(function (global) {
  'use strict';

  const DIRECT_CUTOFF_UTC = Date.UTC(2027, 0, 11, 23, 59, 59); // Jan 11, 2027

  // --- Minimal Pure-JS ZIP Reader (Stored + Deflate via DecompressionStream) ---
  async function readZipEntries(arrayBuffer) {
    const view = new DataView(arrayBuffer);
    const bytes = new Uint8Array(arrayBuffer);
    let eocd = -1;
    for (let i = bytes.length - 22; i >= Math.max(0, bytes.length - 65558); i--) {
      if (view.getUint32(i, true) === 0x06054b50) { eocd = i; break; }
    }
    if (eocd === -1) throw new Error('Invalid ZIP archive.');
    const cdSize = view.getUint32(eocd + 12, true);
    const cdOffset = view.getUint32(eocd + 16, true);
    const entries = [];
    let p = cdOffset;
    const dec = new TextDecoder('utf-8');
    while (p < cdOffset + cdSize) {
      if (view.getUint32(p, true) !== 0x02014b50) break;
      const method = view.getUint16(p + 10, true);
      const compSize = view.getUint32(p + 20, true);
      const nameLen = view.getUint16(p + 28, true);
      const extraLen = view.getUint16(p + 30, true);
      const commLen = view.getUint16(p + 32, true);
      const lfhOffset = view.getUint32(p + 42, true);
      const name = dec.decode(bytes.subarray(p + 46, p + 46 + nameLen));
      p += 46 + nameLen + extraLen + commLen;
      if (name.endsWith('/')) continue;
      const lNameLen = view.getUint16(lfhOffset + 26, true);
      const lExtraLen = view.getUint16(lfhOffset + 28, true);
      const dataStart = lfhOffset + 30 + lNameLen + lExtraLen;
      const raw = bytes.subarray(dataStart, dataStart + compSize);
      let out;
      if (method === 0) out = raw;
      else if (method === 8 && typeof DecompressionStream !== 'undefined') {
        const ds = new DecompressionStream('deflate-raw');
        const w = ds.writable.getWriter();
        w.write(raw);
        w.close();
        out = new Uint8Array(await new Response(ds.readable).arrayBuffer());
      } else continue;
      const isText = /\.(html?|css|js|xml|txt|svg|json)$/i.test(name);
      entries.push({ name: name.replace(/^\.?\//, ''), bytes: out, text: isText ? dec.decode(out) : null });
    }
    return entries;
  }

  // --- Minimal Pure-JS Uncompressed ZIP Writer (supports Uint8Array or string content) ---
  function crc32(bytes) {
    let c = 0xffffffff;
    for (let i = 0; i < bytes.length; i++) {
      c ^= bytes[i];
      for (let k = 0; k < 8; k++) c = (c >>> 1) ^ (0xedb88320 & -(c & 1));
    }
    return (c ^ 0xffffffff) >>> 0;
  }

  function createZipUint8Array(files) {
    const enc = new TextEncoder();
    const locals = [];
    const centrals = [];
    let offset = 0;
    for (const f of files) {
      const nameBytes = enc.encode(f.name);
      const dataBytes = f.bytes instanceof Uint8Array ? f.bytes : enc.encode(f.content || '');
      const crc = crc32(dataBytes);
      const lh = new Uint8Array(30 + nameBytes.length);
      const lv = new DataView(lh.buffer);
      lv.setUint32(0, 0x04034b50, true);
      lv.setUint16(4, 20, true);
      lv.setUint32(14, crc, true);
      lv.setUint32(18, dataBytes.length, true);
      lv.setUint32(22, dataBytes.length, true);
      lv.setUint16(26, nameBytes.length, true);
      lh.set(nameBytes, 30);
      locals.push(lh, dataBytes);

      const ch = new Uint8Array(46 + nameBytes.length);
      const cv = new DataView(ch.buffer);
      cv.setUint32(0, 0x02014b50, true);
      cv.setUint16(4, 20, true);
      cv.setUint16(6, 20, true);
      cv.setUint32(16, crc, true);
      cv.setUint32(20, dataBytes.length, true);
      cv.setUint32(24, dataBytes.length, true);
      cv.setUint16(28, nameBytes.length, true);
      cv.setUint32(42, offset, true);
      ch.set(nameBytes, 46);
      centrals.push(ch);
      offset += lh.length + dataBytes.length;
    }
    const cdSize = centrals.reduce((s, a) => s + a.length, 0);
    const eocd = new Uint8Array(22);
    const ev = new DataView(eocd.buffer);
    ev.setUint32(0, 0x06054b50, true);
    ev.setUint16(8, files.length, true);
    ev.setUint16(10, files.length, true);
    ev.setUint32(12, cdSize, true);
    ev.setUint32(16, offset, true);
    const out = new Uint8Array(offset + cdSize + 22);
    let pos = 0;
    for (const a of [...locals, ...centrals, eocd]) { out.set(a, pos); pos += a.length; }
    return out;
  }

  function normalizePath(p) {
    return String(p || '').split('#')[0].split('?')[0].replace(/^\/+/, '').replace(/^\.\//, '');
  }

  function auditArchive(entries) {
    const fileSet = new Set(entries.map((e) => e.name.toLowerCase()));
    const htmlEntries = entries.filter((e) => /\.html?$/i.test(e.name));
    const imageEntries = entries.filter((e) => /\.(png|jpe?g|gif|webp|svg|ico)$/i.test(e.name));

    const pages = [];
    const brokenRefs = [];
    let hasBlogRef = false;
    let hasStoreRef = false;
    let hasFormRef = false;

    for (const e of htmlEntries) {
      const html = e.text || '';
      const titleMatch = html.match(/<title[^>]*>([\s\S]*?)<\/title>/i);
      const title = titleMatch ? titleMatch[1].trim() : e.name;

      if (/\/blog(?:\.html|\/|\b)|wsite-blog/i.test(html)) hasBlogRef = true;
      if (/\/store\/|wsite-com-product|weebly-commerce/i.test(html)) hasStoreRef = true;
      if (/formSubmit\.php|wsite-form/i.test(html)) hasFormRef = true;

      let imgCount = 0;
      const pageBroken = [];

      const attrRe = /<(?:img|a)\b[^>]*?\b(?:src|href)\s*=\s*["']([^"']+)["']/gi;
      let m;
      while ((m = attrRe.exec(html)) !== null) {
        const tag = m[0].slice(0, 4).toLowerCase();
        const rawUrl = m[1].trim();
        if (tag.startsWith('<img')) imgCount++;
        if (!rawUrl || /^(https?:|mailto:|tel:|javascript:|data:|#|\/\/)/i.test(rawUrl)) continue;
        const norm = normalizePath(rawUrl).toLowerCase();
        if (norm && !fileSet.has(norm)) {
          pageBroken.push(rawUrl);
          brokenRefs.push({ page: e.name, ref: rawUrl });
        }
      }

      const notes = [];
      if (/formSubmit\.php|wsite-form/i.test(html)) notes.push('Weebly form (needs replacement)');
      if (/\/blog(?:\.html|\/)/i.test(html)) notes.push('Blog link');
      if (/\/store\//i.test(html)) notes.push('Store link');

      pages.push({
        name: e.name,
        title,
        imgCount,
        brokenCount: pageBroken.length,
        broken: pageBroken,
        notes,
        html
      });
    }

    const redirectPairs = pages
      .filter((p) => !/^index\.html?$/i.test(p.name))
      .map((p) => {
        const from = '/' + p.name;
        const to = '/' + p.name.replace(/\.html?$/i, '');
        return { from, to };
      });

    const dbWarnings = [];
    if (hasBlogRef) dbWarnings.push({ level: 'high', title: 'Blog References Detected', desc: 'Weebly Archive ZIPs may omit database-backed blog posts. Download your "My Data" export separately before login closes.' });
    if (hasStoreRef) dbWarnings.push({ level: 'high', title: 'Store / Product Links Detected', desc: 'Weebly Archive ZIPs may omit online store catalogs and orders. Export your store data / "My Data" separately.' });
    if (hasFormRef) dbWarnings.push({ level: 'warn', title: 'Weebly Contact Forms Detected', desc: 'Forms pointing to Weebly formSubmit.php will stop working on static hosting. Replace with Formspree, Tally, or WPForms.' });
    if (!dbWarnings.length) dbWarnings.push({ level: 'ok', title: 'No Blog / Store / Form References Found', desc: 'Still verify you downloaded "My Data" if you ever used blogs, stores, or memberships.' });

    return {
      entries,
      totalFiles: entries.length,
      pages,
      imageCount: imageEntries.length,
      brokenRefs,
      redirectPairs,
      dbWarnings
    };
  }

  function buildNetlifyRedirects(pairs) {
    if (!pairs.length) return '# No legacy .html pages found beyond index.html\n';
    return '# Netlify / Cloudflare Pages _redirects (generated offline by WeeblyExit)\n' +
      pairs.map((r) => r.from + '  ' + r.to + '  301').join('\n') + '\n';
  }

  function buildHtaccess(pairs) {
    const lines = [
      '# Apache / WordPress 301 Redirects (generated offline by WeeblyExit)',
      'RewriteEngine On'
    ];
    pairs.forEach((r) => {
      lines.push('Redirect 301 ' + r.from + ' ' + r.to);
    });
    return lines.join('\n') + '\n';
  }

  function buildVercelJson(pairs) {
    return JSON.stringify({
      redirects: pairs.map((r) => ({ source: r.from, destination: r.to, permanent: true }))
    }, null, 2) + '\n';
  }

  function cleanWeeblyHtml(html) {
    let out = html;
    out = out.replace(/<script[^>]*weebly\.com[^>]*>[\s\S]*?<\/script>/gi, '<!-- Weebly script removed by WeeblyExit -->');
    out = out.replace(/action=["'][^"']*formSubmit\.php[^"']*["']/gi, 'action="#replace-with-your-form-endpoint"');
    return out;
  }

  function buildCleanedStaticZip(audit) {
    const files = audit.entries.map((e) => {
      if (/\.html?$/i.test(e.name) && typeof e.text === 'string') {
        return { name: e.name, content: cleanWeeblyHtml(e.text) };
      }
      return { name: e.name, bytes: e.bytes, content: e.text || '' };
    });
    files.push({ name: '_redirects', content: buildNetlifyRedirects(audit.redirectPairs) });
    files.push({ name: '.htaccess', content: buildHtaccess(audit.redirectPairs) });
    files.push({ name: 'vercel.json', content: buildVercelJson(audit.redirectPairs) });
    return createZipUint8Array(files);
  }

  function xmlEsc(s) {
    return String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
  }

  function buildWordPressWXR(audit, isPro) {
    const list = isPro ? audit.pages : audit.pages.slice(0, 1);
    const items = list.map((p, idx) => {
      const bodyMatch = p.html.match(/<body[^>]*>([\s\S]*?)<\/body>/i);
      const body = cleanWeeblyHtml(bodyMatch ? bodyMatch[1].trim() : p.html);
      const slug = p.name.replace(/\.html?$/i, '').toLowerCase().replace(/[^a-z0-9\-]+/g, '-');
      return [
        '  <item>',
        '    <title>' + xmlEsc(p.title) + '</title>',
        '    <wp:post_id>' + (idx + 1) + '</wp:post_id>',
        '    <wp:post_name>' + xmlEsc(slug) + '</wp:post_name>',
        '    <wp:status>publish</wp:status>',
        '    <wp:post_type>page</wp:post_type>',
        '    <content:encoded><![CDATA[' + body.replace(/\]\]>/g, ']]]]><![CDATA[>') + ']]></content:encoded>',
        '  </item>'
      ].join('\n');
    }).join('\n');

    return [
      '<?xml version="1.0" encoding="UTF-8" ?>',
      '<rss version="2.0" xmlns:content="http://purl.org/rss/1.0/modules/content/" xmlns:wp="http://wordpress.org/export/1.2/">',
      '<channel>',
      '  <title>WeeblyExit WordPress Export</title>',
      '  <wp:wxr_version>1.2</wp:wxr_version>',
      items,
      '</channel>',
      '</rss>'
    ].join('\n') + '\n';
  }

  function buildAuditReportMd(audit) {
    const lines = [
      '# WeeblyExit — Offline Archive ZIP Audit Report',
      '',
      '- Total files in ZIP: ' + audit.totalFiles,
      '- HTML pages found: ' + audit.pages.length,
      '- Image / media files found: ' + audit.imageCount,
      '- Broken internal links / missing images: ' + audit.brokenRefs.length,
      '- Legacy `.html` 301 redirect rules generated: ' + audit.redirectPairs.length,
      '',
      '## Database-Backed Content Warnings',
      ''
    ];
    audit.dbWarnings.forEach((w) => lines.push('- **' + w.title + '**: ' + w.desc));
    if (audit.brokenRefs.length) {
      lines.push('', '## Broken Internal Links & Missing Images', '');
      audit.brokenRefs.forEach((b) => lines.push('- `' + b.page + '` -> missing `' + b.ref + '`'));
    }
    return lines.join('\n') + '\n';
  }

  function generateSampleEntries() {
    const enc = new TextEncoder();
    const mk = (name, text) => ({ name, text, bytes: enc.encode(text) });
    return [
      mk('index.html', '<html><head><title>Home — Taipei Craft Studio</title><script src="https://cdn2.editmysite.com/js/weebly.com/tracker.js"></script></head><body><h1>Welcome</h1><img src="uploads/hero.jpg"><a href="about.html">About</a><a href="/blog.html">Blog</a><a href="/store/p1/ceramic-mug.html">Shop</a></body></html>'),
      mk('about.html', '<html><head><title>About Us</title></head><body><h1>Our Story</h1><img src="uploads/missing-logo.png"><a href="contact.html">Contact</a></body></html>'),
      mk('contact.html', '<html><head><title>Contact</title></head><body><h1>Contact</h1><form class="wsite-form" action="//www.weebly.com/weebly/apps/formSubmit.php"><input name="email"></form></body></html>'),
      { name: 'uploads/hero.jpg', text: null, bytes: new Uint8Array([0xff, 0xd8, 0xff, 0xd9]) }
    ];
  }

  if (typeof module !== 'undefined' && module.exports) {
    module.exports = {
      auditArchive,
      buildNetlifyRedirects,
      buildHtaccess,
      buildVercelJson,
      buildCleanedStaticZip,
      buildWordPressWXR,
      generateSampleEntries
    };
    return;
  }

  // --- Browser UI ---
  const state = { audit: null, isPro: (typeof window !== "undefined" && !!window.WEEBLY_EXIT_CONFIG && window.WEEBLY_EXIT_CONFIG.offlinePro === true), activeTab: 'audit' };
  const $ = (id) => document.getElementById(id);

  function updateCountdown() {
    const diff = DIRECT_CUTOFF_UTC - Date.now();
    const el = $('countdown-pill');
    if (!el) return;
    if (diff <= 0) { el.textContent = 'Direct Weebly Cutoff Passed (Jan 11, 2027)'; return; }
    el.textContent = 'Direct Login (Jan 11, 2027): ' + Math.floor(diff / 86400000) + ' days left';
  }

  function applyAffiliates() {
    const aff = global.AFFILIATES || {};
  }

  function esc(s) {
    return String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
  }

  function downloadBlob(name, content, mime) {
    const blob = new Blob([content], { type: mime });
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = url;
    a.download = name;
    document.body.appendChild(a);
    a.click();
    a.remove();
    setTimeout(() => URL.revokeObjectURL(url), 1000);
  }

  function renderAudit() {
    const a = state.audit;
    if (!a) return;
    $('workspace').classList.remove('hidden');
    $('btn-clear').classList.remove('hidden');

    $('kpi-pages').textContent = String(a.pages.length);
    $('kpi-files').textContent = a.totalFiles + ' total files';
    $('kpi-images').textContent = String(a.imageCount);
    $('kpi-broken').textContent = String(a.brokenRefs.length);
    $('kpi-broken-card').className = 'kpi-card ' + (a.brokenRefs.length ? 'is-danger' : '');
    const realWarns = a.dbWarnings.filter((w) => w.level !== 'ok').length;
    $('kpi-warnings').textContent = String(realWarns);
    $('kpi-missing-card').className = 'kpi-card ' + (realWarns ? 'is-warn' : '');
    $('kpi-redirects').textContent = String(a.redirectPairs.length);

    $('exports-tier-note').textContent = state.isPro
      ? 'Pro unlocked: Full Cleaned Static Site ZIP & Full WordPress WXR enabled.'
      : 'Free mode previews 1 page in WordPress WXR. Unlock Pro ($19) for full Cleaned Static Site ZIP & full WXR.';

    const wc = $('warning-cards');
    wc.innerHTML = '';
    a.dbWarnings.forEach((w) => {
      const div = document.createElement('div');
      div.className = 'warn-card ' + w.level;
      div.innerHTML = '<strong>' + esc(w.title) + '</strong><span>' + esc(w.desc) + '</span>';
      wc.appendChild(div);
    });

    const tb = $('pages-tbody');
    tb.innerHTML = '';
    a.pages.forEach((p) => {
      const tr = document.createElement('tr');
      tr.innerHTML =
        '<td><code>' + esc(p.name) + '</code></td>' +
        '<td><strong>' + esc(p.title) + '</strong></td>' +
        '<td>' + p.imgCount + '</td>' +
        '<td>' + (p.brokenCount ? '<strong style="color:#fca5a5">' + p.brokenCount + '</strong> (' + esc(p.broken.join(', ')) + ')' : '<span class="muted">0</span>') + '</td>' +
        '<td>' + esc(p.notes.join('; ') || '—') + '</td>';
      tb.appendChild(tr);
    });

    $('redirects-preview').textContent = buildNetlifyRedirects(a.redirectPairs) + '\n' + buildHtaccess(a.redirectPairs);
  }

  async function handleZipFile(file) {
    if (!file) return;
    try {
      const entries = await readZipEntries(await file.arrayBuffer());
      state.audit = auditArchive(entries);
      $('status-line').textContent = 'Audited ' + file.name + ' (' + entries.length + ' files) 100% offline.';
      renderAudit();
    } catch (err) {
      $('status-line').textContent = 'Could not read ZIP: ' + err.message;
    }
  }

  function requirePro(cb) {
    if (!state.audit) return;
    if (!state.isPro) {
      $('pro').scrollIntoView({ behavior: 'smooth' });
      $('pro-feature-note').textContent = 'Get the Pro offline package ($19 one-time) for full exports.';
      return;
    }
    cb();
  }

  function bindEvents() {
    const dz = $('dropzone');
    const fi = $('file-input');

    $('btn-browse').addEventListener('click', (e) => { e.stopPropagation(); fi.click(); });
    $('btn-sample').addEventListener('click', (e) => {
      e.stopPropagation();
      state.audit = auditArchive(generateSampleEntries());
      $('status-line').textContent = 'Loaded synthetic Weebly Archive sample (3 HTML pages, 1 image, 1 missing image, blog/store/form refs).';
      renderAudit();
    });
    $('btn-clear').addEventListener('click', (e) => {
      e.stopPropagation();
      state.audit = null;
      $('workspace').classList.add('hidden');
      $('btn-clear').classList.add('hidden');
      $('status-line').textContent = 'Cleared from memory.';
    });

    dz.addEventListener('click', () => fi.click());
    dz.addEventListener('dragover', (e) => { e.preventDefault(); dz.classList.add('dragover'); });
    dz.addEventListener('dragleave', () => dz.classList.remove('dragover'));
    dz.addEventListener('drop', (e) => { e.preventDefault(); dz.classList.remove('dragover'); handleZipFile(e.dataTransfer.files[0]); });
    fi.addEventListener('change', () => { handleZipFile(fi.files[0]); fi.value = ''; });

    document.querySelectorAll('.tab').forEach((btn) => {
      btn.addEventListener('click', () => {
        state.activeTab = btn.dataset.tab;
        document.querySelectorAll('.tab').forEach((b) => { b.classList.toggle('active', b === btn); b.setAttribute('aria-selected', String(b === btn)); });
        document.querySelectorAll('.panel').forEach((p) => p.classList.remove('active'));
        $('panel-' + state.activeTab).classList.add('active');
      });
    });

    $('btn-dl-audit-md').addEventListener('click', () => { if (state.audit) downloadBlob('weeblyexit-audit-report.md', buildAuditReportMd(state.audit), 'text/markdown'); });
    $('btn-dl-netlify').addEventListener('click', () => { if (state.audit) downloadBlob('_redirects', buildNetlifyRedirects(state.audit.redirectPairs), 'text/plain'); });
    $('btn-dl-htaccess').addEventListener('click', () => { if (state.audit) downloadBlob('.htaccess', buildHtaccess(state.audit.redirectPairs), 'text/plain'); });
    $('btn-dl-vercel').addEventListener('click', () => { if (state.audit) downloadBlob('vercel.json', buildVercelJson(state.audit.redirectPairs), 'application/json'); });

    $('btn-dl-clean-zip').addEventListener('click', () => requirePro(() => {
      downloadBlob('weeblyexit-cleaned-static-site.zip', buildCleanedStaticZip(state.audit), 'application/zip');
    }));
    $('btn-dl-wxr').addEventListener('click', () => {
      if (!state.audit) return;
      downloadBlob('weeblyexit-wordpress.xml', buildWordPressWXR(state.audit, state.isPro), 'application/xml');
    });

  }

  applyAffiliates();
  bindEvents();
  updateCountdown();
})(typeof window !== 'undefined' ? window : globalThis);

;(function () {
  function renderProPurchase() {
    var cfg = window.WEEBLY_EXIT_CONFIG || {};
    var box = document.getElementById("pro-purchase");
    if (!box) return;
    var price = cfg.proPriceLabel || ("$" + (cfg.proPriceUsd || cfg.priceUsd));
    if (!/one[ -]?time/i.test(price)) price += " one-time";
    document.getElementById("pro-purchase-price").textContent = price;
    var target = document.getElementById("pro-checkout");
    target.textContent = "";
    var url = typeof cfg.checkoutUrl === "string" ? cfg.checkoutUrl.trim() : "";
    if (url && /^https:\/\//i.test(url)) {
      var link = document.createElement("a");
      link.id = "pro-get-link";
      link.className = "btn";
      link.href = url;
      link.target = "_blank";
      link.rel = "noopener noreferrer";
      link.textContent = "Get Pro";
      target.appendChild(link);
    } else {
      target.textContent = "Coming soon on SellApp";
    }
    if (cfg.offlinePro === true) {
      target.textContent = "You are using the Pro offline package.";
    }
  }
  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", renderProPurchase);
  else renderProPurchase();
})();
