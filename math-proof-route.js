(() => {
  const currentScript = document.currentScript;
  const proofId = currentScript?.dataset.proofId || '';
  const fallback = [...document.body.childNodes];
  const status = document.getElementById('proof-route-status');
  const expectedPaper = document.getElementById('proof-route-pdf')?.href;

  function absolutize(root) {
    for (const el of root.querySelectorAll('[href], [src]')) {
      for (const attr of ['href', 'src']) {
        const val = el.getAttribute(attr);
        if (!val || /^(?:[a-z][a-z0-9+.-]*:|\/\/|\/|#)/i.test(val)) continue;
        el.setAttribute(attr, '/' + val.replace(/^\.\//, ''));
      }
    }
  }

  function loadScript(src) {
    return new Promise((resolve, reject) => {
      const s = document.createElement('script');
      s.src = src;
      s.onload = resolve;
      s.onerror = reject;
      document.body.append(s);
    });
  }

  fetch('/math-proof.html', {credentials: 'same-origin', cache: 'no-cache'})
    .then(res => {
      if (!res.ok) throw new Error('HTTP ' + res.status);
      return res.text();
    })
    .then(htmlText => {
      const doc = new DOMParser().parseFromString(htmlText, 'text/html');
      const record = doc.getElementById(proofId);
      const choice = doc.querySelector(`.select-menu a[href="#${CSS.escape(proofId)}"]`);
      const paper = record?.dataset.pdf;
      const archivePaper = paper ? new URL(paper, location.origin + '/').href : undefined;
      // The route page and shared archive can be deployed or cached independently.
      if (!record?.matches('section.proof') || !choice || (status && archivePaper !== expectedPaper)) {
        throw new Error('The archive does not match this proof route');
      }
      const scripts = [...doc.body.querySelectorAll('script[src]')].map(s => {
        const src = s.getAttribute('src');
        s.remove();
        return src.startsWith('/') ? src : '/' + src.replace(/^\.\//, '');
      });
      absolutize(doc.body);
      // Older reader scripts only recognize the directory form of the route.
      if (location.pathname.endsWith('/index.html')) {
        const path = location.pathname.slice(0, -'index.html'.length);
        history.replaceState(history.state, '', path + location.search + location.hash);
      }
      document.body.replaceChildren(...doc.body.childNodes);
      return scripts.reduce((chain, src) => chain.then(() => loadScript(src)), Promise.resolve());
    })
    .catch(() => {
      document.body.replaceChildren(...fallback);
      const message = status ?? document.body.appendChild(document.createElement('p'));
      message.textContent = 'The proof reader is temporarily unavailable.';
    });
})();
