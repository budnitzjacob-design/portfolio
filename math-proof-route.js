(() => {
  const currentScript = document.currentScript;
  const proofId = currentScript?.dataset.proofId || '';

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
      const scripts = [...doc.body.querySelectorAll('script[src]')].map(s => {
        const src = s.getAttribute('src');
        s.remove();
        return src.startsWith('/') ? src : '/' + src.replace(/^\.\//, '');
      });
      absolutize(doc.body);
      document.body.replaceChildren(...doc.body.childNodes);
      return scripts.reduce((chain, src) => chain.then(() => loadScript(src)), Promise.resolve());
    })
    .catch(() => {
      if (proofId) location.replace('/math-proof.html#' + proofId);
    });
})();
