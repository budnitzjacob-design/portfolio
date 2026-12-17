{
  const dialog = document.getElementById('luminal-announcement');
  const clock = document.getElementById('luminal-clock');
  const selected = document.getElementById('search-input');
  const search = selected ?? document.getElementById('directory-query');
  const sessionKey = selected ? 'luminal-announcement-seen-selected' : 'luminal-announcement-seen';
  const start = Date.UTC(2026, 11, 15, 2, 10, 0);
  const labels = {
    disproved: ['conjecture or theorem', 'conjectures and theorems'],
    priority: ['proof', 'proofs'],
    subfields: ['subfield', 'subfields'],
  };
  let timer;
  let refresh;
  let request;

  function tick() {
    const now = Date.now();
    const seconds = Math.floor(Math.max(0, now - start) / 1000);
    const parts = [Math.floor(seconds / 86400), Math.floor(seconds / 3600) % 24,
      Math.floor(seconds / 60) % 60, seconds % 60];
    clock.textContent = parts.map(part => String(part).padStart(2, '0')).join(':');
    timer = setTimeout(tick, 1000 - now % 1000);
  }

  async function refreshStats() {
    request?.abort();
    const controller = new AbortController();
    request = controller;
    try {
      const response = await fetch('/mathematics/luminal-stats.json', {
        cache: 'no-store',
        signal: controller.signal,
      });
      if (!response.ok) return;
      const stats = await response.json();
      const keys = Object.keys(labels);
      if (controller.signal.aborted || !dialog.open ||
          !keys.every(key => Number.isSafeInteger(stats?.[key]) && stats[key] >= 0)) return;

      for (const key of keys) {
        dialog.querySelector(`[data-luminal="${key}"]`).textContent = stats[key];
        dialog.querySelector(`[data-luminal-label="${key}"]`).textContent = labels[key][stats[key] === 1 ? 0 : 1];
      }
    } catch {
      // Keep the build-time or last successfully fetched figures.
    }
  }

  function showAnnouncement() {
    try {
      if (sessionStorage.getItem(sessionKey)) return;
    } catch {
      // Show the announcement when storage is unavailable.
    }

    dialog.showModal();
    try {
      sessionStorage.setItem(sessionKey, '1');
    } catch {
      // The dialog remains usable when storage is unavailable.
    }
    tick();
    refreshStats();
    refresh = setInterval(refreshStats, 60_000);
  }

  for (const button of dialog.querySelectorAll('button')) {
    button.addEventListener('click', () => dialog.close());
  }
  dialog.addEventListener('close', () => {
    clearTimeout(timer);
    clearInterval(refresh);
    request?.abort();
    search.focus({ preventScroll: true });
  });

  showAnnouncement();
}
