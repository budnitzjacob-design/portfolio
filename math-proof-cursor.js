const pointer = window.matchMedia('(any-pointer: fine)');

if (pointer.matches) {
  const root = document.documentElement;
  root.classList.add('archive-cursor');

  const trail = document.createElement('canvas');
  trail.id = 'cursor-trail';
  trail.setAttribute('aria-hidden', 'true');
  const context = trail.getContext('2d');
  document.body.append(trail);

  const lifetime = 3000;
  const hotspot = { x: 8, y: 2 };
  const shape = [
    '  #####  ',
    ' ####### ',
    '###   ###',
    '##     ##',
    '      ###',
    '     ### ',
    '    ###  ',
    '   ###   ',
    '   ##    ',
    '         ',
    '   ##    ',
    '   ##    '
  ];
  const pixels = shape.flatMap((row, y) =>
    Array.from(row, (pixel, x) => pixel === '#' ? { x: x + 3, y: y + 2 } : null).filter(Boolean)
  );

  function drawCursor(color) {
    const canvas = document.createElement('canvas');
    canvas.width = 24;
    canvas.height = 26;
    const ctx = canvas.getContext('2d');
    ctx.scale(1.5, 1.5);
    const paint = (fill, border, offsetY = 0) => {
      ctx.fillStyle = fill;
      for (const {x, y} of pixels) {
        ctx.fillRect(x - border, y - border + offsetY, 1 + 2 * border, 1 + 2 * border);
      }
    };
    paint('#121c2a', 2, 1);
    paint('#fff', 1.5);
    paint('#202939', 0.75);
    paint(color, 0);
    return canvas;
  }

  const cursors = ['#ef3038', '#ffdf28', '#37bf52'].map(drawCursor);
  const reducedMotion = matchMedia('(prefers-reduced-motion: reduce)');
  let color = 0;
  let animation = 0;
  let marks = [];

  function showCursor() {
    root.style.setProperty('--archive-cursor', `url("${cursors[color].toDataURL()}") ${hotspot.x} ${hotspot.y}, auto`);
  }

  function sizeTrail() {
    const density = window.devicePixelRatio || 1;
    trail.width = Math.ceil(innerWidth * density);
    trail.height = Math.ceil(innerHeight * density);
    context.setTransform(density, 0, 0, density, 0, 0);
  }

  function fade(now) {
    context.clearRect(0, 0, innerWidth, innerHeight);
    marks = marks.filter(mark => now - mark.time < lifetime);
    for (const mark of marks) {
      context.globalAlpha = 0.46 * Math.max(0, 1 - (now - mark.time) / lifetime);
      context.drawImage(cursors[mark.color], mark.x - hotspot.x, mark.y - hotspot.y);
    }
    animation = marks.length ? requestAnimationFrame(fade) : 0;
  }

  window.addEventListener('pointermove', event => {
    if (event.pointerType !== 'mouse' || reducedMotion.matches) return;
    const last = marks.at(-1);
    const time = performance.now();
    const { clientX: x, clientY: y } = event;
    if (last && (time - last.time < 16 || Math.hypot(x - last.x, y - last.y) < 9)) return;
    marks.push({x, y, time, color});
    if (!animation) animation = requestAnimationFrame(fade);
  }, {passive: true});

  window.addEventListener('contextmenu', event => {
    if (event.button !== 2) return;
    event.preventDefault();
    color = (color + 1) % cursors.length;
    showCursor();
  });

  window.addEventListener('resize', sizeTrail);
  sizeTrail();
  showCursor();
}
