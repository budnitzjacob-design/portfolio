const finePointer = window.matchMedia('(any-pointer: fine)');

if (finePointer.matches) {
  const root = document.documentElement;
  const reducedMotion = window.matchMedia('(prefers-reduced-motion: reduce)');
  const canvas = document.createElement('canvas');
  canvas.id = 'dodeca-cursor';
  canvas.setAttribute('aria-hidden', 'true');
  const ctx = canvas.getContext('2d');
  document.body.append(canvas);

  // The five points around each icosahedron vertex form a pentagonal face
  // of its dual, the regular dodecahedron.
  const phi = (1 + Math.sqrt(5)) / 2;
  const ico = [];
  for (const a of [-1, 1]) for (const b of [-1, 1]) {
    ico.push([0, a, b * phi], [a, b * phi, 0], [b * phi, 0, a]);
  }
  const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
  const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
  const norm = a => { const length = Math.hypot(...a); return a.map(v => v / length); };
  const triangles = [];
  for (let i = 0; i < ico.length; i++) for (let j = i + 1; j < ico.length; j++) for (let k = j + 1; k < ico.length; k++) {
    const distance = (a, b) => a.reduce((sum, v, n) => sum + (v - b[n]) ** 2, 0);
    if ([distance(ico[i], ico[j]), distance(ico[j], ico[k]), distance(ico[k], ico[i])].every(d => Math.abs(d - 4) < 0.001)) triangles.push([i, j, k]);
  }
  const vertices = triangles.map(face => norm(face.reduce((sum, index) => sum.map((v, axis) => v + ico[index][axis]), [0, 0, 0])));
  const faces = ico.map((axis, index) => {
    const normal = norm(axis);
    const reference = Math.abs(normal[2]) < 0.9 ? [0, 0, 1] : [0, 1, 0];
    const u = norm(cross(reference, normal));
    const v = cross(normal, u);
    const points = triangles.map((triangle, point) => triangle.includes(index) ? point : -1).filter(point => point >= 0);
    points.sort((a, b) => Math.atan2(dot(vertices[a], v), dot(vertices[a], u)) - Math.atan2(dot(vertices[b], v), dot(vertices[b], u)));
    return points;
  });

  const hotspot = { x: 8, y: 2 };
  const shape = ['  #####  ', ' ####### ', '###   ###', '##     ##', '      ###', '     ### ', '    ###  ', '   ###   ', '   ##    ', '         ', '   ##    ', '   ##    '];
  const pixels = shape.flatMap((row, y) => Array.from(row, (pixel, x) => pixel === '#' ? { x: x + 3, y: y + 2 } : null).filter(Boolean));
  function questionMark(color) {
    const art = document.createElement('canvas');
    art.width = 24;
    art.height = 26;
    const paint = art.getContext('2d');
    paint.scale(1.5, 1.5);
    for (const [fill, border, offset] of [['#121c2a', 2, 1], ['#fff', 1.5, 0], ['#202939', 0.75, 0], [color, 0, 0]]) {
      paint.fillStyle = fill;
      for (const {x, y} of pixels) paint.fillRect(x - border, y - border + offset, 1 + 2 * border, 1 + 2 * border);
    }
    return art.toDataURL();
  }
  const questionMarks = ['#ef3038', '#ffdf28', '#37bf52'].map(questionMark);
  let cursor = 0;
  let position = null;
  let frame = 0;

  function resize() {
    const density = devicePixelRatio || 1;
    canvas.width = Math.ceil(innerWidth * density);
    canvas.height = Math.ceil(innerHeight * density);
    ctx.setTransform(density, 0, 0, density, 0, 0);
  }
  function rotate(point, angle) {
    const [x, y, z] = point;
    const cy = Math.cos(angle), sy = Math.sin(angle);
    const cx = Math.cos(angle * 0.67), sx = Math.sin(angle * 0.67);
    const x1 = x * cy + z * sy;
    const z1 = z * cy - x * sy;
    return [x1, y * cx - z1 * sx, y * sx + z1 * cx];
  }
  function render(now) {
    frame = 0;
    ctx.clearRect(0, 0, innerWidth, innerHeight);
    if (cursor !== 0 || !position) return;
    const angle = reducedMotion.matches ? 0.55 : now * 0.00048 + 0.55;
    const transformed = vertices.map(point => rotate(point, angle));
    const projected = transformed.map(([x, y, z]) => {
      const scale = 11.7 * 3.5 / (3.5 - z);
      return [position.x + x * scale, position.y - y * scale];
    });
    const visible = faces.map((points, index) => {
      const [a, b, c] = points.map(i => transformed[i]);
      const normal = norm(cross(b.map((value, i) => value - a[i]), c.map((value, i) => value - a[i])));
      return { points, index, normal, depth: points.reduce((sum, i) => sum + transformed[i][2], 0) / points.length };
    }).filter(face => face.normal[2] > 0).sort((a, b) => a.depth - b.depth);
    ctx.save();
    ctx.lineJoin = 'round';
    ctx.lineCap = 'round';
    for (const face of visible) {
      const light = Math.max(0, dot(face.normal, norm([-0.5, 0.7, 1])));
      const hue = [210, 186, 258, 44, 168, 224, 197, 286, 34, 175, 232, 205][face.index];
      const points2d = face.points.map(index => projected[index]);
      const ys = points2d.map(point => point[1]);
      const gradient = ctx.createLinearGradient(0, Math.min(...ys), 0, Math.max(...ys) + 0.01);
      gradient.addColorStop(0, `hsl(${hue} 48% ${Math.round(58 + light * 24)}%)`);
      gradient.addColorStop(0.34, `hsl(${hue} 55% ${Math.round(34 + light * 23)}%)`);
      gradient.addColorStop(0.52, `hsl(${hue} 28% ${Math.round(74 + light * 13)}%)`);
      gradient.addColorStop(1, `hsl(${hue} 58% ${Math.round(29 + light * 19)}%)`);
      ctx.beginPath();
      points2d.forEach(([x, y], number) => {
        if (number) ctx.lineTo(x, y); else ctx.moveTo(x, y);
      });
      ctx.closePath();
      ctx.fillStyle = gradient;
      ctx.fill();
      ctx.strokeStyle = '#203747';
      ctx.lineWidth = 0.8;
      ctx.stroke();
    }
    ctx.restore();
    if (!reducedMotion.matches) frame = requestAnimationFrame(render);
  }
  function updateCursor() {
    root.style.setProperty('--archive-cursor', cursor === 0 ? 'none' : `url("${questionMarks[cursor - 1]}") ${hotspot.x} ${hotspot.y}, auto`);
    if (cursor !== 0) {
      cancelAnimationFrame(frame);
      frame = 0;
      ctx.clearRect(0, 0, innerWidth, innerHeight);
    } else if (position && !frame) frame = requestAnimationFrame(render);
  }
  window.addEventListener('pointermove', event => {
    if (event.pointerType !== 'mouse') return;
    position = { x: event.clientX, y: event.clientY };
    if (cursor === 0 && !frame) frame = requestAnimationFrame(render);
  }, {passive: true});
  document.addEventListener('mouseleave', () => { position = null; ctx.clearRect(0, 0, innerWidth, innerHeight); });
  window.addEventListener('contextmenu', event => {
    if (event.button !== 2) return;
    event.preventDefault();
    cursor = (cursor + 1) % 4;
    updateCursor();
  });
  window.addEventListener('resize', resize);
  reducedMotion.addEventListener('change', () => { if (cursor === 0 && position && !frame) frame = requestAnimationFrame(render); });
  resize();
  root.classList.add('archive-cursor');
  updateCursor();
}
