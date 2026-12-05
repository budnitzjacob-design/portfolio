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
  const edges = [...new Map(faces.flatMap(points => points.map((a, i) => {
    const b = points[(i + 1) % points.length];
    return [[Math.min(a, b), Math.max(a, b)].join('-'), [a, b]];
  }))).values()];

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
    ctx.save();
    ctx.lineJoin = 'round';
    ctx.lineCap = 'round';
    for (const [a, b] of edges.sort((left, right) =>
      (transformed[left[0]][2] + transformed[left[1]][2]) - (transformed[right[0]][2] + transformed[right[1]][2]))) {
      const depth = (transformed[a][2] + transformed[b][2]) / 2;
      ctx.beginPath();
      ctx.moveTo(...projected[a]);
      ctx.lineTo(...projected[b]);
      ctx.strokeStyle = '#064b25';
      ctx.lineWidth = depth < 0 ? 1.7 : 2.7;
      ctx.stroke();
      ctx.strokeStyle = depth < 0 ? '#3cad62' : '#88f77e';
      ctx.lineWidth = depth < 0 ? 0.75 : 1.3;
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
