/* Decorative animation only; Lisp execution remains in WebAssembly. */
(function () {
 'use strict';
 const canvas = document.getElementById('matrix-rain');
 const toggle = document.getElementById('rain-toggle');
 const context = canvas.getContext('2d');
 if (!context) {toggle.checked = false; toggle.disabled = true; return;}
 const reducedMotion = window.matchMedia('(prefers-reduced-motion: reduce)');
 const glyphs = '0123456789NILATOMCONSCARCDRQUOTEｱｲｳｴｵｶｷｸｹｺｻｼｽｾｿ';
 const size = 18; let width = 0, height = 0, drops = [], frame = null, last = 0;
 function resize() {
  width = window.innerWidth; height = window.innerHeight;
  const scale = Math.min(window.devicePixelRatio || 1, 2);
  canvas.width = Math.round(width * scale); canvas.height = Math.round(height * scale);
  context.setTransform(scale, 0, 0, scale, 0, 0);
  context.font = size + 'px monospace';
  drops = Array.from({length: Math.min(Math.ceil(width / size), 180)}, () => Math.random() * height / size);
 }
 function draw(time) {
  frame = null;
  if (!toggle.checked || document.hidden) return;
  if (time - last >= 50) {
   last = time;
   context.fillStyle = 'rgba(10, 18, 13, 0.10)'; context.fillRect(0, 0, width, height);
   for (let i = 0; i < drops.length; i++) {
    context.fillStyle = Math.random() < 0.06 ? '#c5ffdc' : '#35c76b';
    context.fillText(glyphs[Math.floor(Math.random() * glyphs.length)], i * size, drops[i] * size);
    drops[i] += 0.65;
    if (drops[i] * size > height && Math.random() < 0.025) drops[i] = -Math.random() * 20;
   }
  }
  frame = requestAnimationFrame(draw);
 }
 function update() {
  if (frame !== null) cancelAnimationFrame(frame); frame = null;
  if (toggle.checked && !document.hidden) frame = requestAnimationFrame(draw);
  else context.clearRect(0, 0, width, height);
 }
 toggle.checked = !reducedMotion.matches;
 toggle.addEventListener('change', update);
 reducedMotion.addEventListener('change', () => {toggle.checked = !reducedMotion.matches; update();});
 document.addEventListener('visibilitychange', update);
 window.addEventListener('resize', () => {resize(); update();});
 resize(); update();
})();
