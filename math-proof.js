const menu = document.querySelector('.select-menu');
const choices = [...menu.querySelectorAll('a')];

function selectProof() {
  const selected = choices.find(link => link.hash === location.hash) ?? choices[0];
  for (const choice of choices) {
    const active = choice === selected;
    document.querySelector(choice.hash).hidden = !active;
    if (active) choice.setAttribute('aria-current', 'location');
    else choice.removeAttribute('aria-current');
  }
}

menu.addEventListener('keydown', event => {
  const direction = { ArrowDown: 1, ArrowUp: -1 }[event.key];
  const index = choices.indexOf(event.target);
  if (!direction || index < 0) return;
  event.preventDefault();
  choices[(index + direction + choices.length) % choices.length].focus();
});

window.addEventListener('hashchange', selectProof);
selectProof();
