'use strict';

const labels=['A','B'];
let histories, variant='base', rays, period;
const parityName=v=>v?'Odd':'Even';

// Prescribe the watched column and solve for one column farther west each time.
// Include the desired final black reading to find the first bit beyond the cut.
function reconstruct(choices) {
  const watched=[1];
  for(const bit of choices) watched.push(bit,1);
  const L=watched.length;
  const cols=[Array(L+1).fill(0),watched];
  while(cols.at(-1).length>1) {
    const a=cols.at(-1), b=cols.at(-2);
    cols.push(sequence(a.length-1,i=>a[i+1]^(a[i]|b[i])));
  }
  return {
    start:sequence(L-1,i=>cols[L-1-i][0]),
    ray:sequence(L+1,i=>cols[L-i][i])
  };
}

// Evolve the six-cell row directly, holding the right wall white.
function run(start) {
  let x=parseInt(start.join(''),2);
  return sequence(11,()=>{
    const v=x&1;
    x=(x>>>1)^(x|(x<<1));
    return v;
  });
}

function parity(ray,r) {
  const mask=r-1n;
  return ray.reduce((v,bit,i)=>(BigInt(i)&mask)===0n ? v^(1-bit) : v,0);
}

// Exhaust the small extension cubes for an exact count alongside the shortcut.
function count(word,r) {
  if(!r) return 1-reconstruct(word).ray[0];
  return count([...word,0],r-1)+count([...word,1],r-1);
}

const cell=(v,extra='')=>`<span class="cell ${v?'black':''} ${extra}">${v}</span>`;
function drawExamples() {
  $('startsHere').innerHTML='';
  $('runs').innerHTML='<small>Tick</small>'+sequence(11,i=>`<small class="${i%2?'':'even'}">${i}</small>`).join('');
  const results=[], choices=[];
  histories.forEach((word,i)=>{
    const {start}=reconstruct(word);
    const trace=run(start);
    const fail=trace.findIndex((v,t)=>!(t%2 || v));
    const row=labels[i];
    $('startsHere').innerHTML+=`<b>${row}</b>`+start.map(v=>cell(v)).join('')+'<small>│ wall</small>';
    $('runs').innerHTML+=`<b>${row}</b>`+trace.map((v,t)=>
      cell(v,fail===t?'failed':fail>=0 && t>fail?'dim':'')).join('');
    results.push(`<b>${row}</b> ${fail===-1?'passes through tick 10':'first fails at tick '+fail}.`);
    word.forEach((bit,j)=>{
      const button=$('odd'+i+j);
      button.textContent=bit;
      button.setAttribute('aria-pressed',!!bit);
    });
    // At r=15 the second clock reads the OR of the two added physical bits.
    const nonwhite=parity(reconstruct([...word,0]).ray,15n);
    choices.push(fail===6 ? `<b>${row}</b> fails at tick 6, so neither extension works.` :
      `<b>${row}</b> needs tick 7 to be <b>${nonwhite?'black':'white'}</b>.`);
  });
  $('lifetimes').innerHTML=results.join(' &nbsp; ');
  $('choice').innerHTML='To keep both extra starting cells white, read column 15 of the second pattern. For rows that pass tick 6, even means choose white at tick 7 and odd means choose black. '+choices.join(' ');
  drawClocks();
}

const media=matchMedia('(max-width:620px)');
function trials() {
  return histories.map(w=>variant==='base'?w:[...w,0]);
}
function drawClocks() {
  choose('variant',variant);
  rays=trials().map(w=>reconstruct(w).ray);
  period=variant==='base'?8:16;
  const grid=$('clocks');
  grid.replaceChildren();
  let different=0;
  for(let r=1;r<=period;r++) {
    if((r-1)%(media.matches?4:8)===0) {
      const key=document.createElement('b');
      key.innerHTML='+<br>A<br>B';
      grid.append(key);
    }
    const button=document.createElement('button');
    const pair=rays.map(ray=>parity(ray,BigInt(r)));
    different+=pair[0]^pair[1];
    button.value=r;
    button.innerHTML=`<small>+${r}</small>`+pair.map(v=>
      `<span class="${v?'odd':''}">${parityName(v)}</span>`).join('');
    button.setAttribute('aria-label',`${r} extra, A ${parityName(pair[0])}, B ${parityName(pair[1])}`);
    button.onclick=()=>pick(r);
    button.onpointerenter=e=>{if(e.pointerType==='mouse') pick(r);};
    grid.append(button);
  }
  $('clockGuide').textContent=`Hover or tap a column. Its number counts free odd readings beyond tick ${variant==='base'?5:7}. This complete pattern repeats every ${period} choices. Only the parities repeat. The counts can change.`;
  const same=histories[0].join('')===histories[1].join('');
  $('comparison').innerHTML=(different ?
    `The two patterns differ at <b>${different} of ${period}</b> positions.` :
    '<b>Every parity matches</b>, however many free readings you add.')+
    (same?' You chose identical histories.':variant==='base' && !different?
      ' Now fix tick 7 white for both. Will the agreement survive?':'');
  answer();
}

function answer() {
  const s=$('length').value.trim();
  if(!/^[0-9]+$/.test(s) || BigInt(s)===0n) {
    choose('clocks',0);
    $('rays').replaceChildren();
    return readout('answer','Enter a positive whole number');
  }
  const r=BigInt(s);
  const phase=Number((r-1n)%BigInt(period))+1;
  choose('clocks',phase);
  const tick=2n*(BigInt(trials()[0].length)+r);
  $('rays').innerHTML=rays.map((ray,i)=>{
    let whites=0;
    const cells=ray.map((v,j)=>{
      const keep=(BigInt(j)&(r-1n))===0n;
      if(keep && !v) whites++;
      return cell(v,keep?'used':'dim');
    });
    return `<div class="diagonal" style="--size:${ray.length}"><b>${labels[i]}</b>${cells.join('')}<b>${whites} → ${parityName(whites%2)}</b></div>`;
  }).join('');
  const details=trials().map((w,i)=>{
    const name=parityName(parity(rays[i],r));
    const tally=r<=8n?` · ${count(w,Number(r))} of ${2**Number(r)} pass`:'';
    return `<b>${labels[i]}</b> · <span class="count">${name}</span>${tally}`;
  });
  readout('answer',`First test at tick ${fmt(tick)}`,...details,
    r<=8n?'All choices counted here. Compare the result with the highlighted column.':
      `Column +${phase} gives the parity across 2<sup>${fmt(r)}</sup> choices without listing them. The full count is unknown here.`);
}
function pick(n) { $('length').value=n; answer(); }
function restore() {
  histories=[[0,0,0],[1,0,0]];
  variant='base';
  $('length').value=1;
  drawExamples();
}
$('settings').innerHTML='<small>Tick</small><small>1</small><small>3</small><small>5</small>';
labels.forEach((name,i)=>{
  const key=document.createElement('b');
  key.textContent=name;
  $('settings').append(key);
  for(let j=0;j<3;j++) {
    const button=document.createElement('button');
    button.id='odd'+i+j;
    button.setAttribute('aria-label',`${name}, black at tick ${2*j+1}`);
    button.onclick=()=>{histories[i][j]^=1;drawExamples();};
    $('settings').append(button);
  }
});
for(const button of $('variant').children) button.onclick=()=>{
  variant=button.value;
  drawClocks();
};
$('restore').onclick=restore;
$('length').oninput=answer;
$('one').onclick=()=>pick(1);
$('million').onclick=()=>pick(1000000);
media.onchange=drawClocks;
restore();
