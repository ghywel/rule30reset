'use strict';

// Index 0 stays white, depth 1 is immediately to its left.
function wallRows(start, depth, ticks) {
  const length = depth + ticks + 2;
  const rows = [Uint8Array.from({ length }, (_,d) => d > 0 && start(d) ? 1 : 0)];
  for (let t=1; t<=ticks; t++) {
    const prev = rows[t-1], row = new Uint8Array(length);
    for (let d=1; d<length-t; d++) row[d] = rule(prev[d+1],prev[d],prev[d-1]);
    rows.push(row);
  }
  return rows;
}

const stripe = d => d === 1 || d % 2 === 0;
let width, ticks, depth, whole, cut, fail, tick;
function setup() {
  width = Number($('width').value);
  $('kept').textContent = width;
  ticks = Math.max(12,width+6);
  depth = Math.max(14,width+6);
  whole = wallRows(stripe,depth,ticks);
  cut = wallRows(d => d <= width && stripe(d),depth,ticks);
  fail = cut.findIndex((row,t) => !(t%2) && !row[1]);
  setTick(fail,ticks,0);
}
function drawStripes(canvas, w) {
  if (!cut) return;
  const small = w < 520;
  const axis = 34;
  const section = (w-axis)/2;
  const dx = Math.min(22,(section-(small ? 18 : 32))/(depth+1));
  const dy = Math.min(22,Math.max(9,dx));
  const top = 58, gap = dx > 7 ? 1 : 0;
  const s = surface(canvas,top+(ticks+1)*dy+10);
  s.label('Tick',0,38,'left');
  for(let t=0; t<=ticks; t++){
    if (t === tick || (t % (dy < 15 ? 4 : 2) === 0 && Math.abs(t-tick)*dy >= 14)) {
      s.label(t,axis-5,top+(t+.5)*dy,'right',t===tick?blue:muted,t===tick);
    }
  }
  [whole,cut].forEach((rows,side) => {
    const x0 = axis + side*section + (section - (depth+1)*dx - (small?14:22))/2;
    const x = d => x0 + (depth-d)*dx;
    s.label(side ? 'Finite cut' : 'Infinite stripe', x0+dx*(depth+1)/2, 12, 'center',ink,true);
    s.label('Depth '+depth,x0,38,'left');
    s.label('1',x(1)+dx/2,38,'center');
    if(dx>11) s.label('0',x(0)+dx/2,38,'center',blue);
    rows.forEach((row,t) => {
      const y=top+t*dy;
      s.ctx.globalAlpha = t > tick ? .21 : 1;
      for(let d=0; d<=depth; d++) {
        const colour = d===0 ? sky : row[d] ? ink : paper;
        s.box(x(d),y,dx-gap,dy-1,colour);
      }
      const lead=width+2-t;
      if(lead>=1) {
        s.box(x(lead),y,dx-gap,dy-1,gold);
        if(row[lead]) s.box(x(lead)+dx*.22,y+dy*.22,dx*.5,dy*.5,ink);
      }
      if(t%2===0 && (!side || t<=fail)){
        const bad = !row[1];
        if(bad) {
          s.box(x(1),y,dx-gap,dy-1,'#ffb394');
          s.outline(x(1),y,dx-gap,dy-1,coral,2);
        }
        s.label(bad ? '✕':'✓', x(0)+dx+(small?7:12),y+dy/2,'center',bad?coral:mint,true);
      }
      s.ctx.globalAlpha=1;
    });
    s.outline(x0-1,top+tick*dy-1,(depth+1)*dx+1,dy+1,blue,1.6);
    if(side) s.path([[x(width),top-8],[x(width),top+dy+3]],coral,2);
  });
  pickRows(canvas,top,dy,ticks+1,t=>setTick(t));
}
const renderStripes = watch('stripes',drawStripes);
const setTick = player('time','Tick',t => {
  tick = t;
  renderStripes();
  const arrival = width+1;
  if(t<arrival) {
    readout('finding','Still in step',`The first omitted black cell is at depth ${width+2}. Its effect has reached depth ${width+2-t}. Both test cells still agree.`);
  } else if (t === arrival) {
    readout('finding','Different on an odd tick',`The cut now changes the cell at depth 1. Only even ticks count. The next check is tick ${t+1}.`);
  } else if(t<fail) {
    readout('finding','The cut survived a check',`The two readings differed at tick ${arrival}, yet both were black at tick ${arrival+1}. The next even check is tick ${fail}.`);
  } else {
    readout('finding',`First failure at tick ${fail}`,`The cut gives white beside the wall at tick ${fail}. The infinite stripe gives black. That failure comes <strong>${fail-width} ticks beyond the cut width</strong>.`);
  }
},470);
$('first').onclick = () => setTick(width+1);
$('failure').onclick = () => setTick(fail);
$('width').oninput = setup;
setup();

let seed=1493;
const cells = sequence(12,i=>{
  const button=document.createElement('button');
  button.setAttribute('aria-label','Black at depth '+(12-i));
  button.onclick=()=>edit(seed ^ (1<<(11-i)));
  $('editor').append(button);
  return button;
});
function edit(value) {
  seed=value;
  cells.forEach((b,i)=>{
    const bit=seed>>(11-i)&1;
    b.textContent=bit;
    b.setAttribute('aria-pressed',String(!!bit));
  });
  const rows=wallRows(d=>d<=12 && (seed>>(d-1)&1),12,40);
  const death=rows.findIndex((row,t)=>t%2===0 && !row[1]);
  const length=32-Math.clz32(seed);
  const count=death<0 ? rows.length>>1 : death/2;
  $('checks').innerHTML=sequence(count+1,i=>
    `<span class="check ${2*i===death?'fail':''}">${2*i}<b>${2*i===death?'✕':'✓'}</b></span>`).join('');
  readout('answer',death<0?'Still passing':`First failure at tick ${death}`,
    `${count} ${count===1?'check':'checks'} passed. ${length ? 'The last initial black cell is at depth '+length+'. Its first influence reaches the test at tick '+(length-1)+'.' : 'The test cell starts white, so the first check fails immediately.'}`);
}
$('long').onclick=()=>edit(1493);
$('stripe').onclick=()=>edit(0b101010101011);
$('clear').onclick=()=>edit(0);
edit(seed);
