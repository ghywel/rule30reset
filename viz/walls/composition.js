'use strict';

// Bit 128 is site 0. Even the widest run stays between sites -97 and 97.
const at = i => 1n << BigInt(i+128);
const bit = (x,i) => Number((x >> BigInt(i+128)) & 1n);
const advanceRow = x => (x << 1n) ^ (x | (x >> 1n));
const quadratic = d => d & (d >> 1n);
const sum = a => a.reduce((v,w)=>v^w,0n);
function units(mask){
  const bits=[];
  while(mask){
    const unit=mask & -mask;
    bits.push(unit);
    mask^=unit;
  }
  return bits;
}
const size = mask=>units(mask).length;
const seeds=[at(0)];
while(seeds.length<=49) seeds.push(advanceRow(seeds.at(-1)));

let age=0, horizon=24, mask, waves, sites, probeX=0, probeT=2, spot=0;
let overlay='error', selected=-1, preset='first';

function build(base,changes,steps){
  let x=base, altered=x^changes;
  let parts=units(changes), added=0n;
  const originalCount=parts.length;
  return sequence(steps+1,t=>{
    // The two actual rows serve only as an independent check.
    const actual=x^altered;
    const isolated=parts.slice(0,originalCount);
    const prediction=sum(isolated), composite=sum(parts);
    const row={actual,isolated,prediction,composite,error:actual^prediction,
      residual:actual^composite,births:added};
    if(t===steps) return row;
    // Each older impulse evolves on its original background. Re-use it,
    // then make a new impulse for the parity of interactions at each site.
    added=quadratic(composite);
    const y=advanceRow(x);
    for(let j=0;j<parts.length;j++){
      const d=parts[j];
      added^=quadratic(d);
      parts[j]=advanceRow(x^d)^y;
    }
    parts.push(...units(added));
    x=y;
    altered=advanceRow(altered);
    return row;
  });
}
const signed=i=>i>0?'+'+i:String(i);
const colour=v=>v?'black':'white';
const radius=()=>Math.max(3,age+1);
const natural=()=>seeds[age]^seeds[age+1];
function edit(i){
  if(Math.abs(i)>radius()) return;
  spot=i;
  select(age,mask^at(i),'');
}
function inspectCell(canvas,pick,move,keys,onClick){
  canvas.classList.add('pick');
  canvas.tabIndex=0;
  canvas.onpointermove=e=>{if(e.pointerType==='mouse') move(pick(e));};
  canvas.onclick=e=>onClick(pick(e));
  canvas.onkeydown=e=>{
    if(!keys[e.key])return;
    e.preventDefault();
    keys[e.key]();
  };
}

const paintRow=watch('row',(canvas,w)=>{
  if(!waves) return;
  const narrow=w<530, left=narrow?86:162;
  const r=radius()+1, count=2*r+1;
  const dx=Math.min(55,(w-left-10)/count);
  const start=left+(w-left-10-count*dx)/2;
  const showSingles=sites.length>=2 && sites.length<=3;
  const s=surface(canvas,(narrow?253:285)+(showSingles?sites.length*(narrow?32:37):0));
  const x=i=>start+(i+r)*dx, pitch=narrow?32:37;
  const names=narrow?['Original','Altered','Flips','Sum','Correction','Actual']:['Original row','Altered row','Where they differ','Single flips · XOR','Adjacent pairs','Actual next damage'];

  const values=[seeds[age],seeds[age]^mask,mask,waves[1].prediction,waves[1].births,waves[1].actual];
  if(showSingles) {
    names.splice(3,0,...sites.map(i=>narrow?`${signed(i)} alone`:`Flip ${signed(i)} alone`));
    values.splice(3,0,...waves[1].isolated);
  }
  const ys=sequence(names.length,j=>33+j*pitch+(j>=3?20:0));
  const pairIndex=names.length-2;
  s.label('Site',left-10,14,'right',muted,true);
  const interval=Math.ceil(29/dx);
  for(let i=-r;i<=r;i++){
    if(i%interval===0) s.label(signed(i),x(i)+dx/2,14,'center',i?muted:blue,true);
  }
  s.path([[0,ys[3]-13],[w,ys[3]-13]],'#cdd6d9',1);
  names.forEach((name,j)=>{
    s.label(name,left-10,ys[j]+(pitch-6)/2,'right',j===pairIndex?coral:j===names.length-1?blue:ink,true);
    for(let i=-r;i<=r;i++){
      const v=bit(values[j],i);
      const c=j<2?ink:j===pairIndex?coral:blue;
      const h=pitch-6;
      s.box(x(i),ys[j],dx-(dx>5?1:0),h,v?c:paper);
      if(dx>14) s.label(v,x(i)+dx/2,ys[j]+h/2,'center',v?'white':muted,true);
    }
  });
  s.outline(x(spot)-1,ys[0]-2,dx+1,ys.at(-1)+pitch-ys[0]-2,'#bf8900',2);
  const flags=values.map(v=>bit(v,spot));
  const [before,after,changed]=flags;
  const [pred,correction,actual]=flags.slice(-3);
  $('local').textContent=`Site ${signed(spot)} · ${colour(before)} → ${colour(after)} (${changed?'flipped':'unchanged'}). Next damage is ${pred} XOR ${correction} = ${actual}. `+
    (correction?`Both ${signed(spot)} and ${signed(spot+1)} flipped. Reverse the prediction here.`:'No adjacent pair starts here.');
  const pick=e=>Math.floor((e.clientX-canvas.getBoundingClientRect().left-start)/dx)-r;
  function move(i) {
    if(Math.abs(i)>r || i===spot)return;
    spot=i;
    paintRow();
  }
  inspectCell(canvas,pick,move,{
    ArrowLeft:()=>move(spot-1), ArrowRight:()=>move(spot+1), Enter:()=>edit(spot),' ':()=>edit(spot)
  },edit);
});

const paintPlanes=watch('planes',(canvas,w)=>{
  if(!waves) return;
  const stack=w<890, count=stack?1:3, gap=16, chunk=(w-gap*(count-1))/count;
  const left=33;
  const r=Math.max(3,...sites.map(Math.abs))+horizon;
  const dx=(chunk-left-16)/(2*r+1),dy=clamp(dx,4.6,13);
  const panelH=68+dy*(horizon+1);
  const s=surface(canvas,panelH*(stack?3:1)+3);
  const top=j=>stack?j*panelH:0, start=j=>stack?0:j*(chunk+gap);
  const z=overlay==='error'?'XOR mistakes':overlay==='births'?'New corrections':'Remaining errors';
  const names=[selected===-1?'Independent XOR':`Flip at ${signed(sites[selected])} alone`,'Actual damage',z];
  names.forEach((name,j)=>{
    const px=start(j)+left,py=top(j)+51;
    const x=i=>px+(r+i)*dx;
    s.label(name,start(j)+4,top(j)+14,'left',j===2?coral:ink,true);
    s.label('Tick',px-3,py-26,'right');
    for(const site of [-r,0,r]) s.label(signed(site),x(site)+dx/2,py-15);
    waves.forEach((row,t)=>{
      const y=py+t*dy;
      const field=j===0?(selected===-1?row.prediction:row.isolated[selected]):j===1?row.actual:row[overlay];
      if(t===probeT || (t%Math.ceil(22/dy)===0 && Math.abs(t-probeT)*dy>14)){
        s.label(t,px-5,y+dy/2,'right',t===probeT?coral:muted,t===probeT);
      }
      for(let i=-r;i<=r;i++){
        const c=bit(field,i)?(j===2?coral:blue):paper;
        s.box(x(i),y,dx-(dx>=9?1:0),dy-(dy>=9?1:0),c);
      }
    });
    if(j===2 && overlay==='error' && preset==='first') {
      const line=[[x(-2)+dx/2,py+dy/2],[x(horizon-2)+dx/2,py+(horizon+.5)*dy]];
      s.path(line,'white',2.8);
      s.path(line,ink,1.5,[3,3]);
    }
    const u=x(probeX)+dx/2,v=py+(probeT+.5)*dy;
    s.path([[px,v],[px+dx*(2*r+1),v]],'#384c6288',1);
    s.path([[u,py],[u,py+dy*(horizon+1)]],'#384c6288',1);
    const box=Math.max(dx,7);
    s.outline(u-box/2,v-Math.max(7,dy)/2,box,Math.max(7,dy),gold,2);
  });
  const row=waves[probeT];
  const contributors=row.isolated.reduce((n,v)=>n+bit(v,probeX),0);
  $('probe').textContent=`After ${probeT} ticks · site ${signed(probeX)} · ${contributors} individual hits give XOR ${bit(row.prediction,probeX)}. Actual ${bit(row.actual,probeX)}. Corrected sum ${bit(row.composite,probeX)}. `+
    (bit(row.births,probeX)?'A new correction starts here.':'');
  function move([i,t]) {
    if(Math.abs(i)>r||t<0||t>horizon||i===probeX&&t===probeT)return;
    probeX=i;probeT=t;paintPlanes();
  }
  function pick(e){
    const rect=canvas.getBoundingClientRect();
    const u=e.clientX-rect.left,v=e.clientY-rect.top;
    const j=stack?Math.floor(v/panelH):Math.floor(u/(chunk+gap));
    return [Math.floor((u-start(j)-left)/dx)-r,Math.floor((v-top(j)-51)/dy)];
  }
  inspectCell(canvas,pick,move,{
    ArrowRight:()=>move([probeX+1,probeT]),ArrowLeft:()=>move([probeX-1,probeT]),
    ArrowUp:()=>move([probeX,probeT-1]),ArrowDown:()=>move([probeX,probeT+1])
  },move);
});

function draw(){
  waves=build(seeds[age],mask,horizon);
  const wrong=waves.reduce((n,row)=>n+size(row.error),0);
  const span=sites.length ? sites.at(-1)-sites[0]+1 : 0;
  const area=span?horizon*(span+horizon+1):0;
  const left=waves.reduce((n,row)=>n+size(row.residual),0);
  const t=waves.findIndex(r=>r.error!==0n);
  probeT=t<0?2:t;
  probeX=t<0?0:units(waves[t].error)[0].toString(2).length-129;
  choose('horizons',horizon);
  choose('overlays',overlay);
  $('totals').innerHTML=`<p><strong>${t<0?'None':'Tick '+t}</strong>first XOR mistake</p>
    <p><strong>${fmt(wrong)}</strong>wrong cells${area?' out of '+fmt(area):''} in ${horizon} ticks</p>
    <p><strong>${fmt(left)}</strong>wrong after corrections</p>`;
  if(preset==='first'){
    const track=waves.slice(0,16).map((r,t)=>bit(r.error,t-2)).join('');
    readout('story','The two natural flips leave a repeating error',
      `The first row grows from one black cell to three. That changes sites −1 and +1. Two ticks later, neither flip alone affects the centre. Together they do. Follow the dotted diagonal in “XOR mistakes”. It reads <b>${track}</b> from tick 0. The 0011 rhythm repeats forever along this moving line.`);
  }else if(preset==='apart'){
    readout('story','Moving the left flip one site prevents all collisions',
      'The +1 flip only affects sites at or beyond the old right edge. The −2 flip stays at least two places to its left. Their damage patterns never occupy adjacent sites, so the independent sum stays exact forever.');
  }else if(preset==='triple'){
    readout('story','A genuine three-way correction',
      'After two ticks at site 0, even adding all three pair corrections leaves the wrong bit. The response to all three includes a further interaction. The new corrections in the diagram already account for it.');
  }else{
    readout('story',t<0?'No collision in this window':`First disagreement after ${t} ${t===1?'tick':'ticks'}`,
      'Compare “New corrections” with “XOR mistakes”. A correction is a new flip, whose spread can create or erase errors at later ticks. Zero remaining errors checks the composition against a separate two-row simulation.');
  }
  paintRow();
  paintPlanes();
}

function select(t,changes,key){
  age=t;
  mask=changes;
  preset=key;
  spot=clamp(spot,-radius(),radius());
  if(key!=='')spot=key==='triple'?1:0;
  sites=units(mask).map(b=>b.toString(2).length-129);
  selected=-1;
  $('view').replaceChildren(new Option('All single effects · XOR','-1'));
  sites.forEach((i,j)=>$('view').add(new Option(`Flip at site ${signed(i)} alone`,j)));
  $('age').value=age;
  $('back').disabled=!age;
  $('forward').disabled=age===48;
  $('setup').textContent=`Tick ${age} spans ${2*age+1} ${age?'cells':'cell'}. `+
    (mask===natural()?`The altered row is exactly tick ${age+1}.`:'The altered row is a custom experiment.')+
    ` Selected flips · ${sites.length}.`;
  choose('presets',key);
  choose('compare',key);
  draw();
}
function useAge(t){
  const a=clamp(Math.round(t),0,48);
  select(a,seeds[a]^seeds[a+1],a===0?'first':a===16?'many':'natural');
}
$('age').onchange=()=>useAge(Number($('age').value));
$('back').onclick=()=>useAge(age-1);
$('forward').onclick=()=>useAge(age+1);
$('natural').onclick=()=>useAge(age);
$('view').onchange=()=>{selected=Number($('view').value);paintPlanes();};
for(const b of $('horizons').children) b.onclick=()=>{horizon=Number(b.value);draw();};
for(const b of $('overlays').children) b.onclick=()=>{overlay=b.value;choose('overlays',overlay);paintPlanes();};
for(const b of document.querySelectorAll('#presets button,#compare button'))b.onclick=()=>{
  overlay='error';
  const key=b.value;
  if(key==='first'||key==='many') return useAge(key==='many'?16:0);
  const cells={apart:[-2,1],adjacent:[0,1],triple:[-1,1,2]}[key];
  select(0,sum(cells.map(at)),key);
};
useAge(0);
