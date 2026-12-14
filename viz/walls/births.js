'use strict';

// Two-time binomial supports from predict.py. For these 13 columns each
// index fits in 16 bits. High half = r (pulse born at r+1), low = t.
const depth = 12;
const one = new Set([0]);
function toggleTerm(p,n){ if(!p.delete(n)) p.add(n); }
function addTerms(...ps){
  const out=new Set();
  for(const p of ps) for(const i of p) toggleTerm(out,i);
  return out;
}
function multiply(p,q){
  const out=new Set();
  for(const i of p) for(const j of q) toggleTerm(out,i|j);
  return out;
}
function integrate(p){
  const out=new Set();
  for(const i of p){
    const a=i>>>16, b=i&65535;
    toggleTerm(out,i+1);
    toggleTerm(out,(a|(b+1))<<16);
    toggleTerm(out,(a|b)<<16);
  }
  return out;
}
function prefix(x){
  const table=[];
  let far=new Set(), near=new Set();
  for(let k=0;k<=depth;k++){
    const here=new Set();
    for(const i of addTerms(near,far,multiply(near,far))) here.add(i+1);
    if((x>>k)&1) here.add(0);
    table.push(here);
    far=near;
    near=here;
  }
  return table;
}
function compile(x,flips){
  const base=prefix(x), sources=sequence(depth+1,()=>new Set());
  const originals=[flips];
  for(let k=0;k<depth;k++) if((flips>>k)&1) originals.push(1<<k);
  for(const mask of originals){
    const w=prefix(x^mask).map((p,j)=>addTerms(p,base[j]));
    for(let j=2;j<=depth;j++){
      sources[j]=addTerms(sources[j],multiply(w[j-1],w[j-2]));
    }
  }
  for(let k=2;k<=depth-2;k++){
    if(!sources[k].size) continue;
    let far=new Set(), near=one;
    for(let j=k+2;j<=depth;j++){
      const here=integrate(addTerms(near,far,multiply(near,far),
        multiply(near,base[j-3]),multiply(far,base[j-2])));
      for(const i of multiply(near,here)){
        const a=i>>>16,b=i&65535;
        for(const c of sources[k]) toggleTerm(sources[j],((a|c)+1)|b);
      }
      far=near;
      near=here;
    }
  }
  return sources;
}

const matches=(p,t)=>[...p].filter(i=>(Number(t&65535n)&i)===i);
const resultAt=(p,t)=>matches(p,t).length%2;
const periodOf=p=>2**(32-Math.clz32(Math.max(0,...p)));
// Search the suffix strictly after this parent time. Each aligned block
// fixes the high bits, so its first hit is the smallest surviving low mask.
function waitFor(p,t){
  if(!p.size) return null;
  const period=periodOf(p), phase=Number(t&BigInt(period-1));
  let start=phase+1;
  while(start<period){
    const width=start&-start, low=width-1, terms=new Set();
    for(const b of p) if((b&~low&~start)===0) toggleTerm(terms,b&low);
    if(terms.size) return start+Math.min(...terms)-phase;
    start+=width;
  }
  return period+Math.min(...p)-phase;
}
const seedTable=prefix(1);
const seedWord=n=>seedTable.reduce((v,p,j)=>v|(resultAt(p,n)<<j),0);
function naturalAt(n){
  const x=(seedWord(n)<<1)&8191, flips=x^seedWord(n+1n);
  return {x,flips,columns:compile(x,flips)};
}

let ageN=0n, tickH=1n, table=naturalAt(ageN), chosen=3, row=1;
function describe(){
  const p=table.columns[chosen], h=tickH+BigInt(row), t=h-1n;
  const period=periodOf(p), active=matches(p,t), hit=active.length%2;
  const message=hit?'A correction starts here.':'No correction starts here.';
  $('which').textContent=`Tick +${h} · Site ${ageN+1n+h-BigInt(chosen)} · Depth ${chosen}. ${message}`;
  $('bitsRead').textContent=(t&255n).toString(2).padStart(8,'0');
  let why;
  if(chosen<2 || !p.size) why='This depth stays clear forever.';
  else if(chosen===2) why='At an odd starting age this depth fires on every tick.';
  else if(chosen===3) why=ageN%2n?'An odd starting age turns this on at every tick.':'This fires on every even tick forward. Look at the rightmost bit below.';
  else if(chosen===4) why='Add the starting age to the number below. The second bit from the right gives the answer.';
  else if(ageN===0n && chosen===5) why='This fires when either the second or the third bit from the right is on.';
  else if(ageN===0n && chosen===6) why='Read the fourth bit from the right. Reverse it when the three bits to its right are 100.';
  else why=`${active.length} of ${p.size} binary tests pass. An odd number triggers a correction. Each test checks that a particular set of bits is on.`;
  const wait=waitFor(p,t);
  const nextTime=wait===null?'Never':`in ${wait} tick${wait===1?'':'s'}`;
  readout('clock',`Depth ${chosen} · period ${period}`,why,`<b>Next correction</b> · ${nextTime}`);
}

function paintSchedule(canvas,width){
  const left=width>520?78:38, dx=(width-left-4)/13, dy=clamp(dx*.63,16,26), top=25;
  const s=surface(canvas,top+16*dy+5);
  const x=j=>left+(12-j)*dx, y=k=>top+k*dy;
  const xs=j=>x(j)+dx/2;
  const short=tickH>9999999n || (width<=520 && tickH>980n);
  s.label(short?'Δ':'tick',left-8,11,'right');
  for(let j=0;j<=depth;j++) s.label(j,xs(j),11,'center',j===chosen?blue:muted,true);
  s.box(0,y(row),width,dy,'#e4eeff');
  for(let k=0;k<16;k++){
    const h=tickH+BigInt(k);
    s.label(short?'+'+k:h.toString(),left-8,y(k)+dy/2,'right',k===row?blue:muted,k===row);
    for(let j=0;j<=depth;j++){
      const on=resultAt(table.columns[j],h-1n);
      s.box(x(j)+1,y(k)+1,dx-2,dy-2,on?coral:j===chosen||k===row?sky:paper);
    }
  }
  s.outline(x(chosen),y(row),dx,dy,blue,2.5);
  const pick=(j,k)=>{
    if(j<0||j>12||k<0||k>15||(j===chosen && k===row))return;
    chosen=j; row=k; paintSchedule(canvas,width);
  };
  const point=e=>{
    const b=canvas.getBoundingClientRect();
    pick(12-Math.floor((e.clientX-b.left-left)/dx),Math.floor((e.clientY-b.top-top)/dy));
  };
  canvas.classList.add('pick');
  canvas.tabIndex=0;
  canvas.onpointermove=e=>{if(e.pointerType==='mouse')point(e);};
  canvas.onclick=point;
  canvas.onkeydown=e=>{
    const move={ArrowLeft:[1,0],ArrowRight:[-1,0],ArrowDown:[0,1],ArrowUp:[0,-1]}[e.key];
    if(move){e.preventDefault();pick(chosen+move[0],row+move[1]);}
  };
  describe();
}
const drawSchedule=watch('schedule',paintSchedule);
function jump(n,h){
  if(ageN!==n) table=naturalAt(n);
  ageN=n; tickH=h; row=0;
  $('ageN').value=n; $('tickH').value=h;
  $('earlier').disabled=h===1n;
  choose('examples',`${n},${h}`);
  const flips=sequence(13,k=>k).filter(k=>table.flips>>k&1);
  $('origins').textContent=`Start at seed age ${n}. Within this strip, cells at depths ${flips.join(', ')} flip. The first displayed row is +${h} ticks forward.`;
  drawSchedule();
}
$('examples').onclick=e=>{
  const b=e.target.closest('button');
  if(b){ chosen=3; jump(...b.value.split(',').map(BigInt)); }
};
$('jump').onsubmit=e=>{e.preventDefault();jump(BigInt($('ageN').value),BigInt($('tickH').value));};
$('earlier').onclick=()=>jump(ageN,tickH>16n?tickH-16n:1n);
$('later').onclick=()=>jump(ageN,tickH+16n);
jump(0n,1n);

// Independent fixed-site diagram. These 32 small examples use the full
// impulse list. They never supply data to the formula above.
const cellAt=i=>1n<<BigInt(i+96);
const advance=x=>(x<<1n)^(x|(x>>1n));
function directPair(m){
  let x=cellAt(0), waves=[x,cellAt(-m)];
  const rows=[x|cellAt(-m)];
  for(let h=1;h<=m;h++){
    let total=0n, within=0n;
    const y=advance(x);
    waves=waves.map(w=>{
      total^=w;
      within^=w&(w>>1n);
      return y^advance(x^w);
    });
    let b=within^(total&(total>>1n));
    rows.push(b);
    while(b){const w=b&-b;waves.push(w);b^=w;}
    x=y;
  }
  return rows;
}
const pattern=pyramid(31);
let gap=16;
for(let t=0;t<32;t++){
  const b=document.createElement('button');
  b.value=t;
  b.textContent=t;
  const c=pattern[t][t];
  b.setAttribute('aria-label',`Tick ${t}, centre ${c?'black':'white'}`);
  if(c)b.className='dark';
  $('centreBits').append(b);
}
function paintMeet(canvas,width){
  const m=gap, rows=directPair(m), pad=32, dx=(width-pad-6)/(m+3);
  const dy=Math.min(32,Math.max(12,Math.min(410/(m+1),dx))), top=23;
  const s=surface(canvas,top+(m+1)*dy+6);
  const x=i=>pad+(m+i+1)*dx, y=h=>top+h*dy;
  const mid=(i,h)=>[x(i)+dx/2,y(h)+dy/2];
  s.label('tick',pad-4,10,'right');
  for(let h=0;h<=m;h++) if(dy>=16||h===m||h===0||(h%4===0 && m-h>1))
    s.label(h,pad-5,y(h)+dy/2,'right',h===m?blue:muted,h===m);
  for(let i=-m-1;i<=1;i++){
    if((i===-m && (m>2||width>400)) || i===-1 || (i===0 && dx>15)) s.label(i,x(i)+dx/2,10);
    for(let h=0;h<=m;h++){
      const fill=rows[h]&cellAt(i)?(h===0?blue:coral):paper;
      s.box(x(i)+1,y(h)+1,dx-2,dy-2,fill);
    }
  }
  s.path([mid(-m,1),mid(-1,m)],mint,2,[3,3]);
  s.outline(x(-1),y(m),dx,dy,blue,2);
  const r=Math.floor(m/2), sites=m%2 ? [-r-1] : r%2?[-r-1,-r]:[-r];
  const on=Boolean(rows[m]&cellAt(-1));
  choose('centreBits',m-1);
  $('pairSetup').innerHTML=`<h3>Centre tick ${m-1}</h3><p>Erase the seed at 0. Turn on the cell at −${m}. Track the new corrections for ${m} tick${m===1?'':'s'}.</p>`;
  readout('first',`First meeting · tick ${r+1}`,`The gap is ${m}. Halve it, round down, then add one. The first orange square${sites.length===1?' is':'s are'} at ${sites.join(' and ')}.`);
  readout('match',`${on?'Correction → black':'No correction → white'}`,
    `The box at site −1 on tick ${m} reads ${Number(on)}. The original centre at tick ${m-1} is ${pattern[m-1][m-1]?'black':'white'}.`);
}
const drawMeet=watch('meet',paintMeet);
$('centreBits').onclick=e=>{const b=e.target.closest('button');if(b){gap=Number(b.value)+1;drawMeet();}};
