'use strict';

const skyFrame='#d9e6ff', extraFrame='#a1e7cc', rejectFrame='#ffdacc';
const seedBits=t=>pyramid(t)[t];
const patchExamples={
  white:'110110101000000000000000011101100',
  black:'010101000111111111111111100101010',
  stripe:'110000101010101010101010101100010',
  seed:seedBits(64).slice(48,81).join(''),
  mixed:'111100100000111110101011000010010'
};
let row, depth=8, shortcuts=2, reveal=false, focusCell=16;

function paintBit(g,x,y,size,value,frame,number=false) {
  const r=Math.max(1,Math.round(size*.13));
  g.box(x+.4,y+.4,size-.8,size-.8,frame);
  if(value==null) {
    g.label('?',x+size/2,y+size/2,'center',muted);
    return;
  }
  g.box(x+r,y+r,size-2*r,size-2*r,value?ink:'#fff');
  if(number && size>=17) g.label(String(value),x+size/2,y+size/2,'center',value?'#fff':ink,true);
}

// No intermediate cells are consulted by the patch rules.
function pinPatches(x,mode) {
  const n=x.length, rows=sequence(depth+1,()=>Array(n).fill(null));
  const put=(t,i,v,extra)=>{
    if(i<t||i>=n-t) return;
    const previous=rows[t][i];
    if(previous && previous.v!==v) throw Error('Inconsistent patches');
    if(!previous||!extra) rows[t][i]={v,extra};
  };
  for(let stripe=0;stripe<=Math.min(mode,1);stripe++) {
    for(let L=0;L<n;) {
      let R=L;
      while(R+1<n && (x[R]^x[R+1])===stripe) R++;
      const c=x[L],A=x[L-1]^c,B=x[L-2]^c,C=x[L-3]^c;
      for(let t=1;t<=depth && 2*t<=R-L+1;t++) {
        for(let i=L+t;i<=R-t;i++) put(t,i,stripe?x[i]:0,false);
        if(mode<2) continue;
        const p=t%2,q=p^c;
        if(stripe) put(t,L+t-1,x[L-1]^p,true);
        else {
          put(t,L+t-1,A,true);
          put(t,L+t-2,B^(q&A),true);
          put(t,L+t-3,C^(q&(A^B))^(p&A&B),true);
          if(c) put(t,R-t+1,0,true);
        }
      }
      L=R+1;
    }
  }
  return rows;
}

// Used for grading or revealing the omitted sites only.
function actual(x) {
  const rows=[x];
  for(let t=0;t<depth;t++) {
    const r=rows[t];
    rows.push(r.map((v,i)=>rule(r[i-1],v,r[i+1])));
  }
  return rows;
}
function restorePatch() {
  row=Array.from(patchExamples[$('patch').value],Number);
  reveal=false;
}
function drawPatch(canvas,width) {
  const n=row.length, size=Math.min(28,(width-32)/n), dy=Math.max(22,size+3);
  const g=surface(canvas,dy*9+29), x0=(width-n*size+25)/2, y0=22;
  const pins=pinPatches(row,shortcuts), check=reveal?actual(row):null;
  let basic=0,more=0,total=0;
  g.label('Tick',2,9,'left');
  g.label('Change any cell ↓',x0+n*size/2,9,'center',blue);
  for(let t=0;t<=depth;t++) {
    const y=y0+dy*t;
    g.label(String(t),x0-8,y+size/2,'right',t?muted:blue,true);
    for(let i=t;i<n-t;i++) {
      const p=pins[t][i];
      if(t) {
        total++;
        if(p) p.extra ? more++ : basic++;
      }
      const colour=!t?row[i]:(p?p.v:check?.[t][i]);
      paintBit(g,x0+i*size,y,size,colour,!t?'#c4cfd2':p?p.extra?extraFrame:skyFrame:'#eee',!t);
    }
  }
  g.outline(x0+size*focusCell,y0-1,size,size+2,blue,1.5);
  $('summary').textContent=(basic+more)+' of '+total+' pinned';
  $('reveal').textContent=reveal?'Hide check':'Reveal all';
  readout('why',basic+' inside · '+more+' outside',
    'Either constant colour gives a white interior after one tick. Each tick cuts one cell off each side of the usual triangle.',
    shortcuts===0?'Try adding stripes. A perfectly alternating patch keeps its colours inside the shrinking triangle.':
    shortcuts===1?'Alternating patches keep their colours inside. Try adding outside cells to reach beyond the triangles.':
    'Green frames use the nearby cells too. For example, a white gap at least 16 cells wide copies its three left neighbours eight sites to the right on tick 8.',
    reveal?'Plain grey frames show the true colours that the shortcuts missed.':'Select Reveal all to compare with ordinary evolution.');
  const flip=()=>{row[focusCell]^=1; repaintPatch();};
  canvas.onclick=e=>{
    const rect=canvas.getBoundingClientRect(), i=Math.floor((e.clientX-rect.left-x0)/size);
    if(e.clientY-rect.top<=y0+dy && i>=0 && i<n) {focusCell=i;flip();}
  };
  canvas.onkeydown=e=>{
    if(['ArrowLeft','ArrowRight',' ','Enter'].includes(e.key)){
      e.preventDefault();
      if(e.key===' '||e.key==='Enter') flip();
      else {focusCell=clamp(focusCell+(e.key==='ArrowRight'?1:-1),0,n-1);repaintPatch();}
    }
  };
}

// At depth eight the input for three consecutive outputs has nineteen bits.
// The leftmost site is bit 0. Mask bit a+2b+4c admits the output abc.
const tables=new Map();
function buildTable(w) {
  if(tables.has(w)) return tables.get(w);
  const n=1<<w, masks=new Uint8Array(n), votes=new Int16Array(n), guesses=new Uint8Array(n);
  for(let x=0;x<1<<19;x++) {
    let y=x;
    for(let t=0;t<8;t++) y^=(y>>>1)|(y>>>2);
    const k=x&(n-1);
    masks[k]|=1<<(y&7);
    votes[k]+=(y&1)?1:-1;
    if(x<n) guesses[k]=y&1;
  }
  for(let i=0;i<n;i++) if(votes[i]) guesses[i]=Number(votes[i]>0);
  tables.set(w,{masks,guesses});
  return tables.get(w);
}
const triples=sequence(8,x=>x);
const digits=v=>sequence(3,i=>v>>i&1).join('');
const maskOf=f=>triples.reduce((m,x)=>m|(f(x)?1<<x:0),0);
function single(m,i=0) {
  const black=maskOf(x=>(x>>i)&1);
  return !(m&black)?0:!(m&~black)?1:null;
}
function combine(raw) {
  const m=raw.slice(0,-2), n=m.length;
  m[n-1]&=maskOf(x=>[1,2].every(j=>raw[n-1+j]&maskOf(y=>(y&1)===(x>>j&1))));
  for(let i=1;i<n;i++) m[i]&=maskOf(x=>m[i-1]&(3<<(2*(x&3))));
  for(let i=n-2;i>=0;i--) m[i]&=maskOf(x=>m[i+1]&(17<<(x>>1)));
  if(m.some(x=>!x)) throw Error('No consistent forecast');
  return [...m.map(v=>single(v)),single(m[n-1],1),single(m[n-1],2)];
}

let w=11, origin=0, cursor=0, pageSize=25, age, base, answer, solo, joint, proposed, raw, rejected;
function forecast() {
  age=Number($('age').value);
  base=seedBits(age);
  const n=base.length-16, table=buildTable(w);
  const keys=sequence(n,j=>base.slice(j,j+w).reduce((v,b,i)=>v|(b<<i),0));
  raw=keys.map(k=>table.masks[k]);
  proposed=keys.map(k=>table.guesses[k]);
  solo=raw.map(m=>single(m));
  joint=combine(raw);
  rejected=sequence(n-2,j=>j).filter(j=>!(raw[j] & (1<<(proposed[j]+2*proposed[j+1]+4*proposed[j+2]))));
  answer=actual(base)[8].slice(8,-8);
  const known=x=>x.filter(a=>a!=null).length;
  const repairs=joint.filter((a,i)=>a!=null && a!==proposed[i]).length;
  $('span').textContent=n+' sites at tick '+(age+8);
  $('counts').innerHTML=[['Pinned separately',known(solo)],['Pinned together',known(joint)],['Wrong guesses fixed',repairs],['Rejected triples',rejected.length]]
    .map(([label,v])=>'<div class="score"><span>'+label+'</span><b>'+v+'</b></div>').join('');
  $('nextError').disabled=!rejected.length;
  choose('prefix',w);
  cursor=rejected[0]??Math.floor(n/2);
  origin=clamp(cursor-4,0,n-pageSize);
}

function drawForecast(canvas,width) {
  const n=answer.length;
  pageSize=width<430?13:25;
  origin=clamp(origin,Math.max(0,cursor-pageSize+3),Math.min(cursor,n-pageSize));
  const size=Math.min(30,width/pageSize), x0=(width-size*pageSize)/2;
  const topSize=Math.min(30,width/19), tx=(width-topSize*19)/2;
  const gap=size+31, start=topSize+55;
  const g=surface(canvas,start+4*gap+9);
  g.label('Starting row at tick '+age,width/2,10,'center',ink,true);
  base.slice(cursor,cursor+19).forEach((v,i)=>paintBit(g,tx+i*topSize,25,topSize,v,i<w?skyFrame:'#e9eeef',true));
  g.outline(tx,25,w*topSize,topSize,blue,1.5);
  const labels=['Independent guesses','Pinned separately','Pinned together','Real row · check only'];
  [proposed,solo,joint,answer].forEach((r,k)=>{
    const y=start+k*gap+13;
    g.label(labels[k],width/2,y-13,'center',ink,true);
    for(let j=0;j<pageSize;j++) {
      const i=origin+j,v=r[i];
      const frame=!k&&v!==answer[i]?rejectFrame:k===2&&solo[i]==null&&v!=null?extraFrame:'#e1e7e9';
      paintBit(g,x0+j*size,y,size,v,frame,true);
    }
    g.outline(x0+(cursor-origin)*size,y,3*size,size,blue,2);
  });
  $('site').textContent='Tick '+(age+8)+' · sites '+(8+cursor-age)+' to '+(10+cursor-age);
  const options=triples.filter(y=>raw[cursor]&(1<<y)).map(digits);
  $('example').textContent=options.join('  ');
  const guess=proposed.slice(cursor,cursor+3).join(''), truth=answer.slice(cursor,cursor+3).join('');
  $('decision').innerHTML=(options.includes(guess)?'The guess <strong>'+guess+'</strong> passes this test. It could still be wrong.':
      'Reject <b>'+guess+'</b>. Each bit passes its own test, but no completion of this prefix gives that triple.')+
      ' The actual three cells read <strong>'+truth+'</strong>.';
  $('prev').disabled=origin===0;
  $('next').disabled=origin===n-pageSize;
  inspect(canvas,(x,y)=>y<start?-1:origin+clamp(Math.floor((x-x0)/size)-1,0,pageSize-3),
    i=>{cursor=i;repaintForecast();},()=>cursor,0,n-3);
}
restorePatch();
choose('rules',shortcuts);
const repaintPatch=watch('strip',drawPatch);
$('restore').onclick=$('patch').onchange=()=>{restorePatch();repaintPatch();};
for(const b of $('rules').querySelectorAll('button')) b.onclick=()=>{
  shortcuts=Number(b.value);choose('rules',shortcuts);repaintPatch();
};
$('reveal').onclick=()=>{reveal=!reveal;repaintPatch();};
forecast();
const repaintForecast=watch('forecast',drawForecast);
$('age').onchange=()=>{forecast();repaintForecast();};
for(const b of $('prefix').querySelectorAll('button')) b.onclick=()=>{w=Number(b.value);forecast();repaintForecast();};
$('nextError').onclick=()=>{
  cursor=rejected.find(i=>i>cursor)??rejected[0];
  origin=clamp(cursor-4,0,answer.length-pageSize);
  repaintForecast();
};
for(const jump of [-1,1]) $(jump<0?'prev':'next').onclick=()=>{
  origin=clamp(origin+jump*(pageSize-2),0,answer.length-pageSize);
  cursor=origin;repaintForecast();
};
$('firstCase').onclick=()=>{$('age').value='64';w=11;forecast();repaintForecast();};

// Pins.lean, witness_image and mirage. No time loop.
function showWitness(t) {
  choose('height',t);
  const h=t-2;
  $('inputs').textContent='Start black at '+(h%2?fmt(-h):fmt(-h-1)+' and '+fmt(0-h))+
    ', white everywhere else. The second starting row adds a black cell at +'+fmt(t)+'.';
  $('twins').innerHTML='<strong>Tick '+fmt(t)+'</strong><small>0</small><small>+1</small><small>+2</small>'+
    [0,1].map(b=>'<b>'+(b?'Second history':'Real future')+'</b>'+
      [h%2^b,1,1].map((v,j)=>'<span class="'+(v?'dark ':'')+(j===0?'changed':'')+'">'+v+'</span>').join('')).join('');
}
for(const b of $('height').querySelectorAll('button')) b.onclick=()=>showWitness(Number(b.value));
showWitness(8);
