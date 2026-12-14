'use strict';

// Keep only the 17-cell slice around the requested ages, west first.
const starts8=[35951,10477,918,521];
const partners=[[8,3182,3184],[8,919,3529],[6,56,1373],[6,35,1044],[4,24,56],[4,24,732]];
const wanted=new Set(starts8);
for (const [d,a,b] of partners) for (let k=0;k<=d;k++) {
  wanted.add(a+k); wanted.add(b+k);
}
const saved=new Map();
walkSeed(Math.max(...wanted),(age,row)=>{
  if (!wanted.has(age))return;
  const slice=Number(row >> BigInt(age-8) & 131071n);
  saved.set(age,sequence(17,i=>slice>>i&1));
});
const showSite=x=>x<0?'−'+(-x):x>0?'+'+x:'0';
const paintName=b=>b?'black':'white';
const at=(t,x)=>saved.get(t)[x+8];
function shrink(row) {
  return sequence(row.length-2,i=>rule(row[i],row[i+1],row[i+2]));
}
function evolve(row) {
  const all=[row.slice()];
  while(all.at(-1).length>1) all.push(shrink(all.at(-1)));
  return all;
}
const traceOf=steps=>steps.map((line,k)=>line[8-k]);

// Setting site -j decides tick j and preserves every earlier centre bit.
function adjust(row) {
  for(let j=1;j<=7;j++) {
    let local=row.slice(8-j,9+j);
    while(local.length>1)local=shrink(local);
    if(local[0]!==j%2)row[8-j]^=1;
  }
}
function runTest(row) {
  const pos=row.slice(9,16).indexOf(1);
  return {len:pos===-1?7:pos, signal:Number(pos===5||pos===6)};
}
let age, row, cone, focusCell;
function selectStart(value) {
  age=value;
  row=saved.get(age).slice();
  focusCell=[8,0];
  choose('starts8',age);
  updateCone();
}
function flip(site) {
  row[8+site]^=1;
  adjust(row);
  focusCell=[8,0];
  updateCone();
}
function makeChoices() {
  for(const t of starts8) {
    const start=saved.get(t), trace=traceOf(evolve(start)), pass=!trace[8];
    const b=document.createElement('button');
    b.value=t;
    b.innerHTML='<strong>Tick '+fmt(t)+'</strong><span class="preview '+(pass?'':'lost')+'" aria-hidden="true">'+
      trace.map(x=>'<i class="'+(x?'dark':'')+'"></i>').join('')+'</span>'+
      '<span>−8 is '+paintName(start[0])+' · '+(pass?'holds':'breaks')+'</span>';
    b.onclick=()=>selectStart(t);
    $('starts8').append(b);
  }
  for(const site of [-8,1,2,3,4,5,6,7]) {
    const b=document.createElement('button');
    b.dataset.site=site;
    b.onclick=()=>flip(site);
    $(site<0?'westBits':'eastBits').append(b);
  }
}
$('restore').onclick=()=>selectStart(age);
$('swap').onclick=()=>flip(-8);
function updateCone() {
  cone=evolve(row);
  const trace=traceOf(cone);
  const {len,signal}=runTest(row), answer=row[0]^signal, dirty=row.some((x,i)=>x!==saved.get(age)[i]);
  if(trace.slice(0,8).join('')!=='01010101'||trace[8]!==answer) throw Error('Eight-tick identity failed');
  $('age').textContent=(dirty?'Edited from tick ':'Tick ')+fmt(age);
  $('origin').classList.toggle('edited',dirty);
  $('origin').textContent=dirty?'Constructed row':'Single seed';
  $('restore').disabled=!dirty;
  $('wVal').textContent=paintName(row[0])+' · '+row[0];
  $('eVal').textContent=(signal?'yes':'no')+' · '+signal;
  $('run').textContent=len===7?'All seven sites are white. The run is already too long.':
    'The first black cell is at +'+(len+1)+'. '+(len===0?'There are no leading whites.':len===1?'There is one leading white.':'There are '+len+' leading whites.');
  $('relation').textContent=answer?'≠':'=';
  $('relation').classList.toggle('broken',!!answer);
  $('swap').textContent=answer?'Match −8 to the east':'Break the match at −8';
  $('outcome').classList.toggle('broken',!!answer);
  readout('outcome',answer?'Two blacks in a row':'The eighth change holds',
    'The two answers '+(answer?'differ, so the centre stays black.':'match, so the centre returns to white.')+
    ' This is XOR. Different bits give 1, matching bits give 0.',
    '<strong>'+row[0]+' XOR '+signal+' = '+answer+'</strong> · '+(dirty?'after eight ticks':'at tick '+fmt(age+8)));
  for(const b of document.querySelectorAll('.controls8 button')) {
    const site=Number(b.dataset.site), value=row[8+site];
    b.className=(value?'dark ':'')+(site>0&&site<=len+1?'evidence':'');
    b.innerHTML='<small>'+showSite(site)+'</small>'+value;
    b.setAttribute('aria-label','Flip site '+showSite(site)+', currently '+paintName(value));
  }
  repaintCone();
}
function drawCone(canvas,width) {
  const step=Math.min(40,(width-38)/17), h=Math.max(23,step+2), top=25;
  const middle=width/2+10;
  const s=surface(canvas,top+9*h+9);
  const px=x=>middle+step*x, py=k=>top+(k+.5)*h;
  const half=Math.max(5,step*.43);
  const {len}=runTest(row);
  const positions=width<430?[-8,-4,0,1,4,7,8]:sequence(17,j=>j-8);
  for(const j of positions) s.label(j>0&&width<430?String(j):showSite(j),px(j),10,'center',j===0?blue:muted,j===0);
  s.label('t',9,10);
  for(let k=0;k<=8;k++) {
    const y=py(k);
    s.label('+'+k,10,y,'center',k===8?blue:muted,k===8);
    for(let j=-8+k;j<=8-k;j++) {
      const value=cone[k][8-k+j], x=px(j);
      const west=j===k-8&&k<8;
      const test=k===0&&j>0&&j<8&&j<=len+1;
      const colour=j===0?(k===8?(value?coral:mint):blue):west?'#de9f00':test?mint:'#c5d1d4';
      const bg=value?ink:'#fff';
      s.box(x-half,y-half,half*2,half*2,bg);
      s.outline(x-half,y-half,half*2,half*2,colour,j===0||west||test?2.4:1);
      if(step>=16||j===0) s.label(value,x,y,'center',value?'white':ink,j===0);
    }
    if(k<8)s.path([[px(k-8)+half,py(k)+half],[px(k-7)-half,py(k+1)-half]],'#de9f00',2.5);
  }
  const [k,j]=focusCell, q=8-k+j, c=cone[k][q];
  if(k!==8)s.outline(px(j)-half-1,py(k)-half-1,2*half+2,2*half+2,blue,2);
  const desc='Tick +'+k+' · site '+showSite(j)+' · '+paintName(c)+' ('+c+'). ';
  const why=k===0?(j<0&&j>-8?'This input sets the centre at tick +'+(-j)+'.':
    j===-8?'Changing this cell alone flips the eighth answer.':j===0?'We start on white.':
    j===8?'The decision already follows from the other inputs.':'This cell is in the eastern test.'):
    'Parents '+cone[k-1].slice(q,q+3).join('')+' give '+c+'. '+(cone[k-1][q+1]||cone[k-1][q+2]?'Flip the left parent.':'Keep the left parent.');
  $('cellInfo').textContent=desc+why;
  canvas.setAttribute('aria-label','Centre colours from the starting row to tick eight: '+traceOf(cone).join(' ')+'. '+desc+why);
  const cells=cone.flatMap((line,t)=>line.map((_,i)=>[t,i-8+t]));
  inspect(canvas,(x,y)=>{
    const t=Math.floor((y-top)/h), j=Math.round((x-middle)/step);
    return t<0||t>8||Math.abs(j)>8-t?-1:t*(18-t)+j+8-t;
  },index=>{
    focusCell=cells[index];
    repaintCone();
  },()=>k*(18-k)+j+8-k,0,80);
}
makeChoices();
const repaintCone=watch('cone',(el,w)=>{ if(cone)drawCone(el,w); });
selectStart(starts8[0]);

// Both histories are actual rows. At the meeting tick their centres are white,
// so the two opposite left bits can cancel only against opposite right bits.
let pairData, tick;
function selectPair(index) {
  pairData=partners[index];
  const [d,a,b]=pairData;
  tick=d-1;
  $('ageA').textContent='A · tick '+fmt(a);
  $('ageB').textContent='B · tick '+fmt(b);
  $('meetTitle').textContent='At tick +'+tick+' the difference reaches −1';
  const table=$('meetingTable');
  table.innerHTML='<small>Row</small><small>−1</small><small>0</small><small>+1</small><small>Next 0</small>';
  for(const [i,t] of [a,b].entries()) {
    const parents=[-1,0,1].map(x=>at(t+tick,x));
    const child=at(t+d,0);
    if(parents[1]!==0||rule(...parents)!==child)throw Error('Meeting test failed');
    table.innerHTML+='<strong>'+(i?'B':'A')+'</strong>'+
      parents.map(x=>'<i class="'+(x?'dark':'')+'">'+x+'</i>').join('')+
      '<i class="last '+(child?'dark':'fail')+'">'+child+'</i>';
  }
  const east=at(a+tick,1)!==at(b+tick,1);
  const failing=at(a+d,0)?'B':'A';
  $('result').classList.toggle('broken',!east);
  readout('result',east?'Both centres change':'Only one changes',
    east?'The two starts differ at −1 and also at +1. The differences cancel. Both white centres turn black on update '+d+'.':
      'The two starts differ at −1 but agree at +1. One difference reaches the centre. Row '+failing+' repeats white on update '+d+'.',
    east?'This saves one update. Each later update must earn its own agreement.':
      'To see a cancellation, switch to the other pair at this distance.');
  repaintMeeting();
}
function drawMeeting(canvas,width) {
  const [d,a,b]=pairData;
  const step=Math.min(50,(width-52)/(d+2)), top=28;
  const rowH=clamp(step*.63,20,26), band=2*rowH+9;
  const left=44+(width-48-(d+2)*step)/2;
  const s=surface(canvas,top+(d+1)*band);
  const px=j=>left+(d+j+.5)*step, py=k=>top+k*band;
  for(let j=-d;j<=1;j++)s.label(showSite(j),px(j),10,'center',j===0?blue:muted,j===0);
  s.label('t',12,10);
  const dx=step*.43, dy=rowH*.43;
  for(let k=0;k<=d;k++) {
    const y=py(k);
    if(tick===k)s.box(0,y-3,width,band-4,'#edf3ff');
    s.label('+'+k,12,y+rowH,'center',k===tick?blue:muted,true);
    for(const [n,t] of [a,b].entries()) {
      const sy=y+(n+.5)*rowH;
      s.label(n?'B':'A',34,sy,'center',muted,true);
      for(let j=-d;j<=1;j++) {
        const x=px(j), v=at(t+k,j), mark=j===k-d&&k<d;
        const read=k===d-1&&j===1, last=k===d&&j===0;
        const dim=j<k-d || (k===d&&j>0);
        const colour=mark?'#e1a000':read?mint:last?(v?mint:coral):j===0?blue:'#c6d1d5';
        s.box(x-dx,sy-dy,dx*2,dy*2,v?(dim?'#b9c4c8':ink):'#fff');
        s.outline(x-dx,sy-dy,dx*2,dy*2,colour,mark||read||j===0?2.4:1);
        s.label(v,x,sy,'center',dim?'#405057':v?'#fff':ink,j===0||mark);
      }
    }
    if(k<d-1)s.path([[px(k-d)+dx*.65,y+rowH*2],[px(k+1-d)-dx*.65,py(k+1)]],'#de9f00',2.4);
  }
  const [ta,tb]=[a+tick,b+tick], site=tick-d;
  let msg='At ages '+fmt(ta)+' and '+fmt(tb)+', ';
  if(tick<d) {
    msg+='the first western difference is at '+showSite(site)+' (A = '+at(ta,site)+', B = '+at(tb,site)+'). ';
    msg+=tick===d-1?'At +1 the two rows '+(at(ta,1)===at(tb,1)?'match.':'differ too.'):'The centres both read '+paintName(at(ta,0))+'.';
  } else msg+='the centres are '+paintName(at(ta,0))+' and '+paintName(at(tb,0))+'.';
  $('meetingInfo').textContent=msg;
  canvas.setAttribute('aria-label','The first western difference advances from −'+d+' to −1. '+msg);
  pickRows(canvas,top,band,d+1,k=>{tick=k;repaintMeeting();},()=>tick);
}
partners.forEach(([d,a,b],i)=>{
  const option=document.createElement('option');
  option.value=i;
  const both=at(a+d,0)&&at(b+d,0);
  option.textContent='−'+d+' · '+fmt(a)+' & '+fmt(b)+' · '+(both?'both pass':'one breaks');
  $('pairChoice').append(option);
});
$('pairChoice').onchange=e=>selectPair(Number(e.target.value));
const repaintMeeting=watch('meeting',(el,w)=>{ if(pairData)drawMeeting(el,w); });
selectPair(0);

// The version of Twin.Window that takes just two arrays of 19 observations.
function observe(u,v) {
  const checks=sequence(16,t=>{
    const p=u[t]|v[t+1];
    return {p,tests:[u[t]===u[t+1], u[t+2]===1-(p|v[t+2]),
      !v[t+1]||v[t+2]===1-u[t], !v[t+2]||v[t+3]===1-p]};
  });
  const passes=checks.map(c=>c.tests.every(Boolean));
  const rhythms=[0,1].map(q=>sequence(8,i=>passes[q+2*i]).every(Boolean));
  return {checks,passes,rhythms};
}

// Keep two extra cells on each side so all five columns are present at +19.
function stripAt(t,build) {
  let x;
  walkSeed(t,(n,bits)=>{
    if(n===t) x=sequence(43,i=>Number((bits>>BigInt(t+i-21))&1n));
  });
  if(build!==null) {
    x[21]=build;
    for(let j=1;j<=19;j++){
      let part=x.slice(21-j,22+j);
      while(part.length>1)part=shrink(part);
      x[21-j]^=part[0]^build^(j&1);
    }
  }
  return sequence(20,()=>{
    const m=(x.length-1)/2;
    const slice=x.slice(m-2,m+3);
    x=shrink(x);
    return slice;
  });
}
let strip,observed,showing,selectedCheck;
function describeCheck(t) {
  selectedCheck=t;
  const {p,tests}=observed.checks[t];
  const u=i=>strip[t+i][0],v=i=>strip[t+i][4];
  const labels=[
    'U must stay the same. It reads '+u(0)+' then '+u(1)+'.',
    'U at +'+(t+2)+' must be '+(1-(p|v(2)))+' because '+(p||v(2)?'P or the new V is black.':'P and the new V are white.')+' It is '+u(2)+'.',
    v(1)?'V at +'+(t+2)+' must be the opposite of the first U. It reads '+v(2)+'.':'The first extra check is off. V at +'+(t+1)+' is white.',
    v(2)?'V at +'+(t+3)+' must be the opposite of P. It reads '+v(3)+'.':'The second extra check is off. V at +'+(t+2)+' is white.'
  ];
  $('checkLabel').textContent='Ticks +'+t+' to +'+(t+3)+' · '+(observed.passes[t]?'passes':'fails');
  $('sensorMath').innerHTML='<p>Set P to 1 if the first U or the second V is black. Here <b>P = '+p+'</b>.</p>'+
    labels.map((s,i)=>'<p class="'+(tests[i]?'met':'miss')+'">'+(tests[i]?'✓ ':'✕ ')+s+'</p>').join('');
  for(const [j,r] of Array.from($('sensorRows').querySelectorAll('.obs')).entries()){
    r.classList.toggle('inspect',j>=t&&j<t+4);
    const b=r.querySelector('button');
    if(b)b.setAttribute('aria-pressed',String(j===t));
  }
}
function drawStrip(){
  const box=$('sensorRows'), {passes,rhythms}=observed;
  box.innerHTML='<div class="obsHead"><b>Tick</b><b>−2</b><b>−1</b><b>0</b><b>+1</b><b>+2</b><b>+0</b><b>+1</b></div>';
  const winner=rhythms.indexOf(true);
  for(const [j,slice] of strip.entries()){
    const line=document.createElement('div');
    line.className='obs';
    line.innerHTML='<span>+'+j+'</span>'+slice.map((n,i)=>{
      const outer=i===0||i===4;
      if(!showing&&(!outer||j===19))return '<i class="covered">?</i>';
      const cl=(n?'one ':'')+(i===2?'middle ':outer&&j<19?'sensor ':'');
      return '<i class="'+cl+'">'+n+'</i>';
    }).join('');
    if(j<16){
      const b=document.createElement('button');
      b.style.gridColumn=7+(j%2);
      b.textContent=passes[j]?'Pass':'Fail';
      b.className=passes[j]?'met':'miss';
      b.setAttribute('aria-label','Check at +'+j+' for black at +'+(j%2)+', '+b.textContent);
      b.onmouseenter=b.onfocus=b.onclick=()=>describeCheck(j);
      line.append(b);
    }
    box.append(line);
  }
  const repeats=strip.flatMap((s,k)=>k&&s[2]===strip[k-1][2]?[k]:[]);
  if(winner<0&&!repeats.length || winner>=0&&
      (strip[16+winner][2]!==1||strip[17+winner][2]!==0||rhythms[1-winner]))throw Error('Window implication failed');
  const title=winner<0?'Both rhythms fail':'Black at +'+winner+' passes all eight';
  const forecast=winner<0?'There must be two identical centre colours in a row somewhere from +0 to +19.':
    'The centre is forced black at +'+(16+winner)+' and white at +'+(17+winner)+'. This guarantee covers that pair alone.';
  const reveal=showing?(repeats.length?'First repeat at +'+(repeats[0]-1)+' and +'+repeats[0]+'.':'The centre changes on all 19 updates.'):'Reveal the centre to check.';
  readout('prediction',title,forecast,'<strong>'+reveal+'</strong>');
  $('reveal').textContent=showing?'Cover centre':'Reveal centre';
  $('reveal').setAttribute('aria-pressed',String(showing));
  describeCheck(selectedCheck);
}
function showWindow(t,build=null) {
  strip=stripAt(t,build);
  observed=observe(strip.slice(0,19).map(r=>r[0]),strip.slice(0,19).map(r=>r[4]));
  showing=false;
  selectedCheck=observed.rhythms.indexOf(true);
  if(selectedCheck<0) selectedCheck=observed.passes.indexOf(false);
  $('seedAge').value=t;
  choose('presets',build===null?t:build?'black':'white');
  $('sensorSource').textContent=build===null?'Single seed · ticks '+fmt(t)+'–'+fmt(t+19):
    'Constructed · '+paintName(build)+' first · east from tick '+fmt(t);
  drawStrip();
}
$('sensorForm').onsubmit=e=>{e.preventDefault();showWindow($('seedAge').valueAsNumber);};
$('reveal').onclick=()=>{showing=!showing;drawStrip();};
for(const b of $('presets').querySelectorAll('button'))b.onclick=()=>{
  if(b.value==='white'||b.value==='black'){
    if($('seedAge').reportValidity())showWindow($('seedAge').valueAsNumber,Number(b.value==='black'));
  }else showWindow(Number(b.value));
};
showWindow(3182);

// The necessary conditions on five consecutive white-phase readings at +1.
// Keep the colour supplied by a visitor separate from a deduced colour.
const letters='ABCDE';
const words=sequence(32,n=>sequence(5,j=>(n>>j)&1)).filter(x=>!x.join('').includes('11'));
const netControls=[];
let facts;
function updateNet(){
  const survivor=words.filter(x=>facts.every((v,j)=>v===null||v===(j<5?x[j]:
    j<9?x[j-5]^x[j-4]:x[j-9]&x[j-7])));
  const pinned=sequence(5,j=>survivor.length&&survivor.every(x=>x[j]===survivor[0][j])?survivor[0][j]:null);
  for(const [j,b] of netControls.entries()){
    const v=facts[j],shown=v??(j<5?pinned[j]:null);
    const name=j<5?letters[j]:j<9?letters[j-5]+letters[j-4]:letters[j-9]+letters[j-7];
    const reading=v===null?'unknown':paintName(v);
    const derived=j<5&&v===null&&shown!==null;
    b.className=(j<5?'node':j<9?'edge':'product')+(v===null?'':' fixed')+(shown===1?' one':'');
    b.setAttribute('aria-label',(j<5?'Cell ':'Site −8 for ')+name+', '+(derived?'deduced '+paintName(shown):reading)+'. Change reading');
    b.innerHTML=j<5?'<small>'+name+'</small>'+(shown??'?'):j<9?
      (v===null?'?':v?'≠':'='):'<span>'+name+'</span> '+(v??'?');
  }
  const n=survivor.length;
  readout('netSummary',n===0?'No possible colouring':n===1?'All five cells are fixed':n+' possible colourings',
    n===0?'These readings cannot coexist with an alternating centre. Change one to see whether the contradiction disappears.':
    n===1?'Only one word remains, in order from A to E.':'The question marks can still take either colour. The surviving words, from A to E, are',
    survivor.map(x=>'<code>'+x.join('')+'</code>').join(' '));
}
function netButton(j,parent){
  const b=document.createElement('button');
  b.onclick=()=>{facts[j]=facts[j]===null?1:facts[j]===1?0:null;choose('netExamples',-1);updateNet();};
  netControls[j]=b;
  $(parent).append(b);
}
for(let j=0;j<5;j++){
  netButton(j,'netChain');
  if(j<4)netButton(5+j,'netChain');
}
for(let j=9;j<12;j++)netButton(j,'extraEdges');
function netExample(n){
  facts=Array(5).fill(null).concat(n===1?[1,0,1,1]:[1,1,1,1], [n>=2?1:null,n===3?1:null,null]);
  choose('netExamples',n);
  updateNet();
}
for(const b of $('netExamples').querySelectorAll('button'))b.onclick=()=>netExample(Number(b.value));
netExample(0);
