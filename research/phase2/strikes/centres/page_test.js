// Checks viz/strike/index.html against a plain flood fill. node page_test.js <page> [word]; word '' is the seed; 'big' times deep pyramids.
const fs=require('fs');const s=fs.readFileSync(process.argv[2],'utf8');
const src=s.slice(s.indexOf('const POP'),s.indexOf('/* The current strike:'))+`;return {build,bit,descend,cluster,edgeWays,lo,get strikes(){return strikes},get mips(){return mips},get bits(){return bits},get blocks(){return blocks}}`;
const E=new Function(src)();
for(const w of process.argv[3]==='big'?[]:[process.argv[3]||''])for(const T of [33,256,1024]){
 E.build(T,w);const W=2*T+3,at=(t,c)=>(t+1)*W+c+1,g=new Uint8Array(W*(T+3));let bad=0;
 for(let t=0;t<=T;t++)for(let c=E.lo(t);c<=T+t;c++)g[at(t,c)]=E.bit(t,c);
 for(let t=1;t<=T;t++)for(let c=1;c<=T+t;c++)if(g[at(t,c)]!==(g[at(t-1,c-1)]^(g[at(t-1,c)]|g[at(t-1,c+1)])))bad++;   // the rule holds everywhere
 let mid=0;if(w)for(let t=0;t<=T;t++)if(g[at(t,T)]!=w[t%w.length])mid++; for(let c=T+1;c<=2*T;c++)if(g[at(0,c)])mid++;
 const flood=(t,c)=>{const seen=new Set([at(t,c)]),q=[at(t,c)];for(const i of q)for(const d of[-W,W,-1,1])if(g[i+d]&&!seen.has(i+d)){seen.add(i+d);q.push(i+d);}return seen;};
 let cb=0,wb=0;for(let k=0;k<150;k++){let t,c;do{t=Math.floor(Math.random()*(T+1));c=E.lo(t)+Math.floor(Math.random()*(T+t-E.lo(t)+1));if(k<20)c=T+t;else if(k<50)c=T;else if(k<70)c=E.lo(t)+Math.floor(Math.random()*4);}while(!g[at(t,c)]);
  const d=E.descend(t,c),K=E.cluster(d.t,d.c),seen=flood(t,c);let n=0,ok=true;for(let u=0;u<=T;u++)for(let e=K.l[u];e<=K.r[u];e++)if(g[at(u,e)]){n++;if(!seen.has(at(u,e)))ok=false;}
  if(!ok||n!==seen.size||n!==K.cells)cb++;
  if(k%10===0){const set=new Set();for(const{rows}of E.edgeWays(K))rows.forEach((u,q)=>set.add(at(u,T+u-q)));const want=new Set();for(let u=0;u<=T;u++)if(seen.has(at(u,T+u))){const v=E.descend(u,T+u);for(let q=0;q<=T;q++)for(let e=v.l[q];e<=v.r[q];e++)want.add(at(q,e));}if(set.size!==want.size||[...set].some(i=>!want.has(i)))wb++;}}
 const cnt=col=>{const left=new Set();for(let u=0;u<=T;u++)if(g[at(u,col(u))])left.add(at(u,col(u)));let n=0;while(left.size){const i=left.values().next().value;n++;for(const j of flood((i/W|0)-1,i%W-1))left.delete(j);}return n;};
 const b=cnt(u=>T),e=cnt(u=>T+u);console.log(`${w||'seed'} T=${T}: rule ${bad}, centre/right ${mid}, clusters ${cb}, ways ${wb}, centre strikes ${E.blocks}/${b}, edge strikes ${E.strikes.length}/${e}${E.blocks===b&&E.strikes.length===e?'':'  <<<'}`);
}
if(process.argv[3]==='big')for(const [w,T] of [['',16384],['10',16384],['1',16384],['110',16384],['1000',16384],['1101110',16384],['11110000',16384],['10',32768]]){const t0=performance.now();E.build(T,w);let bad=0;if(w)for(let t=0;t<=T;t++)if(E.bit(t,T)!=w[t%w.length])bad++;console.log(w||'seed',T,(performance.now()-t0).toFixed(0)+' ms',(E.bits.length*4/1e6).toFixed(0)+' MB','centre wrong',bad,'centre strikes',E.blocks,'edge',E.strikes.length);}
