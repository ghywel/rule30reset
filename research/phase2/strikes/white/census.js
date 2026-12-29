// Every white strike (white cells joined corner to corner): count and the seven largest. node census.js <page> <seed|word> <last row>
const fs=require('fs');const s=fs.readFileSync(process.argv[2],'utf8');
const E=new Function(s.slice(s.indexOf('const POP'),s.indexOf('/* The current strike:'))+`;return {build,bit,lo}`)();
const w=process.argv[3]==='seed'?'':process.argv[3],T=+process.argv[4];E.build(T,w);
const W=2*T+1,seen=new Uint32Array(Math.ceil(W*(T+1)/32)+1),big=[];let n=0;
const st=new Float64Array(5e7);const inside=(t,c)=>t>=0&&t<=T&&c>=E.lo(t)&&c<=T+t&&!E.bit(t,c);
for(let t=0;t<=T;t++)for(let c=E.lo(t);c<=T+t;c++){let k=t*W+c;if(E.bit(t,c)||seen[Math.floor(k/32)]>>>(k%32)&1)continue;
 let sp=0,m=0,lo=t,hi=t,cl=c,cr=c;st[sp++]=k;seen[Math.floor(k/32)]|=1<<k%32;
 while(sp){const q=st[--sp],u=Math.floor(q/W),d=q-u*W;m++;if(u>hi)hi=u;if(u<lo)lo=u;if(d<cl)cl=d;if(d>cr)cr=d;for(const a of[-1,1])for(const b of[-1,1])if(inside(u+a,d+b)){const j=(u+a)*W+d+b,i=Math.floor(j/32);if(!(seen[i]>>>(j%32)&1)){seen[i]|=1<<j%32;st[sp++]=j;}}}
 n++;if(big.length<7||m>big[6][0]){big.push([m,`rows ${lo}-${hi} cols ${cl-T}..${cr-T}`]);big.sort((a,b)=>b[0]-a[0]);big.length=Math.min(big.length,7);}}
console.log(w||'seed',T,'strikes',n,big.map(b=>b.join(' ')).join(' | '));
