// Strikes across the centre above row 4,096, for the seed and every primitive word to period 6 starting black. node words.js <page>
const fs=require('fs');const s=fs.readFileSync(process.argv[2],'utf8');
const E=new Function(s.slice(s.indexOf('const POP'),s.indexOf('/* The current strike:'))+`;return {build,bit,get blocks(){return blocks}}`)();
const words=[];const seen=new Set();for(let P=1;P<=6;P++)for(let v=1;v<1<<P;v++){const w=v.toString(2).padStart(P,'0');const r=[...w].map((_,i)=>w.slice(i)+w.slice(0,i));if(r.slice(1).includes(w))continue;if(w[0]=='1')words.push(w);}
// every primitive word starting black, all phases
const T=4096;console.log('seed '+(E.build(T,''),E.blocks));for(const w of words){E.build(T,w);let p=0;for(let q=1;q<=64&&!p;q++){let ok=true;for(let t=2000;t+q<=T&&ok;t++)if(E.bit(t,T-1)!==E.bit(t+q,T-1))ok=false;if(ok)p=q;}console.log(w.padEnd(7),'strikes',E.blocks,'period of column -1 from row 2000:',p||'none to 64');}
