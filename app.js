// Trade Ledger: prop firm tracker + journal. Data lives in your own Firestore, private to your Google account.
import {initializeApp} from "https://www.gstatic.com/firebasejs/10.14.1/firebase-app.js";
import {getAuth,GoogleAuthProvider,signInWithPopup,signInWithRedirect,signInWithCredential,onAuthStateChanged,signOut} from "https://www.gstatic.com/firebasejs/10.14.1/firebase-auth.js";
import {initializeFirestore,getFirestore,persistentLocalCache,persistentMultipleTabManager,collection,doc,onSnapshot,getDoc,addDoc,setDoc,updateDoc,deleteDoc,writeBatch} from "https://www.gstatic.com/firebasejs/10.14.1/firebase-firestore.js";
import {firebaseConfig} from "./firebase-config.js";

/* ---------------- constants ---------------- */
const MON=['Jan','Feb','Mar','Apr','May','Jun','Jul','Aug','Sep','Oct','Nov','Dec'];
const SIZES=[5000,6000,10000,15000,25000,50000,100000,200000];
const TYPES=['1 Step','2 Step','3 Step','Instant'];
const MODELS=['Standard','Flex','Pro','Lite'];
const PHASES=['Phase 1','Phase 2','Phase 3','Funded'];
const OUTS=['In Progress','Passed','Breached'];
const REASONS=['Daily DD','Max DD','Max Risk Breach','Rule Violation','Inactivity','Time Limit','Other'];
const STATUSES=['Active','Payout Pending','Breached','Closed'];
const METHODS=['Rise','Crypto (USDT/USDC)','Bank Wire','Deel','Other'];
const PAIRS=['XAUUSD','EURUSD','GBPUSD','US100'];
const EMODELS=['FVG mitigation','IFVG','OTE','Order Block','Breaker Block','Liquidity Grab','Unicorn','Other'];
const SESSIONS=['London','New York','Asia'];
const MULT={XAUUSD:100,EURUSD:100000,GBPUSD:100000,US100:1};
const SLOW_DAYS=45;

/* ---------------- tiny helpers ---------------- */
const $=(s,r)=>(r||document).querySelector(s);
const esc=s=>String(s==null?'':s).replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const usd=(n,d=2)=>(n<0?'-':'')+'$'+Math.abs(n).toLocaleString('en-US',{minimumFractionDigits:d,maximumFractionDigits:d});
const inr=n=>'₹'+Math.round(n).toLocaleString('en-IN');
const pad=n=>String(n).padStart(2,'0');
const today=()=>{const n=new Date();return n.getFullYear()+'-'+pad(n.getMonth()+1)+'-'+pad(n.getDate())};
const fdate=s=>{if(!s)return '';const p=s.split('-');return p[2]+' '+MON[+p[1]-1]+' '+p[0]};
const sdate=s=>{if(!s)return '';const p=s.split('-');return p[2]+'-'+MON[+p[1]-1]+'-'+p[0].slice(2)};
const yr=s=>(s||'').slice(0,4), mo=s=>+(s||'').slice(5,7);
const num=v=>(typeof v==='number'&&isFinite(v))?v:(parseFloat(v)||0);
const sum=(a,f)=>a.reduce((t,x)=>t+f(x),0);
const net=p=>num(p.amt)-num(p.fee);
const cost=c=>num(c.fee)-num(c.ref);
const byDate=(a,b)=>(a.d||'')<(b.d||'')?-1:(a.d||'')>(b.d||'')?1:0;
const ord=n=>{const s=['th','st','nd','rd'],v=n%100;return n+(s[(v-20)%10]||s[v]||s[0])};
const daysBetween=(a,b)=>Math.round((new Date(b+'T00:00:00Z')-new Date(a+'T00:00:00Z'))/864e5);
const addDays=(d,n)=>{const t=new Date(d+'T00:00:00Z');t.setUTCDate(t.getUTCDate()+n);return t.toISOString().slice(0,10)};
const CUR_YEAR=String(new Date().getFullYear());

/* ---------------- state ---------------- */
let USER=null,db=null,auth=null;
let challenges=[],accounts=[],payouts=[],balLog=[],rules=[],journal=[],SET={};
const SETTERS={challenges:v=>challenges=v,accounts:v=>accounts=v,payouts:v=>payouts=v,balance:v=>balLog=v,rules:v=>rules=v,journal:v=>journal=v,files:v=>files=v,lvltypes:v=>lvltypes=v,assetnotes:v=>assetnotes=v,strategies:v=>strategies=v,emodels:v=>emodels=v};
const loaded={};let unsubs=[];let files=[],lvltypes=[],assetnotes=[],strategies=[],emodels=[];
const S={tab:'dashboard',year:CUR_YEAR,month:'All',countN:0,countInit:false,payView:'count',certAcc:null,certPay:null,
  repYear:CUR_YEAR,repMonth:String(new Date().getMonth()+1),eqAcc:null,chOut:'All',chFirm:'All',imp:null};
const TABS=[['dashboard','Dashboard'],['challenges','Challenges'],['accounts','Funded Accounts'],['payouts','Payouts'],['journal','Journal'],['playbook','Playbook',1],['playbook-demo','Playbook Demo',1],['balance','Balance Log'],['equity','Equity Curve'],['rules','Firm Rules'],['goals','Goals'],['monthly','Monthly'],['yearly','Yearly'],['breach','Breach Analysis'],['report','Monthly Report'],['pass-certs','Passing Certificates',1],['payout-certs','Payout Certificates',1],['settings','Settings']];

const firms=()=>{const s=[];[...(SET.firms||[]),...challenges.map(x=>x.firm),...accounts.map(x=>x.firm),...rules.map(x=>x.firm),...payouts.map(x=>x.firm)].forEach(f=>{if(f&&s.indexOf(f)<0)s.push(f)});return s};
const owner=()=>SET.name||(USER&&USER.displayName)||'Trader';
const goalOf=y=>((SET.goals||{})[y])||{y:0,m:0};
function yearList(){
  const s={};s[CUR_YEAR]=1;s[String(+CUR_YEAR+1)]=1;
  [...challenges.map(x=>x.d),...payouts.map(x=>x.d),...accounts.map(x=>x.funded),...journal.map(x=>x.d),...balLog.map(x=>x.d)].forEach(d=>{if(d&&/^\d{4}/.test(d))s[yr(d)]=1});
  Object.keys(SET.goals||{}).forEach(y=>s[y]=1);
  return Object.keys(s).sort();
}
const inF=d=>!!d&&(S.year==='All'||yr(d)===S.year)&&(S.month==='All'||mo(d)===+S.month);
const isLive=a=>a.status==='Active'||a.status==='Payout Pending';

/* ---------------- data layer ---------------- */
const colRef=k=>collection(db,'users',USER.uid,k);
const docRef=(k,id)=>doc(db,'users',USER.uid,k,id);
const clean=o=>{const r={};Object.keys(o).forEach(k=>{if(k!=='_id'&&o[k]!==undefined)r[k]=o[k]});return r};
const fail=e=>{console.error(e);toast(e&&e.code==='permission-denied'?'Permission denied. Check that firestore.rules is published (SETUP.md step 5).':'Could not save: '+((e&&e.message)||e),1)};
const safe=p=>Promise.resolve(p).catch(fail);
const add=(k,o)=>safe(addDoc(colRef(k),clean(o)));
const upd=(k,id,o)=>safe(updateDoc(docRef(k,id),clean(o)));
const del=(k,id)=>safe(deleteDoc(docRef(k,id)));
const saveSet=patch=>safe(setDoc(docRef('settings','main'),patch,{merge:true}));

function listen(){
  const keys=Object.keys(SETTERS);
  keys.forEach(k=>{
    unsubs.push(onSnapshot(colRef(k),snap=>{
      const arr=snap.docs.map(d=>Object.assign({},d.data(),{_id:d.id}));
      SETTERS[k](arr);loaded[k]=1;schedule();
    },fail));
  });
  unsubs.push(onSnapshot(docRef('settings','main'),snap=>{SET=snap.exists()?snap.data():{};loaded.settings=1;schedule()},fail));
  setTimeout(()=>{if(USER&&Object.keys(loaded).length<7){loaded.timeout=1;schedule()}},6000);
}
function unlisten(){unsubs.forEach(f=>{try{f()}catch(e){}});unsubs=[];Object.keys(loaded).forEach(k=>delete loaded[k]);challenges=[];accounts=[];payouts=[];balLog=[];rules=[];journal=[];files=[];lvltypes=[];assetnotes=[];strategies=[];emodels=[];SET={}}
let raf=0;function schedule(){if(raf)return;raf=requestAnimationFrame(()=>{raf=0;render()})}

/* ---------------- calculations ---------------- */
const ruleFor=a=>rules.find(r=>r.firm===a.firm&&r.type===a.type&&(r.model||'')===(a.model||''));
function accCalc(a){
  const r=ruleFor(a),R=r||{max:0,split:0,risk:0,dd:'Static',cycle:0,first:0};
  const size=num(a.size),bal=num(a.bal),peak=Math.max(num(a.peak),bal,size);
  const base=R.dd==='Trailing'?Math.min(peak,size):size;
  const breach=R.max?base-size*R.max/100:null;
  const mine=payouts.filter(p=>p.acc===a.id).sort(byDate);
  const last=mine.length?mine[mine.length-1].d:'';
  let next='';
  if(last&&R.cycle)next=addDays(last,R.cycle);else if(!last&&a.funded&&R.first)next=addDays(a.funded,R.first);
  const cst=sum(challenges.filter(c=>c.fid&&c.fid===a.id),cost);
  const paid=sum(mine,net);
  return {has:!!r,r:R,breach,buffer:breach==null?null:bal-breach,withdraw:Math.max(0,bal-size)*R.split/100,riskUsd:size*R.risk/100,last,next,cost:cst,paid,
    roi:cst?((paid-cst)/cst*100):null,pl:size?(bal-size)/size*100:0}
}
function monthsData(y){return MON.map((m,i)=>{
  const p=sum(payouts.filter(x=>yr(x.d)===y&&mo(x.d)===i+1),net),c=sum(challenges.filter(x=>yr(x.d)===y&&mo(x.d)===i+1),cost);
  return {m,pay:p,cost:c,net:p-c}})}
const jcalc=t=>{const sg=t.dir==='Buy'?1:-1,m=MULT[t.pair]||1;const pnl=(num(t.exit)-num(t.entry))*sg*num(t.lots)*m,risk=Math.abs(num(t.entry)-num(t.sl))*num(t.lots)*m;return {pnl,r:risk?pnl/risk:0}};
const jfmt=(p,v)=>(p==='EURUSD'||p==='GBPUSD')?num(v).toFixed(4):num(v).toFixed(p==='US100'?0:2);
const pendingPassed=()=>challenges.filter(c=>c.out==='Passed'&&(!c.fid||!accounts.some(a=>a.id===c.fid)));

/* ---------------- ui helpers ---------------- */
function toast(m,bad){document.querySelectorAll('.toast').forEach(x=>x.remove());const t=document.createElement('div');t.className='toast';t.textContent=m;if(bad)t.style.background='var(--bad)';document.body.appendChild(t);setTimeout(()=>t.remove(),bad?6000:3800)}
const pill=t=>{const m={Passed:'p-good',Active:'p-good',Breached:'p-bad','In Progress':'p-info','Payout Pending':'p-warn',Closed:'p-info'};return `<span class="pill ${m[t]||'p-warn'}">${esc(t)}</span>`};
const stat=(l,v,n,c,cls)=>`<div class="card stat" style="--c:${c||'var(--accent)'}"><div class="l">${l}</div><div class="v num ${cls||''}">${v}</div><div class="n">${n||''}</div></div>`;
const sel=(id,opts,val,label)=>`<label class="sel">${label}<select id="${id}">${opts.map(o=>`<option value="${o[0]}"${String(o[0])===String(val)?' selected':''}>${o[1]}</option>`).join('')}</select></label>`;
const yearOpts=all=>{const o=all?[['All','All']]:[];yearList().forEach(y=>o.push([y,y]));return o};
const monthOpts=()=>[['All','All']].concat(MON.map((m,i)=>[i+1,m]));
const empty=(t,m,kind)=>`<div class="card empty"><b>${t}</b>${m}${kind?`<div style="margin-top:12px"><button class="primary" data-add="${kind}" type="button">+ Add</button></div>`:''}</div>`;
const firmTile=(f,small)=>{const i=Math.max(0,firms().indexOf(f));const h=[222,158,32,282,340,190,12,250][i%8];return `<span class="lg${small?' sm':''}" style="background:hsl(${h} 62% 42%)">${esc((f||'?').charAt(0).toUpperCase())}</span>`};
const editBtn=(kind,id)=>`<button class="edit" data-edit="${kind}:${id}" type="button" aria-label="Edit">✎</button>`;

/* ---------------- charts ---------------- */
function niceMax(v){if(v<=0)return 100;const p=Math.pow(10,Math.floor(Math.log10(v)));const n=v/p;return (n<=1?1:n<=2?2:n<=5?5:10)*p}
function barChart(labels,series,H){
  H=H||250;const W=640,L=44,R=8,T=10,B=26,pw=W-L-R,ph=H-T-B;
  const all=[];series.forEach(s=>s.v.forEach(x=>all.push(x)));
  const mx=niceMax(Math.max.apply(null,all.concat([1])));let mn=Math.min.apply(null,all.concat([0]));if(mn<0)mn=-niceMax(-mn);
  const y=v=>T+ph*(1-(v-mn)/(mx-mn));let g='';
  for(let i=0;i<=4;i++){const v=mn+(mx-mn)*i/4;g+=`<line x1="${L}" x2="${W-R}" y1="${y(v)}" y2="${y(v)}" stroke="var(--line)"/><text x="${L-6}" y="${y(v)+4}" text-anchor="end">${Math.abs(v)>=1000?(v/1000).toFixed(v%1000?1:0)+'k':Math.round(v)}</text>`}
  const n=labels.length,gw=pw/n,bw=Math.min(22,gw/(series.length+1));let b='';
  labels.forEach((lb,i)=>{const x0=L+gw*i+gw/2-bw*series.length/2;
    series.forEach((s,k)=>{const v=s.v[i],yy=y(Math.max(v,0)),hh=Math.abs(y(v)-y(0));b+=`<rect x="${x0+bw*k}" y="${yy}" width="${bw-2}" height="${Math.max(hh,v?1.5:0)}" rx="3" fill="${s.c}"/>`});
    b+=`<text x="${L+gw*i+gw/2}" y="${H-8}" text-anchor="middle">${lb}</text>`});
  return `<svg class="chart" viewBox="0 0 ${W} ${H}" role="img">${g}<line x1="${L}" x2="${W-R}" y1="${y(0)}" y2="${y(0)}" stroke="var(--muted)" stroke-opacity=".5"/>${b}</svg>`
}
function lineChart(labels,vals,color,H,hline,hlabel){
  H=H||250;const W=640,L=54,R=14,T=12,B=26,pw=W-L-R,ph=H-T-B;
  const all=vals.slice();if(hline!=null)all.push(hline);
  let lo=Math.min.apply(null,all),hi=Math.max.apply(null,all);const pd=(hi-lo||1)*.12;lo-=pd;hi+=pd;
  const x=i=>L+(labels.length>1?pw*i/(labels.length-1):pw/2),y=v=>T+ph*(1-(v-lo)/(hi-lo));let g='';
  for(let i=0;i<=4;i++){const v=lo+(hi-lo)*i/4;g+=`<line x1="${L}" x2="${W-R}" y1="${y(v)}" y2="${y(v)}" stroke="var(--line)"/><text x="${L-6}" y="${y(v)+4}" text-anchor="end">${Math.round(v).toLocaleString('en-US')}</text>`}
  const pts=vals.map((v,i)=>x(i)+','+y(v)).join(' ');
  const area=`M${x(0)},${y(lo)} L${pts.replace(/ /g,' L')} L${x(vals.length-1)},${y(lo)} Z`;
  let xl='';const step=Math.ceil(labels.length/7);labels.forEach((lb,i)=>{if(i%step===0||i===labels.length-1)xl+=`<text x="${x(i)}" y="${H-8}" text-anchor="middle">${lb}</text>`});
  const hl=hline!=null?`<line x1="${L}" x2="${W-R}" y1="${y(hline)}" y2="${y(hline)}" stroke="var(--bad)" stroke-dasharray="5 4"/><text x="${W-R}" y="${y(hline)-5}" text-anchor="end" style="fill:var(--bad)">${hlabel}</text>`:'';
  return `<svg class="chart" viewBox="0 0 ${W} ${H}" role="img">${g}<path d="${area}" fill="${color}" fill-opacity=".12"/>${hl}<polyline points="${pts}" fill="none" stroke="${color}" stroke-width="2.5" stroke-linejoin="round"/><circle cx="${x(vals.length-1)}" cy="${y(vals[vals.length-1])}" r="4.5" fill="${color}"/>${xl}</svg>`
}

/* ---------------- views ---------------- */
const V={};
function alertsHTML(){
  const A=[],ready=[];
  accounts.filter(isLive).forEach(a=>{const c=accCalc(a);
    if(c.buffer!=null&&a.size&&c.buffer/a.size<.02)A.push(['p-bad','Near breach',`${a.id} is ${(c.buffer/a.size*100).toFixed(1)}% from its breach level, ${usd(c.buffer,0)} left`,'accounts']);
    if(c.next&&c.next<=today()&&c.pl>0)ready.push(a.id)});
  if(ready.length)A.push(['p-good','Payout ready',`${ready.length} account${ready.length>1?'s':''} in profit and past the payout date: ${ready.join(', ')}`,'accounts']);
  challenges.filter(c=>c.out==='In Progress'&&c.d&&daysBetween(c.d,today())>SLOW_DAYS).forEach(c=>A.push(['p-warn','Slow',`${c.p2||c.p1||'Challenge'} (${c.firm}) has been in progress for ${daysBetween(c.d,today())} days`,'challenges']));
  if(!A.length)return '';
  return `<div class="card"><h3>Needs attention</h3>${A.map(x=>`<div class="alert"><span class="pill ${x[0]}">${x[1]}</span><span class="t">${esc(x[2])}</span><button class="lnk" data-tab="${x[3]}" type="button">Open</button></div>`).join('')}</div>`
}
V.dashboard=function(){
  const P=payouts.filter(p=>inF(p.d)),C=challenges.filter(c=>inF(c.d));
  const pay=sum(P,net),cst=sum(C,cost),pl=pay-cst;
  const pas=C.filter(c=>c.out==='Passed').length,br=C.filter(c=>c.out==='Breached').length,ip=C.filter(c=>c.out==='In Progress').length,fin=pas+br;
  const act=accounts.filter(isLive),cap=sum(act,a=>num(a.size)),wd=sum(act,a=>accCalc(a).withdraw);
  const ready=act.filter(a=>{const c=accCalc(a);return c.next&&c.next<=today()&&c.pl>0}).length;
  const pend=pendingPassed().length;
  const gy=S.year==='All'?CUR_YEAR:S.year,g=goalOf(gy),py=sum(payouts.filter(p=>yr(p.d)===gy),net);
  const md=monthsData(gy);let cum=0;const cumS=md.map(m=>{cum+=m.net;return cum});
  const gmM=S.month!=='All'?+S.month:(gy===CUR_YEAR?new Date().getMonth()+1:12);
  const gm=g.m||g.y/12,thisM=md[gmM-1].pay;
  const first=!challenges.length&&!accounts.length&&!payouts.length;
  const firmRows=firms().map(f=>{const cc=C.filter(c=>c.firm===f),pp=P.filter(p=>p.firm===f);if(!cc.length&&!pp.length)return '';const co=sum(cc,cost),pa=sum(pp,net);
    return `<tr><td>${firmTile(f,1)}<b>${esc(f)}</b></td><td class="r num">${cc.length}</td><td class="r num">${cc.filter(c=>c.out==='Passed').length}</td><td class="r num">${usd(co)}</td><td class="r num">${usd(pa)}</td><td class="r num ${pa-co>=0?'pos':'neg'}">${usd(pa-co)}</td></tr>`}).join('');
  return `<div class="head"><div><h2>Dashboard</h2><p>Showing ${S.year==='All'?'all years':S.year}${S.month==='All'?'':' · '+MON[S.month-1]}</p></div><span class="sp"></span><div class="filters">${sel('fy',yearOpts(1),S.year,'Select Year')}${sel('fm',monthOpts(),S.month,'Select Month')}</div></div>`
  +(first?`<div class="card"><h3>Welcome</h3><p style="margin:0 0 12px">Nothing here yet. If you have your Excel tracker data, import it once from Settings. Otherwise add your first challenge.</p><div class="row" style="justify-content:flex-start"><button class="primary" data-tab="settings" type="button">Import my data</button><button class="iconbtn" data-add="challenge" type="button">+ Add challenge</button></div></div>`:'')
  +(pend?`<div class="banner">⚠ ${pend} passed challenge(s) waiting for a funded account ID. Open Challenges and tap Add funded ID.</div>`:'')
  +alertsHTML()
  +`<div class="grid">${stat('Total payouts',usd(pay),P.length+' payouts, after fees','var(--good)')}${stat('Challenge cost',usd(cst),C.length+' bought, net of refunds','var(--bad)')}${stat('Net P/L',usd(pl),'payouts minus cost',pl>=0?'var(--good)':'var(--bad)',pl>=0?'pos':'neg')}${stat('ROI',cst?Math.round(pl/cst*100)+'%':'–','return on challenge cost')}</div>`
  +`<div class="grid">${stat('Challenges bought',C.length,'in this period')}${stat('Passed',pas,'funded','var(--good)')}${stat('Breached',br,'lost','var(--bad)')}${stat('In progress',ip,'running now','var(--warn)')}${stat('Pass rate',fin?Math.round(pas/fin*100)+'%':'–',fin+' finished')}</div>`
  +`<div class="grid">${stat('Active accounts',act.length,'right now, ignores filters')}${stat('Active capital',usd(cap,0),'sum of sizes')}${stat('Withdrawable',usd(wd),'after profit split','var(--good)')}${stat('Payout ready',ready,'in profit, past cycle date','var(--warn)')}${stat('Breached accounts',accounts.length-act.length,'funded, then lost','var(--bad)')}</div>`
  +`<div class="grid two"><div class="card"><h3>${gy} goal</h3><div style="display:flex;justify-content:space-between;margin-bottom:8px"><b class="num">${usd(py,0)}</b><span class="note num">${g.y?`of ${usd(g.y,0)} · ${Math.round(py/g.y*100)}%`:'No target set. Set one in Goals'}</span></div><div class="prog"><i style="width:${Math.min(100,g.y?py/g.y*100:0)}%"></i></div></div>`
  +`<div class="card"><h3>${MON[gmM-1]} target</h3><div style="display:flex;justify-content:space-between;margin-bottom:8px"><b class="num">${usd(thisM,0)}</b><span class="note num">${gm?`of ${usd(gm,0)} · ${Math.round(thisM/gm*100)}%`:'No target set'}</span></div><div class="prog g"><i style="width:${Math.min(100,gm?thisM/gm*100:0)}%"></i></div></div></div>`
  +`<div class="grid two"><div class="card"><h3>Payouts vs cost by month, ${gy}</h3><div class="legend"><span><b style="background:var(--good)"></b>Payouts</span><span><b style="background:var(--bad)"></b>Cost</span></div>${barChart(MON,[{c:'var(--good)',v:md.map(m=>m.pay)},{c:'var(--bad)',v:md.map(m=>m.cost)}])}</div><div class="card"><h3>Cumulative net P/L, ${gy}</h3>${lineChart(MON,cumS,'var(--accent)')}</div></div>`
  +`<div class="card"><h3>Results by firm</h3><div class="tablewrap"><table><thead><tr><th>Firm</th><th class="r">Bought</th><th class="r">Passed</th><th class="r">Cost</th><th class="r">Payouts</th><th class="r">Net P/L</th></tr></thead><tbody>${firmRows||'<tr><td colspan="6" class="note">No data in this period.</td></tr>'}</tbody></table></div></div>`
};
function chAction(c){
  const b=(k,t)=>`<button class="iconbtn" data-act="${k}" data-id="${c._id}" type="button" style="padding:5px 11px">${t}</button> `;
  if(c.out==='In Progress')return ((c.type!=='1 Step'&&c.type!=='Instant'&&c.phase==='Phase 1')||(c.type==='3 Step'&&c.phase==='Phase 2')?b('pnext','Passed '+c.phase):b('pass','Mark passed'))+b('breach','Breached');
  if(c.out==='Passed'&&(!c.fid||!accounts.some(a=>a.id===c.fid)))return b('addfid','Add funded ID');
  return '<span class="note">–</span>'
}
V.challenges=function(){
  let list=challenges.slice().sort(byDate);
  if(S.chOut!=='All')list=list.filter(c=>c.out===S.chOut);
  if(S.chFirm!=='All')list=list.filter(c=>c.firm===S.chFirm);
  const rows=list.map((c,i)=>{const flag=c.out==='Passed'&&(!c.fid||!accounts.some(a=>a.id===c.fid));
    return `<tr><td class="num">${i+1}</td><td>${sdate(c.d)}</td><td>${firmTile(c.firm,1)}${esc(c.firm)}</td><td class="num">${esc(c.p1)||'–'}</td><td class="num">${esc(c.p2)||'–'}</td><td class="num ${flag?'flag':''}">${esc(c.fid)||(flag?'Add account ID':'–')}</td><td class="r num">${usd(num(c.size),0)}</td><td>${esc(c.type)}${c.model?' · '+esc(c.model):''}</td><td>${esc(c.phase)}</td><td>${pill(c.out)}</td><td class="r num">${usd(num(c.fee))}</td><td class="r num">${usd(cost(c))}</td><td>${esc(c.reason)}</td><td>${chAction(c)}</td><td>${editBtn('challenge',c._id)}</td></tr>`}).join('');
  return `<div class="head"><div><h2>Challenges</h2><p>One row per challenge. The fee is counted once, whatever the phase.</p></div><span class="sp"></span><div class="filters">${sel('chout',[['All','All'],...OUTS.map(o=>[o,o])],S.chOut,'Outcome')}${sel('chfirm',[['All','All'],...firms().map(f=>[esc(f),esc(f)])],S.chFirm,'Firm')}</div><button class="primary" data-add="challenge" type="button">+ Add challenge</button></div>`
  +(challenges.length?`<div class="card"><div class="tablewrap"><table style="min-width:1250px"><thead><tr><th>#</th><th>Bought</th><th>Firm</th><th>Phase 1 ID</th><th>Phase 2 ID</th><th>Funded ID</th><th class="r">Size</th><th>Type · Model</th><th>Phase</th><th>Outcome</th><th class="r">Fee</th><th class="r">Net cost</th><th>Breach reason</th><th>Action</th><th></th></tr></thead><tbody>${rows||'<tr><td colspan="15" class="note">No challenges match this filter.</td></tr>'}</tbody></table></div></div><p class="note">Orange cell: passed, but the funded account is not added yet. Tap Add funded ID.</p>`:empty('No challenges yet','Add your first one, or import your Excel data from Settings.','challenge'))
};
V.accounts=function(){
  const rows=accounts.slice().sort((a,b)=>(a.funded||'')<(b.funded||'')?-1:1).map((a,i)=>{const c=accCalc(a),live=isLive(a),close=live&&c.buffer!=null&&a.size&&c.buffer/a.size<.02;
    return `<tr><td class="num">${i+1}</td><td><b class="num">${esc(a.id)}</b></td><td>${firmTile(a.firm,1)}${esc(a.firm)}</td><td class="r num">${usd(num(a.size),0)}</td><td>${esc(a.type)}${a.model?' · '+esc(a.model):''}</td><td>${pill(a.status)}</td>
    <td class="r">${live?`<input class="bal num" data-bal="${a._id}" type="number" step="any" value="${num(a.bal)}" aria-label="Balance for ${esc(a.id)}">`:`<span class="num">${usd(num(a.bal))}</span>`}</td>
    <td class="r num ${c.pl>=0?'pos':'neg'}">${c.pl.toFixed(2)}%</td><td class="r num">${c.breach==null?'–':usd(c.breach)}</td><td class="r num ${close?'neg':''}">${c.buffer==null?'–':usd(c.buffer)}</td><td class="r num">${live&&c.has?usd(c.withdraw):'–'}</td><td class="r num">${c.has&&c.r.risk?usd(c.riskUsd,0):'–'}</td><td class="num ${live&&c.next&&c.next<=today()?'pos':''}">${live&&c.next?sdate(c.next):'–'}</td><td class="r num">${usd(c.cost)}</td><td class="r num">${usd(c.paid)}</td><td class="r num ${c.roi>=0?'pos':'neg'}">${c.roi==null?'–':Math.round(c.roi)+'%'}</td>
    <td>${live?`<button class="iconbtn" data-act="accbreach" data-id="${a._id}" type="button" style="padding:5px 11px">Mark breached</button>`:'<span class="note">–</span>'}</td><td>${editBtn('account',a._id)}</td></tr>`}).join('');
  const missing=accounts.filter(a=>!ruleFor(a)).length;
  return `<div class="head"><div><h2>Funded accounts</h2><p>Type the latest balance in the yellow box. Limits and split come from Firm Rules.</p></div><span class="sp"></span><button class="primary" data-add="account" type="button">+ Add account</button></div>`
  +(missing?`<div class="banner">⚠ ${missing} account(s) have no matching row in Firm Rules (firm, type and model must match), so breach levels are blank.</div>`:'')
  +(accounts.length?`<div class="card"><div class="tablewrap"><table style="min-width:1500px"><thead><tr><th>#</th><th>Account ID</th><th>Firm</th><th class="r">Size</th><th>Type · Model</th><th>Status</th><th class="r">Balance</th><th class="r">P/L</th><th class="r">Breach level</th><th class="r">Buffer</th><th class="r">Withdrawable</th><th class="r">Max risk / trade</th><th>Next payout</th><th class="r">Cost</th><th class="r">Payouts</th><th class="r">ROI</th><th>Action</th><th></th></tr></thead><tbody>${rows}</tbody></table></div></div>`:empty('No funded accounts yet','They appear here when you mark a challenge as passed and add the funded ID.','account'))
};
const sortedPay=()=>payouts.slice().sort(byDate);
const certPick=(items,selId,key,label)=>`<div class="certpick"><label for="cs-${key}">${label}</label><select class="field" id="cs-${key}" data-sel="${key}">${items.map(it=>`<option value="${it.k}"${it.k===selId?' selected':''}>${esc(it.t)} · ${esc(it.s)}${it.b?'  ✓ uploaded':''}</option>`).join('')}</select></div>`;
const FILE_CAPS={pass:5,lvl:5,em:5,pt:3},BLOB={},BLOBREQ={},PDF_MAX=650*1024,DATA_MAX=900000;
const readURL=f=>new Promise((res,rej)=>{const r=new FileReader();r.onload=()=>res(r.result);r.onerror=()=>rej(new Error('Could not read the file'));r.readAsDataURL(f)});
async function shrink(file){
  const url=await readURL(file);
  const img=await new Promise((res,rej)=>{const i=new Image();i.onload=()=>res(i);i.onerror=()=>rej(new Error('This image could not be opened'));i.src=url});
  let max=1800,q=.85;
  for(let n=0;n<8;n++){
    const sc=Math.min(1,max/Math.max(img.width,img.height));
    const c=document.createElement('canvas');c.width=Math.max(1,Math.round(img.width*sc));c.height=Math.max(1,Math.round(img.height*sc));
    const x=c.getContext('2d');x.fillStyle='#fff';x.fillRect(0,0,c.width,c.height);x.drawImage(img,0,0,c.width,c.height);
    const out=c.toDataURL('image/jpeg',q);
    if(out.length<=DATA_MAX)return out;
    q=Math.max(.5,q-.1);max=Math.round(max*.8);
  }
  throw new Error('This image is too large, even after shrinking');
}
async function uploadFiles(spec,list){
  const [kind,ref]=spec.split(':');let have=files.filter(f=>f.kind===kind&&f.ref===ref).length,ok=0;const cap=FILE_CAPS[kind]||Infinity;
  for(const f of Array.from(list)){
    if(have>=cap){toast('Up to '+cap+' files for each item. Delete one first.',1);break}
    try{
      let data,mime;
      if(f.type==='application/pdf'){
        if(f.size>PDF_MAX)throw new Error('This PDF is over 650 KB. Screenshot it as an image, or make the PDF smaller.');
        data=await readURL(f);mime='application/pdf';
        if(data.length>DATA_MAX)throw new Error('This PDF is too large to store.');
      }else if((f.type||'').startsWith('image/')){data=await shrink(f);mime='image/jpeg'}
      else throw new Error('Only images and PDFs can be uploaded.');
      toast('Saving '+f.name+'…');
      const saved=await add('files',kind==='pt'?{kind,ref,name:f.name,mime,size:f.size,at:Date.now(),cap:''}:{kind,ref,name:f.name,mime,data,size:f.size,at:Date.now()});
      if(!saved)return;
      if(kind==='pt'){await setDoc(docRef('blobs',saved.id),{data});BLOB[saved.id]=data}
      have++;ok++;
    }catch(e){toast(e.message||'Upload failed',1);return}
  }
  if(ok)toast(kind==='pt'?(ok===1?'Image saved':ok+' images saved'):ok===1?'Certificate saved':ok+' certificates saved');
}
function delFileDoc(f){if(!f)return;del('files',f._id);if(f.kind==='pt'){del('blobs',f._id);delete BLOB[f._id]}}
const ptOf=(id,g)=>files.filter(f=>f.kind==='pt'&&String(f.ref).startsWith(id+'|'+(g?g+'|':'')));
function ptRemap(id,g,oldA,newA){
  oldA=arr(oldA);newA=arr(newA);const fl=ptOf(id,g);if(!fl.length)return;
  const taken=new Set(),map={};
  oldA.forEach((t,i)=>{if(newA[i]===t&&!taken.has(i)){map[i]=i;taken.add(i)}});
  oldA.forEach((t,i)=>{if(map[i]!=null)return;const j=newA.findIndex((x,jj)=>x===t&&!taken.has(jj));if(j>=0){map[i]=j;taken.add(j)}});
  oldA.forEach((t,i)=>{if(map[i]!=null)return;if(i<newA.length&&!taken.has(i)){map[i]=i;taken.add(i)}});
  fl.forEach(f=>{const i=+String(f.ref).split('|')[2],j=map[i];if(j==null)delFileDoc(f);else if(j!==i)upd('files',f._id,{ref:id+'|'+g+'|'+j})})
}
function ptShift(id,g,k){ptOf(id,g).forEach(f=>{const i=+String(f.ref).split('|')[2];if(i===k)delFileDoc(f);else if(i>k)upd('files',f._id,{ref:id+'|'+g+'|'+(i-1)})})}
function openFile(id){
  const f=files.find(x=>x._id===id);if(!f)return;
  const w=window.open('','_blank');
  const src=f.data?Promise.resolve(f.data):BLOB[id]?Promise.resolve(BLOB[id]):getDoc(docRef('blobs',id)).then(x=>{const d=x.data();if(!d)throw new Error('missing');BLOB[id]=d.data;return d.data});
  src.then(d=>fetch(d)).then(r=>r.blob()).then(b=>{const u=URL.createObjectURL(b);if(w)w.location.href=u;else{const a=document.createElement('a');a.href=u;a.target='_blank';a.download=f.name;document.body.appendChild(a);a.click();a.remove()}}).catch(()=>{if(w)w.close();toast('Could not open the file',1)});
}
function fileStage(kind,ref,title,sub){
  const fl=files.filter(f=>f.kind===kind&&f.ref===ref).sort((a,b)=>(a.at||0)-(b.at||0));
  const items=fl.map(f=>`<div class="card fileitem"><div class="row" style="align-items:center"><b class="fname">${f.mime==='application/pdf'?'📄 ':''}${esc(f.name)}</b><span class="sp"></span><button class="iconbtn" data-fopen="${f._id}" type="button">${f.mime==='application/pdf'?'Open':'Full size'}</button><button class="iconbtn" data-fdel="${f._id}" type="button">Delete</button></div>${f.mime==='application/pdf'?'':`<img class="fimg" src="${f.data}" data-fopen="${f._id}" title="Click to open full size" alt="Certificate: ${esc(f.name)}">`}</div>`).join('');
  return `<div class="row" style="align-items:center;margin-bottom:10px"><div><h3 style="margin:0">${title}</h3><div class="note">${sub}</div></div><span class="sp"></span><label class="iconbtn upl">＋ Upload certificate<input type="file" accept="image/*,application/pdf" multiple hidden data-up="${kind}:${ref}"></label></div>${items||`<div class="card empty"><b>No certificate uploaded yet</b>Upload the image or PDF the firm sent you.</div>`}<p class="note">Images are shrunk to fit. PDFs must be under 650 KB.${FILE_CAPS[kind]?' Up to '+FILE_CAPS[kind]+' files for each challenge.':''}</p>`
}
const hasFile=(kind,ref)=>files.some(f=>f.kind===kind&&f.ref===ref);
function payCertBlock(){
  const list=sortedPay();if(!list.length)return empty('No payouts yet','Add a payout first, then upload the firm\u2019s certificate for it.','payout');
  if(!S.certPay||!list.some(p=>p._id===S.certPay))S.certPay=list[list.length-1]._id;
  const items=list.map((x,i)=>({k:x._id,o:i+1,t:'#'+(i+1)+' '+usd(net(x))+' · '+x.firm,s:fdate(x.d)+(x.acc?' · '+x.acc:''),b:hasFile('payout',x._id)})).reverse();
  const p=list.find(x=>x._id===S.certPay);
  return `${certPick(items,S.certPay,'cp','Choose a payout')}<div class="cert-stage">${fileStage('payout',p._id,usd(net(p))+' from '+esc(p.firm),fdate(p.d)+(p.acc?' · account '+esc(p.acc):''))}</div>`
}
V.payouts=function(){
  const list=sortedPay();
  const head=`<div class="head"><div><h2>Payouts</h2><p>${list.length} payouts · ${usd(sum(list,net))} received in total</p></div><span class="sp"></span><div class="seg" role="group" aria-label="View">${[['overview','Overview'],['history',`History <i class="bd">${list.length}</i>`],['certs',`Certificates <i class="bd">${list.length}</i>`],['count','Count up']].map(v=>`<button type="button" data-pv="${v[0]}" aria-pressed="${S.payView===v[0]}">${v[1]}</button>`).join('')}</div><button class="primary" data-add="payout" type="button">+ Add payout</button></div>`;
  if(!list.length)return head+empty('No payouts yet','Add your first payout and it shows up here, in the count-up view and as a certificate.','payout');
  if(S.payView==='overview'){
    const tn=sum(list,net),mx=Math.max.apply(null,list.map(net)),y=S.year==='All'?CUR_YEAR:S.year,my=monthsData(y);
    const fr=firms().map(f=>{const g=list.filter(p=>p.firm===f);if(!g.length)return '';return `<tr><td>${firmTile(f,1)}<b>${esc(f)}</b></td><td class="r num">${g.length}</td><td class="r num">${usd(sum(g,net))}</td><td class="r num">${usd(sum(g,net)/g.length)}</td></tr>`}).join('');
    return head+`<div class="grid">${stat('Total received',usd(tn),'after fees','var(--good)')}${stat('Payouts',list.length,'since '+fdate(list[0].d))}${stat('Average payout',usd(tn/list.length),'per payout')}${stat('Largest payout',usd(mx),'single payout','var(--warn)')}</div><div class="grid two"><div class="card"><h3>Payouts by month, ${y}</h3>${barChart(MON,[{c:'var(--good)',v:my.map(m=>m.pay)}])}</div><div class="card"><h3>By firm</h3><div class="tablewrap"><table style="min-width:0"><thead><tr><th>Firm</th><th class="r">Payouts</th><th class="r">Total</th><th class="r">Average</th></tr></thead><tbody>${fr}</tbody></table></div></div></div>`
  }
  if(S.payView==='certs')return head+payCertBlock();
  if(S.payView==='history'){
    const rows=list.slice().reverse().map(p=>{const cr=net(p)*num(p.rate);const fy=mo(p.d)>=4?yr(p.d)+'-'+String(+yr(p.d)+1).slice(2):(+yr(p.d)-1)+'-'+yr(p.d).slice(2);
      return `<tr><td>${sdate(p.d)}</td><td>${firmTile(p.firm,1)}${esc(p.firm)}</td><td class="num">${esc(p.acc)||'–'}</td><td>${esc(p.method)}</td><td class="r num">${usd(num(p.amt))}</td><td class="r num">${usd(num(p.fee))}</td><td class="r num"><b>${usd(net(p))}</b></td><td class="r num">${p.rate?num(p.rate).toFixed(2):'–'}</td><td class="r num">${p.rate?inr(cr):'–'}</td><td>FY ${fy}</td><td><button class="lnk" data-cert="${p._id}" type="button">Certificate</button></td><td>${editBtn('payout',p._id)}</td></tr>`}).join('');
    return head+`<div class="card"><div class="tablewrap"><table style="min-width:980px"><thead><tr><th>Date</th><th>Firm</th><th>Account</th><th>Method</th><th class="r">Amount</th><th class="r">Fee</th><th class="r">Net</th><th class="r">USD/INR</th><th class="r">INR</th><th>FY</th><th></th><th></th></tr></thead><tbody>${rows}</tbody></table></div></div>`
  }
  if(!S.countInit){S.countN=Math.min(list.length,S.countN||list.length);S.countInit=true}
  const n=Math.min(S.countN,list.length);let run=0;for(let k=0;k<n;k++)run+=net(list[k]);
  const rows2=list.map((p,i)=>{const on=i<n;return `<div class="prow ${on?'on':'off'}" data-n="${i+1}" role="button" tabindex="0"><span class="ord">${ord(i+1)}</span>${firmTile(p.firm)}<span class="m"><b>${esc(p.firm)}${p.acc?' · '+esc(p.acc):''}</b><span>${fdate(p.d)} · ${esc(p.method||'')}</span></span><b class="num">${usd(net(p))}</b><span class="tick">${on?'<svg width="12" height="12" viewBox="0 0 12 12" fill="none" stroke="currentColor" stroke-width="2.2"><path d="M2 6.5l3 3 5-6"/></svg>':''}</span></div>`}).join('');
  const last=n?list[n-1]:null,whole=Math.floor(run),cents=(run-whole).toFixed(2).slice(1);
  return head+`<p class="note">Tap your payouts in order. Each tap adds to the total from $0.</p><div class="count"><div>${rows2}</div><div class="total"><div style="font-size:12px;color:var(--hero-muted);font-weight:700;letter-spacing:.06em;text-transform:uppercase">Running total</div><div class="big num"><small>$</small>${whole.toLocaleString('en-US')}<small>${cents}</small></div><div class="sub">${last?`+${usd(net(last))} from the ${ord(n)} payout · ${esc(last.firm)}`:'Tap the first payout to begin'}</div><div class="prog"><i style="width:${n/list.length*100}%"></i></div><div class="sub" style="margin:8px 0 0">${n} of ${list.length} added</div><div class="btns">${n<list.length?`<button class="primary" id="nextpay" type="button">Add ${ord(n+1)} payout</button>`:''}<button class="ghost" id="resetpay" type="button">Reset to $0</button>${last?`<button class="ghost" data-cert="${last._id}" type="button">Open certificate</button>`:''}</div></div></div>`
};
V.journal=function(){
  const rows=journal.slice().sort((a,b)=>byDate(b,a)).map(t=>{const c=jcalc(t);return `<tr><td>${sdate(t.d)}</td><td><b>${esc(t.pair)}</b></td><td><span class="pill ${t.dir==='Buy'?'p-good':'p-bad'}">${esc(t.dir)}</span></td><td>${esc(t.model)}</td><td>${esc(t.session)}</td><td class="r num">${jfmt(t.pair,t.entry)}</td><td class="r num">${jfmt(t.pair,t.sl)}</td><td class="r num">${jfmt(t.pair,t.exit)}</td><td class="r num">${num(t.lots)}</td><td class="r num ${c.pnl>=0?'pos':'neg'}"><b>${usd(c.pnl)}</b></td><td class="r num ${c.r>=0?'pos':'neg'}">${c.r>=0?'+':''}${c.r.toFixed(2)}R</td><td class="num">${esc(t.acc)}</td><td class="note">${esc(t.note)}</td><td>${editBtn('journal',t._id)}</td></tr>`}).join('');
  const head=`<div class="head"><div><h2>Journal</h2><p>Every trade with its P/L and R worked out for you</p></div><span class="sp"></span><button class="primary" data-add="journal" type="button">+ Add trade</button></div>`;
  if(!journal.length)return head+empty('No trades yet','Log a trade with entry, stop loss, exit and lots. P/L and R are calculated for you.','journal');
  const all=journal.map(jcalc),tot=sum(all,x=>x.pnl),wins=all.filter(x=>x.pnl>0).length,avgR=sum(all,x=>x.r)/all.length;
  const models=[];journal.forEach(t=>{if(models.indexOf(t.model)<0)models.push(t.model)});
  const pm=models.map(m=>sum(journal.filter(t=>t.model===m),t=>jcalc(t).pnl));
  return head+`<div class="grid">${stat('Trades',journal.length,'logged')}${stat('Win rate',Math.round(wins/journal.length*100)+'%',wins+' wins','var(--good)')}${stat('Net P/L',usd(tot),'across all trades',tot>=0?'var(--good)':'var(--bad)',tot>=0?'pos':'neg')}${stat('Average R',(avgR>=0?'+':'')+avgR.toFixed(2)+'R','per trade','var(--warn)')}</div>`
  +`<div class="card"><h3>P/L by entry model</h3><div style="max-width:720px">${barChart(models.map(m=>esc(m.split(' ')[0])),[{c:'var(--accent)',v:pm}],220)}</div></div>`
  +`<div class="card"><div class="tablewrap"><table style="min-width:1150px"><thead><tr><th>Date</th><th>Pair</th><th>Side</th><th>Entry model</th><th>Session</th><th class="r">Entry</th><th class="r">SL</th><th class="r">Exit</th><th class="r">Lots</th><th class="r">P/L</th><th class="r">R</th><th>Account</th><th>Notes</th><th></th></tr></thead><tbody>${rows}</tbody></table></div></div><p class="note">P/L = price difference × lots × 100 for XAUUSD, × 100,000 for forex pairs, × 1 for US100.</p>`
};
V.balance=function(){
  const rows=balLog.slice().sort((a,b)=>byDate(b,a)).map(b=>`<tr><td>${sdate(b.d)}</td><td class="num"><b>${esc(b.acc)}</b></td><td class="r num">${usd(num(b.b))}</td><td class="note">${esc(b.note)}</td><td>${editBtn('balance',b._id)}</td></tr>`).join('');
  return `<div class="head"><div><h2>Balance log</h2><p>Optional. Log a balance whenever you like to draw the equity curve.</p></div><span class="sp"></span><button class="primary" data-add="balance" type="button">+ Add balance</button></div>`+(balLog.length?`<div class="card"><div class="tablewrap"><table><thead><tr><th>Date</th><th>Account</th><th class="r">Balance</th><th>Notes</th><th></th></tr></thead><tbody>${rows}</tbody></table></div></div>`:empty('No balances logged','Add one to start the equity curve.','balance'))
};
V.equity=function(){
  const ids=[];balLog.forEach(b=>{if(ids.indexOf(b.acc)<0)ids.push(b.acc)});
  const head=`<div class="head"><div><h2>Equity curve</h2><p>Balance against the breach level</p></div></div>`;
  if(!ids.length)return head+empty('No balances logged yet','Add entries on the Balance Log tab and the curve appears here.','balance');
  if(!S.eqAcc||ids.indexOf(S.eqAcc)<0)S.eqAcc=ids[0];
  const a=accounts.find(x=>x.id===S.eqAcc),data=balLog.filter(b=>b.acc===S.eqAcc).sort(byDate);
  const c=a?accCalc(a):null,vals=data.map(d=>num(d.b));
  return head.replace('</div></div>','</div><span class="sp"></span><div class="filters">'+sel('eqacc',ids.map(i=>[esc(i),esc(i)]),S.eqAcc,'Account')+'</div></div>')
  +`<div class="grid">${stat('Latest balance',usd(vals[vals.length-1]),fdate(data[data.length-1].d))}${stat('Highest balance',usd(Math.max.apply(null,vals)),'from the log','var(--good)')}${c&&c.breach!=null?stat('Breach level',usd(c.breach),`${c.r.dd} drawdown, ${c.r.max}%`,'var(--bad)')+stat('Buffer',usd(c.buffer),'room left','var(--warn)'):''}</div>`
  +`<div class="card"><h3>${esc(S.eqAcc)}${a?' · '+usd(num(a.size),0):''}</h3>${lineChart(data.map(d=>d.d.slice(8)+' '+MON[+d.d.slice(5,7)-1]),vals,'var(--accent)',280,c&&c.breach!=null?c.breach:null,c&&c.breach!=null?'Breach '+usd(c.breach,0):'')}</div>`
};
V.rules=function(){
  const rows=rules.slice().sort((a,b)=>(a.firm+a.type+a.model).localeCompare(b.firm+b.type+b.model)).map(r=>`<tr><td>${firmTile(r.firm,1)}<b>${esc(r.firm)}</b></td><td>${esc(r.type)}</td><td>${esc(r.model)}</td><td class="r num">${r.t1||'–'}%</td><td class="r num">${r.t2?r.t2+'%':'–'}</td><td class="r num">${r.daily}%</td><td class="r num">${r.max}%</td><td>${esc(r.dd)}</td><td class="r num">${r.split}%</td><td class="r num">${r.first||'–'} d</td><td class="r num">${r.cycle||'–'} d</td><td class="r num">${r.mind||'–'}</td><td class="r num">${r.risk?r.risk+'%':'–'}</td><td>${editBtn('rule',r._id)}</td></tr>`).join('');
  return `<div class="head"><div><h2>Firm rules</h2><p>One row per firm, type and model. Accounts pick these up on their own.</p></div><span class="sp"></span><button class="primary" data-add="rule" type="button">+ Add rule</button></div>`+(rules.length?`<div class="card"><div class="tablewrap"><table style="min-width:1100px"><thead><tr><th>Firm</th><th>Type</th><th>Model</th><th class="r">Target 1</th><th class="r">Target 2</th><th class="r">Daily DD</th><th class="r">Max DD</th><th>DD type</th><th class="r">Split</th><th class="r">First payout</th><th class="r">Cycle</th><th class="r">Min days</th><th class="r">Max risk / trade</th><th></th></tr></thead><tbody>${rows}</tbody></table></div></div>`:empty('No rules yet','Add each firm, type and model once. Check the numbers on the firm\u2019s own rule page.','rule'))
};
V.goals=function(){
  const rows=yearList().map(y=>{const g=goalOf(y),ach=sum(payouts.filter(p=>yr(p.d)===y),net),pc=g.y?ach/g.y*100:0;
    return `<tr><td><b>${y}</b></td><td class="r"><input class="bal" data-gy="${y}" data-f="y" type="number" step="any" value="${g.y||''}" aria-label="Yearly target ${y}"></td><td class="r"><input class="bal" data-gy="${y}" data-f="m" type="number" step="any" value="${g.m||''}" placeholder="${g.y?Math.round(g.y/12):''}" aria-label="Monthly target ${y}"></td><td class="r num">${usd(ach)}</td><td class="r num"><b>${g.y?pc.toFixed(0)+'%':'–'}</b></td><td style="min-width:180px"><div class="prog ${pc>=100?'g':''}"><i style="width:${Math.min(100,pc)}%"></i></div></td></tr>`}).join('');
  return `<div class="head"><div><h2>Goals</h2><p>Set a yearly payout target. Leave the monthly box empty to use the yearly target ÷ 12.</p></div></div><div class="card"><div class="tablewrap"><table><thead><tr><th>Year</th><th class="r">Yearly target ($)</th><th class="r">Monthly target ($)</th><th class="r">Net payouts</th><th class="r">Achieved</th><th>Progress</th></tr></thead><tbody>${rows}</tbody></table></div></div>`
};
V.monthly=function(){
  const y=S.year==='All'?CUR_YEAR:S.year,d=monthsData(y);let cum=0;const gm=goalOf(y).m||goalOf(y).y/12;
  const rows=d.map(m=>{cum+=m.net;return `<tr><td><b>${m.m}</b></td><td class="r num">${usd(m.pay)}</td><td class="r num">${usd(m.cost)}</td><td class="r num ${m.net>=0?'pos':'neg'}">${usd(m.net)}</td><td class="r num">${usd(cum)}</td><td class="r num">${gm?Math.round(m.pay/gm*100)+'%':'–'}</td></tr>`}).join('');
  return `<div class="head"><div><h2>Monthly</h2><p>Payouts against costs for ${y}</p></div><span class="sp"></span><div class="filters">${sel('fy2',yearOpts(0),y,'Year')}</div></div><div class="card"><div class="legend"><span><b style="background:var(--good)"></b>Payouts</span><span><b style="background:var(--bad)"></b>Cost</span></div>${barChart(MON,[{c:'var(--good)',v:d.map(m=>m.pay)},{c:'var(--bad)',v:d.map(m=>m.cost)}])}</div><div class="card"><div class="tablewrap"><table><thead><tr><th>Month</th><th class="r">Payouts</th><th class="r">Cost</th><th class="r">Net P/L</th><th class="r">Running</th><th class="r">% of target</th></tr></thead><tbody>${rows}</tbody></table></div></div>`
};
V.yearly=function(){
  const ys=yearList().filter(y=>y<=CUR_YEAR&&(payouts.some(p=>yr(p.d)===y)||challenges.some(c=>yr(c.d)===y)||y===CUR_YEAR));
  let tr='';
  ys.forEach(y=>{const d=monthsData(y),tot=sum(d,m=>m.net);
    tr+=`<tr><td><b>${y}</b></td>${d.map(m=>{const a=Math.min(1,Math.abs(m.net)/900),has=m.pay||m.cost;const bg=!has?'transparent':m.net>=0?`color-mix(in srgb,var(--good) ${Math.round(15+a*45)}%,transparent)`:`color-mix(in srgb,var(--bad) ${Math.round(15+a*45)}%,transparent)`;return `<td><div class="heat num" style="background:${bg}">${has?Math.round(m.net):''}</div></td>`}).join('')}<td class="r num ${tot>=0?'pos':'neg'}"><b>${usd(tot,0)}</b></td></tr>`});
  const sm=ys.map(y=>{const pp=payouts.filter(x=>yr(x.d)===y),p=sum(pp,net),c=challenges.filter(x=>yr(x.d)===y);return `<tr><td><b>${y}</b></td><td class="r num">${c.length}</td><td class="r num">${c.filter(x=>x.out==='Passed').length}</td><td class="r num">${pp.length}</td><td class="r num">${usd(sum(c,cost))}</td><td class="r num">${usd(p)}</td><td class="r num"><b>${usd(p-sum(c,cost))}</b></td></tr>`}).join('');
  return `<div class="head"><div><h2>Yearly</h2><p>Net P/L for every month of every year, in one place</p></div></div><div class="card"><div class="tablewrap"><table style="min-width:980px"><thead><tr><th>Year</th>${MON.map(m=>`<th class="r">${m}</th>`).join('')}<th class="r">Total</th></tr></thead><tbody>${tr}</tbody></table></div></div><div class="card"><h3>Year totals</h3><div class="tablewrap"><table><thead><tr><th>Year</th><th class="r">Challenges</th><th class="r">Passed</th><th class="r">Payouts</th><th class="r">Cost</th><th class="r">Received</th><th class="r">Net</th></tr></thead><tbody>${sm}</tbody></table></div></div>`
};
V.breach=function(){
  const B=challenges.filter(c=>c.out==='Breached'&&inF(c.d));
  const uniq=(f,extra)=>{const s=(extra||[]).slice();B.forEach(c=>{const v=f(c);if(v!==''&&v!=null&&s.indexOf(v)<0)s.push(v)});return s};
  const by=(f,keys)=>keys.map(k=>{const g=B.filter(c=>f(c)===k);return {k,n:g.length,lost:sum(g,cost)}}).filter(r=>r.n);
  const reasons=by(c=>c.reason||'Not set',uniq(c=>c.reason||'Not set',REASONS)),phases=by(c=>c.phase,uniq(c=>c.phase,PHASES)),fm=by(c=>c.firm,uniq(c=>c.firm,[])),sizes=by(c=>num(c.size),uniq(c=>num(c.size),[]).sort((a,b)=>a-b));
  const tbl=(t,rows,f)=>`<div class="card"><h3>${t}</h3><div class="tablewrap"><table style="min-width:0"><thead><tr><th>${t.replace('By ','')}</th><th class="r">Breached</th><th class="r">Fees lost</th></tr></thead><tbody>${rows.map(r=>`<tr><td>${esc(f?f(r.k):r.k)}</td><td class="r num">${r.n}</td><td class="r num">${usd(r.lost)}</td></tr>`).join('')||'<tr><td colspan="3" class="note">None.</td></tr>'}</tbody></table></div></div>`;
  return `<div class="head"><div><h2>Breach analysis</h2><p>${B.length} breached challenges · ${usd(sum(B,cost))} in fees · ${S.year==='All'?'all years':S.year}</p></div><span class="sp"></span><div class="filters">${sel('fy',yearOpts(1),S.year,'Year')}</div></div>`
  +(B.length?`<div class="card"><h3>Breaches by reason</h3><div style="max-width:720px">${barChart(reasons.map(r=>esc(r.k)),[{c:'var(--bad)',v:reasons.map(r=>r.n)}],200)}</div></div><div class="grid two">${tbl('By reason',reasons)}${tbl('By phase',phases)}${tbl('By firm',fm)}${tbl('By account size',sizes,k=>usd(k,0))}</div>`:empty('No breaches in this period','Nice. Change the year filter to look at other periods.'))
};
V.report=function(){
  const y=S.repYear,m=+S.repMonth,py=m===1?String(+y-1):y,pm=m===1?12:m-1;
  const mt=(yy,mm)=>{const P=payouts.filter(p=>yr(p.d)===yy&&mo(p.d)===mm),C=challenges.filter(c=>yr(c.d)===yy&&mo(c.d)===mm);return {P,C,pay:sum(P,net),cost:sum(C,cost)}};
  const a=mt(y,m),b=mt(py,pm),g=goalOf(y).m||goalOf(y).y/12;
  const cmp=(l,v,pv,inv)=>{const d=v-pv;const good=inv?d<=0:d>=0;return `<div class="card stat"><div class="l">${l}</div><div class="v num">${usd(v)}</div><div class="n">vs ${usd(pv)} in ${MON[pm-1]} · <span class="${good?'pos':'neg'}">${d>=0?'+':''}${usd(d)}</span></div></div>`};
  const accs=accounts.filter(isLive);
  return `<div class="head"><div><h2>Monthly report</h2><p>One-page summary for any month</p></div><span class="sp"></span><div class="filters">${sel('ry',yearOpts(0),y,'Year')}${sel('rm',MON.map((x,i)=>[i+1,x]),m,'Month')}</div></div>`
  +`<div class="card" style="background:var(--hero);color:var(--hero-ink)"><div style="font-size:12px;letter-spacing:.08em;text-transform:uppercase;color:var(--hero-muted);font-weight:700">${MON[m-1]} ${y}</div><div style="font-size:34px;font-weight:800;letter-spacing:-.02em" class="num">${usd(a.pay-a.cost)} <span style="font-size:14px;color:var(--hero-muted);font-weight:600">net for the month</span></div>${g?`<div class="prog" style="margin-top:12px;background:rgba(255,255,255,.12)"><i style="width:${Math.min(100,a.pay/g*100)}%"></i></div><div style="font-size:12px;color:var(--hero-muted);margin-top:6px" class="num">${Math.round(a.pay/g*100)}% of the ${usd(g,0)} monthly target</div>`:''}</div>`
  +`<div class="grid">${cmp('Payouts',a.pay,b.pay)}${cmp('Challenge cost',a.cost,b.cost,1)}${cmp('Net',a.pay-a.cost,b.pay-b.cost)}</div>`
  +`<div class="grid two"><div class="card"><h3>Payouts this month</h3>${a.P.length?a.P.map(p=>`<div style="display:flex;justify-content:space-between;padding:6px 0;border-bottom:1px solid var(--line)"><span>${sdate(p.d)} · ${esc(p.firm)}</span><b class="num">${usd(net(p))}</b></div>`).join(''):'<p class="note">No payouts logged.</p>'}</div><div class="card"><h3>Challenges bought</h3>${a.C.length?a.C.map(c=>`<div style="display:flex;justify-content:space-between;gap:8px;padding:6px 0;border-bottom:1px solid var(--line)"><span>${sdate(c.d)} · ${esc(c.firm)} ${usd(num(c.size),0)}</span><span>${pill(c.out)} <b class="num">${usd(num(c.fee))}</b></span></div>`).join(''):'<p class="note">None bought.</p>'}</div></div>`
  +`<div class="card"><h3>Funded accounts now</h3>${accs.length?accs.map(x=>{const c=accCalc(x);return `<div style="display:flex;justify-content:space-between;gap:8px;padding:6px 0;border-bottom:1px solid var(--line);flex-wrap:wrap"><span>${esc(x.id)} · ${esc(x.firm)} ${usd(num(x.size),0)}</span><span class="num">${usd(num(x.bal))} <span class="${c.pl>=0?'pos':'neg'}">(${c.pl.toFixed(2)}%)</span></span></div>`}).join(''):'<p class="note">No active accounts.</p>'}</div>`
};
V['pass-certs']=function(){
  const list=challenges.slice().sort(byDate);
  const head=`<div class="head"><div><h2>Passing certificates</h2><p>Upload the certificate a firm sends for any of your challenges</p></div></div>`;
  if(!list.length)return head+empty('No challenges yet','Add a challenge first, then upload its certificate here.','challenge');
  if(!S.certAcc||!list.some(c=>c._id===S.certAcc)){const ps=list.filter(c=>c.out==='Passed');S.certAcc=(ps.length?ps[ps.length-1]:list[list.length-1])._id}
  const c=list.find(x=>x._id===S.certAcc);
  const items=list.map((x,i)=>({k:x._id,o:i+1,t:'#'+(i+1)+' '+x.firm+' · '+usd(num(x.size),0),s:x.type+(x.model?' '+x.model:'')+(x.p1?' · '+x.p1:'')+' · '+(x.out||'In Progress'),b:hasFile('pass',x._id)})).reverse();
  const ids=[c.p1,c.p2,c.fid].filter(Boolean).join(' → ');
  return head+`${certPick(items,S.certAcc,'ca','Choose a challenge account')}<div class="cert-stage">${fileStage('pass',c._id,esc(c.firm)+' · '+usd(num(c.size),0),esc(c.type)+(c.model?' '+esc(c.model):'')+' · '+esc(c.out||'In Progress')+(ids?' · '+esc(ids):'')+(c.end?' · ended '+fdate(c.end):''))}</div>`
};
V['payout-certs']=function(){return `<div class="head"><div><h2>Payout certificates</h2><p>Upload the certificate each firm sends with a payout</p></div></div>`+payCertBlock()};
V.settings=function(){
  const f=firms(),st=S.imp;
  const counts=o=>['challenges','accounts','payouts','balance','rules','journal'].map(k=>[k,(o[k]||[]).length]).filter(x=>x[1]);
  return `<div class="head"><div><h2>Settings</h2><p>${esc(USER?USER.email||'':'')}</p></div></div>`
  +`<div class="card"><h3>Firms</h3><div class="chips">${f.map(x=>`<span class="chipx">${esc(x)}<button data-rmfirm="${esc(x)}" type="button" aria-label="Remove ${esc(x)}">×</button></span>`).join('')||'<span class="note">No firms yet. Add one below, or just pick “Add new firm” in any form.</span>'}</div><div class="row" style="justify-content:flex-start;margin-top:12px"><input class="field" id="newfirm" placeholder="New firm name" aria-label="New firm name"><button class="iconbtn" id="addfirm" type="button">Add firm</button></div><p class="note">Removing a firm only removes it from the list. Existing records keep their firm name.</p></div>`
  +`<div class="card"><h3>Import my data</h3><p style="margin:0 0 10px">Choose the <b>my-data.json</b> file that came with the app. It brings in your challenges, funded accounts, firm rules, balance log and goals from the Excel tracker.</p><input id="impfile" type="file" accept=".json,application/json">`
  +(st?`<div style="margin-top:12px"><b>Ready to import:</b> ${counts(st).map(x=>x[1]+' '+x[0]).join(', ')||'nothing found in this file'}.${(challenges.length||accounts.length)?'<br><span class="neg">You already have data. Importing adds these on top, so you may see duplicates.</span>':''}<div class="row" style="justify-content:flex-start;margin-top:10px"><button class="primary" id="doimp" type="button">Import now</button><button class="iconbtn" id="cancelimp" type="button">Cancel</button></div></div>`:'')+`</div>`
  +`<div class="card"><h3>Backup</h3><p style="margin:0 0 10px">Download everything as one file. Keep a copy somewhere safe now and then.</p><button class="iconbtn" id="backup" type="button">Download backup (JSON)</button></div>`
  +`<div class="card"><h3>Account</h3><button class="iconbtn" id="signout" type="button">Sign out</button></div>`
};

/* ---------------- playbook ---------------- */
const DEMO={
 g:['A level only counts if it sits on the Daily or higher, or is an H4 level inside a Daily zone.','Take the wick for lines and the body-to-wick for zones. Never mix them.','Two or more different level types stacked at the same price (confluence) upgrades it to A grade.','A level touched twice is weak. The third touch is usually the break.','Price closing a 1H candle fully through a level, with no reaction, makes it invalid.','No level is traded on red-news days unless price has already reacted to it.'],
 lvl:[
  {_id:'dl0',n:'Previous day high / low',p:'A',tf:'Daily',as:'All assets',mark:['Open the Daily chart and take yesterday\u2019s high and low.','Draw a line at the wick tip, not the body.','Extend it across today\u2019s sessions.'],valid:['Yesterday\u2019s range was a normal size (not a tiny inside day)','Not yet swept today','Price has not closed a 1H candle beyond it'],invalid:['Swept and price closed 2 hourly candles beyond it','A new day starts (mark new ones)'],note:'The most watched liquidity. Reactions are strongest at London open.'},
  {_id:'dl1',n:'Order block',p:'A',tf:'4H / 1H',as:'XAUUSD, EURUSD, US100',mark:['Find a strong displacement move that broke structure.','Mark the last opposite candle before that move.','Draw the zone from the candle\u2019s body to its wick.'],valid:['The move broke structure with a full-body candle','An FVG or imbalance was left behind','Unmitigated: price has not come back to it yet','In discount for demand, in premium for supply','Agrees with the Daily bias'],invalid:['Price closes fully through the block','Already used once (mitigated)','Daily bias has flipped'],note:'Use the 50% of the block as the precise entry level.'},
  {_id:'dl2',n:'Fair value gap (FVG)',p:'B',tf:'4H / 1H / 15M',as:'All assets',mark:['Find three candles where candle 1 and candle 3 do not overlap.','Mark from the high of candle 1 to the low of candle 3 (for a bullish gap).'],valid:['Created by displacement, not a slow drift','Not yet filled','Formed with the trend, not against it'],invalid:['Price closes through the whole gap','Filled past its 50% midpoint and rejected'],note:'Works best when it sits inside a larger Daily zone.'},
  {_id:'dl3',n:'Supply / demand zone (HTF)',p:'A',tf:'Weekly / Daily',as:'XAUUSD, EURUSD, GBPUSD',mark:['Find the base (tight range) before a strong move away.','Mark the whole base from its high to its low.','Note the date it formed.'],valid:['Strong move away from the base (at least 2\u00d7 its size)','Fresh: touched at most once','At least 2R of room to the next level','Clear origin, not in the middle of a range'],invalid:['Touched 3 times','Daily candle closes through the zone'],note:'Weekly zones outrank everything else.'},
  {_id:'dl4',n:'Liquidity (equal highs / lows, Asian range)',p:'B',tf:'1H / 15M',as:'All assets',mark:['Mark two or more highs or lows at nearly the same price.','Or mark the Asian session high and low.'],valid:['At least 2 clean touches','Visible on 1H or higher','Obvious place for stops to sit'],invalid:['Already swept (the liquidity is gone)'],note:'These are targets more often than entries.'},
  {_id:'dl5',n:'Round numbers / weekly and monthly open',p:'C',tf:'Weekly / Monthly',as:'XAUUSD, US100',mark:['Mark every 100 (or 50) points on gold, each 500 on US100.','Mark the weekly and monthly open lines.'],valid:['Lines up with another level type (confluence)'],invalid:['Nothing else sits there (alone it is not a level)'],note:'Only useful as confluence, never on its own.'}],
 notes:[
  {_id:'dn0',asset:'XAUUSD',tags:'London + NY \u00b7 Fast',pts:[{t:'Best moves: London open to NY open. The Asian range is usually the liquidity to be swept.',pin:1},{t:'Average daily range about 250\u2013350 points. Skip entries whose stop is wider than the max risk rule.'},{t:'Reacts strongly to US data: CPI, NFP, FOMC. No new trades 15 min either side.'},{t:'Spread widens at rollover (after NY close). Do not hold through it.'}]},
  {_id:'dn1',asset:'EURUSD',tags:'London \u00b7 Slower',pts:[{t:'Respects 4H order blocks well in London. Quiet in Asia.',pin:1},{t:'Fridays after 1 pm London it stops moving, often mean-reverts.'},{t:'ECB and US data days move it fast. Check the calendar first.'}]},
  {_id:'dn2',asset:'GBPUSD',tags:'London \u00b7 Volatile',pts:[{t:'Sweeps the Asian high or low in the first hour of London, then reverses.',pin:1},{t:'Wider wicks than EURUSD. Size down.'}]},
  {_id:'dn3',asset:'US100',tags:'NY only \u00b7 Gaps',pts:[{t:'Only trade the NY open (first 90 min). Dead in Asia.',pin:1},{t:'Gaps at the open often get filled. Wait for the first 15M candle.'},{t:'Big-tech earnings weeks are unpredictable. Half size.'}]}],
 strats:[
  {_id:'ds0',n:'ICT Silver Bullet (London)',tf:'4H bias, 15M execution',as:'XAUUSD, EURUSD, GBPUSD',m:'London sweep + FVG, Breaker block',steps:['Mark 4H and Daily levels the night before','Identify bias: where is price drawn to?','Wait for the Asian high or low to be swept','Enter on the FVG after displacement','Target the next marked level, minimum 2R'],rules:['Max 2 trades a day','Stop after 2 losses in a row','No trade 15 min around red news'],avoid:'Choppy Asian-style range all morning, Friday afternoon.'},
  {_id:'ds1',n:'Daily level retest',tf:'Daily bias, 1H execution',as:'EURUSD, US100',m:'Order block retest',steps:['Mark Daily supply and demand weekly','Only trade when price reaches a marked level','Confirm with a shift in structure on 1H','Enter at the retest, stop beyond the zone'],rules:['Max 1 trade per level','Half size if the level is older than 2 weeks'],avoid:'Levels already tapped twice.'},
  {_id:'ds2',n:'NY open fade',tf:'5M execution',as:'US100, XAUUSD',m:'NY open reversal',steps:['Let the first 15M candle close','Look for a sweep of the pre-market high or low','Enter on the reversal, stop beyond the sweep'],rules:['Half risk until the win rate recovers'],avoid:'Gap days above 1%, earnings weeks.'}],
 models:[
  {_id:'dm0',n:'London sweep + FVG',tf:'15M entry / 4H bias',as:'XAUUSD, GBPUSD, EURUSD',st:{tr:38,w:.58,r:1.7,pl:1240},ck:['4H bias is clear (bullish or bearish)','Asian high or low swept','Displacement candle after the sweep','FVG left behind, not yet filled','Stop beyond the sweep, risk inside max risk per trade','In London session window']},
  {_id:'dm1',n:'Order block retest',tf:'1H entry / Daily bias',as:'EURUSD, US100',st:{tr:21,w:.48,r:2.1,pl:610},ck:['Daily level marked and price is at it','OB has an imbalance after it','Retest on lower timeframe shows a shift in structure','Stop under the OB','At least 2R to the next level']},
  {_id:'dm2',n:'NY open reversal',tf:'5M entry',as:'US100, XAUUSD',st:{tr:14,w:.36,r:1.4,pl:-220},ck:['Wait for the first 15M candle to close','Price at a marked level','News checked','Risk halved on gap days']},
  {_id:'dm3',n:'Breaker block',tf:'15M entry / 1H bias',as:'XAUUSD',st:{tr:9,w:.67,r:1.9,pl:540},ck:['1H structure broken','Old OB now acts as breaker','Entry at breaker, stop beyond it']}]
};
const PB={live:{sub:'overview',open:null,lo:null,lt:null,lchk:{},tick:{},pt:{}},demo:{sub:'overview',open:'ds0',lo:'dl0',lt:'dl1',lchk:{dl1:[true,true,true,true,false]},tick:{dm0:[true,true,true,false,false,true]},pt:{'dl0|mark|0':1}}};
const csv=s=>String(s||'').split(',').map(x=>x.trim()).filter(Boolean);
const arr=a=>Array.isArray(a)?a:[];
function pbSrc(demo){
  if(demo)return {lvl:DEMO.lvl,notes:DEMO.notes,strats:DEMO.strats,models:DEMO.models,g:DEMO.g};
  const by=(a,b)=>(a.at||0)-(b.at||0)||String(a.n||a.asset||'').localeCompare(String(b.n||b.asset||''));
  return {lvl:lvltypes.slice().sort(by),notes:assetnotes.slice().sort(by),strats:strategies.slice().sort(by),models:emodels.slice().sort(by),g:arr(SET.gRules)};
}
function emStats(m,demo){
  if(demo)return m.st;
  const ts=journal.filter(t=>t.model===m.n);if(!ts.length)return {tr:0,w:0,r:0,pl:0};
  const c=ts.map(jcalc);return {tr:ts.length,w:c.filter(x=>x.pnl>0).length/ts.length,r:sum(c,x=>x.r)/ts.length,pl:sum(c,x=>x.pnl)}
}
const pbA=(mode,a,v)=>`data-pb="${mode}" data-pba="${a}"${v!=null?` data-pbv="${esc(v)}"`:''}`;
const pbAdd=(mode,kind)=>mode==='demo'?'data-demo="1"':`data-add="${kind}"`;
const pbEdit=(mode,kind,id)=>mode==='demo'?`<button class="edit" data-demo="1" type="button" aria-label="Edit">✎</button>`:editBtn(kind,id);
const gradePill=p=>`<span class="pill ${(p==='A+'||p==='A')?'p-good':p==='B'?'p-info':'p-warn'}">${esc(p||'B')} grade</span>`;
const DEMOSRC={};
function demoSvg(kind){let x=20,p=[];const cs=[[92,70],[88,74],[76,96],[60,84],[50,66],[58,42],[40,24],[28,38],[22,30],[18,50]];cs.forEach(([o,cl])=>{const up=cl<o,col=up?'#1f9d63':'#d64545';p.push(`<rect x="${x}" y="${Math.min(o,cl)}" width="14" height="${Math.abs(o-cl)||2}" fill="${col}"/><line x1="${x+7}" x2="${x+7}" y1="${Math.min(o,cl)-8}" y2="${Math.max(o,cl)+8}" stroke="${col}"/>`);x+=26});
 const z=kind==='ob'?'<rect x="70" y="64" width="210" height="22" fill="#3b5bfd" opacity=".18"/><text x="76" y="79" font-size="11" fill="#3b5bfd" font-family="sans-serif">Order block</text>':'<rect x="120" y="30" width="160" height="18" fill="#f5a524" opacity=".25"/><text x="126" y="43" font-size="11" fill="#b36b00" font-family="sans-serif">Asian high swept</text>';
 return 'data:image/svg+xml;utf8,'+encodeURIComponent(`<svg xmlns="http://www.w3.org/2000/svg" width="300" height="130" viewBox="0 0 300 130"><rect width="300" height="130" fill="#fff"/>${z}${p.join('')}<text x="8" y="122" font-size="9" fill="#999" font-family="sans-serif">Example chart</text></svg>`)}
const DEMOIMG={'dl0|mark|0':[{src:demoSvg('ob'),cap:'Displacement that broke the swing high'}],'dl1|valid|2':[{src:demoSvg('ob'),cap:'Unmitigated: first touch only'},{src:demoSvg('sw'),cap:'Already mitigated, skip this one'}],'ds0|steps|1':[{src:demoSvg('sw'),cap:'Asian high swept in London'}]};
const ptFiles=(mode,ref)=>mode==='demo'?(DEMOIMG[ref]||[]).map((x,i)=>{const id='dm_'+ref+'_'+i;DEMOSRC[id]=x.src;return {_id:id,src:x.src,cap:x.cap,mime:'image/svg+xml'}}):files.filter(f=>f.kind==='pt'&&f.ref===ref).sort((a,b)=>(a.at||0)-(b.at||0));
function ptClip(mode,ref){const n=ptFiles(mode,ref).length,o=PB[mode].pt[ref];return `<button class="clip ${n?'has':'faint'} ${o?'on':''}" ${pbA(mode,'pt',ref)} type="button" title="${n?n+' image'+(n>1?'s':''):'Add an image to this point'}" aria-label="Images for this point">📎${n?' '+n:''}</button>`}
function ptTray(mode,ref){
  if(!PB[mode].pt[ref])return '';
  const fl=ptFiles(mode,ref),live=mode==='live';
  const th=fl.map(f=>{const src=f.src||BLOB[f._id];
    const img=!src?'<div class="ph">Loading…</div>':f.mime==='application/pdf'?`<button class="iconbtn" data-fopen="${f._id}" type="button">📄 ${esc(f.name)}</button>`:`<img src="${src}" ${live?`data-fopen="${f._id}"`:`data-demoview="${f._id}"`} title="Click for full size" alt="${esc(f.cap||f.name||'Image')}">`;
    return `<div class="ptf"><div class="thumb">${img}${live?`<button class="x" data-fdel="${f._id}" type="button" aria-label="Delete image">✕</button>`:''}</div>${live?`<input class="field cap" data-fcap="${f._id}" value="${esc(f.cap||'')}" placeholder="Short note (optional)" maxlength="140" aria-label="Caption">`:`<div class="capt">${esc(f.cap||'')}</div>`}</div>`}).join('');
  return `<div class="tray"><div class="strip">${th}${fl.length<3?(live?`<label class="iconbtn upl sm">＋ Add image<input type="file" accept="image/*,application/pdf" multiple hidden data-up="pt:${esc(ref)}"></label>`:`<button class="iconbtn upl sm" data-demo="1" type="button">＋ Add image</button>`):''}</div>${fl.length?'':'<div class="note">No images on this point yet. Up to 3.</div>'}</div>`
}
function pbLoadBlobs(){
  Object.keys(PB.live.pt).filter(r=>PB.live.pt[r]).forEach(ref=>files.filter(f=>f.kind==='pt'&&f.ref===ref&&f.mime!=='application/pdf'&&!BLOB[f._id]&&!BLOBREQ[f._id]).forEach(f=>{
    BLOBREQ[f._id]=1;getDoc(docRef('blobs',f._id)).then(x=>{const d=x.data();if(d&&d.data){BLOB[f._id]=d.data;delete BLOBREQ[f._id];render()}else delete BLOBREQ[f._id]}).catch(()=>{delete BLOBREQ[f._id]})}))
}
const bullets=(l,cls,m,id,g)=>{const tag=cls==='n'?'ol':'ul';return arr(l).length?`<${tag} class="pts ${cls||''}">${arr(l).map((x,i)=>{const ref=id?id+'|'+g+'|'+i:'';return `<li>${esc(x)}${ref?' '+ptClip(m,ref)+ptTray(m,ref):''}</li>`}).join('')}</${tag}>`:'<p class="note" style="margin:0">Nothing added yet.</p>'};
function fileStrip(kind,ref){
  const fl=files.filter(f=>f.kind===kind&&f.ref===ref).sort((a,b)=>(a.at||0)-(b.at||0));
  return `<div class="strip">${fl.map(f=>`<div class="thumb">${f.mime==='application/pdf'?`<button class="iconbtn" data-fopen="${f._id}" type="button">📄 ${esc(f.name)}</button>`:`<img src="${f.data}" data-fopen="${f._id}" title="Click to open full size" alt="${esc(f.name)}">`}<button class="x" data-fdel="${f._id}" type="button" aria-label="Delete">✕</button></div>`).join('')}<label class="iconbtn upl sm">＋ Screenshot<input type="file" accept="image/*,application/pdf" multiple hidden data-up="${kind}:${ref}"></label></div><div class="note">Up to ${FILE_CAPS[kind]||5} files. Images are shrunk to fit, PDFs must be under 650 KB.</div>`
}
function pbHead(mode,s){
  const P=PB[mode],demo=mode==='demo';
  const subs=[['overview','Overview'],['levels','Levels & zones',s.lvl.length],['notes','Asset notes',s.notes.length],['strats','Strategies',s.strats.length],['models','Entry models',s.models.length]];
  return `<div class="head"><div><h2>${demo?'Playbook demo':'Playbook'}</h2><p>${demo?'The same layout filled with example data. Nothing here is saved.':'Your levels, asset rules, strategies and entry models in one place'}</p></div><span class="sp"></span><div class="seg" role="group" aria-label="Playbook view">${subs.map(([k,l,n])=>`<button type="button" ${pbA(mode,'sub',k)} aria-pressed="${P.sub===k}">${l}${n!=null?`<i class="bd">${n}</i>`:''}</button>`).join('')}</div></div>${demo?'<div class="banner" style="margin-top:12px;background:var(--info-bg);color:var(--accent)">Example data, so you can see how it works. Your own entries go in the <b>Playbook</b> tab.</div>':''}`
}
function pbGlobalRules(mode,s,limit){
  const demo=mode==='demo',g=limit?s.g.slice(0,limit):s.g;
  return `<div class="card"><div class="row" style="align-items:center"><h3 style="margin:0">Rules for every level</h3><span class="sp"></span>${limit?`<button class="iconbtn" ${pbA(mode,'sub','levels')} type="button">Open Levels &amp; zones</button>`:`<button class="iconbtn" ${demo?'data-demo="1"':pbA(mode,'gradd')} type="button">+ Add rule</button>`}</div>${g.length?`<ul class="pts" style="margin-top:10px">${g.map((r,i)=>`<li>${esc(r)}${limit?'':' '+ptClip(mode,'g|g|'+i)}${!demo&&!limit?` <button class="x inl" ${pbA(mode,'grdel',i)} type="button" aria-label="Remove rule">✕</button>`:''}${limit?'':ptTray(mode,'g|g|'+i)}</li>`).join('')}</ul>`:'<p class="note" style="margin:10px 0 0">The important points that apply to every level, for example "a level touched twice is weak". Add your first one.</p>'}</div>`
}
function pbOverview(mode,s){
  const demo=mode==='demo';
  const withT=s.models.map(m=>({m,st:emStats(m,demo)})).filter(x=>x.st.tr>0);
  const best=withT.slice().sort((a,b)=>b.st.r-a.st.r)[0];
  const rows=s.models.map(m=>{const x=emStats(m,demo);return `<tr><td>${esc(m.n)}</td><td class="r num">${x.tr}</td><td class="r num">${x.tr?Math.round(x.w*100)+'%':'–'}</td><td class="r num">${x.tr?x.r.toFixed(1)+'R':'–'}</td><td class="r num ${x.pl>=0?'pos':'neg'}">${x.tr?(x.pl>=0?'+':'-')+usd(Math.abs(x.pl)):'–'}</td></tr>`}).join('');
  return `<div class="grid">${stat('Level types',s.lvl.length,s.lvl.filter(x=>x.p==='A+'||x.p==='A').length+' are A or A+ grade','var(--accent)')}${stat('Assets',s.notes.length,'each with its own notes','var(--warn)')}${stat('Strategies',s.strats.length,'linked to entry models','var(--good)')}${stat('Best entry model',best?esc(best.m.n):'–',best?Math.round(best.st.w*100)+'% win · '+best.st.r.toFixed(1)+'R average · from your Journal':'Shows once you log trades in Journal with that model','var(--good)')}</div>
  <div class="grid two" style="margin-top:12px">${pbGlobalRules(mode,s,4)}<div class="card"><h3>Entry models, from your Journal</h3><p class="note" style="margin:0 0 8px">Win rate and R are worked out from trades you log in Journal, so there is nothing to type twice. The model name must match.</p>${s.models.length?`<div class="tablewrap"><table style="min-width:0"><thead><tr><th>Model</th><th class="r">Trades</th><th class="r">Win</th><th class="r">Avg R</th><th class="r">P/L</th></tr></thead><tbody>${rows}</tbody></table></div>`:`<p class="note" style="margin:0">No entry models yet. Add one in the Entry models tab.</p>`}</div></div>`
}
function pbLevels(mode,s){
  const demo=mode==='demo',P=PB[mode];
  const sel=s.lvl.find(x=>x._id===P.lt)||s.lvl[0];
  let check='';
  if(sel){
    const t=P.lchk[sel._id]||[],v=arr(sel.valid),ok=v.length&&v.every((_,i)=>t[i]),miss=v.filter((_,i)=>!t[i]);
    check=`<div class="card"><h3>Validity check</h3><p class="note" style="margin:0 0 10px">Pick the level you have marked, tick what is true. Every rule must be true to count.</p><select class="field" data-pb="${mode}" data-pbsel="lt" style="width:100%;margin-bottom:10px" aria-label="Level type">${s.lvl.map(x=>`<option value="${x._id}" ${x._id===sel._id?'selected':''}>${esc(x.n)}</option>`).join('')}</select>${v.length?v.map((c,i)=>`<label class="ck"><input type="checkbox" data-pb="${mode}" data-pblc="${i}" ${t[i]?'checked':''}> <span>${esc(c)}</span></label>`).join(''):'<p class="note">Add "valid when" rules to this level type to use the check.</p>'}${v.length?`<div class="verdict ${ok?'yes':'no'}">${ok?'✓ Valid level. Trade it as '+esc(sel.p||'B')+' grade.':'✗ Not valid yet. Missing: '+miss.map(x=>'“'+esc(x)+'”').join(', ')}</div>`:''}</div>`;
  }
  const cards=s.lvl.map(x=>{const open=P.lo===x._id;return `<div class="card" style="margin-bottom:12px"><div class="row" style="align-items:center"><div><h3 style="margin:0">${esc(x.n)}</h3><div class="note">${esc(x.tf||'')}${x.as?' · '+esc(x.as):''}</div></div><span class="sp"></span>${gradePill(x.p)}<button class="iconbtn" ${pbA(mode,'lopen',x._id)} type="button">${open?'Hide':'Show'} rules</button>${pbEdit(mode,'lvl',x._id)}</div>${open?`<div class="grid two" style="margin-top:12px"><div><h4>How to mark it</h4>${bullets(x.mark,'n',mode,x._id,'mark')}</div><div><h4>Valid when (all true)</h4>${bullets(x.valid,'ok',mode,x._id,'valid')}<h4>Invalid when</h4>${bullets(x.invalid,'bad',mode,x._id,'invalid')}</div></div>${x.note?`<div class="note" style="margin-top:10px">💡 ${esc(x.note)}</div>`:''}<h4>Example screenshots</h4>${demo?'<div class="note">📎 In your own Playbook you attach a good example and a bad one here (up to 5).</div>':fileStrip('lvl',x._id)}`:''}</div>`}).join('');
  return `${pbGlobalRules(mode,s)}<div class="row" style="margin:12px 0;align-items:center"><span class="note">One card for each type of level or zone you use. Open one to see how to mark it and when it is valid.</span><span class="sp"></span><button class="primary" ${pbAdd(mode,'lvl')} type="button">+ Add level type</button></div>${s.lvl.length?`<div class="lvgrid">${check}<div>${cards}</div></div>`:`<div class="card empty"><b>No level types yet</b>Add each kind of level or zone you trade (order block, previous day high, supply zone…) with how to mark it and when it is valid.<div style="margin-top:12px"><button class="primary" ${pbAdd(mode,'lvl')} type="button">+ Add level type</button></div></div>`}`
}
function pbNotes(mode,s){
  const demo=mode==='demo';
  if(!s.notes.length)return `<div class="card empty"><b>No assets yet</b>Add each asset you trade, then keep its key points: best sessions, typical range, news rules, what to avoid.<div style="margin-top:12px"><button class="primary" ${pbAdd(mode,'anote')} type="button">+ Add asset</button></div></div>`;
  return `<div class="row" style="margin:12px 0"><span class="sp"></span><button class="primary" ${pbAdd(mode,'anote')} type="button">+ Add asset</button></div><div class="grid two">${s.notes.map((n,ni)=>{const pts=arr(n.pts).map((p,i)=>({p,i})).sort((a,b)=>(b.p.pin?1:0)-(a.p.pin?1:0));return `<div class="card"><div class="row" style="align-items:center;margin-bottom:8px"><span class="lg" style="background:hsl(${(ni*70+30)%360} 60% 42%)">${esc((n.asset||'?')[0]).toUpperCase()}</span><div style="margin-left:10px"><h3 style="margin:0">${esc(n.asset)}</h3><div class="note">${esc(n.tags||'')}</div></div><span class="sp"></span>${pbEdit(mode,'anote',n._id)}</div>${pts.length?`<ul class="pts">${pts.map(({p,i})=>`<li>${p.pin?'<span class="pill p-warn">Pinned</span> ':''}${esc(p.t)} ${ptClip(mode,n._id+'|p|'+i)}${demo?'':` <button class="x inl" ${pbA(mode,'ptpin',n._id+':'+i)} type="button" title="${p.pin?'Unpin':'Pin'}" aria-label="Pin">${p.pin?'📌':'📍'}</button><button class="x inl" ${pbA(mode,'ptdel',n._id+':'+i)} type="button" aria-label="Remove point">✕</button>`}${ptTray(mode,n._id+'|p|'+i)}</li>`).join('')}</ul>`:'<p class="note" style="margin:0">No points yet.</p>'}<div class="row" style="margin-top:10px"><input class="field" data-np="${n._id}" placeholder="Add a point about ${esc(n.asset)}…" style="flex:1"><button class="iconbtn" ${demo?'data-demo="1"':pbA(mode,'addp',n._id)} type="button">Add</button></div></div>`}).join('')}</div>`
}
function pbStrats(mode,s){
  const P=PB[mode];
  if(!s.strats.length)return `<div class="card empty"><b>No strategies yet</b>Write each strategy once: its steps, rules, and what to avoid.<div style="margin-top:12px"><button class="primary" ${pbAdd(mode,'strat')} type="button">+ Add strategy</button></div></div>`;
  return `<div class="row" style="margin:12px 0"><span class="sp"></span><button class="primary" ${pbAdd(mode,'strat')} type="button">+ Add strategy</button></div>`+s.strats.map(x=>{const open=P.open===x._id;return `<div class="card" style="margin-bottom:12px"><div class="row" style="align-items:center"><div><h3 style="margin:0">${esc(x.n)}</h3><div class="note">${esc(x.tf||'')}${x.as?' · '+esc(x.as):''}</div></div><span class="sp"></span><div class="chips">${csv(x.m).map(m=>`<span class="pill p-info">${esc(m)}</span>`).join('')}</div><button class="iconbtn" ${pbA(mode,'open',x._id)} type="button">${open?'Hide':'Show'} details</button>${pbEdit(mode,'strat',x._id)}</div>${open?`<div class="grid two" style="margin-top:12px"><div><h4>Steps</h4>${bullets(x.steps,'n',mode,x._id,'steps')}</div><div><h4>Rules</h4>${bullets(x.rules,'',mode,x._id,'rules')}${x.avoid?`<h4>Avoid</h4><p style="margin:0">${esc(x.avoid)}</p>`:''}</div></div>`:''}</div>`}).join('')
}
function pbModels(mode,s){
  const demo=mode==='demo',P=PB[mode];
  if(!s.models.length)return `<div class="card empty"><b>No entry models yet</b>Add each entry model with its pre-trade checklist. Use the same name in Journal and its win rate and R appear here.<div style="margin-top:12px"><button class="primary" ${pbAdd(mode,'emodel')} type="button">+ Add entry model</button></div></div>`;
  return `<div class="row" style="margin:12px 0"><span class="note" style="align-self:center">Tick the checklist before you enter a trade. It resets when you leave the page.</span><span class="sp"></span><button class="primary" ${pbAdd(mode,'emodel')} type="button">+ Add entry model</button></div><div class="grid two">${s.models.map(m=>{const ck=arr(m.ck),t=P.tick[m._id]||[],done=ck.filter((_,i)=>t[i]).length,ok=ck.length&&done===ck.length,x=emStats(m,demo);return `<div class="card"><div class="row" style="align-items:center"><div><h3 style="margin:0">${esc(m.n)}</h3><div class="note">${esc(m.tf||'')}${m.as?' · '+esc(m.as):''}</div></div><span class="sp"></span>${ck.length?`<span class="pill ${ok?'p-good':'p-warn'}">${ok?'Ready to enter':done+' of '+ck.length}</span>`:''}${pbEdit(mode,'emodel',m._id)}</div>${ck.length?`<div class="prog ${ok?'g':''}" style="margin:10px 0"><i style="width:${done/ck.length*100}%"></i></div>`:'<p class="note">Add a checklist to this model.</p>'}${ck.map((c,i)=>`<div class="ckrow"><label class="ck"><input type="checkbox" data-pb="${mode}" data-pbck="${m._id}:${i}" ${t[i]?'checked':''}> <span>${esc(c)}</span></label>${ptClip(mode,m._id+'|ck|'+i)}</div>${ptTray(mode,m._id+'|ck|'+i)}`).join('')}<div class="mstats"><div><span>Trades</span><b>${x.tr}</b></div><div><span>Win rate</span><b>${x.tr?Math.round(x.w*100)+'%':'–'}</b></div><div><span>Avg R</span><b>${x.tr?x.r.toFixed(1)+'R':'–'}</b></div><div><span>P/L</span><b class="${x.pl>=0?'pos':'neg'}">${x.tr?(x.pl>=0?'+':'-')+usd(Math.abs(x.pl)):'–'}</b></div></div><h4>Example screenshots</h4>${demo?'<div class="note">📎 In your own Playbook you attach example screenshots here (up to 5).</div>':fileStrip('em',m._id)}</div>`}).join('')}</div>`
}
function pbView(mode){
  const s=pbSrc(mode==='demo'),P=PB[mode];
  const body={overview:pbOverview,levels:pbLevels,notes:pbNotes,strats:pbStrats,models:pbModels}[P.sub](mode,s);
  return pbHead(mode,s)+`<div style="margin-top:12px">${body}</div>`
}
V.playbook=()=>{const h=pbView('live');setTimeout(pbLoadBlobs,0);return h};
V['playbook-demo']=()=>pbView('demo');
function pbAct(mode,a,v,el){
  const P=PB[mode],live=mode==='live';
  if(a==='sub'){P.sub=v;render();return}
  if(a==='pt'){P.pt[v]=!P.pt[v];render();return}
  if(a==='open'){P.open=P.open===v?null:v;render();return}
  if(a==='lopen'){P.lo=P.lo===v?null:v;if(P.lo)P.lt=v;render();return}
  if(!live)return;
  if(a==='gradd'){openModal({title:'Add a rule for every level',fields:[F('t','Rule','text',0,{r:1})],vals:{},onSave:o=>{saveSet({gRules:[...arr(SET.gRules),o.t]});toast('Added')}});return}
  if(a==='grdel'){const g=arr(SET.gRules).slice();g.splice(+v,1);saveSet({gRules:g});ptShift('g','g',+v);return}
  const [id,i]=String(v||'').split(':');
  if(a==='addp'){const inp=document.querySelector(`[data-np="${id}"]`),n=assetnotes.find(x=>x._id===v);if(!n||!inp||!inp.value.trim())return;upd('assetnotes',v,{pts:[...arr(n.pts),{t:inp.value.trim(),pin:0}]});return}
  const n=assetnotes.find(x=>x._id===id);if(!n)return;
  const pts=arr(n.pts).map(p=>Object.assign({},p));
  if(a==='ptdel'){pts.splice(+i,1);upd('assetnotes',id,{pts});ptShift(id,'p',+i)}
  else if(a==='ptpin'){pts[+i].pin=pts[+i].pin?0:1;upd('assetnotes',id,{pts})}
}
function pbChange(el){
  if(el.dataset.fcap!==undefined){upd('files',el.dataset.fcap,{cap:el.value.trim()});return}
  const mode=el.dataset.pb,P=PB[mode];
  if(el.dataset.pbck!==undefined){const [id,i]=el.dataset.pbck.split(':');const t=(P.tick[id]||(P.tick[id]=[])).slice();t[+i]=el.checked;P.tick[id]=t;render()}
  else if(el.dataset.pblc!==undefined){const s=pbSrc(mode==='demo'),sel=s.lvl.find(x=>x._id===P.lt)||s.lvl[0];if(!sel)return;const t=(P.lchk[sel._id]||[]).slice();t[+el.dataset.pblc]=el.checked;P.lchk[sel._id]=t;render()}
  else if(el.dataset.pbsel==='lt'){P.lt=el.value;P.lo=el.value;render()}
}

/* ---------------- forms ---------------- */
const lastOf=(arr,k)=>{const a=arr.slice().sort(byDate);return a.length?a[a.length-1][k]:undefined};
const F=(k,l,t,o,x)=>Object.assign({k,l,t,o},x||{});
const KINDS={
  challenge:{col:'challenges',name:'challenge',f:[F('d','Purchase date','date',0,{r:1}),F('firm','Firm','firm',0,{r:1}),F('p1','Phase 1 account ID','text'),F('p2','Phase 2 account ID','text'),F('fid','Funded account ID','text'),F('size','Size ($)','select',SIZES,{n:1}),F('type','Type','select',TYPES),F('model','Model','select',['',...MODELS]),F('phase','Phase reached','select',PHASES),F('out','Outcome','select',OUTS),F('fee','Fee ($)','number'),F('ref','Fee refunded ($)','number'),F('end','End date','date'),F('reason','Breach reason','select',['',...REASONS]),F('note','Notes','text')],
    defaults:()=>({d:today(),firm:lastOf(challenges,'firm'),size:lastOf(challenges,'size')||6000,type:lastOf(challenges,'type')||'2 Step',model:lastOf(challenges,'model')||'Standard',phase:'Phase 1',out:'In Progress',fee:lastOf(challenges,'fee')||0,ref:0})},
  account:{col:'accounts',name:'funded account',f:[F('id','Account ID','text',0,{r:1}),F('firm','Firm','firm',0,{r:1}),F('size','Size ($)','select',SIZES,{n:1}),F('type','Type','select',TYPES),F('model','Model','select',['',...MODELS]),F('funded','Funded date','date'),F('status','Status','select',STATUSES),F('bal','Current balance ($)','number'),F('note','Notes','text')],
    defaults:()=>({funded:today(),status:'Active',size:6000,type:'2 Step',model:'Standard'}),
    prep:(v,old)=>{if(!v.bal&&!old)v.bal=v.size;v.peak=Math.max(num(old&&old.peak),num(v.bal),num(v.size))}},
  payout:{col:'payouts',name:'payout',f:[F('d','Payout date','date',0,{r:1}),F('firm','Firm','firm',0,{r:1}),F('acc','Account ID','acc'),F('amt','Gross amount ($)','number',0,{r:1}),F('fee','Transfer fee ($)','number'),F('method','Method','select',METHODS),F('rate','USD/INR rate','number'),F('note','Notes','text')],
    defaults:()=>({d:today(),method:lastOf(payouts,'method')||'Rise',rate:lastOf(payouts,'rate')||'',fee:0})},
  balance:{col:'balance',name:'balance',f:[F('d','Date','date',0,{r:1}),F('acc','Account ID','acc',0,{r:1}),F('b','Balance ($)','number',0,{r:1}),F('note','Notes','text')],defaults:()=>({d:today()}),
    after:v=>{const a=accounts.find(x=>x.id===v.acc);if(!a)return;const lastD=balLog.filter(b=>b.acc===v.acc&&b._id!==v._id).map(b=>b.d).sort().pop()||'';if(v.d>=lastD)upd('accounts',a._id,{bal:v.b,peak:Math.max(num(a.peak),num(v.b),num(a.size))})}},
  rule:{col:'rules',name:'firm rule',f:[F('firm','Firm','firm',0,{r:1}),F('type','Type','select',TYPES),F('model','Model','select',['',...MODELS]),F('t1','Phase 1 target %','number'),F('t2','Phase 2 target %','number'),F('daily','Daily DD %','number'),F('max','Max DD %','number',0,{r:1}),F('dd','DD type','select',['Static','Trailing']),F('split','Profit split %','number'),F('first','First payout after (days)','number'),F('cycle','Payout cycle (days)','number'),F('mind','Min trading days','number'),F('risk','Max risk per trade % (of starting balance)','number')],defaults:()=>({type:'2 Step',model:'Standard',dd:'Static',split:80,first:21,cycle:14})},
  journal:{col:'journal',name:'trade',f:[F('d','Date','date',0,{r:1}),F('pair','Pair','select',PAIRS),F('dir','Side','select',['Buy','Sell']),F('model','Entry model','select',EMODELS),F('session','Session','select',SESSIONS),F('entry','Entry price','number',0,{r:1}),F('sl','Stop loss','number',0,{r:1}),F('exit','Exit price','number',0,{r:1}),F('lots','Lots','number',0,{r:1}),F('acc','Account ID','acc'),F('note','Notes','text')],
    defaults:()=>({d:today(),pair:lastOf(journal,'pair')||'XAUUSD',dir:'Buy',model:lastOf(journal,'model')||'FVG mitigation',session:lastOf(journal,'session')||'London',acc:lastOf(journal,'acc')||''})}
  ,lvl:{col:'lvltypes',name:'level type',f:[F('n','Name','text',0,{r:1}),F('p','Grade','select',['A+','A','B','C']),F('tf','Timeframe','text'),F('as','Assets (comma separated)','text'),F('mark','How to mark it (one step per line)','area',0,{list:1}),F('valid','Valid when, all must be true (one per line)','area',0,{list:1}),F('invalid','Invalid when (one per line)','area',0,{list:1}),F('note','Tip or note','text')],defaults:()=>({p:'A'}),prep:(v,old)=>{if(!old)v.at=Date.now()}},
  anote:{col:'assetnotes',name:'asset',f:[F('asset','Asset','text',0,{r:1}),F('tags','Tags (for example London · Fast)','text')],defaults:()=>({}),prep:(v,old)=>{if(!old){v.at=Date.now();v.pts=[]}}},
  strat:{col:'strategies',name:'strategy',f:[F('n','Name','text',0,{r:1}),F('tf','Timeframes','text'),F('as','Assets (comma separated)','text'),F('m','Entry models used (comma separated)','text'),F('steps','Steps (one per line)','area',0,{list:1}),F('rules','Rules (one per line)','area',0,{list:1}),F('avoid','Avoid when','text')],defaults:()=>({}),prep:(v,old)=>{if(!old)v.at=Date.now()}},
  emodel:{col:'emodels',name:'entry model',f:[F('n','Name (use the same name in Journal)','text',0,{r:1}),F('tf','Timeframes','text'),F('as','Assets (comma separated)','text'),F('ck','Pre-trade checklist (one item per line)','area',0,{list:1})],defaults:()=>({}),prep:(v,old)=>{if(!old)v.at=Date.now()}}
};
function openModal(o){
  const ov=document.createElement('div');ov.className='ov';
  const v=o.vals||{};
  const fields=o.fields.map(f=>{const id='mf_'+f.k,val=v[f.k]==null?'':v[f.k],lab=`<label for="${id}" class="${f.r?'req':''}">${f.l}`;
    if(f.t==='select'){const opts=f.o.slice();if(val!==''&&opts.map(String).indexOf(String(val))<0)opts.push(val);return `${lab}<select id="${id}">${opts.map(x=>`<option value="${esc(x)}"${String(x)===String(val)?' selected':''}>${esc(x===''?'—':x)}</option>`).join('')}</select></label>`}
    if(f.t==='firm'){const fl=firms();const isNew=val!==''&&fl.indexOf(val)<0&&false;return `${lab}<select id="${id}">${fl.map(x=>`<option value="${esc(x)}"${x===val?' selected':''}>${esc(x)}</option>`).join('')}${val===''&&!fl.length?'':''}<option value="__new">＋ Add new firm…</option></select></label><input class="field" id="${id}_new" placeholder="New firm name" hidden aria-label="New firm name">`}
    if(f.t==='acc')return `${lab}<input id="${id}" list="acclist" value="${esc(val)}" autocomplete="off"></label>`;
    if(f.t==='area')return `${lab}<textarea id="${id}" rows="4">${esc(Array.isArray(val)?val.join('\n'):val)}</textarea></label>`;
    return `${lab}<input id="${id}" type="${f.t}" ${f.t==='number'?'step="any"':''} value="${esc(val)}"></label>`}).join('');
  ov.innerHTML=`<form class="modal" novalidate><h2>${o.title}</h2>${o.note?`<p class="note" style="margin:0">${o.note}</p>`:''}${fields}<datalist id="acclist">${accounts.map(a=>`<option value="${esc(a.id)}">`).join('')}</datalist><div class="err" id="mferr"></div><div class="row">${o.onDelete?'<button class="danger" type="button" data-del="1">Delete</button><span class="sp"></span>':''}<button class="iconbtn" type="button" data-x="1">Cancel</button><button class="primary" type="submit">Save</button></div></form>`;
  document.body.appendChild(ov);
  const close=()=>ov.remove();
  o.fields.forEach(f=>{if(f.t==='firm'){const s=$('#mf_'+f.k,ov),n=$('#mf_'+f.k+'_new',ov);const sync=()=>{n.hidden=s.value!=='__new'};s.onchange=sync;if(!s.value||s.value==='__new'||!firms().length){if(!firms().length){s.value='__new'}}sync();if(v[f.k]&&firms().indexOf(v[f.k])<0){const op=document.createElement('option');op.value=op.textContent=v[f.k];s.insertBefore(op,s.firstChild);s.value=v[f.k]}}});
  $('[data-x]',ov).onclick=close;ov.onclick=e=>{if(e.target===ov)close()};
  const dl=$('[data-del]',ov);
  if(dl)dl.onclick=()=>{if(dl.dataset.sure){close();o.onDelete()}else{dl.dataset.sure='1';dl.textContent='Tap again to delete'}};
  $('form',ov).onsubmit=e=>{e.preventDefault();const out={};let bad='';
    o.fields.forEach(f=>{const el=$('#mf_'+f.k,ov);let x=el.value;
      if(f.t==='firm'&&x==='__new'){x=$('#mf_'+f.k+'_new',ov).value.trim()}
      if(f.t==='number'||f.n)x=x===''?'':parseFloat(x);
      if(f.t==='text'||f.t==='acc')x=String(x).trim();
      if(f.t==='area')x=f.list?String(x).split('\n').map(z=>z.trim()).filter(Boolean):String(x).trim();
      if(f.r&&(x===''||x==null||(typeof x==='number'&&isNaN(x))))bad=bad||f.l+' is required';
      out[f.k]=x});
    if(bad){$('#mferr',ov).textContent=bad;return}
    close();o.onSave(out)};
  const first=ov.querySelector('input:not([hidden]),select');if(first&&!o.vals)first.focus();
}
function ensureFirm(name){if(name&&firms().indexOf(name)<0||(SET.firms||[]).indexOf(name)<0){const nf=(SET.firms||[]).slice();if(nf.indexOf(name)<0)nf.push(name);if(name)saveSet({firms:nf})}}
function openKind(kind,id){
  const K=KINDS[kind],old=id?DATAOF(K.col).find(x=>x._id===id):null;
  const fields=kind==='journal'?K.f.map(f=>f.k==='model'?Object.assign({},f,{o:[...new Set([...emodels.map(m=>m.n),...EMODELS])]}):f):K.f;
  openModal({title:(old?'Edit ':'Add ')+K.name,fields,vals:old?Object.assign({},old):K.defaults(),
    onSave:v=>{
      v.firm&&ensureFirm(v.firm);
      numFix(kind,v);
      if(K.prep)K.prep(v,old);
      if(old){({lvl:['mark','valid','invalid'],strat:['steps','rules'],emodel:['ck']}[kind]||[]).forEach(g=>ptRemap(id,g,old[g],v[g]));upd(K.col,id,v);if(K.after)K.after(Object.assign({_id:id},v))}
      else{add(K.col,v);if(K.after)K.after(v)}
      toast(old?'Saved':'Added')},
    onDelete:old?()=>{del(K.col,id);files.filter(f=>f.ref===id||String(f.ref).startsWith(id+'|')).forEach(delFileDoc);toast('Deleted')}:null});
}
const DATAOF=col=>({challenges,accounts,payouts,balance:balLog,rules,journal,lvltypes,assetnotes,strategies,emodels}[col]);
function numFix(kind,v){['fee','ref','amt','b','bal','rate'].forEach(k=>{if(k in v&&v[k]==='')v[k]=(k==='rate'?'':0)});
  ['t1','t2','daily','max','split','first','cycle','mind','risk'].forEach(k=>{if(k in v&&v[k]==='')v[k]=0});}

/* ---------------- challenge flow actions ---------------- */
function createAccountFrom(c,date){
  if(!c.fid||accounts.some(a=>a.id===c.fid))return;
  add('accounts',{id:c.fid,firm:c.firm,size:num(c.size),type:c.type,model:c.model||'',funded:date||today(),status:'Active',bal:num(c.size),peak:num(c.size),note:''});
  toast(ruleFor({firm:c.firm,type:c.type,model:c.model||''})?`${c.fid} added to Funded Accounts, rules filled in`:`${c.fid} added. No rule found for ${c.firm} ${c.type} ${c.model||''}. Add one in Firm Rules`)
}
function doAct(k,id){
  if(k==='accbreach'){const a=accounts.find(x=>x._id===id);if(!a)return;
    openModal({title:'Mark account breached',note:'The row stays for your history. Its cost and payouts stay in your totals.',fields:[F('reason','Breach reason','select',REASONS),F('d','Date breached','date')],vals:{d:today(),reason:'Max DD'},
      onSave:v=>{upd('accounts',id,{status:'Breached',reason:v.reason,ended:v.d});toast(a.id+' marked breached')}});return}
  const c=challenges.find(x=>x._id===id);if(!c)return;
  if(k==='pnext'){const nxt=c.phase==='Phase 1'?'Phase 2':'Phase 3';
    openModal({title:'Passed '+c.phase,note:`Type the login the firm sent for ${nxt}. You can leave it blank and add it later.`,fields:[F('p','Account ID for '+nxt,'text')],vals:{},
      onSave:v=>{const patch={phase:nxt};if(v.p){if(nxt==='Phase 2')patch.p2=v.p;else patch.p3=v.p}upd('challenges',id,patch);toast('Moved to '+nxt)}})}
  else if(k==='pass')openModal({title:'Mark passed',note:'Type the funded login the firm gave you. The account is created with its rules filled in. No ID yet? Leave it blank and add it later.',fields:[F('fid','Funded account ID','text'),F('d','Date passed','date')],vals:{d:today(),fid:c.fid||''},
    onSave:v=>{const patch={out:'Passed',phase:'Funded',end:v.d||today()};if(v.fid)patch.fid=v.fid;upd('challenges',id,patch);if(v.fid)createAccountFrom(Object.assign({},c,patch),v.d);else toast('Marked passed. Add the funded ID when the firm sends it')}});
  else if(k==='addfid')openModal({title:'Add funded ID',fields:[F('fid','Funded account ID','text',0,{r:1}),F('d','Funded date','date')],vals:{d:today(),fid:c.fid||''},
    onSave:v=>{upd('challenges',id,{fid:v.fid});createAccountFrom(Object.assign({},c,{fid:v.fid}),v.d)}});
  else if(k==='breach')openModal({title:'Mark breached',note:'The fee stays in your costs.',fields:[F('reason','Breach reason','select',REASONS),F('d','Date breached','date')],vals:{d:today(),reason:'Max DD'},
    onSave:v=>{upd('challenges',id,{out:'Breached',end:v.d||today(),reason:v.reason});toast('Marked breached')}});
}

/* ---------------- shell ---------------- */
function renderTabs(){$('#tabs').innerHTML=TABS.map(t=>`<button class="tab" role="tab" data-tab="${t[0]}" aria-selected="${S.tab===t[0]}" type="button">${t[1]}${t[2]?'<span class="new">New</span>':''}</button>`).join('')}
function render(){
  if(!USER)return;
  renderTabs();
  const ready=Object.keys(loaded).length>=7||loaded.timeout;
  $('#view').innerHTML=ready?(V[S.tab]||V.dashboard)():'<div class="card empty"><b>Loading your data…</b>Connecting to your ledger.</div>';
  const sel2=$('#tabs [aria-selected=true]');if(sel2&&sel2.scrollIntoView)sel2.scrollIntoView({inline:'center',block:'nearest'})
}
function go(t){S.tab=t;try{if(location.hash!=='#'+t)location.hash=t}catch(e){}render();window.scrollTo(0,0)}
function fromHash(){const h=(location.hash||'').slice(1);if(h&&V[h])S.tab=h}

document.addEventListener('click',e=>{
  const dv=e.target.closest('[data-demoview]');if(dv){const src=DEMOSRC[dv.dataset.demoview];const w=window.open('','_blank');fetch(src).then(r=>r.blob()).then(b=>{const u=URL.createObjectURL(b);if(w)w.location.href=u}).catch(()=>{if(w)w.close()});return}
  const dm=e.target.closest('[data-demo]');if(dm){toast('This is the demo. Add your own in the Playbook tab.');return}
  const pb=e.target.closest('[data-pba]');if(pb){pbAct(pb.dataset.pb,pb.dataset.pba,pb.dataset.pbv,pb);return}
  const t=e.target.closest('[data-tab]');if(t){go(t.dataset.tab);return}
  const ed=e.target.closest('[data-edit]');if(ed){const p=ed.dataset.edit.split(':');openKind(p[0],p[1]);return}
  const ac=e.target.closest('[data-act]');if(ac){doAct(ac.dataset.act,ac.dataset.id);return}
  const ad=e.target.closest('[data-add]');if(ad){openKind(ad.dataset.add);return}
  const pv=e.target.closest('[data-pv]');if(pv){S.payView=pv.dataset.pv;render();return}
  const c=e.target.closest('[data-cert]');if(c){S.certPay=c.dataset.cert;S.payView='certs';go('payouts');return}
  const fo=e.target.closest('[data-fopen]');if(fo){openFile(fo.dataset.fopen);return}
  const fd=e.target.closest('[data-fdel]');if(fd){if(confirm('Delete this file?')){delFileDoc(files.find(x=>x._id===fd.dataset.fdel));toast('Deleted')}return}
  const ca=e.target.closest('[data-ca]');if(ca){S.certAcc=ca.dataset.ca;render();return}
  const cp=e.target.closest('[data-cp]');if(cp){S.certPay=cp.dataset.cp;render();return}
  const r=e.target.closest('.prow[data-n]');if(r){const n=+r.dataset.n;S.countN=(S.countN===n?n-1:n);render();return}
  const rf=e.target.closest('[data-rmfirm]');if(rf){saveSet({firms:firms().filter(x=>x!==rf.dataset.rmfirm)});return}
  const id=e.target.id;
  if(id==='nextpay'){S.countN++;render()}
  else if(id==='resetpay'){S.countN=0;render()}
  else if(id==='addfirm'){const v=$('#newfirm').value.trim();if(v){ensureFirm(v);$('#newfirm').value=''}}
  else if(id==='signout'){signOut(auth)}
  else if(id==='backup')backup();
  else if(id==='cancelimp'){S.imp=null;render()}
  else if(id==='doimp')runImport();
});
document.addEventListener('keydown',e=>{const r=e.target.closest&&e.target.closest('.prow[data-n]');if(r&&(e.key==='Enter'||e.key===' ')){e.preventDefault();r.click()}});
document.addEventListener('change',e=>{
  const el=e.target,id=el.id,v=el.value;
  if(el.dataset&&(el.dataset.pbck!==undefined||el.dataset.pblc!==undefined||el.dataset.pbsel||el.dataset.fcap!==undefined)){pbChange(el)}
  else if(id==='fy'||id==='fy2'){S.year=v;render()}else if(id==='fm'){S.month=v;render()}
  else if(id==='eqacc'){S.eqAcc=v;render()}else if(id==='ry'){S.repYear=v;render()}else if(id==='rm'){S.repMonth=v;render()}
  else if(id==='chout'){S.chOut=v;render()}else if(id==='chfirm'){S.chFirm=v;render()}
  else if(el.dataset&&el.dataset.sel){if(el.dataset.sel==='ca')S.certAcc=v;else S.certPay=v;render()}
  else if(id==='impfile'){readImport(el.files[0])}
  else if(el.dataset&&el.dataset.up){const fl=Array.from(el.files);el.value='';if(fl.length)uploadFiles(el.dataset.up,fl)}
  else if(el.dataset&&el.dataset.bal){const a=accounts.find(x=>x._id===el.dataset.bal);if(a){const b=parseFloat(v);if(!isNaN(b)){upd('accounts',a._id,{bal:b,peak:Math.max(num(a.peak),b,num(a.size))});toast('Balance saved')}}}
  else if(el.dataset&&el.dataset.gy){const y=el.dataset.gy,f=el.dataset.f;saveSet({goals:{[y]:{[f]:parseFloat(v)||0}}})}
});
$('#addany').onclick=()=>{if(S.tab==='playbook-demo'){toast('This is the demo. Add your own in the Playbook tab.');return}if(S.tab==='playbook'){openKind({overview:'lvl',levels:'lvl',notes:'anote',strats:'strat',models:'emodel'}[PB.live.sub]);return}const m={dashboard:'payout',challenges:'challenge',accounts:'account',payouts:'payout',journal:'journal',balance:'balance',rules:'rule'};openKind(m[S.tab]||'payout')};
$('#theme').onclick=()=>{const r=document.documentElement,dark=r.getAttribute('data-theme')?r.getAttribute('data-theme')==='dark':matchMedia('(prefers-color-scheme:dark)').matches;const n=dark?'light':'dark';r.setAttribute('data-theme',n);try{localStorage.setItem('tl-theme',n)}catch(e){}};
try{const t=localStorage.getItem('tl-theme');if(t)document.documentElement.setAttribute('data-theme',t)}catch(e){}
window.addEventListener('hashchange',()=>{fromHash();render()});

/* ---------------- import / backup ---------------- */
function readImport(file){
  if(!file)return;const r=new FileReader();
  r.onload=()=>{try{S.imp=JSON.parse(r.result)}catch(e){S.imp=null;toast('That file is not valid JSON',1)}render()};
  r.readAsText(file);
}
async function runImport(){
  const o=S.imp;if(!o)return;const ops=[];
  ['challenges','accounts','payouts','balance','rules','journal'].forEach(k=>(o[k]||[]).forEach(x=>ops.push([k,x])));
  toast('Importing '+ops.length+' records…');
  try{
    for(let i=0;i<ops.length;i+=400){const b=writeBatch(db);ops.slice(i,i+400).forEach(p=>b.set(doc(colRef(p[0])),clean(p[1])));await b.commit()}
    const patch={};if(o.firms&&o.firms.length)patch.firms=Array.from(new Set([...(SET.firms||[]),...o.firms]));if(o.goals)patch.goals=o.goals;
    if(Object.keys(patch).length)await setDoc(docRef('settings','main'),patch,{merge:true});
    S.imp=null;toast('Import finished');render();go('dashboard')
  }catch(e){fail(e)}
}
function backup(){
  const o={exported:new Date().toISOString(),challenges:challenges.map(clean),accounts:accounts.map(clean),payouts:payouts.map(clean),balance:balLog.map(clean),rules:rules.map(clean),journal:journal.map(clean),firms:firms(),goals:SET.goals||{},files:files.map(f=>({kind:f.kind,ref:f.ref,name:f.name,mime:f.mime,data:f.data})),playbook:{rules:SET.gRules||[],levelTypes:lvltypes.map(clean),assets:assetnotes.map(clean),strategies:strategies.map(clean),entryModels:emodels.map(clean)}};
  const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([JSON.stringify(o,null,1)],{type:'application/json'}));a.download='trade-ledger-backup-'+today()+'.json';document.body.appendChild(a);a.click();a.remove();
}

/* ---------------- boot ---------------- */
function showLogin(msg){$('#login').hidden=false;$('#lerr').textContent=msg||''}
const configured=firebaseConfig&&firebaseConfig.apiKey&&!/PASTE/i.test(firebaseConfig.apiKey);
if(!configured){
  $('#ltitle').textContent='One step left';
  $('#ltext').innerHTML='Open <b>firebase-config.js</b> and paste your Firebase settings (SETUP.md, step 3). Then reload this page.';
  $('#gbtn').hidden=true;
}else{
  const fapp=initializeApp(firebaseConfig);
  auth=getAuth(fapp);
  try{db=initializeFirestore(fapp,{localCache:persistentLocalCache({tabManager:persistentMultipleTabManager()})})}catch(e){db=getFirestore(fapp)}
  const popupSignIn=async()=>{
    $('#lerr').textContent='';
    try{await signInWithPopup(auth,new GoogleAuthProvider())}
    catch(e){
      if(e&&(e.code==='auth/popup-blocked'||e.code==='auth/operation-not-supported-in-this-environment')){try{await signInWithRedirect(auth,new GoogleAuthProvider())}catch(e2){$('#lerr').textContent=e2.message}}
      else if(e&&e.code==='auth/unauthorized-domain')$('#lerr').textContent='This web address is not allowed yet. Add it under Firebase, Authentication, Settings, Authorized domains (SETUP.md step 4).';
      else if(e&&e.code!=='auth/popup-closed-by-user'&&e.code!=='auth/cancelled-popup-request')$('#lerr').textContent=(e&&e.message)||'Sign-in failed';
    }
  };
  $('#gbtn').onclick=popupSignIn;
  // Preferred: Google's own button (needs googleClientId in firebase-config.js). Avoids Firebase's hosted popup page.
  const cid=firebaseConfig.googleClientId;
  if(cid&&!/PASTE/i.test(cid)){
    $('#gbtn').hidden=true;
    const holder=document.createElement('div');holder.id='gsi';holder.style.minHeight='44px';$('#gbtn').after(holder);
    const sc=document.createElement('script');sc.src='https://accounts.google.com/gsi/client';sc.async=true;
    sc.onload=()=>{
      google.accounts.id.initialize({client_id:cid,callback:async r=>{
        $('#lerr').textContent='';
        try{await signInWithCredential(auth,GoogleAuthProvider.credential(r.credential))}
        catch(e){$('#lerr').textContent=(e&&e.code==='auth/operation-not-allowed')?'Google sign-in is not enabled in Firebase (Authentication, Sign-in method).':((e&&e.message)||'Sign-in failed')}
      }});
      google.accounts.id.renderButton(holder,{theme:'filled_blue',size:'large',text:'continue_with',shape:'pill',width:260});
    };
    sc.onerror=()=>{$('#gbtn').hidden=false;$('#lerr').textContent='Could not load Google sign-in. Check your connection and try again.'};
    document.head.appendChild(sc);
  }
  onAuthStateChanged(auth,u=>{
    if(u){USER=u;$('#login').hidden=true;fromHash();render();listen()}
    else{USER=null;unlisten();$('#view').innerHTML='';showLogin()}
  });
}
const chip=$('#syncchip');
const setNet=()=>{chip.textContent=navigator.onLine?'Synced':'Offline';chip.classList.toggle('off',!navigator.onLine)};
window.addEventListener('online',setNet);window.addEventListener('offline',setNet);setNet();
