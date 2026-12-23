import init,{bridge_verify,bridge_public,flow_identity_from_seed,native_vault_address,spl_vault_address} from './pkg/v2_browser_wallet.js';
import {getWasmModule} from './flow-worker.js';
import {createProgress,balanceView,explorerUrl} from './progress.js';
import {hkdf,signIn} from './keys.js';
import {un58,transaction,hex,unhex,checkedDeposit,validateEndpoint} from './ordinary.js';
import {parsePqAddress} from './pq-address.js';
import {filterSpendableDisplayNotes,formatDuplicateNullifierWarning,receivedBannerAmount} from './dupnf.js';
import {createScanner,decodeImageFile,cameraErrorMessage,canUseLiveCamera,isEmbeddedWebView,PHOTO_FAIL_MESSAGE} from './qr-scan.js';

const $=s=>document.querySelector(s),status=$('#status'),result=$('#result');
const params=new URL(location.href).searchParams,run=params.get('run')||'1',role=params.get('role')||'sender';
const preview=params.get('preview')==='1';
const ui=createProgress($('#progress'),{preview});const balanceUi=balanceView($('#balance-total'));
if(preview)$('#preview-badge').hidden=false;
let config,provider,connected,busy=false,parsedRecipient=null,pqCheckSeq=0;
const short=s=>s&&s.length>12?`${s.slice(0,4)}…${s.slice(-4)}`:s||'';
const CHIP={signing:'Signing',allowance:'Signing allowance','not-signing':'Not signing',idle:'Connected'};
const relayedMode=!preview||params.get('relayer')!=='0';
let relay=null;
function wallet(state){const c=$('#wallet-chip');c.textContent=CHIP[state];c.dataset.state=state;$('#wallet-row').hidden=false;}
{const begin=ui.begin,dispatch=ui.dispatch;
 ui.begin=key=>{begin(key);wallet(key.endsWith('Relayed')?'not-signing':'idle');};
 ui.dispatch=e=>{dispatch(e);if(e.t==='stage'&&(e.id==='approve'||e.id==='sign')){if(e.state==='active')wallet(e.id==='sign'?'signing':'allowance');else if(e.state==='done')wallet('idle');}};}
const MAXV=2**30-1;
const NATIVE_MINTS=new Set(['7ZQeDPznstdEYyPSnJAcZ8euB6jPoPFKMmsQFQXZyYZd','11111111111111111111111111111111','So11111111111111111111111111111111111111112']);
const isNativeMint=m=>!m||NATIVE_MINTS.has(m);
let display=null;
const PREVIEW_DISPLAY={symbol:'SOL',per:1000,unit:1_000_000,decimals:3};
const fmtNum=n=>{if(!display)return n.toLocaleString();const dec=display.decimals??3;const w=Math.trunc(n/display.per),f=String(Math.abs(n)%display.per).padStart(dec,'0');return `${w.toLocaleString()}.${f}`;};
const fmt=n=>display?`${fmtNum(n)} ${display.symbol}`:n.toLocaleString();
const AMT={deposit:{input:'#deposit-amount',hint:'#deposit-hint',button:'#deposit'},payment:{input:'#pay-amount',hint:'#pay-hint',button:'#prove'},withdrawal:{input:'#pay-amount',hint:'#pay-hint',button:'#withdraw'}};
const limits={deposit:null,payment:null,withdrawal:null};
function amountOf(name){if(!AMT[name])return NaN;const t=$(AMT[name].input).value.replace(/[,\s]/g,'');if(display){const dec=display.decimals??3;const re=new RegExp(`^(\\d{1,7})(?:\\.(\\d{1,${dec}}))?$`);const m=re.exec(t);return m?Number(m[1])*display.per+Number((m[2]||'').padEnd(dec,'0')):NaN;}return /^\d{1,10}$/.test(t)?Number(t):NaN;}
function validate(name){
 const a=AMT[name],raw=$(a.input).value.replace(/[,\s]/g,''),n=amountOf(name),max=limits[name]===null?MAXV:Math.min(limits[name],MAXV),empty=raw==='';
 const ok=Number.isSafeInteger(n)&&n>=1&&n<=max;
 let msg='';
 if(!empty&&!ok){
  if(display&&/^\d+(?:\.\d+)?$/.test(raw)&&Number.isNaN(n))msg=`Use ${fmt(1)} steps`;
  else if(n===0)msg=`Minimum ${fmt(1)}`;
  else if(n>max)msg=`Max ${fmt(max)}`;
  else msg='Invalid amount';
 }
 $(a.hint).textContent=msg;
 const recipientOk=name!=='payment'||$('#recipient-select').value!=='address'||!!parsedRecipient;
 $(a.button).disabled=!ok||!recipientOk||busy;return ok&&recipientOk;
}
for(const name of Object.keys(AMT))$(AMT[name].input).addEventListener('input',()=>validate(name));
function setLimit(name,max){limits[name]=max;validate(name);}
function showPqMsg(text,state='error'){
 const el=$('#pq-msg');
 if(!text){el.hidden=true;el.textContent='';delete el.dataset.state;return;}
 el.textContent=text;el.dataset.state=state;el.hidden=false;
}
function showQrStatus(text,state='info'){
 const el=$('#qr-status');
 el.textContent=text||'';
 if(state==='error')el.dataset.state='error';else delete el.dataset.state;
}
async function applyPqAddress(raw,{fromInput=false,source='input'}={}){
 const seq=++pqCheckSeq;
 const res=await parsePqAddress(raw);
 if(seq!==pqCheckSeq)return false;
 if(res.ok){
  parsedRecipient=res;
  if($('#recipient-select').value!=='address')$('#recipient-select').value='address';
  $('#pq-address').hidden=false;
  if(!fromInput||$('#pq-address').value!==res.address)$('#pq-address').value=res.address;
  $('#pq-fp-value').textContent=res.fingerprintGrouped;
  $('#pq-fingerprint').hidden=false;
  showPqMsg('');
  validate('payment');
  return true;
 }
 if(fromInput){
  parsedRecipient=null;
  $('#pq-fingerprint').hidden=true;
  showPqMsg(raw.trim()?res.message:'');
  validate('payment');
 }else if(source==='camera'){showQrStatus(res.message,'error');}
 else{showPqMsg(res.message,'error');}
 return false;
}
let liveVideoUsable=canUseLiveCamera()&&!isEmbeddedWebView();
function syncPhotoDefault(){
 const photoMode=!liveVideoUsable;
 const b=$('#take-qr-photo');if(b){b.classList.toggle('photo-default',photoMode);if(photoMode)b.dataset.default='photo';else delete b.dataset.default;}
 const scanBtn=$('#scan-address');if(scanBtn){scanBtn.dataset.mode=photoMode?'photo':'live';if(photoMode)scanBtn.setAttribute('aria-describedby','scan-hint');else scanBtn.removeAttribute('aria-describedby');}
 const hint=$('#scan-hint');if(hint)hint.hidden=!photoMode;
}
function rememberPhotoPath(){liveVideoUsable=false;syncPhotoDefault();}
syncPhotoDefault();
const qrScanner=createScanner({
 video:$('#qr-video'),onText:text=>applyPqAddress(text,{source:'camera'}),onStatus:text=>showQrStatus(text,'info'),
 onClose:()=>{$('#qr-scanner').hidden=true;showQrStatus('');const o=$('#qr-take-photo-offer');if(o)o.hidden=true;},
 onFallback:msg=>{rememberPhotoPath();showPqMsg(msg,'info');},
 onPhotoOffer:show=>{const o=$('#qr-take-photo-offer');if(o)o.hidden=!show;},
 onTorchChange:(supported,on)=>{const b=$('#qr-torch');if(!b)return;b.hidden=!supported;b.setAttribute('aria-pressed',on?'true':'false');b.textContent=on?'Flashlight on':'Flashlight';}
});
function payType(){
 const wallet=$('#pay-type').value==='wallet';
 $('#recipient-select').hidden=wallet;$('#pq-recipient').hidden=wallet;$('#destination-select').hidden=!wallet;
 if(wallet){qrScanner.stop();$('#paste-address').hidden=$('#destination-select').value!=='paste';}
 else $('#paste-address').hidden=true;
 $('#prove').hidden=wallet;$('#withdraw').hidden=!wallet;
 $('#seg-private').classList.toggle('on',!wallet);$('#seg-public').classList.toggle('on',wallet);
 $('#pay-line').textContent=wallet?'Visible on Solana':'Amount and recipient hidden';
 $('#pay-fee').textContent=relay?`Fee ${fmt(wallet?relay.withdrawal:relay.transfer)}`:'';
 validate(wallet?'withdrawal':'payment');capText();
}
$('#pay-type').addEventListener('change',payType);
for(const [id,v] of [['#seg-private','shielded'],['#seg-public','wallet']])$(id).addEventListener('click',()=>{$('#pay-type').value=v;payType();});
const opt=(t,v,d)=>{const o=document.createElement('option');o.textContent=t;o.value=v||'';o.disabled=!!d;return o;};
let sig=null,accounts=[],sol=[],harnessDestination=null;
const COUNT_KEY='aspis-v2-account-count';
const accountCount=()=>{try{return Math.max(3,Number(localStorage.getItem(COUNT_KEY))||3);}catch{return 3;}};
async function deriveAccounts(){
 await init({module_or_path:await getWasmModule()});accounts=[];sol=[];
 for(let n=0;n<accountCount();n++){
  accounts.push(JSON.parse(flow_identity_from_seed(await hkdf(sig,`account/${n}`))));
  sol.push(n?bridge_public(await hkdf(sig,`solana/${n}`)):null);
 }
 window.v2Accounts=accounts.map(a=>({owner:a.owner,address:a.address,fingerprint:a.fingerprint,xwing_public:a.xwing_public}));
}
function fakeAccounts(){
 const h=n=>Array.from({length:80},(_,i)=>'0123456789abcdef'[(i*7+n*13+(i>>2))%16]).join('');
 accounts=[0,1,2].map(n=>({owner:h(n),view_public:h(n+9),view:h(n+4)}));sol=[null,'9xQeWvG816bUx9EPjHmaT23yvVM2ZWbrrpZb9PusVFin','7Hq3demoXyZ9destinationAcct4'];
}
function fillProfiles(s){
 if(s)harnessDestination=s.destination||harnessDestination;
 const r=$('#recipient-select'),d=$('#destination-select'),sc=$('#scan-select'),prevR=r.value;
 r.replaceChildren(...accounts.slice(1).map((a,i)=>opt(`Wallet ${i+2} · ${short(a.owner)}`,`acct:${i+1}`)),opt('Aspis address','address'),opt('New wallet','new'));
 if(prevR==='address')r.value='address';
 d.replaceChildren(...sol.slice(1).map((k,i)=>opt(`Wallet ${i+2} · ${short(k)}`,`sol:${i+1}`)),...(harnessDestination?[opt(`Test account · ${short(harnessDestination)}`,'harness')]:[]),opt('New wallet','new'),opt('Paste address','paste'));
 sc.replaceChildren(opt('Main','acct:0'),...accounts.slice(1).map((a,i)=>opt(`Wallet ${i+2}`,`acct:${i+1}`)),opt('New wallet','new'));
}
async function addAccount(){
 const n=accounts.length;try{localStorage.setItem(COUNT_KEY,String(n+1));}catch{}
 if(sig){accounts.push(JSON.parse(flow_identity_from_seed(await hkdf(sig,`account/${n}`))));sol.push(bridge_public(await hkdf(sig,`solana/${n}`)));}
 else{accounts.push({owner:'ab'.repeat(40),view_public:'cd'.repeat(40)});sol.push('NewDemoWalletAddr'+n);}
 window.v2Accounts=accounts.map(a=>({owner:a.owner,address:a.address,fingerprint:a.fingerprint,xwing_public:a.xwing_public}));
 return n;
}
$('#recipient-select').addEventListener('change',async e=>{
 if(e.target.value==='new'){const n=await addAccount();fillProfiles();e.target.value=`acct:${n}`;}
 const isAddr=e.target.value==='address';
 $('#pq-address').hidden=!isAddr;
 if(!isAddr){qrScanner.stop();$('#pq-fingerprint').hidden=true;showPqMsg('');}
 else{if(parsedRecipient)$('#pq-fingerprint').hidden=false;if(!$('#pq-address').value)$('#pq-address').focus();}
 validate('payment');
});
$('#pq-address').addEventListener('input',()=>{void applyPqAddress($('#pq-address').value,{fromInput:true});});
$('#scan-address').addEventListener('click',async()=>{
 showPqMsg('');
 if(!liveVideoUsable){$('#qr-photo-file').value='';$('#qr-photo-file').click();return;}
 $('#qr-scanner').hidden=false;$('#qr-take-photo-offer').hidden=true;showQrStatus('Starting camera…','info');
 try{await qrScanner.start();}catch(err){$('#qr-scanner').hidden=true;showQrStatus('');rememberPhotoPath();showPqMsg(cameraErrorMessage(err),'error');}
});
$('#qr-take-photo-offer').addEventListener('click',()=>{rememberPhotoPath();qrScanner.stop();$('#qr-photo-file').value='';$('#qr-photo-file').click();});
$('#qr-torch').addEventListener('click',()=>{void qrScanner.toggleTorch();});
$('#qr-close').addEventListener('click',()=>qrScanner.stop());
$('#paste-pq').addEventListener('click',async()=>{
 if(navigator.clipboard&&typeof navigator.clipboard.readText==='function'){
  try{
   const text=await navigator.clipboard.readText();
   if(!text||!text.trim()){showPqMsg('Clipboard is empty.','error');return;}
   if(await applyPqAddress(text,{source:'paste'}))qrScanner.stop();
   return;
  }catch{$('#recipient-select').value='address';$('#pq-address').hidden=false;$('#pq-address').focus();showPqMsg('Clipboard access was refused.','error');return;}
 }
 $('#recipient-select').value='address';$('#pq-address').hidden=false;$('#pq-address').focus();
});
async function handleQrImageFile(file){
 if(!file)return;
 showPqMsg('Reading photo…','info');
 try{const text=await decodeImageFile(file,{onProgress:msg=>showPqMsg(msg,'info')});if(!text){showPqMsg(PHOTO_FAIL_MESSAGE,'error');return;}if(await applyPqAddress(text,{source:'image'}))qrScanner.stop();}
 catch{showPqMsg(PHOTO_FAIL_MESSAGE,'error');}
}
$('#take-qr-photo').addEventListener('click',()=>{qrScanner.stop();$('#qr-photo-file').value='';$('#qr-photo-file').click();});
$('#choose-qr-image').addEventListener('click',()=>{qrScanner.stop();$('#qr-image-file').value='';$('#qr-image-file').click();});
$('#qr-photo-file').addEventListener('change',async e=>{const file=e.target.files?.[0];e.target.value='';await handleQrImageFile(file);});
$('#qr-image-file').addEventListener('change',async e=>{const file=e.target.files?.[0];e.target.value='';await handleQrImageFile(file);});
$('#destination-select').addEventListener('change',async e=>{
 if(e.target.value==='new'){const n=await addAccount();fillProfiles();e.target.value=`sol:${n}`;}
 const paste=e.target.value==='paste';$('#paste-address').hidden=!paste;
});
$('#paste-address').addEventListener('input',()=>{
 const v=$('#paste-address').value.trim();let msg='';
 if(v){
  let ok=false;try{ok=un58(v).length===32;}catch{}
  if(!ok)msg='Invalid address';
  else if(config?.deployment?.vault&&v===config.deployment.vault)msg='Cannot send to the pool vault address';
  else if(relay?.payout&&relay.withdrawal>0&&v===relay.payout)msg='Cannot send to the relayer fee address';
 }
 $('#pay-hint').textContent=msg;
});
async function depositLimit(){
 try{
  const r=await fetch(`flow-config?run=${encodeURIComponent(run)}&role=${role}&wallet=${connected}&step=deposit`,{cache:'no-store'});const s=await r.json();
  const rpcCall=async(method,params)=>(await(await fetch(config.endpoint,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({jsonrpc:'2.0',id:1,method,params})})).json()).result;
  const isNative=isNativeMint(config.deployment.mint);
  const unit=display?display.unit:(isNative?1_000_000:1_000);
  if(isNative){
   const lamports=(await rpcCall('getBalance',[connected,{commitment:'finalized'}])).value;
   const units=Math.floor(Math.max(0,lamports-1_000_000)/unit);
   setLimit('deposit',Math.min(units,MAXV));
   setPublicBalance(Math.floor(lamports/unit));
  }else{
   const src=s.source_token_account||config.deployment.source_token_account;
   const bal=Number((await rpcCall('getTokenAccountBalance',[src,{commitment:'finalized'}])).value.amount);
   const units=Math.floor(bal/unit);
   setLimit('deposit',Math.min(units,MAXV));
   setPublicBalance(units);
  }
  fillProfiles(s);
 }catch{setLimit('deposit',null);}
}
window.flowResults={};
window.__dbg=()=>({busy});
const VIEWS=['connect','home','shield','send','progress','receipt'];
function view(n){if(n!=='send')qrScanner.stop();for(const v of VIEWS)$('#v-'+v).hidden=v!==n;document.querySelector('main').dataset.view=n;window.scrollTo(0,0);}
async function previewStep(name){
 if(AMT[name]&&!validate(name))return;
 const {playPreview}=await import('./preview.js');
 if(AMT[name])setPending(name,amountOf(name));
 return playPreview(name,{setPublic:setPublicBalance,payType,relayed:relayedMode,fillProfiles,ui,view,after:afterStep,status,showBalance,$,role,amountOf,setLimit,validate,get busy(){return busy;},set busy(v){busy=v;}});
}
let heldNotes=[];
function capText(){
 const el=$('#pay-cap');if(!el)return;
 if(!heldNotes.length){el.textContent='';return;}
 const wallet=$('#pay-type').value==='wallet',fee=relay?(wallet?relay.withdrawal:relay.transfer):0;
 const total=heldNotes.reduce((a,n)=>a+n.value,0),max=Math.max(...heldNotes.map(n=>n.value));
 el.textContent=`Up to ${fmt(Math.max(0,max-fee))} in one payment · balance ${fmt(total)} in ${heldNotes.length} note${heldNotes.length===1?'':'s'}`;
}
function showBalance(balance,error){
 $('#scan').disabled=false;
 if(error){$('#balance-total').textContent='Unavailable';return;}
 const assetId=Number(config?.deployment?.asset_id??1);
 const totals=balance.totals.length?balance.totals:[{asset:assetId,value:'0'}];
 if(totals.length===1&&Number.isSafeInteger(Number(totals[0].value)))balanceUi.set(Number(totals[0].value),display?display.symbol:'units',fmtNum);
 else balanceUi.text(totals.map(t=>`${BigInt(t.value).toLocaleString()}`).join(' / '));
 window.hiddenBalance=balance;heldNotes=filterSpendableDisplayNotes(balance.notes);capText();
 {const m=Math.max(0,...heldNotes.map(n=>n.value));setLimit('payment',Math.max(0,m-(relay?.transfer||0)));setLimit('withdrawal',Math.max(0,m-(relay?.withdrawal||0)));}
 const warnEl=$('#dupnf-warning');
 if(warnEl){const msg=formatDuplicateNullifierWarning(balance.warnings);warnEl.textContent=msg;warnEl.hidden=!msg;}
}
function setPublicBalance(n){if(Number.isFinite(n))$('#public-balance').textContent=`Wallet ${fmt(n)}`;}
const seen=new Set();let pending=null;
function setPending(name,amount){if(name==='deposit')pending={amount};if(name==='payment')pending={amount,to:$('#recipient-select').value==='address'&&parsedRecipient?parsedRecipient.fingerprintGrouped:$('#recipient-select').selectedOptions[0].textContent.split(' ·')[0]};if(name==='withdrawal'){const o=$('#destination-select').selectedOptions[0];pending={amount,to:short(o.value==='harness'?harnessDestination:o.value==='paste'?short($('#paste-address').value.trim()):(o.textContent.split(' · ')[1]||''))};}}
function receipt({title,text,see,fee}){
 const sum=ui.summary();
 $('#receipt-title').textContent=title;$('#receipt-text').textContent=text;$('#receipt-see').textContent=see;
 const l=$('#receipt-link');l.replaceChildren();
 if(sum.verifySig){const a=document.createElement(sum.verifyHref&&!preview?'a':'span');a.textContent='View transaction';if(sum.verifyHref&&!preview){a.href=sum.verifyHref;a.target='_blank';a.rel='noopener';}l.append(a);}
 const f=$('#receipt-fee');f.hidden=relayedMode||!fee;f.textContent='Fees paid by your session account';
 $('#receipt-facts').textContent=[sum.transactions?`${sum.transactions} transactions`:'',sum.kb?`${sum.kb.toFixed(0)} KB uploaded`:'',pending?.seconds?`${pending.seconds.toFixed(0)} s`:''].filter(Boolean).join(' · ');
 $('#receipt-stages').replaceChildren(sum.stages);
 {const box=$('#receipt-sigs');box.replaceChildren();
  const clusterInfo={endpoint:config?.endpoint||'',name:config?.cluster||'localnet'};
  const link=(sig,cls,key)=>{const a=document.createElement(preview?'span':'a');a.className=cls||'';if(key){const k=document.createElement('span');k.className='k';k.textContent=key;a.append(k);}a.append(short(sig));if(!preview){a.href=explorerUrl(sig,clusterInfo);a.target='_blank';a.rel='noopener';}return a;};
  const head=t=>{const h=document.createElement('h4');h.textContent=t;box.append(h);};
  const recs=sum.records||[];if(recs.length)head(`On-chain records (Solana ${clusterInfo.name})`);
  const main=recs.find(r=>r.id==='verify')||recs.find(r=>r.id==='send');
  if(main){box.append(link(main.sigs[0],'main',main.id==='verify'?'Proof verified':'Shield'));}
  for(const r of recs){for(const [i,s] of r.sigs.entries()){if(main&&r===main&&i===0)continue;box.append(link(s,'',r.sigs.length>1?`${r.label} ${i+1}`:r.label));}}}
 $('#receipt-details').open=true;
 view('receipt');
}
function afterStep(name,data){
 if(name!=='identity')wallet('idle');
 if(name==='identity'){view('home');$('#scan-select').hidden=false;wallet('idle');$('#wallet-addr').textContent=short(connected);status.textContent='';if(role==='sender'&&!preview)depositLimit();}
 else if(name==='deposit'){const n=pending?.amount;receipt({title:'Shielded',text:`Shielded ${fmt(n)}.`,see:'The amount and your account are visible on Solana.',fee:false});depositLimit();}
 else if(name==='payment'){const n=pending.amount;receipt({title:'Sent',text:`Sent ${fmt(n)} to ${pending.to}, privately.`,see:'A private payment happened. Amount, sender and recipient are hidden.',fee:true});}
 else if(name==='withdrawal'){const n=pending.amount;receipt({title:'Sent',text:`Sent ${fmt(n)} to ${pending.to}. The amount and recipient are visible on Solana.`,see:`${fmt(n)} went to ${pending.to}. The amount and recipient are visible on Solana.`,fee:true});depositLimit();}
 else if(name==='scan'){
  const idx=Number(String($('#scan-select').value).split(':')[1]||0);
  const v=receivedBannerAmount(data,idx,seen);
  if(v!==null){const r=$('#received');r.textContent=`You received ${fmt(v)}`;r.hidden=false;}
  else if(!(data&&data.value>0&&data.status!=='shadowed'&&data.status!=='spent'&&!data.spent))$('#received').hidden=true;
  view('home');
 }
}
let syncP=null;
async function step(name,opts={}){
 if(syncP&&!opts.background){
  if(name==='balance')return syncP;
  if(name!=='identity'){const was=status.textContent;status.textContent='Syncing your balance…';await syncP.catch(()=>{});if(status.textContent==='Syncing your balance…')status.textContent=was==='Syncing your balance…'?'':was;}
 }
 const bg=!!opts.background;
 let amount;if(AMT[name]){if(!validate(name))return;amount=amountOf(name);}
 let dest;
 if(name==='withdrawal'&&$('#destination-select').value!=='harness'){
  const dv=$('#destination-select').value;let owner=dv.startsWith('sol:')?sol[Number(dv.split(':')[1])]:dv==='paste'?$('#paste-address').value.trim():'';
  try{if(!owner||un58(owner).length!==32)throw 0;}catch{status.textContent='Invalid address';return;}
  const isNative=isNativeMint(config?.deployment?.mint);
  const vault=config?.deployment?.vault||(config?.deployment?.pool?(isNative?native_vault_address(config.deployment.pool):spl_vault_address(config.deployment.pool,config.deployment.mint)):null);
  if(vault&&owner===vault){status.textContent='Cannot send to the pool vault address';return;}
  if(relay?.payout&&relay.withdrawal>0&&owner===relay.payout){status.textContent='Cannot send to the relayer fee address';return;}
  dest={owner};
 }
 if(name==='payment'){
  const rv=$('#recipient-select').value;
  if(rv==='address'){if(!parsedRecipient){status.textContent='Enter a valid Aspis address';return;}}
  else if(!/^acct:\d+$/.test(rv)){status.textContent='Choose a recipient';return;}
 }
 if(busy)return;busy=true;if(!bg)window.demoResult=null;if(name==='scan')balanceUi.text('Syncing…');
 setPending(name,amount);
 const button=$({identity:'#connect',deposit:'#deposit',payment:'#prove',scan:'#scan',withdrawal:'#withdraw',balance:'#scan'}[name]);button.disabled=true;button.setAttribute('aria-busy','true');
 const started=performance.now();let signatures=0;
 try{
  let settings={};if(!['identity','balance'].includes(name)){
   const r=await fetch(`flow-config?run=${encodeURIComponent(run)}&role=${role}&wallet=${connected}&step=${name}${dest?'&own=1':''}`,{cache:'no-store'});if(!r.ok)throw Error('flow configuration unavailable; retain profile');settings=await r.json();
  }
  const flowUi=['deposit','payment','withdrawal'].includes(name);if(flowUi){ui.begin(relayedMode&&(name==='payment'||name==='withdrawal')?name+'Relayed':name);view('progress');}
  const worker=new Worker('./worker.js?flow',{type:'module'});
  await new Promise((resolve,reject)=>{
   worker.onmessage=async({data})=>{
    if(data.approval){
     try{
      await init({module_or_path:await getWasmModule()});const a=data.approval;if(a.connected!==connected||provider.publicKey?.toBase58()!==connected)throw Error('wallet account changed');
      const expected=unhex(a.message);
      const expectedSource=settings.source_token_account||settings.source;
      if(a.kind!=='deposit'||a.value!==amount||a.source!==expectedSource||a.format!=='v0')throw Error('deposit terms changed');
      if(++signatures!==1)throw Error('second provider signature refused');
      ui.dispatch({t:'stage',id:'sign',state:'active',note:'Waiting for your signature'});
      const tx=transaction(expected);
      const signed=await provider.signTransaction(tx);ui.dispatch({t:'stage',id:'sign',state:'done'});if(provider.publicKey?.toBase58()!==connected)throw Error('wallet account changed');
      worker.postMessage({op:'signed-approval',...checkedDeposit(signed,expected,connected,bridge_verify),provider_signatures:signatures});
     }catch(error){worker.postMessage({op:'signed-approval',error:String(error)});}return;
    }
    if(data.ui){ui.dispatch(data.ui);return;}
    if(data.balance_progress||data.phase)return;
    worker.terminate();
    if(data.error){if(name==='scan'&&data.balance&&/No unspent received note/.test(data.error)){showBalance(data.balance);window.demoResult={...data,error:undefined,empty:true,value:0};afterStep('scan',{value:0});resolve();return;}reject(Error(`${data.error} ${data.adapter_error||''}`));return;}
    const reveal=()=>{if(data.balance||data.balance_error)showBalance(data.balance,data.balance_error);};
    if(bg){window.syncResult={...data,click_seconds:(performance.now()-started)/1000};}else{window.demoResult={...data,click_seconds:(performance.now()-started)/1000};window.flowResults[name]=window.demoResult;}
    pending&&(pending.seconds=data.step_seconds);
    if(flowUi)ui.finish({seconds:data.step_seconds,signatures:data.provider_signatures,amount:name==='withdrawal'?data.settlement?.withdrawn:undefined,amountText:name==='withdrawal'&&data.settlement?.withdrawn!==undefined?fmt(data.settlement.withdrawn):undefined}).then(()=>{reveal();afterStep(name,data);});else{reveal();afterStep(name,data);}
    result.textContent=`${name} · ${data.step_seconds.toFixed(1)} s`;resolve();
   };
   worker.onerror=e=>{worker.terminate();reject(Error(e.message));};
   const pickIdx=v=>Number(String(v).split(':')[1]);
   const identity=accounts[name==='scan'?pickIdx($('#scan-select').value):0];
   const rv=$('#recipient-select').value;
   const rcp=name==='payment'?(rv==='address'?{owner:parsedRecipient.ownerHex,xwing_public:parsedRecipient.xwingPublicHex,address:parsedRecipient.address}:accounts[pickIdx(rv)]):undefined;
   worker.postMessage({op:'flow',step:name,endpoint:config.endpoint,connected,run,role,amount,identity,destination:dest,relayer:relay?.base,fees:relay&&{payout:relay.payout,transfer:relay.transfer,withdrawal:relay.withdrawal,deposit_sponsor:relay.deposit_sponsor},recipient:rcp&&{owner:rcp.owner,view_public:rcp.view_public,xwing_public:rcp.xwing_public,address:rcp.address},threads:params.get('threads')?Number(params.get('threads')):undefined,force_single:params.get('no_sab')==='1',config:{...settings,deployment:config.deployment}});
  });
 }catch(error){if(['deposit','payment','withdrawal'].includes(name))ui.fail(error.message);if(name==='scan')balanceUi.text('Unavailable');if(bg){window.syncResult={error:String(error)};balanceUi.text('Unavailable');}else window.demoResult={error:String(error)};status.textContent=`Stopped: ${error.message}`;if(['deposit','payment','withdrawal'].includes(name)){setTimeout(()=>view(name==='deposit'?'shield':'send'),1500);}}
 finally{busy=false;button.removeAttribute('aria-busy');if(name==='balance')button.disabled=false;if(window.demoResult?.error&&AMT[name])validate(name);}
}
$('#connect').addEventListener('click',async()=>{
 if(preview){display=display||PREVIEW_DISPLAY;fakeAccounts();fillProfiles();return previewStep('identity');}
 const connectStart=performance.now();
 try{
  const response=await fetch('config.json',{cache:'no-store'});if(!response.ok)throw Error('runtime config unavailable');config=await response.json();validateEndpoint(config.endpoint);ui.setCluster({endpoint:config.endpoint,name:config.cluster||'localnet'});
  if(params.get('provider')==='test'){if(config.provider!=='test')throw Error('test provider not enabled');provider=await(await import('./provider-test.js')).testProvider({maxSignatures:role==='sender'?20:2});}else{provider=window.solflare;if(!provider)throw Error('Open this page with Solflare installed');}
  const connection=await provider.connect();connected=(connection?.publicKey||provider.publicKey)?.toBase58();if(!connected)throw Error('wallet account unavailable');
  display=config.display||null;
  if(display){for(const el of document.querySelectorAll('.token-line'))el.textContent=`${display.symbol} · ${config.cluster||'Solana'} · Aspis V2`;$('#deposit-amount').placeholder=`Amount (${display.symbol})`;$('#pay-amount').placeholder=`Amount (${display.symbol})`;}
  const assetId=Number(config.deployment.asset_id??1);
  if(config.relayer){const f=await(await fetch(config.relayer+'/fees',{cache:'no-store'})).json();const row=f.fee_table.find(r=>r[0]===assetId);if(!row)throw Error('relayer fee table');relay={base:config.relayer,payout:f.payout_account,transfer:row[1],withdrawal:row[2],deposit_sponsor:f.deposit_sponsor||null};}
  await init({module_or_path:await getWasmModule()});status.textContent='Sign in to Aspis V2';wallet('signing');
  sig=await signIn(provider,{check:params.get('provider')==='test',verify:bridge_verify,connected});wallet('idle');await deriveAccounts();fillProfiles();
  view('home');$('#scan-select').hidden=false;$('#wallet-addr').textContent=short(connected);status.textContent='';balanceUi.text('Syncing…');
  await step('identity');if(window.demoResult&&!window.demoResult.error)window.demoResult.click_seconds=(performance.now()-connectStart)/1000;
  balanceUi.text('Syncing…');$('#balance-total').dataset.syncing='1';
  const t0=performance.now();syncP=step('balance',{background:true}).finally(()=>{delete $('#balance-total').dataset.syncing;window.syncSeconds=(performance.now()-t0)/1000;syncP=null;for(const n of Object.keys(AMT))validate(n);});
 }catch(error){status.textContent=`Failed: ${error.message}`;$('#connect').disabled=false;}
});
for(const [id,name] of [['deposit','deposit'],['prove','payment'],['scan','scan'],['withdraw','withdrawal']])$('#'+id).addEventListener('click',()=>preview?previewStep(name):step(name));
$('#open-shield').addEventListener('click',()=>{view('shield');});
$('#open-send').addEventListener('click',()=>{payType();view('send');});
for(const b of document.querySelectorAll('[data-back]'))b.addEventListener('click',()=>view('home'));
$('#receipt-done').addEventListener('click',()=>{view('home');if(preview)previewStep('scan');else step('balance');});
$('#scan-select').addEventListener('change',async()=>{if($('#scan-select').value==='new'){const n=await addAccount();fillProfiles();$('#scan-select').value=`acct:${n}`;}view('home');$('#received').hidden=true;if(preview)previewStep('scan');else step('scan');});
