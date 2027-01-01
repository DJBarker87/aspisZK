import init,{bridge_verify,bridge_public,flow_identity_from_seed,native_vault_address,spl_vault_address,keys_identity_split,keys_identity_watch_split,keys_account_master,keys_export_ivk_split,keys_export_fvk_split,keys_issue_address_split,disclosure_context,disclosure_build,disclosure_verify,keys_phrase_from_master,keys_new_master} from './pkg/v2_browser_wallet.js';
import {chooseKeyMode} from './modes.js';
import {saveMaster} from './seedstore.js';
import {getWasmModule} from './flow-worker.js';
import {createProgress,balanceView,explorerUrl} from './progress.js';
import {hkdf,signIn} from './keys.js';
import {un58,transaction,hex,unhex,checkedDeposit,checkedSigned,validateEndpoint} from './ordinary.js';
import {DEFAULT_MAX_RELAYER_FEE,PRIVACY_SELF_SUBMIT_NOTE,WITHDRAWAL_LINKAGE_WARNING,WITHDRAWAL_DEST_PAYS_NOTE,defaultRelayersForConfig,parseRelayerList,loadRelayerPrefs,saveRelayerPrefs,loadLinkedAddresses,recordLinkedAddress,shouldShowWithdrawalLinkageWarning,resolveSubmissionTarget} from './relayer-config.js';
import {parsePqAddress} from './pq-address.js';
import {maxPayable,partCount} from './split.js';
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
let relayedMode=params.get('relayer')!=='0';
let relay=null;
let relayerPrefs={urls:[],mode:'auto',withdrawalFeeChoice:'relayer'};
let relayerResolution={mode:'self',relay:null,cheapestTransfer:null,cheapestWithdrawal:null,responsive:[],fallback:false,tried:[]};
let knownLinkedAddresses=[];
let activeWithdrawalFallbackDialog=null;
function wallet(state){const c=$('#wallet-chip');c.textContent=CHIP[state];c.dataset.state=state;$('#wallet-row').hidden=false;}
{const begin=ui.begin,dispatch=ui.dispatch;
 ui.begin=key=>{begin(key);wallet(key.endsWith('Relayed')?'not-signing':'idle');};
 ui.dispatch=e=>{dispatch(e);if(e.t==='stage'&&(e.id==='approve'||e.id==='sign')){if(e.state==='active')wallet(e.id==='sign'?'signing':'allowance');else if(e.state==='done')wallet('idle');}};}
const MAXV=2**30-1;
const NATIVE_MINTS=new Set(['7ZQeDPznstdEYyPSnJAcZ8euB6jPoPFKMmsQFQXZyYZd','11111111111111111111111111111111','So11111111111111111111111111111111111111112']);
const isNativeMint=m=>!m||NATIVE_MINTS.has(m);
let display=null;
let heldNotes=[];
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
 if(ok&&name!=='deposit'&&heldNotes.length){
  const fee=relay?(name==='withdrawal'?relay.withdrawal:relay.transfer):0,k=partCount(heldNotes.map(x=>x.value),n,fee);
  if(k>1)msg=`Sent as ${k} payments, each with its own fee`;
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
 $('#rpc-dest-row').hidden=!wallet;if(wallet){qrScanner.stop();$('#paste-address').hidden=$('#destination-select').value!=='paste';}
 else $('#paste-address').hidden=true;
 $('#prove').hidden=wallet;$('#withdraw').hidden=!wallet;
 $('#seg-private').classList.toggle('on',!wallet);$('#seg-public').classList.toggle('on',wallet);
 $('#pay-line').textContent=wallet?'Visible on Solana':'Amount and recipient hidden';
 const activeR=activeRelayerFor(wallet?'withdrawal':'payment');
 $('#pay-fee').textContent=activeR?`Fee ${fmt(wallet?activeR.withdrawal:activeR.transfer)}`:(wallet?'No relayer reachable (choose fee option on send)':'Pool fee 0 (you pay Solana transaction fees and temporary rent)');
 renderSubmissionUi();
 validate(wallet?'withdrawal':'payment');capText();
}
$('#pay-type').addEventListener('change',payType);
for(const [id,v] of [['#seg-private','shielded'],['#seg-public','wallet']])$(id).addEventListener('click',()=>{$('#pay-type').value=v;payType();});
const opt=(t,v,d)=>{const o=document.createElement('option');o.textContent=t;o.value=v||'';o.disabled=!!d;return o;};
let sig=null,keyState=null,accounts=[],sol=[],harnessDestination=null;
const COUNT_KEY='aspis-v2-account-count';
const accountCount=()=>{try{return Math.max(3,Number(localStorage.getItem(COUNT_KEY))||3);}catch{return 3;}};
// Account n of the active key mode. Signature-only accounts keep the pre-R10 derivation (so
// existing accounts still open); phrase and password modes use the key tree, one master per account.
async function deriveAccount(n){
 if(keyState.mode==='signature')return {identity:JSON.parse(flow_identity_from_seed(await hkdf(sig,`account/${n}`))),sol:n?bridge_public(await hkdf(sig,`solana/${n}`)):null};
 const am=keys_account_master(keyState.master,n);
 const d=config.deployment;
 return {identity:JSON.parse(keys_identity_split(am,d.pool_account,d.domain,0)),sol:n?bridge_public(unhex(keys_account_master(keyState.master,1000000+n))):null};
}
const publicAccounts=()=>accounts.map(a=>({owner:a.owner,address:a.address,fingerprint:a.fingerprint,xwing_public:a.xwing_public}));
async function deriveAccounts(){
 await init({module_or_path:await getWasmModule()});accounts=[];sol=[];
 if(keyState.mode==='watch'){const d=config.deployment;accounts.push(JSON.parse(keys_identity_watch_split(keyState.ivk,d.pool_account,d.domain,0)));sol.push(null);window.v2Accounts=publicAccounts();return;}
 for(let n=0;n<accountCount();n++){const r=await deriveAccount(n);accounts.push(r.identity);sol.push(r.sol);}
 window.v2Accounts=publicAccounts();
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
 if(keyState?.mode==='watch'){status.textContent='A watch-only wallet has one account';return 0;}
 const n=accounts.length;try{localStorage.setItem(COUNT_KEY,String(n+1));}catch{}
 if(keyState){const r=await deriveAccount(n);accounts.push(r.identity);sol.push(r.sol);}
 else{accounts.push({owner:'ab'.repeat(40),view_public:'cd'.repeat(40)});sol.push('NewDemoWalletAddr'+n);}
 window.v2Accounts=publicAccounts();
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

// Backup and key tools: phrase display, incoming viewing key export, and the signature-only migration.
function setupKeyTools(){
 const box=$('#keys-box'),out=$('#keys-out'),note=$('#keys-note');
 const mode=keyState.mode;box.hidden=false;out.hidden=true;
 $('#show-phrase').hidden=mode!=='phrase';
 $('#export-ivk').hidden=!(mode==='phrase'||mode==='password');
 $('#migrate').hidden=mode!=='signature';
 $('#export-fvk').hidden=!(mode==='phrase'||mode==='password');
 $('#issue-address').hidden=mode!=='watch';
 $('#payee-tools').hidden=!(mode==='phrase'||mode==='password');
 for(const id of ['#open-shield','#open-send'])$(id).hidden=mode==='watch';
 note.textContent={phrase:'Your recovery phrase restores this wallet on any device.',password:'This wallet is protected by your password if your Solana key is ever exposed. To restore it you need your Solana wallet and the same password.',signature:'This wallet comes from your Solana signature alone. Moving to a wallet with a recovery phrase protects it if that signature is ever exposed.',watch:'Watch-only: this wallet cannot send or deposit.'}[mode];
 $('#show-phrase').onclick=()=>{out.value=keys_phrase_from_master(keyState.master);out.hidden=false;};
 $('#export-ivk').onclick=()=>{const d=config.deployment;out.value=keys_export_ivk_split(accounts[0].master,d.pool_account,d.domain,64,64);out.hidden=false;note.textContent='This incoming viewing key (aspisivk2:) shows incoming payments at the listed addresses. It cannot spend or detect spends.';};
 $('#migrate').onclick=()=>migrateToNewWallet();
 $('#export-fvk').onclick=()=>{const d=config.deployment;out.value=keys_export_fvk_split(accounts[0].master,d.pool_account,d.domain);out.hidden=false;note.textContent='This full viewing key (aspisfvk2:) detects every incoming payment and every spend by nullifier and can issue receiving addresses. It cannot spend.';};
 $('#issue-address').onclick=()=>{
  const d=config.deployment,slot='v2-issue-'+accounts[0].owner.slice(0,16);let k=Number(localStorage.getItem(slot)||0);
  try{const a=JSON.parse(keys_issue_address_split(keyState.ivk,d.pool_account,d.domain,k));localStorage.setItem(slot,String(k+1));out.value=a.address;out.hidden=false;window.v2Issued=[...(window.v2Issued||[]),a];note.textContent=`Receiving address ${k+1} (${a.remaining} left in this viewing key). The wallet that owns this key finds payments sent to it.`;}
  catch(e){note.textContent=String(e).replace(/^"|"$/g,'');}
 };
 $('#payee-add').onclick=async()=>{const a=$('#payee-address').value.trim(),l=$('#payee-label').value.trim();if(!/^aspis1/.test(a)){$('#disclosure-msg').textContent='Enter an Aspis address';return;}$('#payee-address').value='';$('#payee-label').value='';await step('balance',{background:true,payees:[{address:a,label:l||a}]});};
 $('#verify-run').onclick=()=>verifyProof();
}
async function migrateToNewWallet(){
 if(busy)return;
 const master=keys_new_master(),words=keys_phrase_from_master(master);
 const out=$('#keys-out');out.value=words;out.hidden=false;
 if(params.get('provider')!=='test'&&!confirm('Write down the 24 words shown in the box, then press OK. The wallet is only saved after you confirm.'))return;
 await saveMaster(master);
 const idn=JSON.parse(keys_identity_split(master,config.deployment.pool_account,config.deployment.domain,0));
 const rcp={owner:idn.owner,view_public:idn.view_public,xwing_public:idn.xwing_public,address:idn.address};
 window.v2Migration={recovery_phrase_shown:true,payments:0,new_address:idn.address};
 for(let guard=0;guard<64;guard++){
  const fee=relay?.transfer||0,m=Math.max(0,...heldNotes.map(n=>n.value));
  if(m-fee<1)break;
  await step('payment',{amount:m-fee,recipient:rcp});
  if(window.demoResult?.error){status.textContent=`Stopped: ${window.demoResult.error}`;return;}
  window.v2Migration.payments++;
  if(!busy)await step('balance',{background:true});
 }
 status.textContent='Funds moved. Reload and choose Open saved wallet.';
}
window.flowResults={};
window.__dbg=()=>({busy});
const VIEWS=['connect','mode','home','shield','send','split','progress','receipt'];
function view(n){if(n!=='send')qrScanner.stop();for(const v of VIEWS)$('#v-'+v).hidden=v!==n;document.querySelector('main').dataset.view=n;window.scrollTo(0,0);}
async function previewStep(name){
 if(AMT[name]&&!validate(name))return;
 const {playPreview}=await import('./preview.js');
 if(AMT[name])setPending(name,amountOf(name));
 return playPreview(name,{setPublic:setPublicBalance,payType,relayed:relayedMode,fillProfiles,ui,view,after:afterStep,status,showBalance,$,role,amountOf,setLimit,validate,get busy(){return busy;},set busy(v){busy=v;}});
}
function capText(){
 const el=$('#pay-cap');if(!el)return;
 if(!heldNotes.length){el.textContent='';return;}
 const wallet=$('#pay-type').value==='wallet',fee=relay?(wallet?relay.withdrawal:relay.transfer):0;
 const vs=heldNotes.map(n=>n.value),total=vs.reduce((a,v)=>a+v,0),max=Math.max(...vs),all=maxPayable(vs,fee);
 el.textContent=`Up to ${fmt(Math.max(0,max-fee))} in one payment, ${fmt(all)} in several · balance ${fmt(total)} in ${heldNotes.length} note${heldNotes.length===1?'':'s'}`;
}
let sentHistory=[];
function renderHistory(list){
 sentHistory=list||[];window.v2History=sentHistory;const ul=$('#history-list');if(!ul)return;ul.replaceChildren();
 for(const [i,r] of sentHistory.entries()){
  const li=document.createElement('li'),who=r.kind==='withdrawal'?`to ${short(r.destination||'')}`:(r.payee?`to ${r.payee}`:'to an address not yet named');
  li.textContent=`${r.amount!=null?fmt(r.amount):'?'} ${who}`;
  if(r.kind==='withdrawal'||r.payee_owner){const b=document.createElement('button');b.type='button';b.className='secondary';b.textContent='Export proof';b.onclick=()=>exportProof(i);li.append(' ',b);}
  ul.append(li);
 }
 $('#history-note').textContent=sentHistory.length?'':'No sent payments found.';
}
function exportProof(i){
 const r=sentHistory[i],out=$('#disclosure-out'),msg=$('#disclosure-msg');
 try{
  const ctx=JSON.parse(disclosure_context(JSON.stringify(config)));
  const note=r.kind==='withdrawal'?'{}':JSON.stringify({owner:r.payee_owner,value:r.amount,asset:r.asset,salt:r.recipient_salt});
  const pkg=disclosure_build(ctx.pool_program,ctx.pool_account,ctx.domain,r.signature,BigInt(r.slot||0),r.kind==='withdrawal'?'withdrawal':'recipient',note,'');
  out.value=pkg;out.hidden=false;window.v2Disclosure=pkg;
  msg.textContent=r.kind==='withdrawal'?'Proof of this withdrawal. It shows the public amount and destination.':`Proof of this payment. Anyone with it can check who was paid and how much, and nothing else about your wallet.`;
 }catch(e){window.v2DisclosureErr=String(e);msg.textContent='Could not build the proof';}
}
async function verifyProof(){
 const o=$('#verify-out');
 try{
  const pkg=JSON.parse($('#verify-in').value);
  const rpcCall=async(method,params)=>{const r=await fetch(config.endpoint,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({jsonrpc:'2.0',id:1,method,params})});return (await r.json()).result;};
  const tx=await rpcCall('getTransaction',[pkg.signature,{encoding:'json',commitment:'finalized',maxSupportedTransactionVersion:1}]);
  const ctx=JSON.parse(disclosure_context(JSON.stringify(config)));
  const v=JSON.parse(disclosure_verify(JSON.stringify(pkg),JSON.stringify(tx),ctx.pool_program));
  window.v2Verified=v;
  o.textContent=v.kind==='withdrawal'?`Verified: ${fmt(v.value)} withdrawn in this transaction.`:`Verified: ${fmt(v.value)} was paid to ${short(v.owner||'')}${v.payee_address_matches_owner===false?' (the address in the proof does not match)':''}.`;
 }catch(e){window.v2Verified={error:String(e)};o.textContent='Not verified';}
}
function showBalance(balance,error){
 $('#scan').disabled=false;
 if(error){$('#balance-total').textContent='Unavailable';return;}
 const assetId=Number(config?.deployment?.asset_id??1);
 const totals=balance.totals.length?balance.totals:[{asset:assetId,value:'0'}];
 if(totals.length===1&&Number.isSafeInteger(Number(totals[0].value)))balanceUi.set(Number(totals[0].value),display?display.symbol:'units',fmtNum);
 else balanceUi.text(totals.map(t=>`${BigInt(t.value).toLocaleString()}`).join(' / '));
 window.hiddenBalance=balance;heldNotes=filterSpendableDisplayNotes(balance.notes);capText();
 {const vs=heldNotes.map(n=>n.value);setLimit('payment',maxPayable(vs,relay?.transfer||0));setLimit('withdrawal',maxPayable(vs,relay?.withdrawal||0));}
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
 else if(name==='deposit'){const n=pending?.amount;knownLinkedAddresses=recordLinkedAddress(window.localStorage,connected);receipt({title:'Shielded',text:`Shielded ${fmt(n)}.`,see:'The amount and your account are visible on Solana.',fee:false});depositLimit();}
 else if(name==='payment'){const n=pending.amount;const selfUsed=!!data?.self_submitted;receipt({title:'Sent',text:`Sent ${fmt(n)} to ${pending.to}, privately.`,see:selfUsed?'Amount and recipient are hidden. Your Solana paying address is visible on chain because you submitted this payment yourself.':'A private payment happened. Amount, sender and recipient are hidden.',fee:true});}
 else if(name==='withdrawal'){const n=pending.amount;const selfUsed=!!data?.self_submitted;const destPaid=!!data?.destination_pays;receipt({title:'Sent',text:`Sent ${fmt(n)} to ${pending.to}. The amount and recipient are visible on Solana.`,see:selfUsed?(destPaid?`${fmt(n)} went to ${pending.to}. The destination address paid its own Solana fee.`:`${fmt(n)} went to ${pending.to}. The amount, recipient, and your paying address are visible on Solana.`):`${fmt(n)} went to ${pending.to}. The amount and recipient are visible on Solana.`,fee:true});depositLimit();}
 else if(name==='scan'){
  const idx=Number(String($('#scan-select').value).split(':')[1]||0);
  const v=receivedBannerAmount(data,idx,seen);
  if(v!==null){const r=$('#received');r.textContent=`You received ${fmt(v)}`;r.hidden=false;}
  else if(!(data&&data.value>0&&data.status!=='shadowed'&&data.status!=='spent'&&!data.spent))$('#received').hidden=true;
  view('home');
 }
}
let syncP=null;
// Payment splitting (client R13). When no single note covers amount + fee but the notes together do, the payment
// is sent as several ordinary payments after one approval of the whole plan; split.js documents the selection
// rule. A journal of the plan lives in the wallet's encrypted store, so a reload or a crash between parts can be
// resumed. Nothing is resent automatically: a part whose outcome is unknown blocks the next one until a scan
// shows its note spent.
let splitActive=false,splitJournal=null;
const pickRecipient=r=>r&&{owner:r.owner,view_public:r.view_public,xwing_public:r.xwing_public,address:r.address};
function currentRecipient(opts){
 const rv=$('#recipient-select').value,pickIdx=v=>Number(String(v).split(':')[1]);
 return opts.recipient?opts.recipient:rv==='address'?{owner:parsedRecipient.ownerHex,xwing_public:parsedRecipient.xwingPublicHex,address:parsedRecipient.address}:accounts[pickIdx(rv)];
}
async function flowCall(stepName,extra={},{waitSync=true}={}){
 if(waitSync&&syncP)await syncP.catch(()=>{});
 const worker=new Worker('./worker.js?flow',{type:'module'});
 return await new Promise((resolve,reject)=>{
  worker.onmessage=({data})=>{
   if(data.ui||data.balance_progress||data.phase)return;
   worker.terminate();
   if(data.error)reject(Error(data.error));else resolve(data);
  };
  worker.onerror=e=>{worker.terminate();reject(Error(e.message));};
  worker.postMessage({op:'flow',step:stepName,endpoint:config.endpoint,connected,run,role,identity:accounts[0],relayer:relay?.base,fees:relay&&{payout:relay.payout,transfer:relay.transfer,withdrawal:relay.withdrawal,deposit_sponsor:relay.deposit_sponsor},config:{deployment:config.deployment},...extra});
 });
}
function showSplitPlan(plan,kind){
 const left=plan.parts.filter(p=>p.state!=='settled'),n=left.length;
 $('#split-title').textContent=`Send ${fmt(plan.remaining_amount)} in ${n} payments`;
 const ol=$('#split-parts');ol.replaceChildren();
 for(const p of left){const li=document.createElement('li');li.textContent=`${fmt(p.amount)}, fee ${fmt(p.fee)}`;ol.append(li);}
 $('#split-total').textContent=`Fees ${fmt(plan.total_fees)} in total. ${fmt(plan.remaining_amount+plan.total_fees)} leaves your balance.`;
 $('#split-privacy').textContent=kind==='withdrawal'
  ?`Your ${n} withdrawals appear on Solana one after another, each with its own transaction and fee.`
  :`The recipient receives ${n} separate notes, and an observer sees ${n} payments close together.`;
 $('#split-confirm').textContent=`Send ${n} payments`;
 view('split');
}
const splitChoice=()=>new Promise(res=>{$('#split-confirm').onclick=()=>res(true);$('#split-cancel').onclick=()=>res(false);});
async function runSplitParts(plan,name,rcp){
 const n=plan.parts.length;let failed=null;const settled=[],results=[];
 splitActive=true;window.splitReport=null;
 try{
  for(let i=0;i<n;i++){
   const p=plan.parts[i];
   if(p.state==='settled'){settled.push(i+1);continue;}
   status.textContent=`Payment ${i+1} of ${n}`;
   await step(name,{amount:p.amount,recipient:rcp,split:{plan_id:plan.id,index:i}});
   const res=window.demoResult;
   if(!res||res.error){failed={index:i,error:res?.error||'no result'};break;}
   settled.push(i+1);results.push({part:i+1,verify_cu:res.verify_cu,proof_bytes:res.proof_bytes});
  }
 }finally{splitActive=false;}
 const sentAmount=plan.parts.reduce((a,p,i)=>a+(settled.includes(i+1)?p.amount:0),0),left=plan.amount-sentAmount;
 window.splitReport={parts:n,settled,results,remaining_amount:failed?left:0,error:failed?failed.error:null,stopped_at:failed?failed.index+1:null};
 if(!failed){
  splitJournal=null;renderSplitBanner();
  receipt({title:'Sent',text:`Sent ${fmt(plan.amount)} in ${n} payments${name==='payment'?', privately':''}.`,
   see:name==='payment'?`${n} private payments happened close together. Amounts, sender and recipient are hidden, and the recipient received ${n} notes.`:`${n} withdrawals to the same address appeared on Solana close together.`,fee:true});
  if(name==='withdrawal')depositLimit();
  return;
 }
 status.textContent=`Stopped: ${failed.error}`;
 receipt({title:'Stopped',text:`${settled.length} of ${n} payments were sent (${fmt(sentAmount)}). ${fmt(left)} was not sent. Nothing is resent automatically.`,
  see:failed.error,fee:true});
 try{splitJournal=(await flowCall('split-status')).split||null;}catch{}
 renderSplitBanner();
}
async function splitFlow(name,amount,dest,opts){
 if(busy||splitActive)return;
 splitActive=true;window.demoResult=null;
 let proposal;
 try{
  const rcp=name==='payment'?pickRecipient(currentRecipient(opts)):null;
  const label=name==='payment'?$('#recipient-select').selectedOptions[0]?.textContent.split(' ·')[0]||'':short(dest.owner);
  status.textContent='Planning payments…';
  proposal=await flowCall('plan',{kind:name==='withdrawal'?'withdrawal':'payment',amount,to:label,recipient:rcp,destination:dest||null});
  if(proposal.single){splitActive=false;status.textContent='';return step(name,{...opts,nosplit:true});}
  const plan=proposal.split;status.textContent='';
  showSplitPlan(plan,name);
  if(!await splitChoice()){status.textContent='Cancelled. Nothing was sent.';view('send');splitActive=false;return;}
  splitActive=false;
  pending={amount,to:label};
  await runSplitParts(plan,name,rcp);
 }catch(error){
  splitActive=false;window.demoResult={error:String(error)};status.textContent=`Stopped: ${error.message}`;view('send');
 }
}
function renderSplitBanner(){
 const el=$('#split-banner');if(!el)return;
 if(!splitJournal){el.hidden=true;return;}
 const j=splitJournal,left=j.parts.filter(p=>p.state!=='settled').length;
 $('#split-banner-text').textContent=`An earlier payment of ${fmt(j.amount)} was split into ${j.parts.length} payments, and ${left} ${left===1?'is':'are'} still to send (${fmt(j.remaining_amount)}).${j.unknown_parts?.length?' One of them may still be settling; resume after a few minutes.':''}`;
 el.hidden=false;
}
async function checkSplit(){
 try{splitJournal=(await flowCall('split-status',{},{waitSync:false})).split||null;}catch{splitJournal=null;}
 renderSplitBanner();
}
async function resumeSplit(){
 if(!splitJournal||busy||splitActive)return;
 const j=splitJournal,name=j.kind==='withdrawal'?'withdrawal':'payment';
 if(name==='withdrawal'){
  if(!j.destination?.owner){status.textContent='The destination of this payment was not saved';return;}
  $('#pay-type').value='wallet';payType();
  const ds=$('#destination-select');ds.value='paste';ds.dispatchEvent(new Event('change'));
  const pa=$('#paste-address');pa.value=j.destination.owner;pa.dispatchEvent(new Event('input'));
 }
 showSplitPlan(j,name);
 if(!await splitChoice()){view('home');return;}
 pending={amount:j.amount,to:j.to};
 await runSplitParts(j,name,j.recipient);
}
async function discardSplit(){
 if(busy||splitActive)return;
 try{await flowCall('split-abandon');}catch(error){status.textContent=`Could not discard: ${error.message}`;return;}
 splitJournal=null;renderSplitBanner();status.textContent='The unfinished payment was discarded. Notes that were not spent stay in your balance.';
}
$('#split-resume').addEventListener('click',()=>{void resumeSplit();});
$('#split-discard').addEventListener('click',()=>{void discardSplit();});
window.splitState=()=>({active:splitActive,journal:splitJournal});
async function step(name,opts={}){
 if(keyState?.mode==='watch'&&['deposit','payment','withdrawal'].includes(name)){status.textContent='This watch-only wallet cannot send or deposit';window.demoResult={error:'watch-only wallet cannot spend'};return;}
 if(syncP&&!opts.background){
  if(name==='balance')return syncP;
  if(name!=='identity'){const was=status.textContent;status.textContent='Syncing your balance…';await syncP.catch(()=>{});if(status.textContent==='Syncing your balance…')status.textContent=was==='Syncing your balance…'?'':was;}
 }
 const bg=!!opts.background;
 let amount;if(AMT[name]){if(opts.amount===undefined&&!validate(name))return;amount=opts.amount??amountOf(name);}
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
  if(opts.recipient){}
  else if(rv==='address'){if(!parsedRecipient){status.textContent='Enter a valid Aspis address';return;}}
  else if(!/^acct:\d+$/.test(rv)){status.textContent='Choose a recipient';return;}
 }
 if(splitActive&&!opts.split)return;
 if(!opts.split&&!bg&&!opts.nosplit&&(name==='payment'||(name==='withdrawal'&&dest))){
  const fee=name==='withdrawal'?(relay?.withdrawal||0):(relay?.transfer||0),vs=heldNotes.map(x=>x.value);
  if(vs.length&&amount+fee>Math.max(...vs)&&maxPayable(vs,fee)>=amount)return splitFlow(name,amount,dest,opts);
 }
 let stepRelay=null,stepSelfSubmit=false,stepFundingPayer=connected,stepDestPays=false;
 if(name==='payment'||name==='withdrawal'){
  const plan=await resolveSendSubmissionPlan(name,dest?.owner||null,opts);
  if(!plan)return;
  stepRelay=plan.relay;stepSelfSubmit=plan.selfSubmit;stepFundingPayer=plan.fundingPayer;stepDestPays=plan.destPays;
  relay=stepRelay;relayedMode=!stepSelfSubmit&&!!stepRelay;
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
      await init({module_or_path:await getWasmModule()});const a=data.approval;
      const expected=unhex(a.message);
      if(++signatures!==1)throw Error('second provider signature refused');
      if(a.kind==='self-submit-fund'){
       const wantSigner=a.funding_payer||connected;
       if(a.format!=='v0'||!(a.lamports>0&&a.lamports<=600_000_000))throw Error('self-submit funding terms invalid');
       ui.dispatch({t:'stage',id:'sign',state:'active',note:wantSigner===connected?'Waiting for your signature':'Waiting for destination wallet signature'});
       const tx=transaction(expected);
       let signed;
       if(typeof provider.signForAccount==='function'){
        signed=await provider.signForAccount(wantSigner,tx);
       }else{
        if(provider.publicKey?.toBase58()!==wantSigner){
         const c2=await provider.connect();const pk2=(c2?.publicKey||provider.publicKey)?.toBase58();
         if(pk2!==wantSigner)throw Error(`switch connected wallet to ${short(wantSigner)} to pay the fee`);
        }
        signed=await provider.signTransaction(tx);
       }
       ui.dispatch({t:'stage',id:'sign',state:'done'});
       worker.postMessage({op:'signed-approval',...checkedSigned(signed,expected,wantSigner,bridge_verify),funding_payer:wantSigner,message:a.message,provider_signatures:signatures});
      }else{
       if(a.connected!==connected||provider.publicKey?.toBase58()!==connected)throw Error('wallet account changed');
       const expectedSource=settings.source_token_account||settings.source;
       if(a.kind!=='deposit'||a.value!==amount||a.source!==expectedSource||a.format!=='v0')throw Error('deposit terms changed');
       ui.dispatch({t:'stage',id:'sign',state:'active',note:'Waiting for your signature'});
       const tx=transaction(expected);
       const signed=await provider.signTransaction(tx);ui.dispatch({t:'stage',id:'sign',state:'done'});if(provider.publicKey?.toBase58()!==connected)throw Error('wallet account changed');
       worker.postMessage({op:'signed-approval',...checkedDeposit(signed,expected,connected,bridge_verify),provider_signatures:signatures});
      }
     }catch(error){worker.postMessage({op:'signed-approval',error:String(error)});}return;
    }
    if(data.ui){ui.dispatch(data.ui);return;}
    if(data.balance_progress||data.phase)return;
    const bgCleanup=data._bg_cleanup;delete data._bg_cleanup;
    worker.terminate();
    if(data.error){if(name==='scan'&&data.balance&&/No unspent received note/.test(data.error)){showBalance(data.balance);window.demoResult={...data,error:undefined,empty:true,value:0};afterStep('scan',{value:0});resolve();return;}reject(Error(`${data.error} ${data.adapter_error||''}`));return;}
    const reveal=()=>{if(data.balance||data.balance_error)showBalance(data.balance,data.balance_error);if(data.history)renderHistory(data.history);};
    if(bg){window.syncResult={...data,click_seconds:(performance.now()-started)/1000};}else{window.demoResult={...data,click_seconds:(performance.now()-started)/1000};window.flowResults[name]=window.demoResult;}
    pending&&(pending.seconds=data.step_seconds);
    const after=opts.split?()=>wallet('idle'):afterStep;
    if(flowUi)ui.finish({seconds:data.step_seconds,signatures:data.provider_signatures,amount:name==='withdrawal'?data.settlement?.withdrawn:undefined,amountText:name==='withdrawal'&&data.settlement?.withdrawn!==undefined?fmt(data.settlement.withdrawn):undefined}).then(()=>{reveal();after(name,data);});else{reveal();after(name,data);}
    result.textContent=`${name} · ${data.step_seconds.toFixed(1)} s`;resolve();
    if(bgCleanup?.kind==='kora-close'&&bgCleanup.relay&&bgCleanup.wire_b64){
     fetch(bgCleanup.relay,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({jsonrpc:'2.0',id:1,method:'signAndSendTransaction',params:{transaction:bgCleanup.wire_b64,signer_key:bgCleanup.kora_signer,respond_after:'confirmed'}})}).catch(()=>{});
    }else if(bgCleanup?.kind==='self-recover'){
     setTimeout(()=>{
      try{
       const rw=new Worker('./worker.js?flow',{type:'module'});
       rw.onmessage=()=>rw.terminate();rw.onerror=()=>rw.terminate();
       rw.postMessage({op:'flow',step:'recover-session-bg',endpoint:config.endpoint,connected,run,role,identity,config:{deployment:config.deployment}});
      }catch{}
     },50);
    }
   };
   worker.onerror=e=>{worker.terminate();reject(Error(e.message));};
   const pickIdx=v=>Number(String(v).split(':')[1]);
   const identity=accounts[name==='scan'?pickIdx($('#scan-select').value):0];
   const rv=$('#recipient-select').value;
   const rcp=name==='payment'?currentRecipient(opts):undefined;
   worker.postMessage({op:'flow',coin:params.get('provider')==='test'?params.get('coin'):null,payees_add:opts.payees||null,step:name,endpoint:config.endpoint,connected,funding_payer:stepFundingPayer,destination_pays:stepDestPays,run,role,amount,identity,destination:dest,self_submit:stepSelfSubmit,relayer:stepRelay?.base||null,relay_protocol:stepRelay?.protocol||null,kora_signer:stepRelay?.kora_signer||null,relay_paid_gateway:!!stepRelay?.paid_gateway,fees:stepRelay&&{payout:stepRelay.payout,transfer:stepRelay.transfer,withdrawal:stepRelay.withdrawal,deposit_sponsor:stepRelay.deposit_sponsor},recipient:rcp&&{owner:rcp.owner,view_public:rcp.view_public,xwing_public:rcp.xwing_public,address:rcp.address},rpc_destination_fallback:name==='withdrawal'&&(()=>{const e=$('#rpc-dest-optin');return !!e&&e.checked;})(),threads:params.get('threads')?Number(params.get('threads')):undefined,force_single:params.get('no_sab')==='1',config:{...settings,deployment:config.deployment},split:opts.split,test_fail_part:params.get('provider')==='test'&&params.get('split_fail_part')?Number(params.get('split_fail_part')):undefined});
  });
 }catch(error){if(['deposit','payment','withdrawal'].includes(name))ui.fail(error.message);if(name==='scan')balanceUi.text('Unavailable');if(bg){window.syncResult={error:String(error)};balanceUi.text('Unavailable');}else window.demoResult={error:String(error)};status.textContent=`Stopped: ${error.message}`;if(['deposit','payment','withdrawal'].includes(name)&&!opts.split){setTimeout(()=>view(name==='deposit'?'shield':'send'),1500);}}
 finally{busy=false;button.removeAttribute('aria-busy');if(name==='balance')button.disabled=false;if(window.demoResult?.error&&AMT[name])validate(name);}
}
const REQUIRED_SELF_SUBMIT_LAMPORTS=180_000_000;
function activeRelayerFor(kind){
 if(relayerPrefs.mode==='self')return null;
 if(kind==='withdrawal'){
  if(relayerPrefs.withdrawalFeeChoice!=='relayer')return null;
  return relayerResolution.cheapestWithdrawal||null;
 }
 return relayerResolution.cheapestTransfer||null;
}
function renderSubmissionUi(){
 const wallet=$('#pay-type')?.value==='wallet';
 const activeR=activeRelayerFor(wallet?'withdrawal':'payment');
 const sm=$('#submit-mode');if(sm)sm.value=relayerPrefs.mode;
 const wf=$('#withdrawal-fee-choice');if(wf)wf.value=relayerPrefs.withdrawalFeeChoice;
 const rl=$('#relayer-list');if(rl&&document.activeElement!==rl)rl.value=relayerPrefs.urls.join('\n');
 const pAdv=$('#relayer-privacy');
 if(pAdv){
  if(relayerPrefs.withdrawalFeeChoice==='connected'&&shouldShowWithdrawalLinkageWarning({feePayer:connected,knownLinkedAddresses})){
   pAdv.textContent=WITHDRAWAL_LINKAGE_WARNING;pAdv.hidden=false;
  }else if(relayerPrefs.withdrawalFeeChoice==='destination'){
   pAdv.textContent=WITHDRAWAL_DEST_PAYS_NOTE;pAdv.hidden=false;
  }else if(relayerPrefs.mode==='self'||!relayerResolution.cheapestTransfer){
   pAdv.textContent=PRIVACY_SELF_SUBMIT_NOTE;pAdv.hidden=false;
  }else{pAdv.hidden=true;}
 }
 const pSend=$('#send-self-privacy');
 if(pSend){
  if(!wallet&&!activeR){
   pSend.textContent=PRIVACY_SELF_SUBMIT_NOTE;pSend.hidden=false;
  }else if(wallet&&relayerPrefs.withdrawalFeeChoice==='connected'&&shouldShowWithdrawalLinkageWarning({feePayer:connected,knownLinkedAddresses})){
   pSend.textContent=WITHDRAWAL_LINKAGE_WARNING;pSend.hidden=false;
  }else if(wallet&&relayerPrefs.withdrawalFeeChoice==='destination'){
   pSend.textContent=WITHDRAWAL_DEST_PAYS_NOTE;pSend.hidden=false;
  }else{pSend.hidden=true;}
 }
 const st=$('#relayer-status');
 if(st){
  if(relayerPrefs.mode==='self')st.textContent='Manual mode: submitting payments yourself (no relayer).';
  else if(relayerResolution.feeCapExceeded){
   const cap=relayerResolution.cap??DEFAULT_MAX_RELAYER_FEE;
   st.textContent=`Automatic: all ${relayerResolution.responsive.length} responsive relayer(s) exceed the ${fmt(cap)} fee cap (transfers fall back to self-submit; withdrawals will prompt).`;
  }else if(relayerResolution.responsive?.length&&relayerResolution.cheapestTransfer){
   const r=relayerResolution.cheapestTransfer;
   st.textContent=`Automatic: ${relayerResolution.responsive.length} relayer(s) online · cheapest ${r.base} (${r.protocol}, fee ${fmt(r.transfer)} / ${fmt(r.withdrawal)})`;
  }else if(relayerResolution.fallback){
   st.textContent=`Automatic: all ${relayerResolution.tried.length} configured relayer(s) unreachable (transfers fall back to self-submit; withdrawals will prompt).`;
  }else{st.textContent='Automatic: no relayers configured (transfers self-submit; withdrawals will prompt).';}
 }
 window.v2SubmissionState={
  mode:relayerPrefs.mode,
  withdrawal_fee_choice:relayerPrefs.withdrawalFeeChoice,
  resolved_mode:relayerResolution.mode,
  relayer:relayerResolution.cheapestTransfer?.base||null,
  relayer_protocol:relayerResolution.cheapestTransfer?.protocol||null,
  withdrawal_relayer:relayerResolution.cheapestWithdrawal?.base||null,
  responsive_count:relayerResolution.responsive?.length||0,
  fallback:!!relayerResolution.fallback,
  tried:relayerResolution.tried||[],
  configured:relayerPrefs.urls,
  known_linked:knownLinkedAddresses,
  privacy_note:(!activeR)?PRIVACY_SELF_SUBMIT_NOTE:null,
 };
}
async function refreshRelayerTarget(){
 const assetId=Number(config?.deployment?.asset_id??1);
 relayerResolution=await resolveSubmissionTarget({relayers:relayerPrefs.urls,mode:relayerPrefs.mode,assetId,kind:'payment',maxRelayerFee:DEFAULT_MAX_RELAYER_FEE});
 const wallet=$('#pay-type')?.value==='wallet';
 relay=activeRelayerFor(wallet?'withdrawal':'payment');
 relayedMode=!!relay;
 renderSubmissionUi();
 if(heldNotes.length){const vs=heldNotes.map(n=>n.value);setLimit('payment',maxPayable(vs,relayerResolution.cheapestTransfer?.transfer||0));setLimit('withdrawal',maxPayable(vs,relayerResolution.cheapestWithdrawal?.withdrawal||0));}
 capText();
 $('#pay-fee').textContent=relay?`Fee ${fmt(wallet?relay.withdrawal:relay.transfer)}`:(wallet?'No relayer reachable (choose fee option on send)':'Pool fee 0 (you pay Solana transaction fees and temporary rent)');
 validate(wallet?'withdrawal':'payment');
}
async function checkAccountLamports(addr){
 try{
  const r=await fetch(config.endpoint,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({jsonrpc:'2.0',id:1,method:'getBalance',[ 'params' ]:[addr,{commitment:'confirmed'}]})});
  const j=await r.json();return Number(j?.result?.value||0);
 }catch{return 0;}
}
function openWithdrawalFallbackDialog({destOwner,destBalance,connectedLinked}){
 return new Promise(resolve=>{
  const dlg=$('#withdrawal-fallback-dialog');
  const warn=$('#wd-dlg-warning'),dnote=$('#wd-dlg-dest-note');
  const bRetry=$('#wd-dlg-retry'),bDest=$('#wd-dlg-dest'),bConn=$('#wd-dlg-connected'),bCancel=$('#wd-dlg-cancel');
  const destCanPay=!!destOwner&&destBalance>=REQUIRED_SELF_SUBMIT_LAMPORTS;
  warn.textContent=WITHDRAWAL_LINKAGE_WARNING;
  warn.hidden=!connectedLinked;
  bConn.textContent=connectedLinked?`Pay the fee from ${short(connected)} (links it to the destination)`:`Pay the fee from ${short(connected)}`;
  bDest.hidden=!destCanPay;
  dnote.textContent=WITHDRAWAL_DEST_PAYS_NOTE;
  dnote.hidden=!destCanPay;
  dlg.hidden=false;
  window.v2WithdrawalDialog={open:true,dest_can_pay:destCanPay,dest_balance:destBalance,linkage_warning_visible:connectedLinked,connected_label:bConn.textContent};
  const done=choice=>{dlg.hidden=true;window.v2WithdrawalDialog={open:false,choice,dest_can_pay:destCanPay,linkage_warning_visible:connectedLinked};bRetry.onclick=bDest.onclick=bConn.onclick=bCancel.onclick=null;activeWithdrawalFallbackDialog=null;resolve(choice);};
  activeWithdrawalFallbackDialog=done;
  bRetry.onclick=()=>done('retry');
  bDest.onclick=()=>done('destination');
  bConn.onclick=()=>done('connected');
  bCancel.onclick=()=>done('cancel');
 });
}
async function resolveSendSubmissionPlan(name,destOwner,opts){
 if(opts.forceSubmissionPlan)return opts.forceSubmissionPlan;
 if(name==='payment'){
  if(relayerPrefs.mode==='self')return {relay:null,selfSubmit:true,fundingPayer:connected,destPays:false};
  await refreshRelayerTarget();
  if(relayerResolution.cheapestTransfer)return {relay:relayerResolution.cheapestTransfer,selfSubmit:false,fundingPayer:connected,destPays:false};
  return {relay:null,selfSubmit:true,fundingPayer:connected,destPays:false};
 }
 // Withdrawal: respect explicit Advanced choice, or Automatic with interactive relayer-down dialog.
 if(relayerPrefs.withdrawalFeeChoice==='destination'){
  if(!destOwner){status.textContent='Choose a destination address first';return null;}
  return {relay:null,selfSubmit:true,fundingPayer:destOwner,destPays:true};
 }
 if(relayerPrefs.withdrawalFeeChoice==='connected'||relayerPrefs.mode==='self'){
  return {relay:null,selfSubmit:true,fundingPayer:connected,destPays:destOwner===connected};
 }
 while(true){
  await refreshRelayerTarget();
  if(relayerResolution.cheapestWithdrawal)return {relay:relayerResolution.cheapestWithdrawal,selfSubmit:false,fundingPayer:connected,destPays:false};
  const destBalance=destOwner?await checkAccountLamports(destOwner):0;
  const connectedLinked=shouldShowWithdrawalLinkageWarning({feePayer:connected,knownLinkedAddresses});
  const choice=await openWithdrawalFallbackDialog({destOwner,destBalance,connectedLinked});
  if(choice==='retry')continue;
  if(choice==='destination')return {relay:null,selfSubmit:true,fundingPayer:destOwner,destPays:true};
  if(choice==='connected')return {relay:null,selfSubmit:true,fundingPayer:connected,destPays:destOwner===connected};
  status.textContent='Withdrawal cancelled';
  return null;
 }
}
if($('#submit-mode'))$('#submit-mode').addEventListener('change',async e=>{
 relayerPrefs={...relayerPrefs,mode:e.target.value==='self'?'self':'auto'};
 saveRelayerPrefs(window.localStorage,relayerPrefs);
 await refreshRelayerTarget();
});
if($('#withdrawal-fee-choice'))$('#withdrawal-fee-choice').addEventListener('change',async e=>{
 relayerPrefs={...relayerPrefs,withdrawalFeeChoice:e.target.value};
 saveRelayerPrefs(window.localStorage,relayerPrefs);
 await refreshRelayerTarget();
});
if($('#relayer-save'))$('#relayer-save').addEventListener('click',async()=>{
 const parsed=parseRelayerList($('#relayer-list').value);
 if(parsed.invalid.length){$('#relayer-status').textContent=`Ignored invalid endpoint(s): ${parsed.invalid.join(', ')}`;}
 relayerPrefs={...relayerPrefs,urls:parsed.urls};
 saveRelayerPrefs(window.localStorage,relayerPrefs);
 await refreshRelayerTarget();
});
if($('#relayer-reset'))$('#relayer-reset').addEventListener('click',async()=>{
 relayerPrefs={...relayerPrefs,urls:defaultRelayersForConfig(config),mode:'auto',withdrawalFeeChoice:'relayer'};
 saveRelayerPrefs(window.localStorage,relayerPrefs);
 await refreshRelayerTarget();
});
$('#connect').addEventListener('click',async()=>{
 if(preview){display=display||PREVIEW_DISPLAY;fakeAccounts();fillProfiles();return previewStep('identity');}
 const connectStart=performance.now();
 try{
  const response=await fetch('config.json',{cache:'no-store'});if(!response.ok)throw Error('runtime config unavailable');config=await response.json();validateEndpoint(config.endpoint);ui.setCluster({endpoint:config.endpoint,name:config.cluster||'localnet'});
  if(params.get('provider')==='test'){if(config.provider!=='test')throw Error('test provider not enabled');provider=await(await import('./provider-test.js')).testProvider({maxSignatures:role==='sender'?20:2});}else{provider=window.solflare;if(!provider)throw Error('Open this page with Solflare installed');}
  const connection=await provider.connect();connected=(connection?.publicKey||provider.publicKey)?.toBase58();if(!connected)throw Error('wallet account unavailable');
  display=config.display||null;
  if(display){for(const el of document.querySelectorAll('.token-line'))el.textContent=`${display.symbol} · ${config.cluster||'Solana'} · Aspis V2`;$('#deposit-amount').placeholder=`Amount (${display.symbol})`;$('#pay-amount').placeholder=`Amount (${display.symbol})`;}
  knownLinkedAddresses=loadLinkedAddresses(window.localStorage);
  relayerPrefs=loadRelayerPrefs(window.localStorage,config,params);
  await refreshRelayerTarget();
  await init({module_or_path:await getWasmModule()});
  keyState=await chooseKeyMode({params,provider,connected,signIn,verify:bridge_verify,pubkeyBytes:un58(connected),showView:view,status});
  sig=keyState.sig||null;window.v2KeyMode=keyState.mode;wallet('idle');await deriveAccounts();fillProfiles();setupKeyTools();
  view('home');$('#scan-select').hidden=false;$('#wallet-addr').textContent=short(connected);status.textContent='';balanceUi.text('Syncing…');
  await step('identity');if(window.demoResult&&!window.demoResult.error)window.demoResult.click_seconds=(performance.now()-connectStart)/1000;
  balanceUi.text('Syncing…');$('#balance-total').dataset.syncing='1';
  const t0=performance.now();syncP=step('balance',{background:true}).then(()=>checkSplit()).finally(()=>{delete $('#balance-total').dataset.syncing;window.syncSeconds=(performance.now()-t0)/1000;syncP=null;for(const n of Object.keys(AMT))validate(n);});
 }catch(error){status.textContent=`Failed: ${error.message}`;$('#connect').disabled=false;}
});
for(const [id,name] of [['deposit','deposit'],['prove','payment'],['scan','scan'],['withdraw','withdrawal']])$('#'+id).addEventListener('click',()=>preview?previewStep(name):step(name));
$('#open-shield').addEventListener('click',()=>{view('shield');});
$('#open-send').addEventListener('click',()=>{payType();view('send');});
for(const b of document.querySelectorAll('[data-back]'))b.addEventListener('click',()=>view('home'));
$('#receipt-done').addEventListener('click',()=>{view('home');if(preview)previewStep('scan');else step('balance');});
$('#scan-select').addEventListener('change',async()=>{if($('#scan-select').value==='new'){const n=await addAccount();fillProfiles();$('#scan-select').value=`acct:${n}`;}view('home');$('#received').hidden=true;if(preview)previewStep('scan');else step('scan');});
