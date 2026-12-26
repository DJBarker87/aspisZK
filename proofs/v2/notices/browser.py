"""Browser worker, invoice controls and optional fixed-interval polling."""
def apply(here, web, edit):
    (web / "feed.js").write_bytes((here / "feed.js").read_bytes())
    edit(web / "balance.js", 'const keys={...(scanState.ivk?',
         'const keys={page:scanState.page,mailbox:scanState.mailbox,...(scanState.ivk?')
    worker = web / "flow-worker.js"
    edit(worker, "import init,{native_vault_address", """import {broadcast,mailboxPage} from './feed.js';
import init,{notice_invoice,notice_packet,native_vault_address""")
    edit(worker, '    const refresh=async()=>{', """    const inbox=skey+'-mailbox';
    if(data.mailbox && (data.step!=='balance'||identity.scheme!=='tree-v1'||watch))
      throw Error('Notices require a tree wallet');
    const refresh=async()=>{""")
    edit(worker, '      balance=await scanBalance(', """      if(data.mailbox==='poll'){
       scanState.page=await mailboxPage(data.relayer);
       scanState.mailbox=secretBridge.load(inbox)||{};
       scanState.unresolved=[];
      }
      balance=await scanBalance(""")
    edit(worker, '      if(scanState?.after?.history)', """      if(data.mailbox==='poll'){
       secretBridge.store(inbox,scanState.after.mailbox);
       ui({t:'stage',id:'balance',state:'done'});
       return;
      }
      if(scanState?.after?.history)""")
    edit(worker, "    if(data.step==='balance'){await refresh();outcome={refreshed:true};}", """
    if(data.mailbox==='invoice'){
     const created=JSON.parse(notice_invoice(identity.master,JSON.stringify(data.config),JSON.stringify(secretBridge.load(inbox)||{})));
     secretBridge.store(inbox,created.state);
     outcome={invoice:created.invoice};
    }else if(data.step==='balance'){await refresh();outcome={refreshed:true};}""")
    edit(worker, "    if(!balance&&data.step!=='identity')", "    if(!balance&&!data.mailbox&&data.step!=='identity')")
    edit(worker, '      const body=payment.body()', """      const packet=data.step==='payment'&&data.notice
        ? notice_packet(data.notice,v.recipient_address,payment.request_hex()) : null;
      const body=payment.body()""")
    edit(worker, "      ui({t:'stage',id:'settle',state:'done'});", """      if(packet)outcome.notice_posted=await broadcast(relay,packet);
      ui({t:'stage',id:'settle',state:'done'});""")
    html = web / "index.html"
    edit(html, '<section id="v-home" class="view" hidden>', '''<section id="v-home" class="view" hidden>
 <details id="notices" hidden>
  <summary>Encrypted payment notices</summary>
  <p>Share both fields privately with the payer. Polling downloads the public mailbox. The service can see connection times and network addresses.</p>
  <button type="button" id="invoice" class="secondary">Create invoice</button>
  <label>Payment address<textarea id="invoice-address" readonly rows="2"></textarea></label>
  <label>Notice code<textarea id="invoice-code" readonly rows="2"></textarea></label>
  <button type="button" id="poll" class="secondary">Poll mailbox</button>
  <label><input type="checkbox" id="auto-poll"> Poll every minute while open</label>
  <p role="status" id="notice-result"></p>
 </details>''')
    edit(html, '  <input id="pq-address"', '''  <input id="notice-code" type="text" autocomplete="off" spellcheck="false" placeholder="Optional notice code (an1…)" aria-label="Notice code">
  <input id="pq-address"''')
    page = web / "page.js"
    edit(page, "let syncP=null;", """let syncP=null;
function mailbox(action){
 if(busy||syncP||!connected)return;
 $('#notice-result').textContent='Reading wallet…';
 void step('balance',{mailbox:action});
}
$('#invoice').onclick=()=>mailbox('invoice');
$('#poll').onclick=()=>mailbox('poll');
setInterval(()=>{if($('#auto-poll').checked)mailbox('poll');},60000);
""")
    edit(page, "  view('home');$('#scan-select').hidden=false;",
         "  $('#notices').hidden=accounts[0].scheme!=='tree-v1'||!relay||accounts[0].watch_only===true;\n  view('home');$('#scan-select').hidden=false;")
    edit(page, "   worker.postMessage({op:'flow',", """   worker.postMessage({op:'flow',mailbox:opts.mailbox,
    notice:name==='payment'&&!opts.recipient?$('#notice-code').value.trim():'',""")
    edit(page, "    const reveal=()=>", """    if(opts.mailbox){
     const output=$('#notice-result');
     if(data.invoice){
      $('#invoice-address').value=data.invoice.address;
      $('#invoice-code').value=data.invoice.notice;
      output.textContent=data.invoice.overflow?'Older invoices need a full scan.':'Invoice saved.';
     }else{
      const b=data.balance;
      const total=b.totals.map(t=>fmt(Number(t.value))).join(', ')||fmt(0);
      output.textContent=(b.provisional?'Provisional total ':'Full scan total ')+total+'. Refresh the wallet before spending.';
     }
     window.demoResult=data;
     resolve();return;
    }
    if(data.notice_posted!==undefined){
     $('#notice-code').value='';
     $('#notice-result').textContent=data.notice_posted?'Notice posted.':'Payment settled. Notice delivery failed. Ask the recipient to refresh.';
    }
    const reveal=()=>""")
    edit(page, " }catch(error){if(['deposit','payment','withdrawal'].includes(name))",
         " }catch(error){if(opts.mailbox)$('#notice-result').textContent='Mailbox scan failed. Refresh the wallet.';if(['deposit','payment','withdrawal'].includes(name))")
