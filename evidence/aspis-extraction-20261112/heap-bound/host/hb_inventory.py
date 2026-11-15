# Status: target not yet established. Annotate the syntax candidates of the LLBC closure after source/cfg review.
from pathlib import Path
import csv,sys
D=Path(sys.argv[1]);rows=[]
for program in ['verifier','pool']:
 for r in csv.DictReader((D/'graph'/program/'source-candidates.tsv').open(),delimiter='\t'):
  file=r['file'];line=int(r['line']);fn=r['function'];code=r['source'];last=fn.split('::')[-1];formula=None;note='successful deployed path'
  if '.clone()' in code:formula='0';note='Rc/reference-count, Copy/Range clone, or error-only clone; no allocation on a successful path'
  if '/trace.rs' in file:formula='0';note='trace collection cfg inactive at deployed features'
  if '/fast_pairing.rs' in file or last in ['push_k4','push_e4','push_e','final_message_at','query_weight_mle_pairs','prepared_claim_dot','digit_dot','perm_dot','libra_at']:formula='0';note='numeric accumulator push, not Vec::push'
  if last=='filled':formula='0 initially; try_reserve_exact(n): n*sizeof(T)';note='instantiations counted at callers; resize within exact reserved capacity; no shrink on boxing'
  if last=='coefficients':formula={165:'22*6*16 = 2112',166:'22*4*16 = 1408',167:'22*16 = 352'}.get(line)
  if last=='base_lanes_tight':formula={484:'26*16*8 = 3328',492:'26*4*16 = 1664'}.get(line)
  if last=='prepare_packed':formula='LOGICAL_SEMANTIC+LOGICAL_Y1 = 14759'
  if last=='claims':formula='3*29*16 = 1392' if 'filled(' in code else '0 additional; exact-capacity conversion'
  if last=='second_alpha':formula='32+224 = 256; pushes/extends remain within capacity'
  if last=='new' and file.endswith('/verifier.rs'):formula='sizeof(Prepared) = 588'
  if last=='batch_prefix_products':formula='5*q*4 = 440 at q=22' if 'with_capacity' in code else '0 additional; capacity already 5*q'
  if last=='batch_suffix_inverses':formula='5*q*4 = 440 at q=22'
  if last=='group_inverses':formula='q*5*4 = 440 at q=22' if 'with_capacity' in code else '0 additional; capacity already q'
  if last=='for_range':formula={191:'q*4 = 88',192:'q*5*4 = 440',202:'0 additional; reserved 5*q',203:'0 additional; reserved q',205:'0; Vec::new; empty branch not taken for q=22'}.get(line)
  if last=='box_from_parts':formula='sizeof(Weights) = 2116'
  if last=='boxed_at_point':formula='(64+16)*16 = 1280'
  if last=='evaluate_with_selectors':formula='103*16 = 1648'
  if last=='public_bytes':formula='one growing byte Vec; total capacities 8+16+32+64+128+256+512+1024+2048 = 4088';note='fixed frontiers/fields, both variants <2048; Vec::new itself allocates zero'
  mapping={'decode_master_box':'304','decode_checkpoint_box':'176','decode_lane_from_pool_release':'720','scan_proof_buffer':'680','asq8_common':'1576','transfer_statement_box':'1792','withdrawal_statement_box':'1792','authenticate_asq8_accounts':'752'}
  if program=='verifier' and last in mapping:formula=mapping[last]
  if last=='emit_result':formula='0 at d634; 792 at f753';note='removed by R2I-B; fixed [u8;792] returned at head'
  if last=='snapshot' and 'to_vec' in code:formula='length admitted before copy; seven lengths [55815+688,384,192,768,max(v1,256),max(v1,320),1768]; sum <=60191'
  if program=='pool':
   mapping={'decode_checkpoint_master_box_v1':'304','decode_checkpoint_lanes_box_v1':'8*720 = 5760; with_capacity(8); pushes and exact-capacity boxing add zero','decode_terminal_request_box_v1':'312','decode_terminal_master_box_v1':'304','decode_terminal_checkpoint_box_v1':'176','terminal_common_box_v1':'1576','transfer_terminal_statement_box_v1':'1792','withdrawal_terminal_statement_box_v1':'1792','terminal_result_bytes_box_v1':'792','decode_forest_initialization_box_v1':'200','genesis_lane_images_v1':'8*sizeof(pointer) = 64; eight pushes add zero','initialize_vault_account':'Vec data capacity 33; metas 2*34=68; clones of AccountInfo allocate zero','plan_legacy_deposit_transfer_from_identity_v1':'Vec data capacity 10; metas 4*34=136; pushes/extends within capacity','withdrawal_plan_from_checked_values_v1':'Vec data capacity 10; metas 4*34=136; pushes/extends within capacity'}
   if last in mapping and formula is None:formula=mapping[last]
   if file.endswith('/account_write.rs') and 'to_vec' in code:formula='post-CPI length: master384/lane768/checkpoint192/page8256/marker208/token165; see caller inventory and accounting';note='opaque boundary expanded from source; not arbitrary input data'
   if last=='forest_master_image_box_v1':formula='304' if line==2845 else '384'
   if last=='genesis_lane_image_box_v1':formula='720' if line==2872 else '768';note='eight calls at initialize'
   if last=='prepare_deposit_append_v1':formula={1095:'720',1102:'768',1107:'0; inactive deposit-invariant cfg'}.get(line)
   if last=='decode_deposit_lane_box_v1':formula='720' if line==1128 else '0; inactive deposit-invariant cfg'
   if last=='decode_terminal_lane_box_v1':formula='720' if line==1938 else '0; inactive non-source-invariant cfg'
   if last=='next_lane_image_box_v1':formula={2077:'720',2079:'768',2081:'0; inactive non-source-result-invariant cfg'}.get(line)
   if last=='plan_pair_forest_terminal_dispatch_v1':formula='request bytes 320'
   if last=='invoke_pair_forest_terminal_with_runtime_v1':
    if line==340:formula='7*34 = 238'
    elif line==424:formula='sizeof(decoded terminal result) = 784'
    elif line==425:formula='0 additional; exact-capacity Vec into Box<[u8]>'
    elif '.clone()' in code:formula='0; Rc clone; active infos is a stack array'
    else:formula='0; inactive cfg branch at deployed features'
   if last=='note_commitment':formula='18*sizeof(M31) = 72; pushes within capacity'
   if last=='append_digest':formula='0 additional; note_commitment capacity 18 already reserved'
  if formula is None:raise RuntimeError((program,file,line,fn,code))
  rows.append(dict(status='Status: target not yet established',program=program,file=file,line=line,function=fn,size_formula=formula,classification=note,source=code,path=r['path']))
with (D/'inventory.tsv').open('w') as f:
 w=csv.DictWriter(f,fieldnames=list(rows[0]),delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)
print('Status: target not yet established',len(rows),'source syntax sites classified; SDK expansion is in sdk-inventory.tsv')
