import CommonBlocks
noncomputable section
namespace V2.ClientProof.Round
open Aeneas Aeneas.Std V2.Funds.BoundedCollision
open Sound Sound.IOP Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete
open Perm (State24 state24OfArray StateCanonical digest24OfArray DigestCanonical digestOfState24)
open V2.ClientProof.Matrix
open V2.ClientProof (Words)
open V2.ClientProof.Construction
open V2.ClientProof.Interval (inc number more ended)
open AspisV2Client aspis_statement.pool_v1.f5w24_trace aspis_statement.pool_v1.f5w24_types aspis_statement.poseidon24
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option pp.maxSteps 140

structure AppendRecord (s : Snapshot) (pair : Words) (l r : Words) (occB : Bool)
    (after : PairVerifiedAfterstate24) (u : CTrace) : Prop where
  b33 : Slot u 33 (pairInit r occB) (leftRate l) (pairOut l r occB)
  b33Out : digestOfState24 (pairOut l r occB) = digest24OfArray pair
  levels : ∀ j < 20,
    let cur := appendVal s j 0#usize pair
    let next := appendVal s (j + 1) 0#usize pair
    if s.next_pair_index.val.testBit j = true then
      Slot u (34 + j) (nodeInit cur) (leftRate (Path.get s.frontier.val j))
        (nodeOut (Path.get s.frontier.val j) cur) ∧
      digestOfState24 (nodeOut (Path.get s.frontier.val j) cur) = digest24OfArray next
    else
      Slot u (34 + j) (nodeInit (Path.empty j)) (leftRate cur)
        (nodeOut cur (Path.empty j)) ∧
      digestOfState24 (nodeOut cur (Path.empty j)) = digest24OfArray next
  rootEq : after.next_root = appendVal s 20 0#usize pair
  carryEq : ∀ k < 20, s.next_pair_index.val.testBit k = false →
    (∀ j < k, s.next_pair_index.val.testBit j = true) →
    after.next_frontier.val[k]? = some (appendVal s k 0#usize pair)

theorem finishPaymentSlots (x : Input) (y z f : U32) (s : Snapshot) (t : CTrace)
    (l r : Words) (b : Bool) (g : Good t) (zt : ZeroTails t)
    (cl : DigestCanonical l) (cr : DigestCanonical r)
    (amt : Amounts x.value y z f) (bit : x.pair_leaf.second_occupied.val < P24) (hs : Live s) :
    ∃ pair v w u after out,
      write_pair_leaf_24 t 33#usize l r b = .ok (pair,v) ∧
      write_value_aux_24 v (Array.make 3#usize [x.value,y,z]) = .ok w ∧
      write_input_occupancy_24 w x.pair_leaf.second_occupied x.selected_second = .ok u ∧
      build_late_append_24 u s pair = .ok (.Ok after,out) ∧ Good out ∧ ZeroTails out ∧
      AppendRecord s pair l r b after out ∧
      PreservedBlocks t out (fun blk => 33 ≤ blk ∧ blk < 54) ∧
      PathPreserved t out (fun _ => False) := by
  obtain ⟨pair,v,hv,gv,cp,ep,eout33,sl33,aw33⟩ := pairLeafSlot t 33#usize l r b g (by decide)
    (cleanOfCanonical _ cl) (cleanOfCanonical _ cr)
  have ztv := zt.away aw33
  obtain ⟨cx,cy,cz,le⟩ := amountsSmall amt
  obtain ⟨w,hw,gw,plW,ppW⟩ := valueAuxBelow v (Array.make 3#usize [x.value,y,z]) gv
    (by simp [Clean,Array.make,Array.from_val,cx,cy,cz])
    (by intro a1 a2; simp [Array.index_usize,Array.make,Array.from_val]; rintro rfl rfl; exact le)
  have ztw := ztv.low plW
  obtain ⟨u,hu,gu,plU,ppU⟩ := occupancyBelow w x.pair_leaf.second_occupied x.selected_second gw bit
  have ztu := ztw.low plU
  obtain ⟨fr,out,app,run,gout,slots,_,hbF,pbApp,ppApp,ztApp⟩ := appendBothSlots s hs 20 0#usize s.frontier false u pair rfl gu cp
  have ztout := ztApp ztu
  have room : ¬s.next_pair_index ≥ 1048576#u64 := Nat.not_le.mpr hs.capacity
  have val := validateLive s hs
  unfold tree at val
  have hLate : build_late_append_24 u s pair =
      .ok (.Ok ⟨U64.wrapping_add s.next_pair_index 1#u64,appendVal s 20 0#usize pair,fr⟩,out) := by
    simp only [build_late_append_24,hs.sequence,bne_self_eq_false,Bool.false_eq_true,ite_false,
      val,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,IncrementalMerkleTree24.append_one,
      capacityEq,room,checked cp,ite_true,app,uncurry,lift,run,equal]
  change Away t v (16 * 33) at aw33
  change PreservedBlocks u out (fun blk => 34 + 0 ≤ blk ∧ blk < 54) at pbApp
  have pbVU : PreservedBlocks v u (fun _ => False) :=
    ((PreservedBlocks.ofLow plW).trans (PreservedBlocks.ofLow plU)).mono (by intro _ h; cases h <;> assumption)
  have pbVOut : PreservedBlocks v out (fun blk => 34 ≤ blk ∧ blk < 54) :=
    (pbVU.trans pbApp).mono (by intro blk h; rcases h with h|h; exact h.elim; omega)
  have pbAll : PreservedBlocks t out (fun blk => 33 ≤ blk ∧ blk < 54) :=
    ((PreservedBlocks.ofAway aw33).trans pbVOut).mono (by intro blk h; rcases h with h|h <;> omega)
  have ppAll : PathPreserved t out (fun _ => False) :=
    ((((PathPreserved.ofAway (by decide) aw33).trans ppW).trans ppU).trans ppApp).mono
      (by intro _ h; rcases h with ((h|h)|h)|h <;> exact h)
  refine ⟨pair,v,w,u,_,out,hv,hw,hu,hLate,gout,ztout,{
    b33 := sl33.preserved (by decide) pbVOut (by omega)
    b33Out := eout33.trans ep.symm
    levels := fun j hj => by simpa only [UScalar.ofNatCore_val_eq,Nat.sub_zero] using slots j (Nat.zero_le _) hj
    rootEq := rfl
    carryEq := fun k hk hkf hprev => by
      simpa only [UScalar.ofNatCore_val_eq,Nat.sub_zero] using hbF rfl k (Nat.zero_le _) hk hkf (fun j _ hj => hprev j hj)
  },pbAll,ppAll⟩

theorem writeOutputSlots {x : Input} {a dom : U32} {o : Construction.Output} {cm : Words}
    (h : OutputOpening x a o dom cm) (t : CTrace) (k : Usize) (d : Words)
    (g : Good t) (room : k.val + 1 < 57) (ca : a.val < P24) (cv : o.value.val < P24)
    (cc : Forest.clean cm) (cd : DigestCanonical d)
    (ed : digest24OfArray d = ClientProof.squeeze (nf x.nullifier_key x.salt) dom.val) :
    let xs := o.owner_key.val ++ d.val ++ [o.value, a]
    let mid := Perm.permute24 (absorb (ClientProof.initial 0x41530003 22) xs 0 14)
    ∃ inp u, note_input_24 o.owner_key d o.value a = .ok inp ∧
      write_sponge_24 t k aspis_statement.spend.DOMAIN_NOTE inp.to_slice = .ok (cm,u) ∧
      Good u ∧
      Slot u k.val (ClientProof.initial 0x41530003 22) (fun j => wordAt xs j) mid ∧
      Slot u (k.val + 1) mid (fun j => if j < 8 then wordAt xs (14 + j) else 0) (sponge 0x41530003 xs) ∧
      digestOfState24 (sponge 0x41530003 xs) = digest24OfArray cm ∧
      PreservedBlocks t u (fun blk => blk = k.val ∨ blk = k.val + 1) ∧
      PathPreserved t u (fun _ => False) ∧ (ZeroTails t → ZeroTails u) := by
  dsimp only
  obtain ⟨inp,y,u,hi,hw,gu,cy,ey,sl1,sl2,pb,pp,zt⟩ := writeNoteSlots t k o.owner_key d o.value a g room h.key cd cv ca
  have eqCm : y = cm := sameWords cy (cleanPublic cc) (ey.trans (h.commitment d cd ed))
  rw [eqCm] at hw
  exact ⟨inp,u,hi,hw,gu,sl1,sl2,h.commitment d cd ed,pb,pp,zt⟩

structure TransferBlocks (p : PrivateTransferPublic24) (x : Input) (r c : Construction.Output) (s : Snapshot)
    (after : PairVerifiedAfterstate24) (u : CTrace)
    (owner dCh dRec pair : Words) (chSaltSt recSaltSt : State24) : Prop where
  common : CommonRecord owner x p.asset_id p.anchor_root p.nullifier u
  b29 : Slot u 29 (nf x.nullifier_key x.salt) (fun j => if j = 0 then (0x41530007 : M24) else 0) chSaltSt
  dChEq : digest24OfArray dCh = ClientProof.packed chSaltSt
  b32 : Slot u 32 (nf x.nullifier_key x.salt) (fun j => if j = 0 then (0x41530008 : M24) else 0) recSaltSt
  dRecEq : digest24OfArray dRec = ClientProof.packed recSaltSt
  b27 : let xs := r.owner_key.val ++ dRec.val ++ [r.value, p.asset_id]
    Slot u 27 (ClientProof.initial 0x41530003 22) (fun j => wordAt xs j)
      (Perm.permute24 (absorb (ClientProof.initial 0x41530003 22) xs 0 14))
  b28 : let xs := r.owner_key.val ++ dRec.val ++ [r.value, p.asset_id]
    Slot u 28 (Perm.permute24 (absorb (ClientProof.initial 0x41530003 22) xs 0 14))
      (fun j => if j < 8 then wordAt xs (14 + j) else 0) (sponge 0x41530003 xs)
  b28Out : digestOfState24 (sponge 0x41530003 (r.owner_key.val ++ dRec.val ++ [r.value, p.asset_id])) =
    digest24OfArray p.recipient_commitment
  b30 : let xs := c.owner_key.val ++ dCh.val ++ [c.value, p.asset_id]
    Slot u 30 (ClientProof.initial 0x41530003 22) (fun j => wordAt xs j)
      (Perm.permute24 (absorb (ClientProof.initial 0x41530003 22) xs 0 14))
  b31 : let xs := c.owner_key.val ++ dCh.val ++ [c.value, p.asset_id]
    Slot u 31 (Perm.permute24 (absorb (ClientProof.initial 0x41530003 22) xs 0 14))
      (fun j => if j < 8 then wordAt xs (14 + j) else 0) (sponge 0x41530003 xs)
  b31Out : digestOfState24 (sponge 0x41530003 (c.owner_key.val ++ dCh.val ++ [c.value, p.asset_id])) =
    digest24OfArray p.change_commitment
  app : AppendRecord s pair p.recipient_commitment p.change_commitment true after u

structure WithdrawalBlocks (p : WithdrawalPublic24) (x : Input) (c : Construction.Output) (s : Snapshot)
    (after : PairVerifiedAfterstate24) (u : CTrace)
    (owner dCh pair : Words) (chSaltSt : State24) : Prop where
  common : CommonRecord owner x p.asset_id p.anchor_root p.nullifier u
  b27 : Slot u 27 (fun _ => 0) (fun _ => 0) (Perm.permute24 (fun _ => 0))
  b28 : Slot u 28 (fun _ => 0) (fun _ => 0) (Perm.permute24 (fun _ => 0))
  b29 : Slot u 29 (nf x.nullifier_key x.salt) (fun j => if j = 0 then (0x41530007 : M24) else 0) chSaltSt
  dChEq : digest24OfArray dCh = ClientProof.packed chSaltSt
  b30 : let xs := c.owner_key.val ++ dCh.val ++ [c.value, p.asset_id]
    Slot u 30 (ClientProof.initial 0x41530003 22) (fun j => wordAt xs j)
      (Perm.permute24 (absorb (ClientProof.initial 0x41530003 22) xs 0 14))
  b31 : let xs := c.owner_key.val ++ dCh.val ++ [c.value, p.asset_id]
    Slot u 31 (Perm.permute24 (absorb (ClientProof.initial 0x41530003 22) xs 0 14))
      (fun j => if j < 8 then wordAt xs (14 + j) else 0) (sponge 0x41530003 xs)
  b31Out : digestOfState24 (sponge 0x41530003 (c.owner_key.val ++ dCh.val ++ [c.value, p.asset_id])) =
    digest24OfArray p.change_commitment
  b32 : Slot u 32 (fun _ => 0) (fun _ => 0) (Perm.permute24 (fun _ => 0))
  app : AppendRecord s pair p.change_commitment (Array.repeat 10#usize aspis_core.field.M31.ZERO) false after u

open f5w24_prover.client_wallet in
theorem transferSlots (p : PrivateTransferPublic24) (x : Input) (r c : Construction.Output) (s : Snapshot)
    (l : U8) (n : U64) (h : Send p x r c s) :
    ∃ t after owner dCh dRec pair chSaltSt recSaltSt,
      transfer p x r c s l n = .ok (.Ok (t,⟨.PrivateTransfer p,⟨s,after,l,n⟩⟩)) ∧
      TransferBlocks p x r c s after t owner dCh dRec pair chSaltSt recSaltSt := by
  obtain ⟨nz,bx,ny,by',bz,bf⟩ := h.amounts.bounds
  obtain ⟨j,add,fee⟩ := h.amounts.add
  have pub := transferValid p h.fields bf h.recipient
  obtain ⟨cx,cy,cz,_⟩ := amountsSmall h.amounts
  have ca : p.asset_id.val < P24 := h.fields.assetBound
  obtain ⟨t0,h0,g0⟩ := Matrix.init
  have zt0 := ZeroTails.init h0
  obtain ⟨state,t1,owner,h1,g1,cs,es,com1⟩ := commonSlots x _ _ _ h.opening t0 g0 zt0 cx ca
    (cleanPublic h.fields.nullifierBound)
  obtain ⟨_,v29,v,dCh,setD,writeD,getD,gv,cdCh,pkCh,edCh,sl29,aw29⟩ := saltSlot t1 29#usize state DOMAIN_CHANGE_SALT
    g1 (by decide) cs (by unfold DOMAIN_CHANGE_SALT; decide)
  rw [es] at edCh sl29
  have domCh : DOMAIN_CHANGE_SALT.val = 0x41530007 := by unfold DOMAIN_CHANGE_SALT; rfl
  rw [domCh] at sl29
  have ztv := com1.zt.away aw29
  obtain ⟨_,v32,w,dRec,setE,writeE,getE,gw,cdRec,pkRec,edRec,sl32,aw32⟩ := saltSlot v 32#usize state DOMAIN_RECIPIENT_SALT
    gv (by decide) cs (by unfold DOMAIN_RECIPIENT_SALT; decide)
  rw [es] at edRec sl32
  have domRec : DOMAIN_RECIPIENT_SALT.val = 0x41530008 := by unfold DOMAIN_RECIPIENT_SALT; rfl
  rw [domRec] at sl32
  have ztw := ztv.away aw32
  obtain ⟨_,m,inR,writeR,gm,sl27,sl28,out28,pb27,pp27,zt27⟩ := writeOutputSlots h.payment w 27#usize dRec gw
    (by decide) ca cy h.recipient cdRec edRec
  have ztm := zt27 ztw
  obtain ⟨_,u,inC,writeC,gu,sl30,sl31,out31,pb30,pp30,zt30⟩ := writeOutputSlots h.change m 30#usize dCh gm
    (by decide) ca cz h.fields.changeBound cdCh edCh
  have ztu := zt30 ztm
  have change := cleanPublic h.fields.changeBound
  have recipient := cleanPublic h.recipient
  obtain ⟨pair,_,_,_,after,out,pairW,values,occupy,append,_,ztout,appRec,pbApp,ppApp⟩ :=
    finishPaymentSlots x _ _ _ s u _ _ true gu ztu recipient change h.amounts h.opening.canonical h.live
  unfold zeroRate at setD setE
  have hRun : transfer p x r c s l n = .ok (.Ok (out,⟨.PrivateTransfer p,⟨s,after,l,n⟩⟩)) := by
    simp only [transfer,build_transfer_trace_24,pub,core.result.Result.Insts.CoreOpsTry.branch,
      nz,bx,ny,by',bz,valueLimit,ite_false,add,core.option.Option.and_then,
      build_transfer_trace_24.closure.Insts.CoreOpsFunctionFnOnceTupleU32OptionU32.call_once,
      fee,optionSame,Bool.false_eq_true,h0,h1,equal,setD,writeD,getD,setE,writeE,getE,inR,writeR,
      inC,writeC,PairLeafWitness24.two_outputs,checked change,checked recipient,
      ite_true,pairW,values,occupy,append,lift,bind_ok,uncurry]
  change Away t1 v (16 * 29) at aw29
  change Away v w (16 * 32) at aw32
  change PreservedBlocks w m (fun b => b = 27 ∨ b = 28) at pb27
  change PreservedBlocks m u (fun b => b = 30 ∨ b = 31) at pb30
  have pbFromM : PreservedBlocks m out (fun blk => blk = 30 ∨ blk = 31 ∨ (33 ≤ blk ∧ blk < 54)) :=
    (pb30.trans pbApp).mono (by intro blk h; rcases h with (h|h)|h <;> omega)
  have pbFromW : PreservedBlocks w out (fun blk => blk = 27 ∨ blk = 28 ∨ blk = 30 ∨ blk = 31 ∨ (33 ≤ blk ∧ blk < 54)) :=
    (pb27.trans pbFromM).mono (by intro blk h; rcases h with (h|h)|h <;> omega)
  have pbFromV : PreservedBlocks v out (fun blk => blk = 32 ∨ blk = 27 ∨ blk = 28 ∨ blk = 30 ∨ blk = 31 ∨ (33 ≤ blk ∧ blk < 54)) :=
    ((PreservedBlocks.ofAway aw32).trans pbFromW).mono (by intro blk h; rcases h with h|h; exact .inl h; exact .inr h)
  have pbFrom1 : PreservedBlocks t1 out (fun blk => 27 ≤ blk ∧ blk < 54) :=
    ((PreservedBlocks.ofAway aw29).trans pbFromV).mono (by intro blk h; rcases h with h|h|h|h|h|h|h <;> omega)
  have ppFrom1 : PathPreserved t1 out (fun _ => False) :=
    (((((PathPreserved.ofAway (by decide) aw29).trans (PathPreserved.ofAway (by decide) aw32)).trans pp27).trans pp30).trans ppApp).mono
      (by intro _ h; rcases h with (((h|h)|h)|h)|h <;> exact h)
  exact ⟨out,after,owner,dCh,dRec,pair,state24OfArray v29,state24OfArray v32,hRun,{
    common := com1.preserved ztout pbFrom1 (by intro blk h; omega) ppFrom1
    b29 := sl29.preserved (by decide) pbFromV (by omega)
    dChEq := pkCh
    b32 := sl32.preserved (by decide) pbFromW (by omega)
    dRecEq := pkRec
    b27 := sl27.preserved (by decide) pbFromM (by omega)
    b28 := sl28.preserved (by decide) pbFromM (by omega)
    b28Out := out28
    b30 := sl30.preserved (by decide) pbApp (by omega)
    b31 := sl31.preserved (by decide) pbApp (by omega)
    b31Out := out31
    app := appRec
  }⟩

open f5w24_prover.client_wallet in
theorem withdrawalSlots (p : WithdrawalPublic24) (x : Input) (c : Construction.Output) (s : Snapshot)
    (l : U8) (n : U64) (h : Withdraw p x c s) :
    ∃ t after owner dCh pair chSaltSt,
      withdrawal p x c s l n = .ok (.Ok (t,⟨.Withdrawal p,⟨s,after,l,n⟩⟩)) ∧
      WithdrawalBlocks p x c s after t owner dCh pair chSaltSt := by
  obtain ⟨nz,bx,ny,by',bz,bf⟩ := h.amounts.bounds
  obtain ⟨j,add,fee⟩ := h.amounts.add
  have pub := withdrawalValid p h.fields bf ny by' h.destination
  obtain ⟨cx,cy,cz,_⟩ := amountsSmall h.amounts
  have ca : p.asset_id.val < P24 := h.fields.assetBound
  obtain ⟨t0,h0,g0⟩ := Matrix.init
  have zt0 := ZeroTails.init h0
  obtain ⟨state,t1,owner,h1,g1,cs,es,com1⟩ := commonSlots x _ _ _ h.opening t0 g0 zt0 cx ca
    (cleanPublic h.fields.nullifierBound)
  obtain ⟨_,t2,h2,g2,sl27,aw27⟩ := paddingSlot t1 27#usize g1 (by decide)
  have zt2 := com1.zt.away aw27
  obtain ⟨_,t3,h3,g3,sl28,aw28⟩ := paddingSlot t2 28#usize g2 (by decide)
  have zt3 := zt2.away aw28
  obtain ⟨_,v29,v,dCh,setD,writeD,getD,gv,cdCh,pkCh,edCh,sl29,aw29⟩ := saltSlot t3 29#usize state DOMAIN_CHANGE_SALT
    g3 (by decide) cs (by unfold DOMAIN_CHANGE_SALT; decide)
  rw [es] at edCh sl29
  have domCh : DOMAIN_CHANGE_SALT.val = 0x41530007 := by unfold DOMAIN_CHANGE_SALT; rfl
  rw [domCh] at sl29
  have ztv := zt3.away aw29
  obtain ⟨_,u,inC,writeC,gu,sl30,sl31,out31,pb30,pp30,zt30⟩ := writeOutputSlots h.change v 30#usize dCh gv
    (by decide) ca cz h.fields.changeBound cdCh edCh
  have ztu := zt30 ztv
  have change := cleanPublic h.fields.changeBound
  obtain ⟨_,w,h4,gw,sl32,aw32⟩ := paddingSlot u 32#usize gu (by decide)
  have ztw := ztu.away aw32
  have empty : DigestCanonical (Array.repeat 10#usize aspis_core.field.M31.ZERO) := by
    intro i; simp only [Array.repeat,Array.from_val,List.getElem_replicate,aspis_core.field.M31.ZERO]; decide
  unfold zeroState zeroRate at h2 h3 h4
  obtain ⟨pair,_,_,_,after,out,pairW,values,occupy,append,_,ztout,appRec,pbApp,ppApp⟩ :=
    finishPaymentSlots x _ _ _ s w _ _ false gw ztw change empty h.amounts h.opening.canonical h.live
  unfold zeroRate at setD
  have hRun : f5w24_prover.client_wallet.withdrawal p x c s l n = .ok (.Ok (out,⟨.Withdrawal p,⟨s,after,l,n⟩⟩)) := by
    simp only [f5w24_prover.client_wallet.withdrawal,build_withdrawal_trace_24,pub,core.result.Result.Insts.CoreOpsTry.branch,
      nz,bx,bz,valueLimit,ite_false,add,core.option.Option.and_then,
      build_withdrawal_trace_24.closure.Insts.CoreOpsFunctionFnOnceTupleU32OptionU32.call_once,
      fee,optionSame,Bool.false_eq_true,h0,h1,equal,h2,h3,setD,writeD,getD,
      inC,writeC,h4,PairLeafWitness24.single_output,checked change,
      ite_true,pairW,values,occupy,append,lift,bind_ok,uncurry]
  change Away t1 t2 (16 * 27) at aw27
  change Away t2 t3 (16 * 28) at aw28
  change Away t3 v (16 * 29) at aw29
  change PreservedBlocks v u (fun b => b = 30 ∨ b = 31) at pb30
  change Away u w (16 * 32) at aw32
  have pbFromU : PreservedBlocks u out (fun blk => blk = 32 ∨ (33 ≤ blk ∧ blk < 54)) :=
    ((PreservedBlocks.ofAway aw32).trans pbApp).mono (by intro blk h; rcases h with h|h; exact .inl h; exact .inr h)
  have pbFromV : PreservedBlocks v out (fun blk => blk = 30 ∨ blk = 31 ∨ blk = 32 ∨ (33 ≤ blk ∧ blk < 54)) :=
    (pb30.trans pbFromU).mono (by intro blk h; rcases h with (h|h)|h <;> omega)
  have pbFrom3 : PreservedBlocks t3 out (fun blk => blk = 29 ∨ blk = 30 ∨ blk = 31 ∨ blk = 32 ∨ (33 ≤ blk ∧ blk < 54)) :=
    ((PreservedBlocks.ofAway aw29).trans pbFromV).mono (by intro blk h; rcases h with h|h; exact .inl h; exact .inr h)
  have pbFrom2 : PreservedBlocks t2 out (fun blk => blk = 28 ∨ blk = 29 ∨ blk = 30 ∨ blk = 31 ∨ blk = 32 ∨ (33 ≤ blk ∧ blk < 54)) :=
    ((PreservedBlocks.ofAway aw28).trans pbFrom3).mono (by intro blk h; rcases h with h|h; exact .inl h; exact .inr h)
  have pbFrom1 : PreservedBlocks t1 out (fun blk => 27 ≤ blk ∧ blk < 54) :=
    ((PreservedBlocks.ofAway aw27).trans pbFrom2).mono (by intro blk h; rcases h with h|h|h|h|h|h|h <;> omega)
  have ppFrom1 : PathPreserved t1 out (fun _ => False) :=
    ((((((PathPreserved.ofAway (by decide) aw27).trans (PathPreserved.ofAway (by decide) aw28)).trans
      (PathPreserved.ofAway (by decide) aw29)).trans pp30).trans
      (PathPreserved.ofAway (by decide) aw32)).trans ppApp).mono
      (by intro _ h; rcases h with ((((h|h)|h)|h)|h)|h <;> exact h)
  exact ⟨out,after,owner,dCh,pair,state24OfArray v29,hRun,{
    common := com1.preserved ztout pbFrom1 (by intro blk h; omega) ppFrom1
    b27 := sl27.preserved (by decide) pbFrom2 (by omega)
    b28 := sl28.preserved (by decide) pbFrom3 (by omega)
    b29 := sl29.preserved (by decide) pbFromV (by omega)
    dChEq := pkCh
    b30 := sl30.preserved (by decide) pbFromU (by omega)
    b31 := sl31.preserved (by decide) pbFromU (by omega)
    b31Out := out31
    b32 := sl32.preserved (by decide) pbApp (by omega)
    app := appRec
  }⟩

#print axioms finishPaymentSlots
#print axioms transferSlots
#print axioms withdrawalSlots
end V2.ClientProof.Round
