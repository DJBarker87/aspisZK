import nkwallet.join.BlockEquationsNK
import CopyClasses
noncomputable section
namespace V2.ClientProof.Round.NK
open Aeneas Aeneas.Std V2.Funds.BoundedCollision
open Sound Sound.IOP Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete
open Perm (State24 state24OfArray StateCanonical digest24OfArray DigestCanonical digestOfState24)
open V2.ClientProof.Matrix
open V2.ClientProof (Words packed squeeze)
open V2.ClientProof.NK V2.ClientProof.Construction V2.ClientProof.Construction.NK
open V2.ClientProof.Construction.Request V2.ClientProof.Construction.Request.NK
open V2.ClientProof.Construction.Auxiliary V2.ClientProof.Construction.Auxiliary.NK
open V2.ClientProof.Round V2.ClientProof.Round.NK
open V2.ClientProof.Interval (inc number more ended)
open AspisV2Client aspis_statement.pool_v1.f5w24_trace aspis_statement.pool_v1.f5w24_types aspis_statement.poseidon24
open ZK3.Campaign.Seeded.Online Coupling.R3
open V2Model.NK
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option pp.maxSteps 140

private theorem listWordAt_noteNK (o s : Words) (v a : U32) :
    (∀ j < 10, wordAt (o.val ++ s.val ++ [v, a]) j = wordAt o.val j) ∧
    (∀ j < 10, wordAt (o.val ++ s.val ++ [v, a]) (10 + j) = wordAt s.val j) ∧
    wordAt (o.val ++ s.val ++ [v, a]) 20 = (v.val : M24) := by
  have lo : o.val.length = 10 := o.property
  have ls : s.val.length = 10 := s.property
  refine ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩
  · rw [wordAt_append_left (by rw [List.length_append, lo, ls]; omega), wordAt_append_left (by omega)]
  · rw [wordAt_append_left (by rw [List.length_append, lo, ls]; omega),
      wordAt_append_right (by omega), lo, show 10 + j - 10 = j by omega]
  · rw [wordAt_append_right (by rw [List.length_append, lo, ls])]
    have : 20 - (o.val ++ s.val).length = 0 := by rw [List.length_append, lo, ls]
    rw [this]; rfl

private theorem listWordAt_nfNK (k s : Words) :
    (∀ j < 10, wordAt (k.val ++ s.val) j = wordAt k.val j) ∧
    (∀ j < 10, wordAt (k.val ++ s.val) (10 + j) = wordAt s.val j) := by
  have lk : k.val.length = 10 := k.property
  refine ⟨fun j hj => wordAt_append_left (by omega), fun j hj => ?_⟩
  rw [wordAt_append_right (by omega), lk, show 10 + j - 10 = j by omega]

theorem authKeyLinkNK {t' : CTrace} {ak owner : Words} {x : InputNK} {a : U32} {anchor nullifier : Words}
    (com : CommonRecordNK ak owner x a anchor nullifier t')
    (k : Nat) (hk : k < 10) :
    actual t' (Fin.ofNat 27 (0 + k)) (Fin.ofNat 1024 59) =
    actual t' (Fin.ofNat 27 (10 + k)) (Fin.ofNat 1024 0) := by
  have hsrc := actualOut (by decide) com.b3 ⟨k, by omega⟩
  have hdst := actualInit (by decide) com.b0 ⟨10 + k, by omega⟩
  rw [show 16 * 3 + 11 = 59 by decide] at hsrc
  rw [show 16 * 0 = 0 by decide] at hdst
  rw [Nat.zero_add, hsrc, hdst]
  unfold ownerPreStateNK
  rw [dite_eq_left (show 10 ≤ 10 + k ∧ 10 + k < 20 by omega)]
  have hlen : ak.val.length = 10 := ak.property
  change (sponge 0x41530009 x.auth_secret.val ⟨k, by omega⟩ : M24) =
      ((ak.val[(10 + k) - 10]'(by rw [hlen]; omega)).val : M24)
  simp only [Nat.add_sub_cancel_left]
  exact (congrFun com.akEq ⟨k, hk⟩).symm

theorem occupancyBitLinkNK {t : CTrace} {rW : Words} {r1 : Nat → M24} {z1 : State24} {x : InputNK}
    (h4 : Slot t 4 (pairInit rW (occNK x)) r1 z1)
    (hbit : x.pair_leaf.second_occupied = 0#u32 ∨ x.pair_leaf.second_occupied = 1#u32)
    (hflag : Construction.read t.state 0 1017 = some x.pair_leaf.second_occupied) :
    actual t (Fin.ofNat 27 22) (Fin.ofNat 1024 64) =
    actual t (Fin.ofNat 27 0) (Fin.ofNat 1024 1017) := by
  rw [show (64 : Nat) = 16*4 by decide, actualInit (by decide) h4 ⟨22, by decide⟩, pairInit_val,
    Construction.Auxiliary.stored t 0 1017 (by decide) (by decide) _ hflag]
  rcases hbit with e | e <;> simp [occNK, e] <;> rfl

theorem pathTripleLinkNK {ak owner : Words} {x : InputNK} {a : U32} {anchor nullifier : Words} {t : CTrace}
    (com : CommonRecordNK ak owner x a anchor nullifier t)
    (i : Link3) (hlo : 60 ≤ i.val) (hhi : i.val < 132)
    (k : Nat) (hk : k < (Pin3.edge i).src.width) :
    actual t (Fin.ofNat 27 ((Pin3.edge i).src.start + k)) (Fin.ofNat 1024 (Pin3.edge i).src.r) =
    actual t (Fin.ofNat 27 ((Pin3.edge i).dst.start + k)) (Fin.ofNat 1024 (Pin3.edge i).dst.r) := by
  let m := (i.val - 60) / 3
  have hm : m < 24 := by omega
  have hstep : ∃ bit cur lW rW s0 r0 z0 s1 z1,
      PathRow t m bit cur lW rW ∧
      Slot t (prevB m) s0 r0 z0 ∧ digestOfState24 z0 = digest24OfArray cur ∧
      Slot t (curB m) s1 (leftRate lW) z1 ∧
      (∀ c : Fin 10, s1 ⟨10 + c.val,by omega⟩ = wordAt rW.val c.val) := by
    by_cases hm0 : m = 0
    · rw [hm0]; simp only [prevB,curB,ite_true,show (0 : Nat) < 21 by decide]
      refine ⟨slotNK x,chosenNK x,x.pair_leaf.first_commitment,x.pair_leaf.second_commitment,
        _,_,_, _,_, com.p0, com.b2, com.b2Out, com.b4, fun c => ?_⟩
      rw [pairInit_val]
      simp only [show ¬(10 + c.val < 10) by omega,ite_false,show 10 + c.val < 20 by omega,ite_true,
        show 10 + c.val - 10 = c.val by omega]
    by_cases hmloc : m < 21
    · let j : Usize := UScalar.ofNatCore (m - 1) (by scalar_tac)
      have hj : j.val = m - 1 := rfl
      have stCur := com.localSteps j (by omega)
      rw [show 1 + j.val = m by omega,show 5 + j.val = curB m by unfold curB; simp only [hmloc,ite_true]; omega] at stCur
      have hPrev : ∃ s0 r0 z0, Slot t (prevB m) s0 r0 z0 ∧
          digestOfState24 z0 = digest24OfArray (Construction.walk x.membership_siblings.val (localBit x.membership_index) j.val 0#usize (Path.leaf x.pair_leaf)) := by
        by_cases hm1 : m = 1
        · have hj0 : j.val = 0 := by omega
          rw [hj0,Construction.walk,show prevB m = 4 by unfold prevB; simp only [hm1,show (1 : Nat) ≠ 0 by decide,ite_false,show (1 : Nat) < 22 by decide,ite_true]]
          exact ⟨_,_,_,com.b4,com.b4Out⟩
        · let jp : Usize := UScalar.ofNatCore (m - 2) (by scalar_tac)
          have hjp : jp.val = m - 2 := rfl
          have stP := com.localSteps jp (by omega)
          rw [show 5 + jp.val = prevB m by unfold prevB; simp only [hm0,ite_false,show m < 22 by omega,ite_true]; omega,
            show jp.val + 1 = j.val by omega] at stP
          exact ⟨_,_,_,stP.2.1,stP.2.2⟩
      obtain ⟨s0,r0,z0,slP,outP⟩ := hPrev
      refine ⟨_,_,_,_,s0,r0,z0,_,_,stCur.1,slP,outP,stCur.2.1,fun c => ?_⟩
      rw [nodeInit_val]
      simp only [show ¬(10 + c.val < 10) by omega,ite_false,show 10 + c.val < 20 by omega,ite_true,
        show 10 + c.val - 10 = c.val by omega]
    · let j : Usize := UScalar.ofNatCore (m - 21) (by scalar_tac)
      have hj : j.val = m - 21 := rfl
      have stCur := com.upperSteps j (by omega)
      rw [show 21 + j.val = m by omega,show 54 + j.val = curB m by unfold curB; simp only [hmloc,ite_false]; omega] at stCur
      have hPrev : ∃ s0 r0 z0, Slot t (prevB m) s0 r0 z0 ∧
          digestOfState24 z0 = digest24OfArray (Construction.walk x.super_root_siblings.val (upperBit x.input_lane) j.val 0#usize
            (Construction.walk x.membership_siblings.val (localBit x.membership_index) 20 0#usize (Path.leaf x.pair_leaf))) := by
        by_cases hm21 : m = 21
        · have hj0 : j.val = 0 := by omega
          rw [hj0,Construction.walk]
          have stP := com.localSteps 19#usize (by decide)
          rw [show 5 + (19#usize).val = prevB m by unfold prevB; simp only [hm21,show (21 : Nat) ≠ 0 by decide,ite_false,show (21 : Nat) < 22 by decide,ite_true]; decide] at stP
          exact ⟨_,_,_,stP.2.1,stP.2.2⟩
        · let jp : Usize := UScalar.ofNatCore (m - 22) (by scalar_tac)
          have hjp : jp.val = m - 22 := rfl
          have stP := com.upperSteps jp (by omega)
          rw [show 54 + jp.val = prevB m by unfold prevB; simp only [hm0,show ¬(m < 22) by omega,ite_false]; omega,
            show jp.val + 1 = j.val by omega] at stP
          exact ⟨_,_,_,stP.2.1,stP.2.2⟩
      obtain ⟨s0,r0,z0,slP,outP⟩ := hPrev
      refine ⟨_,_,_,_,s0,r0,z0,_,_,stCur.1,slP,outP,stCur.2.1,fun c => ?_⟩
      rw [nodeInit_val]
      simp only [show ¬(10 + c.val < 10) by omega,ite_false,show 10 + c.val < 20 by omega,ite_true,
        show 10 + c.val - 10 = c.val by omega]
  obtain ⟨bit,cur,lW,rW,s0,r0,z0,s1,z1,hp,slP,outP,slC,initC⟩ := hstep
  have hprevB : prevB m < 57 := by unfold prevB; split_ifs <;> omega
  have hcurB : curB m < 57 := by unfold curB; split_ifs <;> omega
  by_cases r0' : (i.val - 60) % 3 = 0
  · have ei : i = ⟨60 + 3*m,by omega⟩ := Fin.ext (by dsimp only [m]; omega)
    rw [ei] at hk ⊢; rw [pathEdge0 ⟨m,hm⟩] at hk ⊢
    dsimp only at hk ⊢
    rw [Nat.zero_add,actualOut hprevB slP ⟨k,by omega⟩,(pathRowRead hm hp k hk).1,wordAt_words _ ⟨k,hk⟩]
    exact congrFun outP ⟨k,hk⟩
  by_cases r1' : (i.val - 60) % 3 = 1
  · have ei : i = ⟨61 + 3*m,by omega⟩ := Fin.ext (by dsimp only [m]; omega)
    rw [ei] at hk ⊢; rw [pathEdge1 ⟨m,hm⟩] at hk ⊢
    dsimp only at hk ⊢
    rw [Nat.zero_add,(pathRowRead hm hp k hk).2.1,actualRate hcurB slC k (by omega)]
    unfold leftRate; rw [ite_eq_left hk]
  · have ei : i = ⟨62 + 3*m,by omega⟩ := Fin.ext (by dsimp only [m]; omega)
    rw [ei] at hk ⊢; rw [pathEdge2 ⟨m,hm⟩] at hk ⊢
    dsimp only at hk ⊢
    rw [(pathRowRead hm hp k hk).2.2,actualInit hcurB slC ⟨10 + k,by omega⟩,initC ⟨k,hk⟩]

theorem madeBlockLinksNK (a : ArgsNK) (h : ValidInputNK a) (p : Wire.PublicPayment)
    (fields : fieldsNK a = Request.inputs p) (treeOK : Request.correctTree p) :
    BlockLinksNK p.data.toStatement (madeNK a h) := by
  let st := p.data.toStatement
  have hPub : publishedNK a h = unstatement (Builder.pub p) := by
    rw [← statement_roundtrip (publishedNK a h),builtStatementNK a h p fields treeOK]
  have hRun := (builtNK a h).1
  have hOcc := (builtNK a h).2.2.2
  obtain ⟨zAmt,hAmt,hWrit,_⟩ := scheduleNK a h
  have readAmt0 : Construction.read (madeNK a h).state 10 1008 = some (witnessInputNK a).value := by
    have w0 := hWrit.2 0 (by decide)
    rw [ite_eq_left (by decide)] at w0
    exact (w0 (witnessInputNK a).value rfl).2.1
  have readAmt1 : Construction.read (madeNK a h).state 10 1010 = some (paidNK a) := by
    have w1 := hWrit.2 1 (by decide)
    rw [ite_eq_left (by decide)] at w1
    exact (w1 (paidNK a) rfl).2.1
  have readAmt2 : Construction.read (madeNK a h).state 10 1012 = some zAmt := by
    have w2 := hWrit.2 2 (by decide)
    rw [ite_eq_left (by decide)] at w2
    exact (w2 zAmt rfl).2.1
  -- Common-block copy links (0, 1, 3, 4, 5, 6, 7, 8, 10, 15, 60..131, 132, 134, 135)
  have commonAndChange :
      ∀ (t' : CTrace) (x : InputNK) (ch : Construction.Output) (asset : U32) (anchor nullifier change : Words)
        (ak owner dCh : Words) (chSaltSt : State24),
        madeNK a h = t' → witnessInputNK a = x → zAmt = ch.value →
        x.pair_leaf.second_occupied = 0#u32 ∨ x.pair_leaf.second_occupied = 1#u32 →
        CommonRecordNK ak owner x asset anchor nullifier t' →
        Slot t' 29 (nf x.nullifier_key x.salt) (fun j => if j = 0 then (0x41530007 : M24) else 0) chSaltSt →
        digest24OfArray dCh = ClientProof.packed chSaltSt →
        Slot t' 30 (ClientProof.initial 0x41530003 22) (fun j => wordAt (ch.owner_key.val ++ dCh.val ++ [ch.value, asset]) j)
          (Perm.permute24 (absorb (ClientProof.initial 0x41530003 22) (ch.owner_key.val ++ dCh.val ++ [ch.value, asset]) 0 14)) →
        Slot t' 31 (Perm.permute24 (absorb (ClientProof.initial 0x41530003 22) (ch.owner_key.val ++ dCh.val ++ [ch.value, asset]) 0 14))
          (fun j => if j < 8 then wordAt (ch.owner_key.val ++ dCh.val ++ [ch.value, asset]) (14 + j) else 0)
          (sponge 0x41530003 (ch.owner_key.val ++ dCh.val ++ [ch.value, asset])) →
        ∀ i : Link3,
          (i.val ∈ ({0,1,3,4,5,6,7,8,10,15,132,134,135} : Finset Nat) ∨ (60 ≤ i.val ∧ i.val < 132)) →
          ∀ k < (Pin3.edge i).src.width,
            actual t' (Fin.ofNat 27 ((Pin3.edge i).src.start + k)) (Fin.ofNat 1024 (Pin3.edge i).src.r) =
            actual t' (Fin.ofNat 27 ((Pin3.edge i).dst.start + k)) (Fin.ofNat 1024 (Pin3.edge i).dst.r) := by
    intro t' x ch asset anchor nullifier change ak owner dCh chSaltSt eqT eqX eqZ hbit com sl29 pkCh sl30 sl31 i hi k hk
    rcases hi with hmem|hpath
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
      have lnIn := listWordAt_noteNK owner x.salt x.value asset
      have lnCh := listWordAt_noteNK ch.owner_key dCh ch.value asset
      have lnNf := listWordAt_nfNK x.nullifier_key x.salt
      rcases hmem with h0|h1|h3|h4|h5|h6|h7|h8|h10|h15|h132|h134|h135
      · -- i = 0: block 1 -> 2
        have ei : i = 0 := Fin.ext h0; subst ei; change k < 24 at hk
        change actual t' (Fin.ofNat 27 (0 + k)) (Fin.ofNat 1024 (16*1 + 11)) = actual t' (Fin.ofNat 27 (0 + k)) (Fin.ofNat 1024 (16*2))
        rw [Nat.zero_add]; exact spongeChainLink (by decide) (by decide) com.b1 com.b2 k hk
      · -- i = 1: block 25 -> 26
        have ei : i = 1 := Fin.ext h1; subst ei; change k < 24 at hk
        change actual t' (Fin.ofNat 27 (0 + k)) (Fin.ofNat 1024 (16*25 + 11)) = actual t' (Fin.ofNat 27 (0 + k)) (Fin.ofNat 1024 (16*26))
        rw [Nat.zero_add]; exact spongeChainLink (by decide) (by decide) com.b25 com.b26 k hk
      · -- i = 3: block 30 -> 31
        have ei : i = 3 := Fin.ext h3; subst ei; change k < 24 at hk
        change actual t' (Fin.ofNat 27 (0 + k)) (Fin.ofNat 1024 (16*30 + 11)) = actual t' (Fin.ofNat 27 (0 + k)) (Fin.ofNat 1024 (16*31))
        rw [Nat.zero_add]; exact spongeChainLink (by decide) (by decide) sl30 sl31 k hk
      · -- i = 4: block 0 output[0..10] -> block 1 rate[0..10] (owner)
        have ei : i = 4 := Fin.ext h4; subst ei; change k < 10 at hk
        have eq : Perm.permute24 (ownerInitNK ak x.nullifier_key) ⟨0 + k, by omega⟩ =
            wordAt (owner.val ++ x.salt.val ++ [x.value, asset]) (0 + k) := by
          simp only [Nat.zero_add]; rw [lnIn.1 k hk,wordAt_words _ ⟨k,hk⟩]; exact (congrFun com.ownerEq ⟨k,hk⟩).symm
        exact outToRateLink (off1 := 0) (off2 := 0) (w := 10) (by decide) (by decide) com.b0 com.b1 k hk (by omega) (by omega) eq
      · -- i = 5: block 0 rate[0..10] -> block 25 rate[0..10] (nullifier_key)
        have ei : i = 5 := Fin.ext h5; subst ei; change k < 10 at hk
        have eq : (if 0 + k < 10 then wordAt x.nullifier_key.val (0 + k) else 0) = wordAt (x.nullifier_key.val ++ x.salt.val) (0 + k) := by
          rw [Nat.zero_add,ite_eq_left hk,lnNf.1 k hk]
        exact rateToRateLink (off1 := 0) (off2 := 0) (w := 10) (by decide) (by decide) com.b0 com.b25 k hk (by omega) (by omega) eq
      · -- i = 6: block 1 rate[10..14] -> block 25 rate[10..14] (salt[0..4])
        have ei : i = 6 := Fin.ext h6; subst ei; change k < 4 at hk
        have eq : wordAt (owner.val ++ x.salt.val ++ [x.value, asset]) (10 + k) =
            wordAt (x.nullifier_key.val ++ x.salt.val) (10 + k) := by
          rw [lnIn.2.1 k (by omega),lnNf.2 k (by omega)]
        exact rateToRateLink (off1 := 10) (off2 := 10) (w := 4) (by decide) (by decide) com.b1 com.b25 k hk (by omega) (by omega) eq
      · -- i = 7: block 2 rate[0..6] -> block 26 rate[0..6] (salt[4..10])
        have ei : i = 7 := Fin.ext h7; subst ei; change k < 6 at hk
        have eq : (if 0 + k < 8 then wordAt (owner.val ++ x.salt.val ++ [x.value, asset]) (14 + (0 + k)) else 0) =
            (if 0 + k < 6 then wordAt (x.nullifier_key.val ++ x.salt.val) (14 + (0 + k)) else 0) := by
          rw [Nat.zero_add,ite_eq_left (by omega),ite_eq_left hk,show 14 + k = 10 + (4 + k) by omega,
            lnIn.2.1 (4 + k) (by omega),lnNf.2 (4 + k) (by omega)]
        exact rateToRateLink (off1 := 0) (off2 := 0) (w := 6) (by decide) (by decide) com.b2 com.b26 k hk (by omega) (by omega) eq
      · -- i = 8: block 2 rate[6] -> row 1008 col 10 (x.value)
        have ei : i = 8 := Fin.ext h8; subst ei; change k < 1 at hk
        have hk0 : k = 0 := by omega
        subst hk0
        rw [eqT,eqX] at readAmt0
        have eq : (if 6 < 8 then wordAt (owner.val ++ x.salt.val ++ [x.value, asset]) (14 + 6) else 0) = (x.value.val : M24) := by
          rw [ite_eq_left (by decide),show 14 + 6 = 20 by decide,lnIn.2.2]
        exact rateToAmountLink (by decide) (by decide) com.b2 readAmt0 eq
      · -- i = 10: block 31 rate[6] -> row 1012 col 10 (ch.value)
        have ei : i = 10 := Fin.ext h10; subst ei; change k < 1 at hk
        have hk0 : k = 0 := by omega
        subst hk0
        rw [eqT,eqZ] at readAmt2
        have eq : (if 6 < 8 then wordAt (ch.owner_key.val ++ dCh.val ++ [ch.value, asset]) (14 + 6) else 0) = (ch.value.val : M24) := by
          rw [ite_eq_left (by decide),show 14 + 6 = 20 by decide,lnCh.2.2]
        exact rateToAmountLink (by decide) (by decide) sl31 readAmt2 eq
      · -- i = 15: block 4 init[22] -> row 1017 col 0 (second_occupied)
        have ei : i = 15 := Fin.ext h15; subst ei; change k < 1 at hk
        have hk0 : k = 0 := by omega
        subst hk0
        have hfl := hOcc.flag
        rw [eqT,eqX] at hfl
        exact occupancyBitLinkNK com.b4 hbit hfl
      · -- i = 132: block 26 -> 29 (nfState)
        have ei : i = 132 := Fin.ext h132; subst ei; change k < 24 at hk
        change actual t' (Fin.ofNat 27 (0 + k)) (Fin.ofNat 1024 (16*26 + 11)) = actual t' (Fin.ofNat 27 (0 + k)) (Fin.ofNat 1024 (16*29))
        rw [Nat.zero_add]; exact spongeChainLink (by decide) (by decide) com.b26 sl29 k hk
      · -- i = 134: block 29 output[10..14] -> block 30 rate[10..14] (dCh[0..4])
        have ei : i = 134 := Fin.ext h134; subst ei; change k < 4 at hk
        have eq : chSaltSt ⟨10 + k,by omega⟩ = wordAt (ch.owner_key.val ++ dCh.val ++ [ch.value, asset]) (10 + k) := by
          rw [lnCh.2.1 k (by omega),wordAt_words _ ⟨k,by omega⟩,congrFun pkCh ⟨k,by omega⟩]
          simp [ClientProof.packed,show k < 4 by omega,Nat.add_comm]
        exact outToRateLink (off1 := 10) (off2 := 10) (w := 4) (by decide) (by decide) sl29 sl30 k hk (by omega) (by omega) eq
      · -- i = 135: block 29 output[0..6] -> block 31 rate[0..6] (dCh[4..10])
        have ei : i = 135 := Fin.ext h135; subst ei; change k < 6 at hk
        have eq : chSaltSt ⟨0 + k,by omega⟩ =
            (if 0 + k < 8 then wordAt (ch.owner_key.val ++ dCh.val ++ [ch.value, asset]) (14 + (0 + k)) else 0) := by
          simp only [Nat.zero_add]
          rw [ite_eq_left (by omega),show 14 + k = 10 + (4 + k) by omega,
            lnCh.2.1 (4 + k) (by omega),wordAt_words _ ⟨4 + k,by omega⟩,congrFun pkCh ⟨4 + k,by omega⟩]
          simp [ClientProof.packed,show ¬(4 + k < 4) by omega]
        exact outToRateLink (off1 := 0) (off2 := 0) (w := 6) (by decide) (by decide) sl29 sl31 k hk (by omega) (by omega) eq
    · exact pathTripleLinkNK com i hpath.1 hpath.2 k hk
  -- Split by transfer vs withdrawal for the remaining links (2, 9, 17, 18, 19, 20..59, 133, 136, 137)
  cases a with
  | send pubIn x rec ch snap lane ckpt =>
    change SendNK pubIn x rec ch snap at h
    obtain ⟨t',after',ak,owner,dCh,dRec,pair,chSaltSt,recSaltSt,hTr,recT⟩ :=
      transferSlotsNK pubIn x rec ch snap lane ckpt h
    have eqPair := core.result.Result.Ok.inj (Result.ok_injective (hRun.symm.trans hTr))
    have eqT : madeNK (.send pubIn x rec ch snap lane ckpt) h = t' := congrArg Prod.fst eqPair
    have eqPub : publishedNK (.send pubIn x rec ch snap lane ckpt) h =
        ⟨.PrivateTransfer pubIn,⟨snap,after',lane,ckpt⟩⟩ := congrArg Prod.snd eqPair
    have hTrans : p.data.transfer = true := by
      have hpay := congrArg (fun q : CPublic => q.payment) (eqPub.symm.trans hPub)
      cases ht : p.data.transfer
      · simp [unstatement,Builder.pub,Builder.variant,ht] at hpay
      · rfl
    have eqSnap : snap = ⟨Builder.addr32 p.data.livePool,Builder.addr32 p.data.liveDomain,
        Builder.counter p,Builder.index p,Builder.row p.data.current,Builder.front p.data.frontier⟩ := by
      have hs := congrArg (fun q : CPublic => q.transition.live_snapshot) (eqPub.symm.trans hPub)
      simp only [unstatement,Builder.pub] at hs; exact hs
    have eqIdx : snap.next_pair_index.val = st.appendIndex := by rw [eqSnap]; rfl
    have eqZ : zAmt = ch.value := by
      have f1 := hAmt.total; have f2 := h.amounts.total
      change rec.value.val + zAmt.val + pubIn.fee_amount.val = x.value.val at f1
      change rec.value.val + ch.value.val + pubIn.fee_amount.val = x.value.val at f2
      exact UScalar.val_eq_imp _ _ (by omega)
    rw [eqT]
    intro i hrem on; dsimp only; intro k hk
    by_cases h138 : i.val = 138
    · have ei : i = ⟨138, by decide⟩ := Fin.ext h138
      subst ei
      rw [edgeNK_138] at hk ⊢
      exact authKeyLinkNK recT.common k hk
    have hlt138 : i.val < 138 := by have := i.isLt; omega
    let i7 : Link3 := ⟨i.val, hlt138⟩
    have hei : i = ⟨i7.val, by omega⟩ := rfl
    rw [hei, edgeNK_lt i7] at hk ⊢
    rw [hei, enabledNK_lt st i7] at on
    change Pin3.enabled st i7 = true at on
    suffices h7 : ∀ (i : Link3), (i.val < 11 ∨ i.val = 15 ∨ 16 < i.val) → Pin3.enabled st i = true →
        ∀ k < (Pin3.edge i).src.width,
          actual t' (Fin.ofNat 27 ((Pin3.edge i).src.start + k)) (Fin.ofNat 1024 (Pin3.edge i).src.r) =
          actual t' (Fin.ofNat 27 ((Pin3.edge i).dst.start + k)) (Fin.ofNat 1024 (Pin3.edge i).dst.r) from
      h7 i7 hrem on k hk
    clear i hrem on k hk hei h138 hlt138 i7
    intro i hrem on k hk
    by_cases hcc : i.val ∈ ({0,1,3,4,5,6,7,8,10,15,132,134,135} : Finset Nat) ∨ (60 ≤ i.val ∧ i.val < 132)
    · exact commonAndChange t' x ch pubIn.asset_id pubIn.anchor_root pubIn.nullifier pubIn.change_commitment
        ak owner dCh chSaltSt eqT rfl eqZ h.opening.bit recT.common recT.b29 recT.dChEq recT.b30 recT.b31 i hcc k hk
    by_cases happ : 20 ≤ i.val ∧ i.val < 60
    · exact appendLevelLink recT.app st eqIdx i happ.1 happ.2 on k hk
    have lnRec := listWordAt_noteNK rec.owner_key dRec rec.value pubIn.asset_id
    have hcases : i.val = 2 ∨ i.val = 9 ∨ i.val = 17 ∨ i.val = 18 ∨ i.val = 19 ∨
        i.val = 133 ∨ i.val = 136 ∨ i.val = 137 := by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hcc
      omega
    rcases hcases with h2|h9|h17|h18|h19|h133|h136|h137
    · have ei : i = 2 := Fin.ext h2; subst ei; change k < 24 at hk
      change actual t' (Fin.ofNat 27 (0 + k)) (Fin.ofNat 1024 (16*27 + 11)) = actual t' (Fin.ofNat 27 (0 + k)) (Fin.ofNat 1024 (16*28))
      rw [Nat.zero_add]; exact spongeChainLink (by decide) (by decide) recT.b27 recT.b28 k hk
    · have ei : i = 9 := Fin.ext h9; subst ei; change k < 1 at hk
      have hk0 : k = 0 := by omega
      subst hk0
      rw [eqT] at readAmt1; change Construction.read t'.state 10 1010 = some rec.value at readAmt1
      have eq : (if 6 < 8 then wordAt (rec.owner_key.val ++ dRec.val ++ [rec.value, pubIn.asset_id]) (14 + 6) else 0) = (rec.value.val : M24) := by
        rw [ite_eq_left (by decide),show 14 + 6 = 20 by decide,lnRec.2.2]
      exact rateToAmountLink (by decide) (by decide) recT.b28 readAmt1 eq
    · have ei : i = 17 := Fin.ext h17; subst ei; change k < 10 at hk
      have eq : sponge 0x41530003 (rec.owner_key.val ++ dRec.val ++ [rec.value, pubIn.asset_id]) ⟨0 + k,by omega⟩ =
          leftRate pubIn.recipient_commitment (0 + k) := by
        simp only [Nat.zero_add]; unfold leftRate; rw [ite_eq_left hk,wordAt_words _ ⟨k,hk⟩]; exact congrFun recT.b28Out ⟨k,hk⟩
      exact outToRateLink (off1 := 0) (off2 := 0) (w := 10) (by decide) (by decide) recT.b28 recT.app.b33 k hk (by omega) (by omega) eq
    · have ei : i = 18 := Fin.ext h18; subst ei
      change (!st.transfer) = true at on; simp [show st.transfer = true from hTrans] at on
    · have ei : i = 19 := Fin.ext h19; subst ei; change k < 10 at hk
      have eq : sponge 0x41530003 (ch.owner_key.val ++ dCh.val ++ [ch.value, pubIn.asset_id]) ⟨k,by omega⟩ =
          pairInit pubIn.change_commitment true ⟨10 + k,by omega⟩ := by
        rw [pairInit_val]
        simp only [show ¬(10 + k < 10) by omega,ite_false,show 10 + k < 20 by omega,ite_true,
          show 10 + k - 10 = k by omega,wordAt_words _ ⟨k,hk⟩]
        exact congrFun recT.b31Out ⟨k,hk⟩
      change actual t' (Fin.ofNat 27 (0 + k)) (Fin.ofNat 1024 (16*31 + 11)) = actual t' (Fin.ofNat 27 (10 + k)) (Fin.ofNat 1024 (16*33))
      rw [Nat.zero_add]; exact outToInitLink (w := 10) (by decide) (by decide) recT.b31 recT.app.b33 k hk (by omega) (by omega) eq
    · have ei : i = 133 := Fin.ext h133; subst ei; change k < 24 at hk
      change actual t' (Fin.ofNat 27 (0 + k)) (Fin.ofNat 1024 (16*26 + 11)) = actual t' (Fin.ofNat 27 (0 + k)) (Fin.ofNat 1024 (16*32))
      rw [Nat.zero_add]; exact spongeChainLink (by decide) (by decide) recT.common.b26 recT.b32 k hk
    · have ei : i = 136 := Fin.ext h136; subst ei; change k < 4 at hk
      have eq : recSaltSt ⟨10 + k,by omega⟩ = wordAt (rec.owner_key.val ++ dRec.val ++ [rec.value, pubIn.asset_id]) (10 + k) := by
        rw [lnRec.2.1 k (by omega),wordAt_words _ ⟨k,by omega⟩,congrFun recT.dRecEq ⟨k,by omega⟩]
        simp [ClientProof.packed,show k < 4 by omega,Nat.add_comm]
      exact outToRateLink (off1 := 10) (off2 := 10) (w := 4) (by decide) (by decide) recT.b32 recT.b27 k hk (by omega) (by omega) eq
    · have ei : i = 137 := Fin.ext h137; subst ei; change k < 6 at hk
      have eq : recSaltSt ⟨0 + k,by omega⟩ =
          (if 0 + k < 8 then wordAt (rec.owner_key.val ++ dRec.val ++ [rec.value, pubIn.asset_id]) (14 + (0 + k)) else 0) := by
        simp only [Nat.zero_add]
        rw [ite_eq_left (by omega),show 14 + k = 10 + (4 + k) by omega,
          lnRec.2.1 (4 + k) (by omega),wordAt_words _ ⟨4 + k,by omega⟩,congrFun recT.dRecEq ⟨4 + k,by omega⟩]
        simp [ClientProof.packed,show ¬(4 + k < 4) by omega]
      exact outToRateLink (off1 := 0) (off2 := 0) (w := 6) (by decide) (by decide) recT.b32 recT.b28 k hk (by omega) (by omega) eq
  | withdraw pubIn x ch snap lane ckpt =>
    change WithdrawNK pubIn x ch snap at h
    obtain ⟨t',after',ak,owner,dCh,pair,chSaltSt,hWd,recW⟩ :=
      withdrawalSlotsNK pubIn x ch snap lane ckpt h
    have eqPair := core.result.Result.Ok.inj (Result.ok_injective (hRun.symm.trans hWd))
    have eqT : madeNK (.withdraw pubIn x ch snap lane ckpt) h = t' := congrArg Prod.fst eqPair
    have eqPub : publishedNK (.withdraw pubIn x ch snap lane ckpt) h =
        ⟨.Withdrawal pubIn,⟨snap,after',lane,ckpt⟩⟩ := congrArg Prod.snd eqPair
    have hTrans : p.data.transfer = false := by
      have hpay := congrArg (fun q : CPublic => q.payment) (eqPub.symm.trans hPub)
      cases ht : p.data.transfer
      · rfl
      · simp [unstatement,Builder.pub,Builder.variant,ht] at hpay
    have eqSnap : snap = ⟨Builder.addr32 p.data.livePool,Builder.addr32 p.data.liveDomain,
        Builder.counter p,Builder.index p,Builder.row p.data.current,Builder.front p.data.frontier⟩ := by
      have hs := congrArg (fun q : CPublic => q.transition.live_snapshot) (eqPub.symm.trans hPub)
      simp only [unstatement,Builder.pub] at hs; exact hs
    have eqIdx : snap.next_pair_index.val = st.appendIndex := by rw [eqSnap]; rfl
    have eqZ : zAmt = ch.value := by
      have f1 := hAmt.total; have f2 := h.amounts.total
      change pubIn.amount.val + zAmt.val + pubIn.fee_amount.val = x.value.val at f1
      change pubIn.amount.val + ch.value.val + pubIn.fee_amount.val = x.value.val at f2
      exact UScalar.val_eq_imp _ _ (by omega)
    rw [eqT]
    intro i hrem on; dsimp only; intro k hk
    by_cases h138 : i.val = 138
    · have ei : i = ⟨138, by decide⟩ := Fin.ext h138
      subst ei
      rw [edgeNK_138] at hk ⊢
      exact authKeyLinkNK recW.common k hk
    have hlt138 : i.val < 138 := by have := i.isLt; omega
    let i7 : Link3 := ⟨i.val, hlt138⟩
    have hei : i = ⟨i7.val, by omega⟩ := rfl
    rw [hei, edgeNK_lt i7] at hk ⊢
    rw [hei, enabledNK_lt st i7] at on
    change Pin3.enabled st i7 = true at on
    suffices h7 : ∀ (i : Link3), (i.val < 11 ∨ i.val = 15 ∨ 16 < i.val) → Pin3.enabled st i = true →
        ∀ k < (Pin3.edge i).src.width,
          actual t' (Fin.ofNat 27 ((Pin3.edge i).src.start + k)) (Fin.ofNat 1024 (Pin3.edge i).src.r) =
          actual t' (Fin.ofNat 27 ((Pin3.edge i).dst.start + k)) (Fin.ofNat 1024 (Pin3.edge i).dst.r) from
      h7 i7 hrem on k hk
    clear i hrem on k hk hei h138 hlt138 i7
    intro i hrem on k hk
    by_cases hcc : i.val ∈ ({0,1,3,4,5,6,7,8,10,15,132,134,135} : Finset Nat) ∨ (60 ≤ i.val ∧ i.val < 132)
    · exact commonAndChange t' x ch pubIn.asset_id pubIn.anchor_root pubIn.nullifier pubIn.change_commitment
        ak owner dCh chSaltSt eqT rfl eqZ h.opening.bit recW.common recW.b29 recW.dChEq recW.b30 recW.b31 i hcc k hk
    by_cases happ : 20 ≤ i.val ∧ i.val < 60
    · exact appendLevelLink recW.app st eqIdx i happ.1 happ.2 on k hk
    have hcases : i.val = 2 ∨ i.val = 9 ∨ i.val = 17 ∨ i.val = 18 ∨ i.val = 19 ∨
        i.val = 133 ∨ i.val = 136 ∨ i.val = 137 := by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hcc
      omega
    rcases hcases with h2|h9|h17|h18|h19|h133|h136|h137
    · have ei : i = 2 := Fin.ext h2; subst ei
      change st.transfer = true at on; simp [show st.transfer = false from hTrans] at on
    · have ei : i = 9 := Fin.ext h9; subst ei
      change st.transfer = true at on; simp [show st.transfer = false from hTrans] at on
    · have ei : i = 17 := Fin.ext h17; subst ei
      change st.transfer = true at on; simp [show st.transfer = false from hTrans] at on
    · have ei : i = 18 := Fin.ext h18; subst ei; change k < 10 at hk
      have eq : sponge 0x41530003 (ch.owner_key.val ++ dCh.val ++ [ch.value, pubIn.asset_id]) ⟨0 + k,by omega⟩ =
          leftRate pubIn.change_commitment (0 + k) := by
        simp only [Nat.zero_add]; unfold leftRate; rw [ite_eq_left hk,wordAt_words _ ⟨k,hk⟩]; exact congrFun recW.b31Out ⟨k,hk⟩
      exact outToRateLink (off1 := 0) (off2 := 0) (w := 10) (by decide) (by decide) recW.b31 recW.app.b33 k hk (by omega) (by omega) eq
    · have ei : i = 19 := Fin.ext h19; subst ei
      change st.transfer = true at on; simp [show st.transfer = false from hTrans] at on
    · have ei : i = 133 := Fin.ext h133; subst ei
      change st.transfer = true at on; simp [show st.transfer = false from hTrans] at on
    · have ei : i = 136 := Fin.ext h136; subst ei
      change st.transfer = true at on; simp [show st.transfer = false from hTrans] at on
    · have ei : i = 137 := Fin.ext h137; subst ei
      change st.transfer = true at on; simp [show st.transfer = false from hTrans] at on

#print axioms pathTripleLinkNK

attribute [local irreducible] madeNK publishedNK baseNK RemainingLanesNK CopiesNK actual

/-- **Complete PIN-8 client trace AIR validity**: every honest `AspisV2ClientPin8.transfer` or
`AspisV2ClientPin8.withdrawal` produces a 139-link, 215-active-row trace satisfying both
`IOP.Valid (baseNK (Wire.statement p).statement D)` and `AirNK (Wire.statement p).statement D`. -/
theorem made_valid_air_nk (a : ArgsNK) (h : ValidInputNK a) (p : Wire.PublicPayment)
    (fields : fieldsNK a = inputs p) (treeOK : correctTree p) (D : Geometry M F G) :
    IOP.Valid (baseNK (Wire.statement p).statement D) (Coupling.R3.Witness.logical (actual (madeNK a h))) ∧
    AirNK (Wire.statement p).statement D (Coupling.R3.Witness.logical (actual (madeNK a h))) := by
  have hvalid : IOP.Valid (baseNK (Wire.statement p).statement D) (Coupling.R3.Witness.logical (actual (madeNK a h))) :=
    validTraceNK (Wire.statement p).statement D a h
      (allFamiliesNK a h p fields D
        (familiesNK a h p fields D
          (madeBlockEquationsNK a h p fields treeOK D)))
      (includeBalanceNK (Wire.statement p).statement a h
        (linksNK (Wire.statement p).statement a h
          (madeBlockLinksNK a h p fields treeOK)))
  exact ⟨hvalid, (exactAirNK (Wire.statement p).statement D _).mpr hvalid⟩

#print axioms authKeyLinkNK
#print axioms madeBlockLinksNK
#print axioms made_valid_air_nk
end V2.ClientProof.Round.NK
