import nkwallet.join.ClientCommonNK
import CommonBlocks

noncomputable section
namespace V2.ClientProof.Round.NK
open Aeneas Aeneas.Std V2.Funds.BoundedCollision
open Sound Sound.IOP Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete
open Perm (State24 state24OfArray StateCanonical digest24OfArray DigestCanonical digestOfState24)
open V2.ClientProof.Matrix
open V2.ClientProof (Words)
open V2.ClientProof.NK V2.ClientProof.Construction V2.ClientProof.Construction.NK
open V2.ClientProof.Interval (inc number more ended returned)
open V2.ClientProof.Round
open AspisV2Client AspisV2ClientPin8
open AspisV2Client.aspis_statement.pool_v1.f5w24_trace
open AspisV2Client.aspis_statement.pool_v1.f5w24_types
open AspisV2Client.aspis_statement.poseidon24
open V2.NKWallet.ClientParityNK
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
set_option pp.maxSteps 140

private theorem copy2R :
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop2 =
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop0 := by
  with_unfolding_all rfl
private theorem copy3R :
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop3 =
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop1 := by
  with_unfolding_all rfl
private theorem copy4R :
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop4 =
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop0 := by
  with_unfolding_all rfl
private theorem copy5R :
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop5 =
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop1 := by
  with_unfolding_all rfl
private theorem copy6R :
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop6 =
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop0 := by
  with_unfolding_all rfl
private theorem copy7R :
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop7 =
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop1 := by
  with_unfolding_all rfl

/-- Initial state of Block 0 before absorbing `nk`: `ak` in lanes `10..19`, `OWNER_TWEAK` in lane `23`. -/
def ownerPreStateNK (ak : Words) : State24 := fun i =>
  if h : 10 ≤ i.val ∧ i.val < 20 then
    ((ak.val[i.val - 10]'(by rw [ak.property]; change i.val - 10 < 10; omega)).val : M24)
  else if i.val = 23 then (0x41531007 : M24)
  else 0

private theorem wp_spec_exists_r {α : Type} {m : Result α} {P : α → Prop}
    (h : Aeneas.Std.WP.spec m P) : ∃ x, m = .ok x ∧ P x := by
  cases hok : m with
  | div => rw [hok, Aeneas.Std.WP.spec_div] at h; exact False.elim h
  | ret x => rw [hok, Aeneas.Std.WP.spec_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    cases e with
    | fail err =>
      have hf : Result.vis (RustEffect.Input.fail err) k = Result.fail err := by
        unfold Result.fail; congr 1; funext x; exact x.elim
      rw [hok, hf, Aeneas.Std.WP.spec_fail] at h; exact False.elim h

theorem ownerInputsNK_states (ak nk : Words) (cak : DigestCanonical ak) (cnk : DigestCanonical nk) :
    ∃ pre2 absorb1, ownerInputsNK ak nk = .ok (pre2, absorb1) ∧
      StateCanonical pre2 ∧ Clean absorb1.val ∧
      state24OfArray pre2 = ownerPreStateNK ak ∧
      (∀ j, j < 14 → wordAt absorb1.val j = if j < 10 then wordAt nk.val j else 0) ∧
      absorb (state24OfArray pre2) absorb1.val 0 14 = ownerInitNK ak nk := by
  obtain ⟨pre2, abs1, hinp, cpre2, cabs1, habs⟩ := ownerInputsNK_spec ak nk cak cnk
  have haklen : ak.val.length = 10 := ak.property
  have hnklen : nk.val.length = 10 := nk.property
  -- Unpack ownerInputsNK directly to recover pre2.val and abs1.val
  have hmut1_spec := core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
    { start := 10#usize, «end» := 20#usize }
    (Array.repeat 24#usize AspisV2Client.aspis_core.field.M31.ZERO).to_slice
    (by decide) (by simp [Array.to_slice, Slice.length, Array.repeat])
  obtain ⟨⟨s1, bk1⟩, hm1, _, hlen1, hbk1⟩ := wp_spec_exists_r hmut1_spec
  have hmut1 : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice AspisV2Client.aspis_core.field.M31))
      (Array.repeat 24#usize AspisV2Client.aspis_core.field.M31.ZERO)
      { start := 10#usize, «end» := 20#usize } =
      .ok (s1, fun o => (Array.repeat 24#usize AspisV2Client.aspis_core.field.M31.ZERO).from_slice (bk1 o)) := by
    simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut, hm1]
  have hcopy1 : core.slice.Slice.copy_from_slice
      AspisV2Client.aspis_core.field.M31.Insts.CoreMarkerCopy s1 (Array.to_slice ak) =
      .ok (Array.to_slice ak) := by
    unfold core.slice.Slice.copy_from_slice
    have hlen_eq : s1.len = (Array.to_slice ak).len :=
      UScalar.val_eq_imp _ _ (by simp [Slice.len, Slice.length] at hlen1 ⊢; simp [hlen1, Array.to_slice, haklen])
    simp [hlen_eq]
  let pre1 := (Array.repeat 24#usize AspisV2Client.aspis_core.field.M31.ZERO).from_slice (bk1 (Array.to_slice ak))
  have hpre1_val : pre1.val = List.replicate 10 0#u32 ++ ak.val ++ List.replicate 4 0#u32 := by
    have hb1 := hbk1 (Array.to_slice ak)
    unfold pre1
    rw [hb1]
    simp [Array.from_slice, Slice.setSlice!, Array.to_slice, List.setSlice!, Array.repeat,
      Array.from_val, AspisV2Client.aspis_core.field.M31.ZERO, haklen,
      List.take_replicate, List.drop_replicate, List.append_assoc]
  have hmut2_spec := core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
    { «end» := 10#usize }
    (Array.repeat 14#usize AspisV2Client.aspis_core.field.M31.ZERO).to_slice
    (by simp [Array.to_slice, Slice.length, Array.repeat])
  obtain ⟨⟨s4, bk2⟩, hm2, _, hlen2, hbk2⟩ := wp_spec_exists_r hmut2_spec
  have hmut2 : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice AspisV2Client.aspis_core.field.M31))
      (Array.repeat 14#usize AspisV2Client.aspis_core.field.M31.ZERO) { «end» := 10#usize } =
      .ok (s4, fun o => (Array.repeat 14#usize AspisV2Client.aspis_core.field.M31.ZERO).from_slice (bk2 o)) := by
    simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut, hm2]
  have hcopy2 : core.slice.Slice.copy_from_slice
      AspisV2Client.aspis_core.field.M31.Insts.CoreMarkerCopy s4 (Array.to_slice nk) =
      .ok (Array.to_slice nk) := by
    unfold core.slice.Slice.copy_from_slice
    have hlen_eq : s4.len = (Array.to_slice nk).len :=
      UScalar.val_eq_imp _ _ (by simp [Slice.len, Slice.length] at hlen2 ⊢; simp [hlen2, Array.to_slice, hnklen])
    simp [hlen_eq]
  have hinp' := hinp
  unfold ownerInputsNK at hinp'
  simp only [hmut1, hcopy1, hmut2, hcopy2, lift, bind_ok, uncurry] at hinp'
  obtain ⟨pre2', hpre2', hinp'⟩ := returned hinp'
  simp only [Result.ok.injEq, Prod.mk.injEq] at hinp'
  obtain ⟨rfl, rfl⟩ := hinp'
  have hpre2_val : pre2'.val = pre1.val.set 23 1095962631#u32 := by
    have hu : Array.update pre1 23#usize AspisV2ClientPin8.aspis_statement.poseidon24.OWNER_TWEAK =
        .ok (Array.from (pre1.val.set 23 1095962631#u32) (by rw [List.length_set, pre1.property])) := by
      simp [Array.update, pre1.property, AspisV2ClientPin8.aspis_statement.poseidon24.OWNER_TWEAK]
    have heq := Result.ok_injective (hpre2'.symm.trans hu)
    rw [heq]; simp [Array.from_val]
  have habs1_val :
      ((Array.repeat 14#usize AspisV2Client.aspis_core.field.M31.ZERO).from_slice (bk2 (Array.to_slice nk))).val =
      nk.val ++ List.replicate 4 0#u32 := by
    have hb2 := hbk2 (Array.to_slice nk)
    simp only [Array.from_slice, hb2]
    simp [Array.to_slice, List.setSlice!, Array.repeat, Array.from_val,
      AspisV2Client.aspis_core.field.M31.ZERO, hnklen, List.drop_replicate]
  refine ⟨pre2', _, hinp, cpre2, cabs1, ?_, ?_, habs⟩
  · funext i
    simp only [state24OfArray, ownerPreStateNK]
    have hlt24 : i.val < 24 := i.isLt
    have hset : pre2'.val[i.val]'(by rw [pre2'.property]; exact hlt24) =
        (pre1.val.set 23 1095962631#u32)[i.val]'(by rw [List.length_set, pre1.property]; exact hlt24) := by
      simp only [hpre2_val]
    change ((pre2'.val[i.val]'(by rw [pre2'.property]; exact hlt24)).val : M24) = _
    rw [hset]
    by_cases h23 : i.val = 23
    · simp [h23]
    · rw [List.getElem_set_ne (by omega)]
      have h1 : pre1.val[i.val]'(by rw [pre1.property]; exact hlt24) =
          (List.replicate 10 0#u32 ++ ak.val ++ List.replicate 4 0#u32)[i.val]'(by simp [haklen]) := by
        simp only [hpre1_val]
      rw [h1]
      by_cases h10 : i.val < 10
      · have hnot : ¬(10 ≤ i.val ∧ i.val < 20) := by omega
        rw [dite_eq_right hnot, ite_eq_right h23,
          List.getElem_append_left (by simp [haklen]; omega),
          List.getElem_append_left (by simp; omega), List.getElem_replicate _]
        rfl
      · by_cases h20 : i.val < 20
        · have hmid : 10 ≤ i.val ∧ i.val < 20 := ⟨by omega, h20⟩
          rw [dite_eq_left hmid, List.getElem_append_left (by simp [haklen]; omega),
            List.getElem_append_right (by simp; omega)]
          simp
        · have hnot : ¬(10 ≤ i.val ∧ i.val < 20) := by omega
          rw [dite_eq_right hnot, ite_eq_right h23,
            List.getElem_append_right (by simp [haklen]; omega), List.getElem_replicate _]
          rfl
  · intro j hj
    simp only [wordAt, habs1_val]
    by_cases h10 : j < 10
    · rw [ite_eq_left h10, List.getElem?_append_left (by rw [hnklen]; exact h10)]
    · rw [ite_eq_right h10, List.getElem?_append_right (by rw [hnklen]; omega)]
      rw [List.getElem?_eq_getElem (by simp [hnklen]; omega), List.getElem_replicate _]
      rfl

structure CommonRecordNK (ak owner : Words) (x : InputNK) (a : U32) (anchor nullifier : Words) (u : CTrace) : Prop where
  zt : ZeroTails u
  akEq : digest24OfArray ak = digestOfState24 (sponge 0x41530009 x.auth_secret.val)
  ownerEq : digest24OfArray owner = digestOfState24 (Perm.permute24 (ownerInitNK ak x.nullifier_key))
  b0 : Slot u 0 (ownerPreStateNK ak)
    (fun j => if j < 10 then wordAt x.nullifier_key.val j else 0)
    (Perm.permute24 (ownerInitNK ak x.nullifier_key))
  b1 : let inN := owner.val ++ x.salt.val ++ [x.value, a]
    Slot u 1 (ClientProof.initial 0x41530003 22) (fun j => wordAt inN j)
      (Perm.permute24 (absorb (ClientProof.initial 0x41530003 22) inN 0 14))
  b2 : let inN := owner.val ++ x.salt.val ++ [x.value, a]
    Slot u 2 (Perm.permute24 (absorb (ClientProof.initial 0x41530003 22) inN 0 14))
      (fun j => if j < 8 then wordAt inN (14 + j) else 0)
      (sponge 0x41530003 inN)
  b2Out : digestOfState24 (sponge 0x41530003 (owner.val ++ x.salt.val ++ [x.value, a])) =
    digest24OfArray (chosenNK x)
  b3 : Slot u 3 (ClientProof.initial 0x41530009 10)
    (fun j => if j < 10 then wordAt x.auth_secret.val j else 0)
    (sponge 0x41530009 x.auth_secret.val)
  p0 : PathRow u 0 (slotNK x) (chosenNK x) x.pair_leaf.first_commitment x.pair_leaf.second_commitment
  b4 : Slot u 4 (pairInit x.pair_leaf.second_commitment (occNK x))
    (leftRate x.pair_leaf.first_commitment)
    (pairOut x.pair_leaf.first_commitment x.pair_leaf.second_commitment (occNK x))
  b4Out : digestOfState24 (pairOut x.pair_leaf.first_commitment x.pair_leaf.second_commitment (occNK x)) =
    digest24OfArray (Path.leaf x.pair_leaf)
  localSteps : ∀ j : Usize, j.val < 20 →
    let cur := walk x.membership_siblings.val (localBit x.membership_index) j.val 0#usize (Path.leaf x.pair_leaf)
    let sib := Path.get x.membership_siblings.val j.val
    let b := localBit x.membership_index j
    let p := orient cur sib b
    PathRow u (1 + j.val) b cur p.1 p.2 ∧
    Slot u (5 + j.val) (nodeInit p.2) (leftRate p.1) (nodeOut p.1 p.2) ∧
    digestOfState24 (nodeOut p.1 p.2) =
      digest24OfArray (walk x.membership_siblings.val (localBit x.membership_index) (j.val + 1) 0#usize (Path.leaf x.pair_leaf))
  upperSteps : ∀ j : Usize, j.val < 3 →
    let lr := walk x.membership_siblings.val (localBit x.membership_index) 20 0#usize (Path.leaf x.pair_leaf)
    let cur := walk x.super_root_siblings.val (upperBit x.input_lane) j.val 0#usize lr
    let sib := Path.get x.super_root_siblings.val j.val
    let b := upperBit x.input_lane j
    let p := orient cur sib b
    PathRow u (21 + j.val) b cur p.1 p.2 ∧
    Slot u (54 + j.val) (nodeInit p.2) (leftRate p.1) (nodeOut p.1 p.2) ∧
    digestOfState24 (nodeOut p.1 p.2) =
      digest24OfArray (walk x.super_root_siblings.val (upperBit x.input_lane) (j.val + 1) 0#usize lr)
  upperRoot : walk x.super_root_siblings.val (upperBit x.input_lane) 3 0#usize
    (walk x.membership_siblings.val (localBit x.membership_index) 20 0#usize (Path.leaf x.pair_leaf)) = anchor
  b25 : let nfI := x.nullifier_key.val ++ x.salt.val
    Slot u 25 (ClientProof.initial 0x41530002 20) (fun j => wordAt nfI j)
      (Perm.permute24 (absorb (ClientProof.initial 0x41530002 20) nfI 0 14))
  b26 : let nfI := x.nullifier_key.val ++ x.salt.val
    Slot u 26 (Perm.permute24 (absorb (ClientProof.initial 0x41530002 20) nfI 0 14))
      (fun j => if j < 6 then wordAt nfI (14 + j) else 0)
      (nf x.nullifier_key x.salt)
  b26Out : digestOfState24 (nf x.nullifier_key x.salt) = digest24OfArray nullifier

theorem CommonRecordNK.preserved {ak owner : Words} {x : InputNK} {a : U32} {anchor nullifier : Words}
    {t u : CTrace} {S : Nat → Prop} (r : CommonRecordNK ak owner x a anchor nullifier t)
    (ztu : ZeroTails u) (pb : PreservedBlocks t u S)
    (out : ∀ b, (b < 27 ∨ 54 ≤ b ∧ b < 57) → ¬S b)
    (pp : PathPreserved t u (fun _ => False)) : CommonRecordNK ak owner x a anchor nullifier u where
  zt := ztu
  akEq := r.akEq
  ownerEq := r.ownerEq
  b0 := r.b0.preserved (by decide) pb (out 0 (by omega))
  b1 := r.b1.preserved (by decide) pb (out 1 (by omega))
  b2 := r.b2.preserved (by decide) pb (out 2 (by omega))
  b2Out := r.b2Out
  b3 := r.b3.preserved (by decide) pb (out 3 (by omega))
  p0 := r.p0.preserved (by decide) pp id
  b4 := r.b4.preserved (by decide) pb (out 4 (by omega))
  b4Out := r.b4Out
  localSteps j hj :=
    let st := r.localSteps j hj
    ⟨st.1.preserved (by omega) pp id, st.2.1.preserved (by omega) pb (out (5 + j.val) (by omega)), st.2.2⟩
  upperSteps j hj :=
    let st := r.upperSteps j hj
    ⟨st.1.preserved (by omega) pp id, st.2.1.preserved (by omega) pb (out (54 + j.val) (by omega)), st.2.2⟩
  upperRoot := r.upperRoot
  b25 := r.b25.preserved (by decide) pb (out 25 (by omega))
  b26 := r.b26.preserved (by decide) pb (out 26 (by omega))
  b26Out := r.b26Out

theorem commonSlotsNK (x : InputNK) (a : U32) (anchor nullifier : Words)
    (h : OpeningNK x a anchor nullifier) (t : CTrace) (g : Good t) (zt : ZeroTails t)
    (cv : x.value.val < P24) (ca : a.val < P24) (cn : DigestCanonical nullifier) :
    ∃ s u ak owner, AspisV2ClientPin8.aspis_statement.pool_v1.f5w24_trace.build_common_24 t x a =
      .ok (.Ok (anchor, nullifier, chosenNK x, s), u) ∧
      Good u ∧ StateCanonical s ∧ state24OfArray s = nf x.nullifier_key x.salt ∧
      CommonRecordNK ak owner x a anchor nullifier u := by
  -- Block 3: auth key ak = H(AUTH_DOMAIN, auth_secret)
  have eauth : x.auth_secret.to_slice.val = x.auth_secret.val := by simp [Array.to_slice]
  have lauth : x.auth_secret.to_slice.val.length = 10 := by rw [eauth, x.auth_secret.property]; rfl
  obtain ⟨ak, t1, hak, g1, cak, eak, sl3, aw3⟩ := sponge1Slot t 3#usize
    AspisV2ClientPin8.aspis_statement.poseidon24.AUTH_DOMAIN
    x.auth_secret.to_slice g (by decide)
    (by unfold AspisV2ClientPin8.aspis_statement.poseidon24.AUTH_DOMAIN; decide)
    (by rw [eauth]; exact cleanOfCanonical _ h.auth) (by omega) (by omega)
  have dom3 : AspisV2ClientPin8.aspis_statement.poseidon24.AUTH_DOMAIN.val = 0x41530009 := by
    unfold AspisV2ClientPin8.aspis_statement.poseidon24.AUTH_DOMAIN; rfl
  rw [dom3, lauth, eauth] at sl3
  rw [dom3, eauth] at eak
  have zt1 := zt.away aw3
  -- Block 0: split-key owner = P(nk || ak || 0 || 0 || 0 || OWNER_TWEAK)[0..10]
  obtain ⟨pre2, abs1, hinp, cpre2, cabs1, hpreState, habsWord, habsInit⟩ :=
    ownerInputsNK_states ak x.nullifier_key cak h.key
  obtain ⟨out, t2, hout, g2, cout, eout, sl0_raw, aw0⟩ :=
    blockSlot t1 0#usize pre2 abs1 g1 (by decide) cpre2 cabs1
  rw [habsInit] at eout
  have sl0 : Slot t2 0 (ownerPreStateNK ak)
      (fun j => if j < 10 then wordAt x.nullifier_key.val j else 0)
      (Perm.permute24 (ownerInitNK ak x.nullifier_key)) := by
    obtain ⟨rate, hrate, hphys⟩ := sl0_raw
    rw [hpreState, eout] at hphys
    exact ⟨rate, fun j hj => (hrate j hj).trans (habsWord j hj), hphys⟩
  have zt2 := zt1.away aw0
  obtain ⟨o, ho, eo, co_of⟩ := firstTen_spec out
  have co : DigestCanonical o := co_of cout
  rw [eout] at eo
  -- Blocks 1, 2: input note commitment
  obtain ⟨inp, d1, t3, hi, hd1, g3, cd1, ed1, sl1, sl2, pb12, pp12, zt12⟩ :=
    writeNoteSlots t2 1#usize o x.salt x.value a g2 (by decide) co h.salt cv ca
  have cc : DigestCanonical (chosenNK x) := by unfold chosenNK; split; exact h.second; exact h.first
  have eqChosen : d1 = chosenNK x := sameWords cd1 cc (ed1.trans (h.commitment ak o cak eak co eo))
  have ed1' : digestOfState24 (sponge 0x41530003 (o.val ++ x.salt.val ++ [x.value, a])) =
      digest24OfArray (chosenNK x) := h.commitment ak o cak eak co eo
  rw [eqChosen] at hd1
  have zt3 := zt12 zt2
  -- Path row 0 & Block 4: pair leaf
  have smallSlot : (slotNK x).val < P24 := by unfold slotNK; cases x.selected_second <;> with_unfolding_all decide
  obtain ⟨t4, hp0, g4, pr0, pl0, pp0⟩ := pathAuxSlot t3 0#usize (slotNK x) (chosenNK x)
    x.pair_leaf.first_commitment x.pair_leaf.second_commitment g3 (by decide) smallSlot
    (cleanOfCanonical _ cc) (cleanOfCanonical _ h.first) (cleanOfCanonical _ h.second)
  have zt4 := zt3.low pl0
  obtain ⟨d4, t5, h4, g5, cd4, ed4, eout4, sl4, aw4⟩ := pairLeafSlot t4 4#usize x.pair_leaf.first_commitment
    x.pair_leaf.second_commitment (occNK x) g4 (by decide)
    (cleanOfCanonical _ h.first) (cleanOfCanonical _ h.second)
  obtain ⟨_, cl4, el4⟩ := (Path.leafHash x.pair_leaf).choose_spec
  have eqLeaf : d4 = Path.leaf x.pair_leaf := sameWords cd4 cl4 (ed4.trans el4.symm)
  rw [eqLeaf] at h4
  have eout4' : digestOfState24 (pairOut x.pair_leaf.first_commitment x.pair_leaf.second_commitment (occNK x)) =
      digest24OfArray (Path.leaf x.pair_leaf) := eout4.trans el4.symm
  have zt5 := zt4.away aw4
  -- Blocks 5..24 & Path rows 1..20: localWalk
  obtain ⟨t6, hloc, g6, c6, locSteps, pbLoc, ppLoc, ztLoc⟩ := localWalkSlots x.membership_siblings x.membership_index
    h.siblings 20 0#usize t5 (Path.leaf x.pair_leaf) rfl g5 cl4
  have zt6 := ztLoc zt5
  -- Blocks 54..56 & Path rows 21..23: upperWalk
  obtain ⟨t7, hupp, g7, _, uppSteps, pbUpp, ppUpp, ztUpp⟩ := upperWalkSlots x.super_root_siblings x.input_lane
    h.upper 3 0#usize t6 _ rfl g6 c6
  have zt7 := ztUpp zt6
  -- Blocks 25, 26: nullifier sponge
  obtain ⟨w, ew, hw⟩ := input20 x.nullifier_key x.salt
  have enf : w.to_slice.val = x.nullifier_key.val ++ x.salt.val := by simp [Array.to_slice, ew]
  have lnf : w.to_slice.val.length = 20 := by rw [enf, List.length_append, x.nullifier_key.property, x.salt.property]; rfl
  obtain ⟨s, u, hs, gu, cs, es, sl25, sl26, pb25, pp25, zt25⟩ := sponge2StateSlot t7 25#usize
    AspisV2Client.aspis_statement.spend.DOMAIN_NULLIFIER w.to_slice g7 (by decide)
    (by unfold AspisV2Client.aspis_statement.spend.DOMAIN_NULLIFIER; decide)
    (by rw [enf]; exact appendClean (cleanOfCanonical _ h.key) (cleanOfCanonical _ h.salt))
    (by omega) (by omega)
  have domNf : AspisV2Client.aspis_statement.spend.DOMAIN_NULLIFIER.val = 0x41530002 := by
    unfold AspisV2Client.aspis_statement.spend.DOMAIN_NULLIFIER; rfl
  rw [domNf, lnf, enf] at sl25 sl26
  rw [domNf, enf] at es
  have ztu := zt25 zt7
  obtain ⟨n, hn, en, c⟩ := firstTen_spec s
  have esNf : state24OfArray s = nf x.nullifier_key x.salt := es
  rw [esNf] at en
  have nn := sameWords (c cs) cn (en.trans h.serial)
  have fin : finishInputNK t7 x anchor (chosenNK x) = .ok (.Ok (anchor, nullifier, chosenNK x, s), u) := by
    simp only [finishInputNK, hw, hs, hn, nn, bind_ok, uncurry]
  have ord : ordered_24 (chosenNK x) (otherNK x) (slotNK x) =
      .ok (x.pair_leaf.first_commitment, x.pair_leaf.second_commitment) := by
    rw [Construction.ordered]; unfold orient chosenNK otherNK slotNK; cases x.selected_second <;> with_unfolding_all rfl
  have hupp' : build_common_24_loop1 ⟨0#usize, 3#usize⟩ t6 x.input_lane x.super_root_siblings
      (walk x.membership_siblings.val (localBit x.membership_index) 20 0#usize (Path.leaf x.pair_leaf)) =
      .ok (t7, anchor) := by
    rw [← rootNK.eq_def x, h.membership] at hupp; exact hupp
  have hCommon : AspisV2ClientPin8.aspis_statement.pool_v1.f5w24_trace.build_common_24 t x a =
      .ok (.Ok (anchor, nullifier, chosenNK x, s), u) := by
    have leafEq : x.pair_leaf.leaf_digest = .ok (Path.leaf x.pair_leaf) := (Path.leafHash _).choose_spec.1
    have selEq : (if x.selected_second then Result.ok x.pair_leaf.second_commitment
        else Result.ok x.pair_leaf.first_commitment) = .ok (chosenNK x) := by unfold chosenNK; split <;> rfl
    have othEq : (if x.selected_second then Result.ok x.pair_leaf.first_commitment
        else Result.ok x.pair_leaf.second_commitment) = .ok (otherNK x) := by unfold otherNK; split <;> rfl
    unfold slotNK at ord hp0
    unfold occNK at h4
    simp only [finishInputNK, nfWords, firstTen, Std.bind_assoc, bind_ok, uncurry, lift,
      AspisV2Client.aspis_core.field.M31.ZERO] at fin
    unfold AspisV2ClientPin8.aspis_statement.pool_v1.f5w24_trace.build_common_24
    simp only [
      eq_aspis_statement_poseidon24_digest24_canonical,
      eq_aspis_statement_pool_v1_f5w24_trace_write_sponge_24,
      eq_aspis_statement_pool_v1_f5w24_trace_write_permutation_24,
      eq_aspis_statement_pool_v1_f5w24_trace_note_input_24,
      eq_aspis_statement_pool_v1_f5w24_trace_ordered_24,
      eq_aspis_statement_pool_v1_f5w24_trace_write_path_aux_24,
      eq_aspis_statement_pool_v1_f5w24_trace_write_pair_leaf_24,
      eq_aspis_statement_pool_v1_f5w24_trace_write_sponge_state_24,
      eq_aspis_statement_pool_v1_f5w24_types_PairLeafWitness24_leaf_digest,
      eq_aspis_statement_pool_v1_f5w24_trace_build_common_24_loop0,
      eq_aspis_statement_pool_v1_f5w24_trace_build_common_24_loop1,
      eq_aspis_statement_pool_v1_f5w24_trace_build_common_24_loop2,
      eq_aspis_statement_pool_v1_f5w24_trace_build_common_24_loop3,
      eq_aspis_statement_pool_v1_f5w24_trace_build_common_24_loop4,
      eq_aspis_statement_pool_v1_f5w24_trace_build_common_24_loop5,
      eq_aspis_statement_pool_v1_f5w24_trace_build_common_24_loop6,
      eq_aspis_statement_pool_v1_f5w24_trace_build_common_24_loop7,
      eq_aspis_statement_spend_DOMAIN_NOTE,
      eq_aspis_statement_spend_DOMAIN_NULLIFIER,
      eq_aspis_core_field_M31_ZERO,
      eq_M31_ONE, eq_M31_Copy, eq_M31_PartialEq, eq_M31_PartialEq_eq,
      checked h.auth, checked h.key, ite_true,
      lift, bind_ok, uncurry, hak]
    unfold ownerInputsNK at hinp
    simp only [lift, bind_ok] at hinp
    obtain ⟨⟨s1, back1⟩, hs1, hinp⟩ := returned hinp
    obtain ⟨s3, hs3, hinp⟩ := returned hinp
    obtain ⟨pre2', hpre2', hinp⟩ := returned hinp
    obtain ⟨⟨s4, back2⟩, hs4, hinp⟩ := returned hinp
    obtain ⟨s6, hs6, hinp⟩ := returned hinp
    simp only [Result.ok.injEq, Prod.mk.injEq] at hinp
    obtain ⟨rfl, rfl⟩ := hinp
    unfold firstTen at ho
    obtain ⟨m0, hm0, ho⟩ := returned ho
    obtain ⟨m1, hm1, ho⟩ := returned ho
    obtain ⟨m2, hm2, ho⟩ := returned ho
    obtain ⟨m3, hm3, ho⟩ := returned ho
    obtain ⟨m4, hm4, ho⟩ := returned ho
    obtain ⟨m5, hm5, ho⟩ := returned ho
    obtain ⟨m6, hm6, ho⟩ := returned ho
    obtain ⟨m7, hm7, ho⟩ := returned ho
    obtain ⟨m8, hm8, ho⟩ := returned ho
    obtain ⟨m9, hm9, ho⟩ := returned ho
    cases Result.ok_injective ho
    simp only [hs1, hs3, hpre2', hs4, hs6, hout, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9,
      hi, hd1, bind_ok, uncurry, lift,
      copy2R, copy3R, copy4R, copy5R, copy6R, copy7R,
      selEq, othEq, equal, ord, hp0, leafEq, unequal,
      AspisV2Client.aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,
      Bool.false_eq_true, ite_false]
    have one := h.occupied
    rcases h.bit with e | e
    · have off : x.selected_second = false := by
        by_contra! bad
        have f := one (by simpa using bad)
        rw [e] at f; exact absurd f (by decide)
      simp only [e, ne_eq, not_true_eq_false, decide_false] at h4
      simp only [off, e, AspisV2Client.aspis_core.field.M31.ZERO, ne_eq, not_true_eq_false,
        decide_false, Bool.false_eq_true, ite_false, h4, bind_ok, uncurry, equal, hloc, hupp']
      exact fin
    · have diff : (1#u32) ≠ 0#u32 := by decide
      simp only [e, ne_eq, diff, not_false_eq_true, decide_true] at h4
      simp only [e, AspisV2Client.aspis_core.field.M31.ZERO, AspisV2Client.aspis_core.field.M31.ONE,
        diff, ne_eq, not_false_eq_true, not_true_eq_false, decide_true, decide_false,
        Bool.false_eq_true, ite_false, h4, bind_ok, uncurry, equal, hloc, hupp', ite_self]
      exact fin
  -- Combine preservation across steps
  change Away t1 t2 (16 * 0) at aw0
  change PreservedBlocks t2 t3 (fun b => b = 1 ∨ b = 2) at pb12
  change Away t4 t5 (16 * 4) at aw4
  change PreservedBlocks t5 t6 (fun blk => 5 + 0 ≤ blk ∧ blk < 25) at pbLoc
  change PathPreserved t5 t6 (fun idx => 1 + 0 ≤ idx ∧ idx < 21) at ppLoc
  change PreservedBlocks t6 t7 (fun blk => 54 + 0 ≤ blk ∧ blk < 57) at pbUpp
  change PathPreserved t6 t7 (fun idx => 21 + 0 ≤ idx ∧ idx < 24) at ppUpp
  change PreservedBlocks t7 u (fun b => b = 25 ∨ b = 26) at pb25
  have pbFrom5 : PreservedBlocks t5 u (fun blk => (5 ≤ blk ∧ blk < 25) ∨ (54 ≤ blk ∧ blk < 57) ∨ blk = 25 ∨ blk = 26) :=
    ((pbLoc.trans pbUpp).trans pb25).mono (by intro blk h; rcases h with (h | h) | h <;> omega)
  have ppFrom5 : PathPreserved t5 u (fun idx => 1 ≤ idx ∧ idx < 24) :=
    ((ppLoc.trans ppUpp).trans pp25).mono (by intro idx h; rcases h with (h | h) | h; omega; omega; exact h.elim)
  have pbFrom3 : PreservedBlocks t3 u (fun blk => blk = 4 ∨ (5 ≤ blk ∧ blk < 25) ∨ (54 ≤ blk ∧ blk < 57) ∨ blk = 25 ∨ blk = 26) :=
    (((PreservedBlocks.ofLow pl0).trans (PreservedBlocks.ofAway aw4)).trans pbFrom5).mono
      (by intro blk h; rcases h with (h | h) | h; exact h.elim; exact .inl h; exact .inr h)
  have pbFrom2 : PreservedBlocks t2 u (fun blk => (1 ≤ blk ∧ blk < 3) ∨ blk = 4 ∨ (5 ≤ blk ∧ blk < 25) ∨ (54 ≤ blk ∧ blk < 57) ∨ blk = 25 ∨ blk = 26) :=
    (pb12.trans pbFrom3).mono (by intro blk h; rcases h with (h | h) | h <;> omega)
  have pbFrom1 : PreservedBlocks t1 u (fun blk => blk = 0 ∨ (1 ≤ blk ∧ blk < 3) ∨ blk = 4 ∨ (5 ≤ blk ∧ blk < 25) ∨ (54 ≤ blk ∧ blk < 57) ∨ blk = 25 ∨ blk = 26) :=
    ((PreservedBlocks.ofAway aw0).trans pbFrom2).mono (by intro blk h; rcases h with h | h; exact .inl h; exact .inr h)
  refine ⟨s, u, ak, o, hCommon, gu, cs, esNf, {
    zt := ztu
    akEq := eak
    ownerEq := eo
    b0 := sl0.preserved (by decide) pbFrom2 (by omega)
    b1 := sl1.preserved (by decide) pbFrom3 (by omega)
    b2 := sl2.preserved (by decide) pbFrom3 (by omega)
    b2Out := ed1'
    b3 := sl3.preserved (by decide) pbFrom1 (by omega)
    p0 := (pr0.away (by decide) (by decide) aw4).preserved (by decide) ppFrom5 (by omega)
    b4 := sl4.preserved (by decide) pbFrom5 (by omega)
    b4Out := eout4'
    localSteps := fun j hj => by
      have st := locSteps j (Nat.zero_le _) hj
      have pbAfterLoc : PreservedBlocks t6 u (fun blk => (54 ≤ blk ∧ blk < 57) ∨ blk = 25 ∨ blk = 26) :=
        (pbUpp.trans pb25).mono (by intro blk h; rcases h with h | h <;> omega)
      have ppAfterLoc : PathPreserved t6 u (fun idx => 21 ≤ idx ∧ idx < 24) :=
        (ppUpp.trans pp25).mono (by intro idx h; rcases h with h | h; omega; exact h.elim)
      refine ⟨st.1.preserved (by omega) ppAfterLoc (by omega),
        st.2.1.preserved (by omega) pbAfterLoc (by omega), st.2.2⟩
    upperSteps := fun j hj => by
      have st := uppSteps j (Nat.zero_le _) hj
      refine ⟨st.1.preserved (by omega) pp25 id,
        st.2.1.preserved (by omega) pb25 (by omega), st.2.2⟩
    upperRoot := h.membership
    b25 := sl25
    b26 := sl26
    b26Out := h.serial
  }⟩

#print axioms ownerInputsNK_states
#print axioms commonSlotsNK
end V2.ClientProof.Round.NK
