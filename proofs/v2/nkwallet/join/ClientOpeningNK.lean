import nkwallet.join.ClientParityNK
import nkwallet.join.BuilderNK
import ClientCommon

noncomputable section
namespace V2.ClientProof.Construction.NK
open Aeneas Aeneas.Std Result AspisV2Client AspisV2ClientPin8
open AspisV2Client.aspis_statement.pool_v1.f5w24_trace
open AspisV2Client.aspis_statement.pool_v1.f5w24_types
open AspisV2Client.aspis_statement.poseidon24
open V2.ClientProof.Matrix V2.Funds.BoundedCollision
open Perm (DigestCanonical digest24OfArray StateCanonical state24OfArray digestOfState24)
open V2.ClientProof.Interval (inc number more ended)
open V2.ClientProof.NK V2.NKWallet.ClientParityNK
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

theorem eq_M31_ONE :
    AspisV2ClientPin8.aspis_core.field.M31.ONE =
    AspisV2Client.aspis_core.field.M31.ONE := by
  unfold AspisV2ClientPin8.aspis_core.field.M31.ONE AspisV2Client.aspis_core.field.M31.ONE; rfl

theorem eq_M31_Copy :
    AspisV2ClientPin8.aspis_core.field.M31.Insts.CoreMarkerCopy =
    AspisV2Client.aspis_core.field.M31.Insts.CoreMarkerCopy := by
  unfold AspisV2ClientPin8.aspis_core.field.M31.Insts.CoreMarkerCopy
    AspisV2Client.aspis_core.field.M31.Insts.CoreMarkerCopy; rfl

theorem eq_M31_PartialEq_eq :
    AspisV2ClientPin8.aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq =
    AspisV2Client.aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq := by
  unfold AspisV2ClientPin8.aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq
    AspisV2Client.aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq; rfl

theorem eq_M31_PartialEq :
    AspisV2ClientPin8.aspis_core.field.M31.Insts.CoreCmpPartialEqM31 =
    AspisV2Client.aspis_core.field.M31.Insts.CoreCmpPartialEqM31 := by
  unfold AspisV2ClientPin8.aspis_core.field.M31.Insts.CoreCmpPartialEqM31
    AspisV2Client.aspis_core.field.M31.Insts.CoreCmpPartialEqM31
  rw [eq_M31_PartialEq_eq]

def chosenNK (x : InputNK) := if x.selected_second then x.pair_leaf.second_commitment
  else x.pair_leaf.first_commitment
def otherNK (x : InputNK) := if x.selected_second then x.pair_leaf.first_commitment
  else x.pair_leaf.second_commitment
def occNK (x : InputNK) := decide (x.pair_leaf.second_occupied ≠ 0#u32)
def slotNK (x : InputNK) := core.convert.num.FromU32Bool.from x.selected_second
def rootNK (x : InputNK) :=
  walk x.super_root_siblings.val (upperBit x.input_lane) 3 0#usize
    (walk x.membership_siblings.val (localBit x.membership_index) 20 0#usize (Path.leaf x.pair_leaf))

/-- Initial Poseidon2 state for Block 0 split-key owner compression:
`nk` in lanes `0..9`, `ak` in lanes `10..19`, `OWNER_TWEAK` (`0x41531007`) in lane `23`. -/
def ownerInitNK (ak nk : Words) : Fin 24 → M24 := fun i =>
  if h1 : i.val < 10 then ((nk.val[i.val]'(by rw [nk.property]; exact h1)).val : M24)
  else if h2 : i.val < 20 then ((ak.val[i.val - 10]'(by rw [ak.property]; change i.val - 10 < 10; omega)).val : M24)
  else if i.val = 23 then (0x41531007 : M24)
  else 0

structure OpeningNK (x : InputNK) (a : U32) (anchor nullifier : Words) : Prop where
  auth : DigestCanonical x.auth_secret
  key : DigestCanonical x.nullifier_key
  salt : DigestCanonical x.salt
  first : DigestCanonical x.pair_leaf.first_commitment
  second : DigestCanonical x.pair_leaf.second_commitment
  bit : x.pair_leaf.second_occupied = 0#u32 ∨ x.pair_leaf.second_occupied = 1#u32
  occupied : x.selected_second → x.pair_leaf.second_occupied = 1#u32
  commitment : ∀ ak o,
    DigestCanonical ak →
    digest24OfArray ak = digestOfState24 (sponge 0x41530009 x.auth_secret.val) →
    DigestCanonical o →
    digest24OfArray o = digestOfState24 (Perm.permute24 (ownerInitNK ak x.nullifier_key)) →
    note o x.salt x.value a = digest24OfArray (chosenNK x)
  siblings : members x.membership_siblings
  upper : members x.super_root_siblings
  membership : rootNK x = anchor
  serial : digestOfState24 (nf x.nullifier_key x.salt) = digest24OfArray nullifier

theorem OpeningNK.canonical {x : InputNK} {a : U32} {anchor nullifier : Words}
    (h : OpeningNK x a anchor nullifier) : x.pair_leaf.second_occupied.val < P24 := by
  rcases h.bit with e | e <;> rw [e] <;> decide

private theorem wp_spec_exists_nk {α : Type} {m : Result α} {P : α → Prop}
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

private theorem array_range_to_mut_ok {α : Type} {N : Usize} (a : Array α N)
    (e : Usize) (he : e.val ≤ N.val) :
    ∃ (sub : Slice α) (back : Slice α → Array α N),
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice α)) a { «end» := e } = .ok (sub, back) ∧
      sub.val.length = e.val ∧
      ∀ sub' : Slice α, sub'.val.length = e.val →
        (back sub').val = sub'.val ++ a.val.drop e.val := by
  have halen : a.val.length = N.val := a.property
  have hspec := core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
    { «end» := e } a.to_slice (by simp [Array.to_slice, Slice.length, halen, he])
  obtain ⟨⟨s1, bk⟩, h, _, hlen1, hbk⟩ := wp_spec_exists_nk hspec
  refine ⟨s1, fun o => a.from_slice (bk o), ?_, ?_, ?_⟩
  · simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
      core.slice.index.Slice.index_mut, h]
  · simpa [Slice.length] using hlen1
  · intro sub' hsub'
    have hsum : e.val + (N.val - e.val) = N.val := by omega
    simp [Array.from_slice, hbk sub', Array.to_slice, List.setSlice!, hsub',
      Nat.min_eq_left he, hsum]

private theorem array_range_mut_ok {α : Type} {N : Usize} (a : Array α N)
    (st e : Usize) (hle : st.val ≤ e.val) (he : e.val ≤ N.val) :
    ∃ (sub : Slice α) (back : Slice α → Array α N),
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice α)) a { start := st, «end» := e } = .ok (sub, back) ∧
      sub.val.length = e.val - st.val ∧
      ∀ sub' : Slice α, sub'.val.length = e.val - st.val →
        (back sub').val = a.val.take st.val ++ sub'.val ++ a.val.drop e.val := by
  have halen : a.val.length = N.val := a.property
  have hspec := core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
    { start := st, «end» := e } a.to_slice
    (by simp [hle]) (by simp [Array.to_slice, Slice.length, halen, he])
  obtain ⟨⟨s1, bk⟩, h, _, hlen1, hbk⟩ := wp_spec_exists_nk hspec
  refine ⟨s1, fun o => a.from_slice (bk o), ?_, ?_, ?_⟩
  · simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
      core.slice.index.Slice.index_mut, h]
  · simpa [Slice.length] using hlen1
  · intro sub' hsub'
    have hmin : min (e.val - st.val) (N.val - st.val) = e.val - st.val := by omega
    have hmin1 : min st.val N.val = st.val := by omega
    have hsum : st.val + (e.val - st.val) = e.val := by omega
    have htot : st.val + ((e.val - st.val) + (N.val - e.val)) = N.val := by omega
    simp [Array.from_slice, hbk sub', Array.to_slice, List.setSlice!, List.append_assoc,
      hsub', hmin, hmin1, hsum, htot]

/-- Exact block-0 input construction matching `AspisV2ClientPin8.build_common_24`. -/
def ownerInputsNK (ak nk : Words) : Result (State × Rate) := do
  let pre := Array.repeat 24#usize AspisV2Client.aspis_core.field.M31.ZERO
  let (s1, back1) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeUsizeSlice AspisV2Client.aspis_core.field.M31))
    pre { start := 10#usize, «end» := 20#usize }
  let s2 ← lift (Array.to_slice ak)
  let s3 ← core.slice.Slice.copy_from_slice AspisV2Client.aspis_core.field.M31.Insts.CoreMarkerCopy s1 s2
  let pre1 := back1 s3
  let pre2 ← Array.update pre1 23#usize AspisV2ClientPin8.aspis_statement.poseidon24.OWNER_TWEAK
  let absorb := Array.repeat 14#usize AspisV2Client.aspis_core.field.M31.ZERO
  let (s4, back2) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeToUsizeSlice AspisV2Client.aspis_core.field.M31))
    absorb { «end» := 10#usize }
  let s5 ← lift (Array.to_slice nk)
  let s6 ← core.slice.Slice.copy_from_slice AspisV2Client.aspis_core.field.M31.Insts.CoreMarkerCopy s4 s5
  ok (pre2, back2 s6)

theorem ownerInputsNK_spec (ak nk : Words) (cak : DigestCanonical ak) (cnk : DigestCanonical nk) :
    ∃ pre2 absorb1, ownerInputsNK ak nk = .ok (pre2, absorb1) ∧
      StateCanonical pre2 ∧ Clean absorb1.val ∧
      absorb (state24OfArray pre2) absorb1.val 0 14 = ownerInitNK ak nk := by
  have haklen : ak.val.length = 10 := ak.property
  have hnklen : nk.val.length = 10 := nk.property
  let pre0 := Array.repeat 24#usize AspisV2Client.aspis_core.field.M31.ZERO
  obtain ⟨s1, back1, hmut1, hlen1, hbk1⟩ := array_range_mut_ok pre0 10#usize 20#usize (by decide) (by decide)
  have hcopy1 : core.slice.Slice.copy_from_slice
      AspisV2Client.aspis_core.field.M31.Insts.CoreMarkerCopy s1 (Array.to_slice ak) =
      .ok (Array.to_slice ak) := by
    unfold core.slice.Slice.copy_from_slice
    have hlen_eq : s1.len = (Array.to_slice ak).len :=
      UScalar.val_eq_imp _ _ (by simp [Slice.len, hlen1, Array.to_slice, haklen])
    simp [hlen_eq]
  let pre1 := back1 (Array.to_slice ak)
  have hpre1_val : pre1.val = List.replicate 10 0#u32 ++ ak.val ++ List.replicate 4 0#u32 := by
    have h := hbk1 (Array.to_slice ak) (by simp [Array.to_slice, haklen])
    simpa [pre1, pre0, Array.repeat, Array.from_val, Array.to_slice,
      AspisV2Client.aspis_core.field.M31.ZERO, List.take_replicate, List.drop_replicate] using h
  have hupd : ∃ pre2, Array.update pre1 23#usize AspisV2ClientPin8.aspis_statement.poseidon24.OWNER_TWEAK = .ok pre2 ∧
      pre2.val = pre1.val.set 23 AspisV2ClientPin8.aspis_statement.poseidon24.OWNER_TWEAK := by
    simp [Array.update, pre1.property, Array.from_val]
  obtain ⟨pre2, hpre2, hpre2_val⟩ := hupd
  let abs0 := Array.repeat 14#usize AspisV2Client.aspis_core.field.M31.ZERO
  obtain ⟨s4, back2, hmut2, hlen2, hbk2⟩ := array_range_to_mut_ok abs0 10#usize (by decide)
  have hcopy2 : core.slice.Slice.copy_from_slice
      AspisV2Client.aspis_core.field.M31.Insts.CoreMarkerCopy s4 (Array.to_slice nk) =
      .ok (Array.to_slice nk) := by
    unfold core.slice.Slice.copy_from_slice
    have hlen_eq : s4.len = (Array.to_slice nk).len :=
      UScalar.val_eq_imp _ _ (by simp [Slice.len, hlen2, Array.to_slice, hnklen])
    simp [hlen_eq]
  let abs1 := back2 (Array.to_slice nk)
  have habs1_val : abs1.val = nk.val ++ List.replicate 4 0#u32 := by
    have h := hbk2 (Array.to_slice nk) (by simp [Array.to_slice, hnklen])
    simpa [abs1, abs0, Array.repeat, Array.from_val, Array.to_slice,
      AspisV2Client.aspis_core.field.M31.ZERO, List.drop_replicate] using h
  have hpre2_elem : ∀ i : Fin 24, pre2.val[i.val]'(by rw [pre2.property]; exact i.isLt) =
      if h : 10 ≤ i.val ∧ i.val < 20 then ak.val[i.val - 10]'(by rw [haklen]; omega)
      else if i.val = 23 then 1095962631#u32
      else 0#u32 := by
    intro i
    have hlt24 : i.val < 24 := i.isLt
    have hset : pre2.val[i.val]'(by rw [pre2.property]; exact hlt24) =
        (pre1.val.set 23 1095962631#u32)[i.val]'(by rw [List.length_set, pre1.property]; exact hlt24) := by
      simp only [hpre2_val, AspisV2ClientPin8.aspis_statement.poseidon24.OWNER_TWEAK]
    rw [hset]
    by_cases h23 : i.val = 23
    · simp [h23]
    · rw [List.getElem_set_ne (by omega)]
      have h1 : pre1.val[i.val]'(by rw [pre1.property]; exact hlt24) =
          (List.replicate 10 0#u32 ++ ak.val ++ List.replicate 4 0#u32)[i.val]'(by
            simp [haklen]) := by simp only [hpre1_val]
      rw [h1]
      by_cases h10 : i.val < 10
      · have hnot : ¬(10 ≤ i.val ∧ i.val < 20) := by omega
        rw [dite_eq_right hnot, ite_eq_right h23,
          List.getElem_append_left (by simp [haklen]; omega),
          List.getElem_append_left (by simp; omega)]
        exact List.getElem_replicate _
      · by_cases h20 : i.val < 20
        · have hmid : 10 ≤ i.val ∧ i.val < 20 := ⟨by omega, h20⟩
          rw [dite_eq_left hmid, List.getElem_append_left (by simp [haklen]; omega),
            List.getElem_append_right (by simp; omega)]
          simp
        · have hnot : ¬(10 ≤ i.val ∧ i.val < 20) := by omega
          rw [dite_eq_right hnot, ite_eq_right h23,
            List.getElem_append_right (by simp [haklen]; omega)]
          exact List.getElem_replicate _
  have habs1_elem : ∀ i : Nat, (hi : i < 14) →
      abs1.val[i]'(by rw [abs1.property]; exact hi) =
      if h : i < 10 then nk.val[i]'(by rw [hnklen]; exact h) else 0#u32 := by
    intro i hi
    have h1 : abs1.val[i]'(by rw [abs1.property]; exact hi) =
        (nk.val ++ List.replicate 4 0#u32)[i]'(by simp [hnklen]; exact hi) := by
      simp only [habs1_val]
    rw [h1]
    by_cases h10 : i < 10
    · rw [dite_eq_left h10, List.getElem_append_left (by rw [hnklen]; exact h10)]
    · rw [dite_eq_right h10, List.getElem_append_right (by rw [hnklen]; omega)]
      exact List.getElem_replicate _
  have hcanon_pre2 : StateCanonical pre2 := by
    intro i
    have he := hpre2_elem i
    change (pre2.val[i.val]'(by rw [pre2.property]; exact i.isLt)).val < P24
    rw [he]
    split
    · next h => exact cak ⟨i.val - 10, by omega⟩
    · split
      · decide
      · decide
  have hclean_abs1 : Clean abs1.val := by
    intro x hx
    rw [habs1_val, List.mem_append] at hx
    rcases hx with hnk | hrep
    · exact cleanOfCanonical _ cnk x hnk
    · rw [List.mem_replicate] at hrep
      rw [hrep.2]; decide
  have habs_eq : absorb (state24OfArray pre2) abs1.val 0 14 = ownerInitNK ak nk := by
    funext i
    unfold absorb
    simp only [zero_add, state24OfArray, ownerInitNK]
    by_cases h14 : i.val < 14
    · rw [ite_eq_left h14]
      have hpe := hpre2_elem i
      have hae := habs1_elem i.val h14
      have hwa : wordAt abs1.val i.val = ((abs1.val[i.val]'(by rw [abs1.property]; exact h14)).val : M24) := by
        simp [wordAt, List.getElem?_eq_getElem (by rw [abs1.property]; exact h14)]
      rw [hwa, hae]
      change ((pre2.val[i.val]'(by rw [pre2.property]; exact i.isLt)).val : M24) + _ = _
      rw [hpe]
      by_cases h10 : i.val < 10
      · have hnot : ¬(10 ≤ i.val ∧ i.val < 20) := by omega
        have h23 : i.val ≠ 23 := by omega
        simp [h10, hnot, h23]
      · have hmid : 10 ≤ i.val ∧ i.val < 20 := ⟨by omega, by omega⟩
        simp [h10, hmid]
    · rw [ite_eq_right h14]
      have hpe := hpre2_elem i
      change ((pre2.val[i.val]'(by rw [pre2.property]; exact i.isLt)).val : M24) = _
      rw [hpe]
      have hnot10 : ¬i.val < 10 := by omega
      rw [dite_eq_right hnot10]
      by_cases h20 : i.val < 20
      · have hmid : 10 ≤ i.val ∧ i.val < 20 := ⟨by omega, h20⟩
        simp [hmid]
      · have hnotmid : ¬(10 ≤ i.val ∧ i.val < 20) := by omega
        rw [dite_eq_right hnotmid, dite_eq_right h20]
        by_cases h23 : i.val = 23
        · simp [h23]
        · simp [h23]
  refine ⟨pre2, abs1, ?_, hcanon_pre2, hclean_abs1, habs_eq⟩
  simp only [ownerInputsNK, pre0, abs0, hmut1, hcopy1, hpre2, hmut2, hcopy2, lift, bind_ok, uncurry, pre1, abs1]

variable {x : InputNK} {a : U32} {anchor nullifier : Words}

theorem openNoteNK (h : OpeningNK x a anchor nullifier) (t : CTrace) (g : Good t)
    (cv : x.value.val < P24) (ca : a.val < P24) :
    ∃ ak t₁ pre2 abs1 out t₂ o inp t₃,
      write_sponge_24 t 3#usize AspisV2ClientPin8.aspis_statement.poseidon24.AUTH_DOMAIN
        x.auth_secret.to_slice = .ok (ak, t₁) ∧
      ownerInputsNK ak x.nullifier_key = .ok (pre2, abs1) ∧
      write_permutation_24 t₁ 0#usize pre2 abs1 = .ok (out, t₂) ∧
      firstTen out = .ok o ∧
      note_input_24 o x.salt x.value a = .ok inp ∧
      write_sponge_24 t₂ 1#usize AspisV2Client.aspis_statement.spend.DOMAIN_NOTE inp.to_slice =
        .ok (chosenNK x, t₃) ∧
      Good t₃ := by
  have eauth : x.auth_secret.to_slice.val = x.auth_secret.val := by simp [Array.to_slice]
  have lenauth : x.auth_secret.to_slice.val.length = 10 := by
    rw [eauth, x.auth_secret.property]; rfl
  obtain ⟨ak, t₁, hak, gt₁, cak, eak⟩ := spongeWrite t 3#usize
    AspisV2ClientPin8.aspis_statement.poseidon24.AUTH_DOMAIN
    x.auth_secret.to_slice g (by decide) (fun _ => by decide)
    (by unfold AspisV2ClientPin8.aspis_statement.poseidon24.AUTH_DOMAIN; decide)
    (by rw [eauth]; exact cleanOfCanonical _ h.auth) (by omega) (by omega)
  obtain ⟨pre2, abs1, hinp, cpre2, cabs1, eabs⟩ := ownerInputsNK_spec ak x.nullifier_key cak h.key
  obtain ⟨out, t₂, hout, gt₂, cout, eout⟩ := Matrix.block t₁ 0#usize pre2 abs1 gt₁ (by decide) cpre2 cabs1
  obtain ⟨o, ho, eo, co_of⟩ := firstTen_spec out
  have co : DigestCanonical o := co_of cout
  obtain ⟨inp, d, t₃, hi, hd, gt₃, cd, ed⟩ := writeNote t₂ 1#usize o x.salt x.value a gt₂
    (by decide) co h.salt cv ca
  have c : DigestCanonical (chosenNK x) := by unfold chosenNK; split; exact h.second; exact h.first
  have eq := sameWords cd c (ed.trans (h.commitment ak o cak
    (by rw [eak, eauth]; unfold AspisV2ClientPin8.aspis_statement.poseidon24.AUTH_DOMAIN; rfl)
    co (by rw [eo, eout, eabs])))
  exact ⟨ak, t₁, pre2, abs1, out, t₂, o, inp, t₃, hak, hinp, hout, ho, hi, by rw [hd, eq], gt₃⟩

theorem openPairNK (h : OpeningNK x a anchor nullifier) (t : CTrace) (g : Good t) :
    ∃ u v, ordered_24 (chosenNK x) (otherNK x) (slotNK x) =
        .ok (x.pair_leaf.first_commitment, x.pair_leaf.second_commitment) ∧
      write_path_aux_24 t 0#usize (slotNK x) (chosenNK x) x.pair_leaf.first_commitment
        x.pair_leaf.second_commitment = .ok u ∧
      write_pair_leaf_24 u 4#usize x.pair_leaf.first_commitment x.pair_leaf.second_commitment
        (occNK x) = .ok (Path.leaf x.pair_leaf, v) ∧ Good v ∧ DigestCanonical (Path.leaf x.pair_leaf) := by
  have c : DigestCanonical (chosenNK x) := by unfold chosenNK; split; exact h.second; exact h.first
  have small : (slotNK x).val < P24 := by unfold slotNK; cases x.selected_second <;> with_unfolding_all decide
  obtain ⟨u, e, f⟩ := pathAux t 0#usize _ _ _ _ g (by decide) small (cleanOfCanonical _ c)
    (cleanOfCanonical _ h.first) (cleanOfCanonical _ h.second)
  obtain ⟨d, v, hv, gv, cd, ed⟩ := leaf u 4#usize _ _ (occNK x) f (by decide)
    (cleanOfCanonical _ h.first) (cleanOfCanonical _ h.second)
  obtain ⟨_, cl, el⟩ := (Path.leafHash x.pair_leaf).choose_spec
  refine ⟨u, v, ?_, e, by rw [hv, sameWords cd cl (ed.trans el.symm)]; rfl, gv, cl⟩
  rw [ordered]
  unfold orient chosenNK otherNK slotNK
  cases x.selected_second <;> with_unfolding_all rfl

def finishInputNK (t : CTrace) (x : InputNK) (r d : Words) : Result Common := do
  let w ← nfWords x.nullifier_key x.salt
  let (s, u) ← write_sponge_state_24 t 25#usize AspisV2Client.aspis_statement.spend.DOMAIN_NULLIFIER w.to_slice
  let n ← firstTen s
  .ok (.Ok (r, n, d, s), u)

theorem finishOpenNK (h : OpeningNK x a anchor nullifier) (t : CTrace) (g : Good t)
    (cn : DigestCanonical nullifier) :
    ∃ s u, finishInputNK t x anchor (chosenNK x) = .ok (.Ok (anchor, nullifier, chosenNK x, s), u) ∧
      Good u ∧ StateCanonical s ∧ state24OfArray s = nf x.nullifier_key x.salt := by
  obtain ⟨w, ew, hw⟩ := input20 x.nullifier_key x.salt
  have e : w.to_slice.val = x.nullifier_key.val ++ x.salt.val := by simp [Array.to_slice, ew]
  have len : w.to_slice.val.length = 20 := by
    rw [e, List.length_append, x.nullifier_key.property, x.salt.property]; rfl
  obtain ⟨s, u, hs, gu, cs, es⟩ := spongeState t 25#usize
    AspisV2Client.aspis_statement.spend.DOMAIN_NULLIFIER
    w.to_slice g (by decide) (fun _ => by decide)
    (by unfold AspisV2Client.aspis_statement.spend.DOMAIN_NULLIFIER; decide)
    (by rw [e]; exact appendClean (cleanOfCanonical _ h.key) (cleanOfCanonical _ h.salt))
    (by omega) (by omega)
  have eq : state24OfArray s = nf x.nullifier_key x.salt := by
    rw [es, e]; unfold AspisV2Client.aspis_statement.spend.DOMAIN_NULLIFIER; rfl
  obtain ⟨n, hn, en, c⟩ := firstTen_spec s
  rw [eq] at en
  have nn := sameWords (c cs) cn (en.trans h.serial)
  exact ⟨s, u, by simp only [finishInputNK, hw, hs, hn, nn, bind_ok, uncurry], gu, cs, eq⟩

#print axioms ownerInputsNK_spec
#print axioms openNoteNK
#print axioms openPairNK
#print axioms finishOpenNK
end V2.ClientProof.Construction.NK
