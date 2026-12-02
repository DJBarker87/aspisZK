import I3PartialNativeS7Support
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace I3.PartialRangeSourceS7
open Aeneas Aeneas.Std ProverAspis PVQM31 I3
open AspisV8R15.ExactTowerBase

/-! UNCOMPILED PROOF PORT from final shared d039dc00f86; target ProverAspis types.
Refinement of the installed `fee_conservation.partial_range` (Funs.lean, fee_conservation.rs
lines 23-32) and of `lift_m31` for the fee lane. The model lanes `feePartialRange` are NEW model
content (the v1 `R0P` model has no fee lanes); they are defined here from the emitted schedule:
bit b < 10 reads z[3+b], 10 <= b < 24 reads succ_z[b-8], 24 <= b < 30 reads xor12_z[b-14];
lane b is v^2 - v, lane 30 is z[2] minus the reconstruction sum of v_b * 2^b. -/

/-- Selected opening for bit `b`, zero outside the 16-cell views. -/
def feeBit {K : Type} [Zero K] (o : R0P.Openings K) (b : Nat) : K :=
  if b < 10 then (if h : 3+b < 16 then o.z ⟨3+b,h⟩ else 0)
  else if b < 24 then (if h : b-8 < 16 then o.succ ⟨b-8,h⟩ else 0)
  else (if h : b-14 < 16 then o.xor12 ⟨b-14,h⟩ else 0)

/-- The 31 residual lanes of `partial_range`. -/
def feePartialRange {K : Type} [Field K] (o : R0P.Openings K) : List K :=
  List.ofFn fun j : Fin 31 =>
    if j.val < 30 then feeBit o j.val ^ 2 - feeBit o j.val
    else o.z 2 - ∑ b ∈ Finset.range 30, feeBit o b * 2 ^ b

def semOpen (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) :
    R0P.Openings QM31Exact :=
  ⟨fun j => absQM31 (arrayAt o.z j),fun j => absQM31 (arrayAt o.succ_z j),
    fun j => absQM31 (arrayAt o.xor12_z j)⟩

theorem shl1_val (s : U32) (h : s.val < 30) : (U32.wrapping_shl 1#u32 s).val = 2 ^ s.val := by
  have hs : s.val % 32 = s.val := Nat.mod_eq_of_lt (by omega)
  show (BitVec.shiftLeft (1#u32).bv (s.val % 32)).toNat = _
  rw [BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, hs]
  have h1 : (1#u32).bv.toNat = 1 := rfl
  rw [h1, Nat.one_shiftLeft]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (show s.val < UScalarTy.U32.numBits from by
    have h32 : UScalarTy.U32.numBits = 32 := rfl
    omega))

theorem range30_next (i : Usize) (hi : i.val < 30) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      ({start := i, «end» := 30#usize} : core.ops.range.Range Usize) =
      .ok (some i, {start := Usize.wrapping_add i 1#usize, «end» := 30#usize}) := by
  have hw : 96 < UScalar.size UScalarTy.Usize := by
    rw [UScalar.size_def]
    change 96 < 2^System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have hs := core.iter.range.IteratorRange.next_UScalar_some_spec
    (ty := UScalarTy.Usize) (cloneInst := core.clone.CloneUsize)
    (partialOrdInst := core.cmp.PartialOrdUsize)
    (by intro x; rfl) (by intro a b; rfl) ({start := i, «end» := 30#usize}) (by
      change i.val < (30#usize).val; scalar_tac)
  have res : ∀ {α : Type} (m : Result α) (p : α → Prop), WP.spec m p → ∃ a, m = .ok a ∧ p a := by
    intro α m p hm
    cases h : m with
    | ret a => exact ⟨a, rfl, by simpa [h] using hm⟩
    | vis e k => simp [h] at hm
    | div => simp [h] at hm
  obtain ⟨⟨o,r⟩,he,ho,hstart,hend⟩ := res _ _ hs
  subst o
  have hr : r = ({start := Usize.wrapping_add i 1#usize, «end» := 30#usize} :
      core.ops.range.Range Usize) := by
    cases r with
    | mk rs re =>
      simp only at hstart hend
      have h1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        rw [Usize.wrapping_add_val_eq]
        simp only [show (1#usize).val=1 from by scalar_tac]
        exact Nat.mod_eq_of_lt (by omega)
      have e1 : rs = Usize.wrapping_add i 1#usize := UScalar.eq_of_val_eq (by rw [h1]; exact hstart)
      subst e1; subst hend; rfl
  simpa only [hr] using he

theorem wadd_small (x y : Usize) (h : x.val + y.val ≤ 96) :
    (Usize.wrapping_add x y).val = x.val + y.val := by
  have hw : 96 < UScalar.size UScalarTy.Usize := by
    rw [UScalar.size_def]
    change 96 < 2^System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  rw [Usize.wrapping_add_val_eq]
  exact Nat.mod_eq_of_lt (by omega)

theorem range30_none (i : Usize) (hi : 30 ≤ i.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      ({start := i, «end» := 30#usize} : core.ops.range.Range Usize) =
      .ok (none, {start := i, «end» := 30#usize}) := by
  have hs := core.iter.range.IteratorRange.next_UScalar_none_spec
    (ty := UScalarTy.Usize) (cloneInst := core.clone.CloneUsize)
    (partialOrdInst := core.cmp.PartialOrdUsize)
    (by intro a b; rfl) ({start := i, «end» := 30#usize}) (by
      change (30#usize).val ≤ i.val; scalar_tac)
  have res : ∀ {α : Type} (m : Result α) (p : α → Prop), WP.spec m p → ∃ a, m = .ok a ∧ p a := by
    intro α m p hm
    cases h : m with
    | ret a => exact ⟨a, rfl, by simpa [h] using hm⟩
    | vis e k => simp [h] at hm
    | div => simp [h] at hm
  obtain ⟨⟨o,r⟩,he,ho,hr⟩ := res _ _ hs
  subst o
  subst r
  exact he

abbrev PRCF := ControlFlow (core.ops.range.Range Usize ×
    aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings ×
    Array aspis_core.field.QM31 31#usize × aspis_core.field.QM31)
  (aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings ×
    Array aspis_core.field.QM31 31#usize × aspis_core.field.QM31)

/-- One loop step on a value already known canonical with the selected abstract value. -/
theorem partial_step (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (v : aspis_core.field.QM31) (res : Array aspis_core.field.QM31 31#usize)
    (rc : aspis_core.field.QM31) (i : Usize) (hi : i.val < 30) (w : QM31Exact)
    (cvv : CanonQM31 v) (hv : absQM31 v = w)
    (cres : ∀ j, CanonQM31 (arrayAt res j)) (crc : CanonQM31 rc) :
    ∃ (res' : Array aspis_core.field.QM31 31#usize) (rc' : aspis_core.field.QM31),
      (do let q ← aspis_core.field.QM31.square v
          let q1 ← aspis_core.field.QM31.sub q v
          let a3 ← Array.update res i q1
          let q2 ← aspis_core.field.QM31.mul_m31 v
            (Std.U32.wrapping_shl 1#u32 (UScalar.cast .U32 i))
          let rc1 ← aspis_core.field.QM31.add rc q2
          Result.ok (ControlFlow.cont
            (({start := Usize.wrapping_add i 1#usize, «end» := 30#usize} :
              core.ops.range.Range Usize), o, a3, rc1) : PRCF)) =
        Result.ok (ControlFlow.cont
          (({start := Usize.wrapping_add i 1#usize, «end» := 30#usize} :
            core.ops.range.Range Usize), o, res', rc') : PRCF) ∧
      (∀ j, CanonQM31 (arrayAt res' j)) ∧ CanonQM31 rc' ∧
      (∀ j, absQM31 (arrayAt res' j) = if j.val = i.val then w ^ 2 - w else absQM31 (arrayAt res j)) ∧
      absQM31 rc' = absQM31 rc + w * 2 ^ i.val := by
  obtain ⟨q,hq,cq,eq⟩ := qm31_square_refines v cvv
  obtain ⟨r,hr,cr,er⟩ := qm31_sub_refines q v cq cvv
  obtain ⟨b,hb,eb⟩ := state_array_update res i r (by scalar_tac)
  have cb : ∀ j, CanonQM31 (arrayAt b j) := by
    intro j; rw [eb]; split_ifs; exact cr; exact cres j
  have hc : (UScalar.cast .U32 i : U32).val = i.val := by
    rw [UScalar.cast_val_eq]
    simp only [UScalarTy.numBits]
    exact Nat.mod_eq_of_lt (by
      have : i.val < 2 ^ 32 := by omega
      simpa using this)
  have hsh := shl1_val (UScalar.cast .U32 i) (by rw [hc]; exact hi)
  rw [hc] at hsh
  have c2 : CanonM31 (Std.U32.wrapping_shl 1#u32 (UScalar.cast .U32 i)) := by
    unfold CanonM31 P
    rw [hsh]
    exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) hi) (by decide)
  obtain ⟨q2,hq2,cq2,eq2⟩ := mul_base_word_refines v _ cvv c2
  obtain ⟨rc1,hrc1,crc1,erc1⟩ := qm31_add_refines rc q2 crc cq2
  refine ⟨b,rc1,?_,cb,crc1,?_,?_⟩
  · simp [hq,hr,hb,hq2,hrc1]
  · intro j
    rw [eb]
    by_cases hj : j.val = i.val
    · simp only [if_pos hj,er,eq,hv]
    · simp only [if_neg hj]
  · rw [erc1,eq2,hsh,hv]
    push_cast
    ring

/-- Complete refinement of one `partial_range` loop segment from bit `i`. -/
theorem partial_range_loop_refines
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (cz : ∀ j, CanonQM31 (arrayAt o.z j)) (cu : ∀ j, CanonQM31 (arrayAt o.succ_z j))
    (cv : ∀ j, CanonQM31 (arrayAt o.xor12_z j)) :
    ∀ (n : Nat) (i : Usize), 30 - i.val = n → i.val ≤ 30 →
    ∀ (res : Array aspis_core.field.QM31 31#usize) (rc : aspis_core.field.QM31),
      (∀ j, CanonQM31 (arrayAt res j)) → CanonQM31 rc →
    ∃ out rc', aspis_statement.pool_v1.fee_conservation.partial_range_loop
        {start := i, «end» := 30#usize} o res rc = .ok (o,out,rc') ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧ CanonQM31 rc' ∧
      (∀ j, absQM31 (arrayAt out j) = if i.val ≤ j.val ∧ j.val < 30 then
        feeBit (semOpen o) j.val ^ 2 - feeBit (semOpen o) j.val else absQM31 (arrayAt res j)) ∧
      absQM31 rc' = absQM31 rc + ∑ b ∈ Finset.Ico i.val 30, feeBit (semOpen o) b * 2 ^ b := by
  intro n
  induction n with
  | zero =>
    intro i hn hi res rc cres crc
    have hi30 : i.val = 30 := by omega
    refine ⟨res,rc,?_,cres,crc,?_,?_⟩
    · unfold aspis_statement.pool_v1.fee_conservation.partial_range_loop
      rw [loop.eq_1]
      simp only [uncurry,aspis_statement.pool_v1.fee_conservation.partial_range_loop.body,
        range30_none i (by omega),bind_ok]
    · intro j; rw [if_neg (by omega)]
    · rw [hi30]; simp
  | succ n ih =>
    intro i hn hi res rc cres crc
    have hlt : i.val < 30 := by omega
    have hnext := range30_next i hlt
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [wadd_small _ _ (by simp only [show (1#usize).val=1 from by scalar_tac]; omega)]
      simp only [show (1#usize).val=1 from by scalar_tac]
    -- selected value, canonical, with abstract value `feeBit`
    have hsel : ∃ v, CanonQM31 v ∧ absQM31 v = feeBit (semOpen o) i.val ∧
        (aspis_statement.pool_v1.fee_conservation.partial_range_loop.body
          {start := i, «end» := 30#usize} o res rc =
          (do let q ← aspis_core.field.QM31.square v
              let q1 ← aspis_core.field.QM31.sub q v
              let a3 ← Array.update res i q1
              let q2 ← aspis_core.field.QM31.mul_m31 v
                (Std.U32.wrapping_shl 1#u32 (UScalar.cast .U32 i))
              let rc1 ← aspis_core.field.QM31.add rc q2
              Result.ok (ControlFlow.cont
                (({start := Usize.wrapping_add i 1#usize, «end» := 30#usize} :
                  core.ops.range.Range Usize), o, a3, rc1) : PRCF))) := by
      by_cases h10 : i < 10#usize
      · have hi10 : i.val < 10 := h10
        have ha := wadd_small 3#usize i (by simp only [show (3#usize).val=3 from by scalar_tac]; omega)
        simp only [show (3#usize).val=3 from by scalar_tac] at ha
        have hh : (Usize.wrapping_add 3#usize i).val < (16#usize).val := by rw [ha]; scalar_tac
        have hh' : 3 + i.val < (16#usize).val := by scalar_tac
        have hx := array_index_at o.z (Usize.wrapping_add 3#usize i) hh
        refine ⟨arrayAt o.z ⟨(Usize.wrapping_add 3#usize i).val,hh⟩,cz _,?_,?_⟩
        · have e : (⟨(Usize.wrapping_add 3#usize i).val,hh⟩ : Fin (16#usize).val) = ⟨3+i.val,hh'⟩ :=
            Fin.ext ha
          rw [e]
          simp only [feeBit,semOpen,if_pos hi10,dif_pos (show 3+i.val<16 by omega)]
        · unfold aspis_statement.pool_v1.fee_conservation.partial_range_loop.body
          simp [hnext,hi10,hx,lift]
      · have hi10 : ¬ i.val < 10 := h10
        by_cases h24 : i < 24#usize
        · have hi24 : i.val < 24 := h24
          have ha := wadd_small 2#usize i (by simp only [show (2#usize).val=2 from by scalar_tac]; omega)
          simp only [show (2#usize).val=2 from by scalar_tac] at ha
          have hs := usize_sub_no_wrap (Usize.wrapping_add 2#usize i) 10#usize
            (by rw [ha]; simp only [show (10#usize).val=10 from by scalar_tac]; omega)
          simp only [ha,show (10#usize).val=10 from by scalar_tac] at hs
          have hh : (Usize.wrapping_sub (Usize.wrapping_add 2#usize i) 10#usize).val < (16#usize).val := by
            rw [hs]; scalar_tac
          have hh' : i.val - 8 < (16#usize).val := by scalar_tac
          have hx := array_index_at o.succ_z (Usize.wrapping_sub (Usize.wrapping_add 2#usize i) 10#usize) hh
          refine ⟨arrayAt o.succ_z ⟨(Usize.wrapping_sub (Usize.wrapping_add 2#usize i) 10#usize).val,hh⟩,cu _,?_,?_⟩
          · have e : (⟨(Usize.wrapping_sub (Usize.wrapping_add 2#usize i) 10#usize).val,hh⟩ :
                Fin (16#usize).val) = ⟨i.val-8,hh'⟩ := Fin.ext (by dsimp only; omega)
            rw [e]
            simp only [feeBit,semOpen,if_neg hi10,if_pos hi24,dif_pos (show i.val-8<16 by omega)]
          · unfold aspis_statement.pool_v1.fee_conservation.partial_range_loop.body
            simp [hnext,hi10,hi24,hx,lift]
        · have hi24 : ¬ i.val < 24 := h24
          have ha := wadd_small 10#usize i (by simp only [show (10#usize).val=10 from by scalar_tac]; omega)
          simp only [show (10#usize).val=10 from by scalar_tac] at ha
          have hs := usize_sub_no_wrap (Usize.wrapping_add 10#usize i) 24#usize
            (by rw [ha]; simp only [show (24#usize).val=24 from by scalar_tac]; omega)
          simp only [ha,show (24#usize).val=24 from by scalar_tac] at hs
          have hh : (Usize.wrapping_sub (Usize.wrapping_add 10#usize i) 24#usize).val < (16#usize).val := by
            rw [hs]; scalar_tac
          have hh' : i.val - 14 < (16#usize).val := by scalar_tac
          have hx := array_index_at o.xor12_z (Usize.wrapping_sub (Usize.wrapping_add 10#usize i) 24#usize) hh
          refine ⟨arrayAt o.xor12_z ⟨(Usize.wrapping_sub (Usize.wrapping_add 10#usize i) 24#usize).val,hh⟩,cv _,?_,?_⟩
          · have e : (⟨(Usize.wrapping_sub (Usize.wrapping_add 10#usize i) 24#usize).val,hh⟩ :
                Fin (16#usize).val) = ⟨i.val-14,hh'⟩ := Fin.ext (by dsimp only; omega)
            rw [e]
            simp only [feeBit,semOpen,if_neg hi10,if_neg hi24,dif_pos (show i.val-14<16 by omega)]
          · unfold aspis_statement.pool_v1.fee_conservation.partial_range_loop.body
            simp [hnext,hi10,hi24,hx,lift]
    obtain ⟨v,cvv,hv,hbody⟩ := hsel
    obtain ⟨res',rc',hstep,cres',crc',eres',erc'⟩ := partial_step o v res rc i hlt _ cvv hv cres crc
    obtain ⟨out,rc'',ho,co,crc2,eo,erc2⟩ := ih (Usize.wrapping_add i 1#usize) (by omega) (by omega)
      res' rc' cres' crc'
    refine ⟨out,rc'',?_,co,crc2,?_,?_⟩
    · unfold aspis_statement.pool_v1.fee_conservation.partial_range_loop
      rw [loop.eq_1]
      simp only [uncurry,hbody,hstep,bind_ok]
      exact ho
    · intro j
      rw [eo,eres',hi1]
      by_cases hj : j.val = i.val
      · have e : feeBit (semOpen o) j.val = feeBit (semOpen o) i.val := by rw [hj]
        have c1 : ¬ (i.val+1 ≤ j.val ∧ j.val < 30) := by omega
        have c2 : (i.val ≤ j.val ∧ j.val < 30) := by omega
        rw [if_neg c1, if_pos hj, if_pos c2, e]
      · by_cases hj2 : i.val+1 ≤ j.val ∧ j.val < 30
        · rw [if_pos hj2, if_pos (show i.val ≤ j.val ∧ j.val < 30 by omega)]
        · rw [if_neg hj2, if_neg hj, if_neg (show ¬(i.val ≤ j.val ∧ j.val < 30) by omega)]
    · rw [erc2,erc',hi1]
      rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
      ring

/-- The fee lane lift (`pair_forest_semantic_terminal.lift_m31`), for a canonical fee word. -/
theorem fee_lift_refines (x : aspis_core.field.M31) (hx : CanonM31 x) :
    ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31 x = .ok out ∧
      CanonQM31 out ∧ absQM31 out = (x.val : QM31Exact) := by
  refine ⟨⟨⟨x,aspis_core.field.M31.ZERO⟩,aspis_core.field.CM31.ZERO⟩,?_,
    ⟨⟨hx,m31_zero_canon⟩,cm31_zero_canon⟩,?_⟩
  · simp only [aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31,
      aspis_core.field.CM31.from_m31,aspis_core.field.QM31.from_cm31,bind_ok]
  · ext <;> simp [absQM31,absCM31,absM31,aspis_core.field.CM31.ZERO,aspis_core.field.M31.ZERO]

/-- The complete installed `fee_conservation.partial_range`. -/
theorem partial_range_refines (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (cz : ∀ j, CanonQM31 (arrayAt o.z j)) (cu : ∀ j, CanonQM31 (arrayAt o.succ_z j))
    (cv : ∀ j, CanonQM31 (arrayAt o.xor12_z j)) :
    ∃ out, aspis_statement.pool_v1.fee_conservation.partial_range o = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      List.ofFn (fun j : Fin 31 => absQM31 (arrayAt out j)) = feePartialRange (semOpen o) := by
  let res0 : Array aspis_core.field.QM31 31#usize := Array.repeat 31#usize aspis_core.field.QM31.ZERO
  have c0 : ∀ j, CanonQM31 (arrayAt res0 j) := by
    intro j; simpa only [res0,arrayAt,Array.repeat,Array.from_val,List.getElem_replicate] using qm31_zero_canon
  obtain ⟨out,rc,hl,co,crc,eo,erc⟩ := partial_range_loop_refines o cz cu cv 30 0#usize
    (by scalar_tac) (by scalar_tac) res0 aspis_core.field.QM31.ZERO c0 qm31_zero_canon
  obtain ⟨d,hd,cd,ed⟩ := qm31_sub_refines (arrayAt o.z ⟨2,by scalar_tac⟩) rc (cz _) crc
  obtain ⟨res,hupd,eupd⟩ := state_array_update out 30#usize d (by scalar_tac)
  have iz := array_index_at o.z 2#usize (by scalar_tac)
  simp only [show (2#usize).val=2 from by scalar_tac] at iz
  have h30 : (30#usize).val = 30 := by scalar_tac
  have h0 : (0#usize).val = 0 := by scalar_tac
  have eupd' : ∀ j, arrayAt res j = if j.val = 30 then d else arrayAt out j := fun j => by
    simp only [eupd j,h30]
  refine ⟨res,?_,?_,?_⟩
  · unfold aspis_statement.pool_v1.fee_conservation.partial_range
    simp [res0,hl,iz,hd,hupd]
  · intro j; rw [eupd']; by_cases hj : j.val = 30
    · simp only [if_pos hj]; exact cd
    · simp only [if_neg hj]; exact co j
  · simp only [feePartialRange]
    refine congrArg List.ofFn (funext fun j => ?_)
    rw [eupd']
    by_cases hj : j.val = 30
    · have e2 : absQM31 (arrayAt o.z ⟨2,by scalar_tac⟩) = (semOpen o).z 2 := rfl
      simp only [if_pos hj,ed,erc,absQM31_zero,zero_add,h0,
        if_neg (show ¬ j.val < 30 by omega),Finset.range_eq_Ico,e2]
    · simp only [if_neg hj,eo,h0,Nat.zero_le,true_and,
        if_pos (show j.val < 30 by have := j.isLt; omega)]

/-- (PASS5) The lane definitions above are the frozen model's `R0P.feeBit`/`R0P.feePartialRange`. -/
theorem feePartialRange_model (o : R0P.Openings QM31Exact) :
    feePartialRange o = R0P.feePartialRange o := by
  have hb : ∀ b, feeBit o b = R0P.feeBit o b := fun b => by
    unfold feeBit R0P.feeBit
    rfl
  simp only [feePartialRange,R0P.feePartialRange,hb]

#print axioms feePartialRange_model
#print axioms shl1_val
#print axioms range30_next
#print axioms partial_range_loop_refines
#print axioms partial_range_refines
#print axioms fee_lift_refines
end I3.PartialRangeSourceS7
