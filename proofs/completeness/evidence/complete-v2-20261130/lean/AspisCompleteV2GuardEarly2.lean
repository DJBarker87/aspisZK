import AspisCompleteV2GuardEarly
import GuardModelSourceIssued

/-! COMPLETENESS row 15, guard refusals, part 4 (30 November 2026): the remaining small pieces of
early16, and the linear-algebra split of traceGuard. Status: target not yet established.

early16:
* `ShiftPoly` for the issued record's shift: `nativeShiftCopy` is the definition of
  `PTOP.QpnNonvac.nativeShift` (privacy lane, branch codex/pv-qpnonvac-20261127,
  QpnNativeCore.lean:27), copied verbatim because that module is not in the compiled objects;
  its identification with the original is `rfl` once the module is available.
  `native_shiftPoly`: degree <= 11 (successor: bit + carry - 2 bit carry, carry a product of at
  most 10 coordinates; absorption: affine).
* per-definition links: `functionals_kind1..3` (index 1..3 of `LateRows.functionals` is `mleL` at
  the claim point), `functionals_kind4` (index 4 is `extraL`), `mleL_apply`, `extraL_apply`,
  `weightAt_def` (unfolding of `GuardModel.weightAt`); each is `rfl` on one definition.
* `inactive_challenge_free`: `GuardModel.inactive` of an issued record does not depend on the
  issued challenges (`allInactive` reads only the template's `inactive`).
traceGuard:
* `prod_surjective_iff`: for M31-linear maps `f`, `g` on the eligible-row space, the joint map
  (query functionals, challenge functionals) is onto iff `f` is onto and `g` restricted to
  `ker f` is onto. With `f` the 88 query functionals (a function of the query set only) and `g`
  the 24 challenge functionals, traceGuard's rank-112 condition splits into a QUERY-ONLY event
  and, per query set, a challenge-polynomial rank event on the fixed subspace `ker f`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.CompleteV2Guard
open MvPolynomial FieldInstance54
attribute [local instance] Classical.propDecidable

/-! ### Shift maps -/

/-- Verbatim copy of `PTOP.QpnNonvac.nativeShift`. -/
def nativeShiftCopy (j : Fin 2) (x : List QM31) : List QM31 :=
  List.ofFn (fun i : Fin 10 =>
    if j = 0 then
      let bit := x.getD i.val 0
      let carry := ∏ t : Fin 10, if i < t then x.getD t.val 0 else 1
      bit + carry - 2 * bit * carry
    else if i.val = 6 ∨ i.val = 7 then 1 - x.getD i.val 0 else x.getD i.val 0)

theorem getD_ofFn10 (f : Fin 10 → QM31) (i : Fin 10) : (List.ofFn f).getD i.val 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp

def carryS (i : Fin 10) : Fin 4 → PV :=
  qprodS (List.ofFn (fun t : Fin 10 => if i < t then alphaS t else qconstS 1))

def succS (i : Fin 10) : Fin 4 → PV :=
  qsubS (qaddS (alphaS i) (carryS i)) (qaddS (qmul (alphaS i) (carryS i)) (qmul (alphaS i) (carryS i)))

def absorbS (i : Fin 10) : Fin 4 → PV :=
  if i.val = 6 ∨ i.val = 7 then qsubS (qconstS 1) (alphaS i) else alphaS i

theorem carry_deg (i : Fin 10) : Deg (carryS i) 10 := by
  have h := deg_prod 1 (List.ofFn (fun t : Fin 10 => if i < t then alphaS t else qconstS 1)) (by
    intro x hx
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hx
    split
    · exact deg_alpha t
    · exact deg_mono (deg_const 1) (Nat.zero_le _))
  rw [List.length_ofFn, mul_one] at h
  exact h

theorem succ_deg (i : Fin 10) : Deg (succS i) 11 := by
  have hb := deg_alpha i
  have hc := carry_deg i
  have hm : Deg (qmul (alphaS i) (carryS i)) 11 := by
    simpa [Nat.add_comm] using deg_mul hb hc
  exact deg_sub (deg_add (deg_mono hb (by omega)) (deg_mono hc (by omega))) (deg_add hm hm)

theorem absorb_deg (i : Fin 10) : Deg (absorbS i) 1 := by
  unfold absorbS
  split
  · exact deg_sub (deg_mono (deg_const 1) (Nat.zero_le _)) (deg_alpha i)
  · exact deg_alpha i

theorem rep_congr {w : V → M31} {x : Fin 4 → PV} {a b : QM31} (h : Rep w x a) (hab : a = b) :
    Rep w x b := hab ▸ h

theorem native_shiftPoly : ShiftPoly nativeShiftCopy 11 := by
  intro k
  by_cases hk : k = 0
  · refine ⟨succS, succ_deg, fun alpha i => ?_⟩
    have hcarry : Rep (alphaLimbs alpha) (carryS i)
        (∏ t : Fin 10, if i < t then alpha t else 1) := by
      rw [← List.prod_ofFn]
      apply rep_prod _ _ (by simp)
      intro m h1 h2
      simp only [List.getElem_ofFn]
      split
      · exact rep_alpha alpha _
      · exact rep_const _ 1
    have hs := rep_sub (rep_add (rep_alpha alpha i) hcarry)
      (rep_add (rep_mul (rep_alpha alpha i) hcarry) (rep_mul (rep_alpha alpha i) hcarry))
    apply rep_congr hs
    rw [hk]
    unfold nativeShiftCopy
    rw [getD_ofFn10]
    simp only [ite_true, getD_ofFn10]
    ring
  · refine ⟨absorbS, fun i => deg_mono (absorb_deg i) (by omega), fun alpha i => ?_⟩
    unfold nativeShiftCopy
    rw [getD_ofFn10]
    simp only [if_neg hk, getD_ofFn10]
    unfold absorbS
    split
    · exact rep_sub (rep_const _ 1) (rep_alpha alpha i)
    · exact rep_alpha alpha i

/-! ### Per-definition links -/

section Links
variable {F : Type} [Field F] {n r : ℕ} (order : _root_.Equiv (Fin (4*r)) (Fin n → Bool)) (first : Fin 56 → Fin (4*r))
  (inact : Finset (Fin n → Bool)) (alpha : Fin n → F) (shift : Fin 2 → List F → List F) (zx zy : Fin 2 → F)

theorem functionals_kind1 : PTOP.LateRows.functionals order first inact alpha shift zx zy 1 =
    PTOP.EarlyRows.mleL (PTOP.EarlyRows.claimPoints shift (List.ofFn alpha) 0) := rfl
theorem functionals_kind2 : PTOP.LateRows.functionals order first inact alpha shift zx zy 2 =
    PTOP.EarlyRows.mleL (PTOP.EarlyRows.claimPoints shift (List.ofFn alpha) 1) := rfl
theorem functionals_kind3 : PTOP.LateRows.functionals order first inact alpha shift zx zy 3 =
    PTOP.EarlyRows.mleL (PTOP.EarlyRows.claimPoints shift (List.ofFn alpha) 2) := rfl
theorem functionals_kind4 : PTOP.LateRows.functionals order first inact alpha shift zx zy 4 =
    PTOP.EarlyRows.extraL (PTOP.LateRows.extraCoefficients order first)
      ((List.ofFn alpha).getD (n-2) 0) ((List.ofFn alpha).getD (n-1) 0) := rfl
theorem mleL_apply (x : List F) (v : PTOP.EarlyRows.Column F n) :
    PTOP.EarlyRows.mleL x v = PTOP.EarlyRows.mle v x := rfl
theorem extraL_apply (dc : PTOP.EarlyRows.Column F n →ₗ[F] (Fin 56 → F)) (a b : F)
    (v : PTOP.EarlyRows.Column F n) :
    PTOP.EarlyRows.extraL dc a b v =
      ∑ i : Fin 28, ((dc v ⟨i.val, by omega⟩) * a ^ i.val + (dc v ⟨28 + i.val, by omega⟩) * b ^ i.val) := rfl
end Links

theorem weightAt_def {Ch : Type} (c : PTOP.GuardModel.Public Ch) (kind : Fin 7) (row : Fin 10 → Bool) :
    PTOP.GuardModel.weightAt c kind row =
      PTOP.LateRows.functionals c.order c.first
        (PTOP.LinkModelPivot.allInactive (PTOP.GuardModel.physicalRow 0) c) c.alpha c.shift c.zx c.zy kind
        (Pi.single row 1) := rfl

theorem inactive_challenge_free (g : PTOP.GuardModel.Public PTOP.GuardModel.SourceChallenges)
    (rep : _root_.Equiv PVSim.Causal.Q4 QM31) (ext : _root_.Equiv PVSim.Causal.E5 WideE)
    (queryPoint : Nat → QM31 × QM31) (foldPoint : Nat → WideE × WideE)
    (ch ch' : PVSim.Causal.PublicChallenges7) (r : Fin 1024) :
    PTOP.GuardModel.inactive (PTOP.GuardModel.sourceIssued g rep ext queryPoint foldPoint ch) r ↔
      PTOP.GuardModel.inactive (PTOP.GuardModel.sourceIssued g rep ext queryPoint foldPoint ch') r :=
  Iff.rfl

/-! ### traceGuard: the query / challenge split -/

theorem prod_surjective_iff {K W A B : Type} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (f : W →ₗ[K] A) (g : W →ₗ[K] B) :
    Function.Surjective (LinearMap.prod f g) ↔
      Function.Surjective f ∧ Function.Surjective (g.domRestrict (LinearMap.ker f)) := by
  constructor
  · intro h
    refine ⟨fun a => ?_, fun b => ?_⟩
    · obtain ⟨w, hw⟩ := h (a, 0)
      exact ⟨w, congrArg Prod.fst hw⟩
    · obtain ⟨w, hw⟩ := h (0, b)
      refine ⟨⟨w, ?_⟩, ?_⟩
      · exact LinearMap.mem_ker.mpr (congrArg Prod.fst hw)
      · exact congrArg Prod.snd hw
  · rintro ⟨hf, hg⟩ ⟨a, b⟩
    obtain ⟨w, hw⟩ := hf a
    obtain ⟨⟨k, hk⟩, hk'⟩ := hg (b - g w)
    have hk0 : f k = 0 := LinearMap.mem_ker.mp hk
    simp only [LinearMap.domRestrict_apply] at hk'
    refine ⟨w + k, Prod.ext ?_ ?_⟩
    · show f (w + k) = a
      rw [map_add, hw, hk0, add_zero]
    · show g (w + k) = b
      rw [map_add, hk']
      abel

#print axioms native_shiftPoly
#print axioms functionals_kind1
#print axioms functionals_kind4
#print axioms weightAt_def
#print axioms inactive_challenge_free
#print axioms prod_surjective_iff
end AspisRefine.CompleteV2Guard
end
