import PlatformWord
import R2LRepairJoinModel
import QuickPin3StaticBridge
import AspisRefusalRealG34

/-!
# Deliverable (1): `realPole`, Cardinality `≤ 4096`, Helper & Round-9 Early-Guard Bridge (`CpLinkPole`)

Connects the corrected all-slots helper (`PTOP.R2L.Repair.helperAllSlots23` /
`helperClearAllSlots23`, `R2LRepairHelperModel.lean`) and round-9 early guard
(`PTOP.R2L.Repair.realModelEarlyGuard`) on a compiled payment `c : CompiledPayment`
directly to G34/G35's `Refused` predicate on `AspisG34.Pin3.AttemptChallenge`:

1. `realPole c lam`: exact `Finset FieldInstance54.QM31` of challenges `chi` on which
   the corrected helper of `c` refuses at `lam`.
2. `realPole_card_le`: `(realPole c lam).card ≤ 4096` (discharging `hpole` of G35's
   `real_perAttempt_refusal_bound_of_guard3Wit_and_g4d` and `real_eightAttempt_refusal_bound_g35`).
3. `rowOf_helper_activePole_iff`, `rowOf_helper_ne_publicError`, `rowOf_helper_ok_iff`:
   exact `↔` between `(rowOf c g4).helper lam chi = .error .activePole` and
   `realRep chi ∈ realPole c (realRep lam)` (never `.error .publicError`).
4. `realModelEarlyGuard_false_iff` & `rowOf_extraMaskOk_false_iff`:
   exact `↔` between `realModelEarlyGuard (List.ofFn (fun i => realRep.symm (x.alpha i))) = false`
   and `¬ ExtraFullRank (x.alpha 8) (x.alpha 9) ∨ ¬ early16 (issuedOf fallback x) ∨ ¬ earlySearch (issuedOf fallback x)`.

32-bit compliant: does not mention `System.Platform.numBits = 64` or unfold `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

noncomputable section
namespace CpLink

open Aeneas Aeneas.Std Result ProverAspis PVQM31
open PVSim PVSim.Causal PVSim.Semantic PVSim.SourceGuard
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.S57 PTOP.R2L.X8 PTOP.R2L.Repair
open ManySpend.OnePayment ManySpend.Multi ManySpend.Quick
open AspisG34.Pin3
open FieldInstance54

attribute [local instance high] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] PTOP.R2L.Compile.unissuedPublic PTOP.R2L.CompileB.sourceTerminal

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

/-! ## 1. `realPole` and Cardinality Bound `≤ 4096` -/

/-- Exact set of `chi : QM31` (given `lam : QM31`) on which the corrected all-slots helper
`helperAllSlots23` of compiled payment `c` refuses with `.error .activePole`. -/
def realPole (c : CompiledPayment) (lam : QM31) : Finset QM31 :=
  Finset.univ.filter fun chi : QM31 =>
    ¬ helperClearAllSlots23
        (I3.preOf39 (I3.canonicalEmbedding42 PTOP.Satisfier.base) c.compiled)
        (I3.indexOf47 c.compiled)
        (I3.modelVariantOf48 c.payment)
        lam chi

/-- Cardinality bound `(realPole c lam).card ≤ 4096` for every compiled payment `c` and `lam`,
directly discharging the `hpole` premise of G35's refusal bounds. -/
theorem realPole_card_le (c : CompiledPayment) (lam : QM31) :
    (realPole c lam).card ≤ 4096 := by
  unfold realPole
  exact @clear_bad_card45_allSlots QM31 _ _
    (I3.preOf39 (I3.canonicalEmbedding42 PTOP.Satisfier.base) c.compiled)
    (I3.indexOf47 c.compiled)
    (I3.modelVariantOf48 c.payment)
    lam

theorem mem_realPole_iff (c : CompiledPayment) (lam chi : QM31) :
    chi ∈ realPole c lam ↔
      ¬ helperClearAllSlots23
          (I3.preOf39 (I3.canonicalEmbedding42 PTOP.Satisfier.base) c.compiled)
          (I3.indexOf47 c.compiled)
          (I3.modelVariantOf48 c.payment)
          lam chi := by
  simp [realPole]

/-- Exact characterization of `.error .activePole` on `(rowOf c g4).helper`. -/
theorem rowOf_helper_activePole_iff (c : CompiledPayment) (g4 : PublicChallenges7 → Bool)
    (lam chi : Q4) :
    (rowOf c g4).helper lam chi = .error .activePole ↔
      realRep chi ∈ realPole c (realRep lam) := by
  rw [rowOf_helper_eq, mem_realPole_iff]
  unfold helperAllSlots23
  change (if helperClearAllSlots23 _ _ _ (realRep lam) (realRep chi) then
        Except.ok _ else (Except.error PVSim.Semantic.HelperError.activePole : Except _ _)) =
      Except.error PVSim.Semantic.HelperError.activePole ↔ _
  split_ifs with hclear
  · constructor
    · intro h; cases h
    · intro h; exact absurd hclear h
  · exact ⟨fun _ => hclear, fun _ => rfl⟩

/-- `(rowOf c g4).helper` never returns `.error .publicError`. -/
theorem rowOf_helper_ne_publicError (c : CompiledPayment) (g4 : PublicChallenges7 → Bool)
    (lam chi : Q4) :
    (rowOf c g4).helper lam chi ≠ .error .publicError := by
  rw [rowOf_helper_eq]
  exact helperAllSlots23_ne_publicError _ _ _ _ _ _ _ lam chi

/-- Exact characterization of `.ok` on `(rowOf c g4).helper`. -/
theorem rowOf_helper_ok_iff (c : CompiledPayment) (g4 : PublicChallenges7 → Bool)
    (lam chi : Q4) :
    (∃ raw, (rowOf c g4).helper lam chi = .ok raw) ↔
      realRep chi ∉ realPole c (realRep lam) := by
  rw [rowOf_helper_eq, mem_realPole_iff]
  unfold helperAllSlots23
  change (∃ raw, (if helperClearAllSlots23 _ _ _ (realRep lam) (realRep chi) then
        Except.ok _ else (Except.error PVSim.Semantic.HelperError.activePole : Except _ _)) =
      Except.ok raw) ↔ _
  split_ifs with hclear
  · exact ⟨fun _ => not_not.mpr hclear, fun _ => ⟨_, rfl⟩⟩
  · constructor
    · rintro ⟨_, h⟩; cases h
    · intro h; exact absurd hclear h

/-! ## 2. Exact Round-9 Early Guard Bridge (`realModelEarlyGuard` ↔ `Refused` Early Guards) -/

/-- `iota (absQM31 (q4ToQM31 q)) = realRep q` via `FieldInstanceVb.rep54`. -/
theorem iota_absQM31_q4ToQM31 (q : Q4) :
    iota (absQM31 (q4ToQM31 q)) = realRep q := by
  have hrep : realRep q = limbsToQM31 q := FieldInstanceVb.rep54 q
  rw [hrep]
  change absQM31 (q4ToQM31 q) = limbsToQM31 q
  ext
  · change (((f4ToM31 (q 0)).val : ℕ) : M31) = m31Res (q 0)
    rw [f4ToM31_val, FieldInstanceVb.m31Res_cast]
  · change (((f4ToM31 (q 1)).val : ℕ) : M31) = m31Res (q 1)
    rw [f4ToM31_val, FieldInstanceVb.m31Res_cast]
  · change (((f4ToM31 (q 2)).val : ℕ) : M31) = m31Res (q 2)
    rw [f4ToM31_val, FieldInstanceVb.m31Res_cast]
  · change (((f4ToM31 (q 3)).val : ℕ) : M31) = m31Res (q 3)
    rw [f4ToM31_val, FieldInstanceVb.m31Res_cast]

theorem q4ListToArray10_getElem! (alpha : List Q4) (i : Nat) (hi : i < 10) :
    (q4ListToArray10 alpha).val[i]! = q4ToQM31 (alpha.getD i Semantic.zero) := by
  unfold q4ListToArray10
  have hlen : i < ((List.range 10).map fun j => q4ToQM31 (alpha.getD j Semantic.zero)).length := by
    simp [hi]
  rw [Array.from_val, getElem!_pos _ i hlen, List.getElem_map, List.getElem_range]

theorem q4ListToArray10_canonical (alpha : List Q4) :
    ValuePointCanonical (q4ListToArray10 alpha) := by
  intro i hi
  rw [q4ListToArray10_getElem! alpha i hi]
  exact q4ToQM31_canon _

theorem q4ListToArray10_ofFn_getElem! (a : Fin 10 → QM31) (i : Fin 10) :
    iota (absQM31 (q4ListToArray10 (List.ofFn (fun j : Fin 10 => realRep.symm (a j)))).val[i.val]!) =
      a i := by
  rw [q4ListToArray10_getElem! _ i.val i.isLt]
  rw [iota_absQM31_q4ToQM31]
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [i.isLt, ↓reduceDIte, Option.getD_some]
  exact realRep.apply_symm_apply (a i)

/-- The emitted early-guard record `issuedEarlyRecord (issuedOf fallback x) (q4ListToArray10 ...)`
is EQUAL to `issuedOf fallback x`. -/
theorem issuedEarlyRecord_eq_issuedOf (fallback : QM31 × QM31) (x : AttemptChallenge) :
    issuedEarlyRecord (issuedOf fallback x)
        (q4ListToArray10 (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i)))) =
      issuedOf fallback x := by
  have horder : (issuedEarlyRecord (issuedOf fallback x)
        (q4ListToArray10 (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i))))).order =
      (issuedOf fallback x).order := rfl
  have hfirst : (issuedEarlyRecord (issuedOf fallback x)
        (q4ListToArray10 (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i))))).first =
      (issuedOf fallback x).first := rfl
  have hinact : (issuedEarlyRecord (issuedOf fallback x)
        (q4ListToArray10 (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i))))).inactive =
      (issuedOf fallback x).inactive := PTOP.QuickPin3.earlyInactive_eq_template
  have hshift : (issuedEarlyRecord (issuedOf fallback x)
        (q4ListToArray10 (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i))))).shift =
      (issuedOf fallback x).shift := PTOP.QuickPin3.earlyShift_eq_native
  have halpha : (issuedEarlyRecord (issuedOf fallback x)
        (q4ListToArray10 (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i))))).alpha =
      (issuedOf fallback x).alpha := by
    funext i
    rw [issuedOf_alpha]
    exact q4ListToArray10_ofFn_getElem! x.alpha i
  unfold issuedEarlyRecord at horder hfirst hinact hshift halpha ⊢
  cases h : issuedOf fallback x
  simp only [h] at horder hfirst hinact hshift halpha
  simp only [horder, hfirst, hinact, hshift, halpha]

/-- Exact characterization of `realModelEarlyGuard ... = false` in terms of G34/G35's three
round-9 refusal disjuncts (`ExtraFullRank`, `early16`, `earlySearch`). -/
theorem realModelEarlyGuard_false_iff
    (R : GuardLibraryRows2) (hAny : StdIteratorAnyRangeUsize)
    (hactive_masks : ActiveRowMasksReturned)
    (fallback : QM31 × QM31) (x : AttemptChallenge) :
    realModelEarlyGuard (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i))) = false ↔
      ¬ AspisRefine.CompleteV2Guard.ExtraFullRank (x.alpha 8) (x.alpha 9) ∨
      ¬ PTOP.GuardModel.early16 (issuedOf fallback x) ∨
      ¬ PTOP.GuardModel.earlySearch (issuedOf fallback x) := by
  let pt := q4ListToArray10 (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i)))
  have hno := noActivePole_iff_model_early_guard R hAny hactive_masks
    (issuedOf fallback x) pt (q4ListToArray10_canonical _)
  rw [issuedEarlyRecord_eq_issuedOf fallback x] at hno
  have h8 : iota (absQM31 pt.val[8]!) = x.alpha 8 :=
    q4ListToArray10_ofFn_getElem! x.alpha ⟨8, by decide⟩
  have h9 : iota (absQM31 pt.val[9]!) = x.alpha 9 :=
    q4ListToArray10_ofFn_getElem! x.alpha ⟨9, by decide⟩
  rw [h8, h9] at hno
  unfold realModelEarlyGuard
  change decide (Pin3Con.NoActivePole pt) = false ↔ _
  rw [decide_eq_false_iff_not, hno]
  tauto

/-- Same characterization directly on `(backbone21 (rowOf c g4)).arith4.extraMaskOk 9`. -/
theorem rowOf_extraMaskOk_false_iff
    (R : GuardLibraryRows2) (hAny : StdIteratorAnyRangeUsize)
    (hactive_masks : ActiveRowMasksReturned)
    (c : CompiledPayment) (g4 : PublicChallenges7 → Bool)
    (fallback : QM31 × QM31) (x : AttemptChallenge) :
    (backbone21 (rowOf c g4)).arith4.extraMaskOk 9
        (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i))) = false ↔
      ¬ AspisRefine.CompleteV2Guard.ExtraFullRank (x.alpha 8) (x.alpha 9) ∨
      ¬ PTOP.GuardModel.early16 (issuedOf fallback x) ∨
      ¬ PTOP.GuardModel.earlySearch (issuedOf fallback x) :=
  realModelEarlyGuard_false_iff R hAny hactive_masks fallback x

#print axioms realPole_card_le
#print axioms rowOf_helper_activePole_iff
#print axioms rowOf_helper_ne_publicError
#print axioms rowOf_helper_ok_iff
#print axioms realModelEarlyGuard_false_iff
#print axioms rowOf_extraMaskOk_false_iff

end CpLink
end
