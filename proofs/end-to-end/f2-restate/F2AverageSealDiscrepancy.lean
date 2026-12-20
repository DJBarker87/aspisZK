import F2AverageSealIssued

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Average.Checked
open Aeneas Aeneas.Std ProverAspis PTOP.R2L
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.payment_relation
open AspisRefine AspisRefine.G37 AspisRefine.PublicWitnessW14
open AspisR1 SpendRelation
open F2Night F2Morning Live Provider
open ManySpend.Multi (CompiledPayment)
open AspisV8R15.ExactTowerBase (M31Exact)
open F2CountExt
open WitnessHardnessN1 (Key)
open R0P (poseidonPermutation nullifierHash)
attribute [local irreducible] R0P.poseidonPermutation buildTypedDelivery finishForestSnapshot
open Classical
open F2Fac (Words)

variable (index : Index) (avail : Nat → Fin 16 → Bool) {n : Nat}

def missed (x : Sample n) := ∃ t : Fin n,
  let prior := runEntropyCampaign 2 (controller index x.select) t.val x.hist (List.ofFn x.raw)
  ∃ j, x.select (prior.1.reverse ++ x.hist) = some j ∧ Source.noContext j.q ∧
    Native.success (payload (cursor j (index j) prior.2).1)

def bypass (x : Sample n) := ∃ t : Fin n,
  let prior := runEntropyCampaign 2 (controller index x.select) t.val x.hist (List.ofFn x.raw)
  ∃ j, x.select (prior.1.reverse ++ x.hist) = some j ∧
    (index j).val < 524288 ∧ 524288 ≤ (snapshot j).val ∧ index j ≠ snapshot j ∧
    Native.success (payload (cursor j (index j) prior.2).1)

theorem missed_iff (x : Sample n) : missed index x ↔ bypass index x := by
  constructor
  · rintro ⟨t,j,hc,hn,hs⟩
    have hl := (successful _ _ _ hs).1
    have hh : 524288 ≤ (snapshot j).val := (Source.noContext_iff _).mp hn
    refine ⟨t,j,hc,hl,hh,?_,hs⟩
    intro he
    rw [he] at hl
    exact Nat.not_le.mpr hl hh
  · rintro ⟨t,j,hc,_,hh,_,hs⟩
    exact ⟨t,j,hc,(Source.noContext_iff _).mpr hh,hs⟩

def overflow (x : Sample n) := ∃ z ∈ outputs index avail x, high z.1

theorem emitted_high (x : Sample n) (c : CompiledPayment) (r : Native.Receipt)
    (hm : (c,r) ∈ outputs index avail x) (hi : high c) : missed index x := by
  obtain ⟨_,_,_,_,call,e,_,_,_,_,he,t,ha,hr,hp,_,a,_,hz⟩ := origin index avail x c r hm
  refine ⟨t,e.job,ha,(Source.noContext_iff _).mpr ?_,?_⟩
  · unfold high at hi
    rw [he] at hi
    exact hi
  · rw [hr]
    obtain ⟨ev,_,hem⟩ := List.mem_filterMap.mp hm
    change (Source.compile avail ev.job.q).bind (fun p =>
      (emit x.H p (payload ev.result)).bind fun y => some (y,payload ev.result)) = some (c,r) at hem
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp hem
    obtain ⟨_,hemit,heq⟩ := Option.bind_eq_some_iff.mp h
    rw [← hr,← hp]
    cases heq
    unfold emit at hemit
    cases h : (payload ev.result).1 with
    | none => rw [h] at hemit; contradiction
    | some z =>
      cases z with
      | error => rw [h] at hemit; contradiction
      | ok d => exact ⟨d,h⟩

theorem no_miss (x : Sample n) : ¬ missed snapshot x := by
  intro hm
  obtain ⟨_,_,_,_,_,hne,_⟩ := (missed_iff _ _).mp hm
  exact hne rfl

theorem safe (x : Sample n) (c : CompiledPayment) (r : Native.Receipt)
    (hm : (c,r) ∈ outputs snapshot avail x) : ¬ high c :=
  fun hi => no_miss x (emitted_high snapshot avail x c r hm hi)

theorem mass_bound (raw : HonestCall.Law (Sample n)) :
    raw.mass (overflow index avail) ≤ raw.mass (bypass index) := by
  apply AspisRR.RealDelivered.mass_mono_support
  rintro x _ ⟨⟨c,r⟩,hm,hi⟩
  exact (missed_iff _ _).mp (emitted_high index avail x c r hm hi)

theorem zero (raw : HonestCall.Law (Sample n)) :
    raw.mass (overflow snapshot avail) = 0 := by
  apply AspisRR.RealHidden.mass_zero
  rintro x ⟨⟨c,r⟩,hm,hi⟩
  exact safe avail x c r hm hi

#print axioms missed_iff
#print axioms emitted_high
#print axioms no_miss
#print axioms safe
#print axioms mass_bound
#print axioms zero
end AspisE2E.F2Average.Checked
