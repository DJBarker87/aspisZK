import F2AverageSealCampaign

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

def original (x : Sample n) (c : CompiledPayment) (r : Native.Receipt)
    (call : Invocation c.payment c.compiled) :=
  ∃ e ∈ events index x, issue avail x.H e = some (c,r) ∧
    Source.sameCall e.job.q call ∧ c.effects = Source.effects avail e.job.q ∧
    c.compiled.public_statement.live_snapshot = e.job.q.snapshot ∧
    ∃ t : Fin n,
      let prior := runEntropyCampaign 2 (controller index x.select) t.val x.hist (List.ofFn x.raw)
      x.select (prior.1.reverse ++ x.hist) = some e.job ∧
        let now := cursor e.job (index e.job) prior.2
        now.1 = e.result ∧ r = payload now.1 ∧ (index e.job).val < 524288 ∧
          ∃ a, material e.job (index e.job) a ∧
            runEntropyCursor 2 a.program prior.2 = (r,now.2)

theorem origin (x : Sample n) (c : CompiledPayment) (r : Native.Receipt)
    (hm : (c,r) ∈ outputs index avail x) :
    WalletBuilt c.payment ∧ Native.framed r ∧
    I3.CompileReturn32 c.payment c.compiled ∧
    (¬ high c → attached x.H c (some r)) ∧
    ∃ call, original index avail x c r call := by
  obtain ⟨e,he,h⟩ := List.mem_filterMap.mp hm
  have hi := h
  change (Source.compile avail e.job.q).bind (fun p =>
    (emit x.H p (payload e.result)).bind fun y => some (y,payload e.result)) = some (c,r) at h
  obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨hw,call,hs⟩ := Source.issued_call avail x.H _ p hp _ _ hy
  obtain ⟨heff,hss,hc⟩ := Source.bound_return avail x.H _ p hp _ _ hy
  obtain ⟨t,ha,hr⟩ := (reached index x.select n x.hist (List.ofFn x.raw)).2 e he
  have hok : Native.success (payload e.result) := by
    unfold emit at hy
    cases hz : (payload e.result).1 with
    | none => rw [hz] at hy; contradiction
    | some z =>
      cases z with
      | error => rw [hz] at hy; contradiction
      | ok d => exact ⟨d,hz⟩
  rw [hr] at hok
  obtain ⟨hl,a,hmat,hcur⟩ := successful _ _ _ hok
  have hf := Native.action_framed a
  have hfr : Native.framed (payload e.result) := by
    rw [hr,← show _ = payload _ from congrArg Prod.fst hcur]
    exact hf _
  refine ⟨hw,hfr,hc,fun hn => attached_of_emit _ _ _ _ hy (Nat.lt_of_not_ge hn),
    call,e,he,hi,hs,heff,hss,t,ha,hr.symm,congrArg payload hr,hl,a,hmat,?_⟩
  rw [hr]
  exact hcur

#print axioms origin
end AspisE2E.F2Average.Checked
