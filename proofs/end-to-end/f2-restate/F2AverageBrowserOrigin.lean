import F2AverageBrowserPosition

set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Browser
open Classical F2Night F2Morning WitnessHardnessN1
open Aeneas.Std
open IdealKeyRecovery ExtractorCost F2CountExt
open F2WitnessIdeal (run_bind qs_bind)
open R0P (poseidonPermutation)
open AspisV8R15.ExactTowerBase (M31Exact)
attribute [local irreducible] R0P.poseidonPermutation
open PTOP.R2L AspisRefine.G37
open Live Provider
open ManySpend.Multi (CompiledPayment)
open Checked (Event issue payload cursor snapshot successful material)
structure Scenario (n : Nat) where
  data : Sample
  H : List U8 → DeliveryDigest

variable (avail : Nat → Fin 16 → Bool) {n : Nat}

def events (x : Scenario n) := (after n x.data).past.reverse.filterMap Report.event

def log (x : Scenario n) := (events x).filterMap (Checked.ordered avail x.H)

def schedule (x : Scenario n) := rows (log avail x)

theorem length_le (x : Scenario n) : (schedule avail x).length ≤ n := by
  rw [schedule,rows,List.length_map]
  apply le_trans (List.length_filterMap_le _ _)
  apply le_trans (List.length_filterMap_le _ _)
  rw [List.length_reverse]
  exact (position n x.data).1

def original (x : Scenario n) (c : CompiledPayment) (r : Native.Receipt)
    (call : Invocation c.payment c.compiled) :=
  ∃ e ∈ events x, issue avail x.H e = some (c,r) ∧
    Source.sameCall e.job.q call ∧ c.effects = Source.effects avail e.job.q ∧
    c.compiled.public_statement.live_snapshot = e.job.q.snapshot ∧
    ∃ t : Fin n,
      let s := after t.val x.data
      ∃ cmd, x.data.policy s.past s.cache = some cmd ∧
        let p := prepare s.cache ⟨[],s.raw⟩ cmd.task
        ∃ y b, p.result = .ok y ∧ cmd.resolve y = some b ∧ assemble y b = some e.job ∧
          let now := cursor e.job (snapshot e.job) p.state.raw
          now.1 = e.result ∧ r = payload now.1 ∧ (snapshot e.job).val < 524288 ∧
            ∃ a, material e.job (snapshot e.job) a ∧
              runEntropyCursor 2 a.program p.state.raw = (r,now.2)

theorem origin (x : Scenario n) (c : CompiledPayment) (r : Native.Receipt)
    (hm : (c,r) ∈ log avail x) :
    WalletBuilt c.payment ∧ Native.framed r ∧
    I3.CompileReturn32 c.payment c.compiled ∧
    attached x.H c (some r) ∧
    ∃ call, original avail x c r call := by
  obtain ⟨e,he,h⟩ := List.mem_filterMap.mp hm
  rw [← Checked.issue_ordered] at h
  have hi := h
  change (Source.compile avail e.job.q).bind (fun p =>
    (emit x.H p (payload e.result)).bind fun y => some (y,payload e.result)) = some (c,r) at h
  obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨hw,call,hs⟩ := Source.issued_call avail x.H _ p hp _ _ hy
  obtain ⟨heff,hss,hc⟩ := Source.bound_return avail x.H _ p hp _ _ hy
  obtain ⟨t,cmd,ha,y',b,hp',hb,hj,hr⟩ := reached n x.data e he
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
  have hi' : c.compiled.public_statement.live_snapshot.next_pair_index.val < 524288 := by
    rw [hss]
    exact hl
  refine ⟨hw,hfr,hc,attached_of_emit _ _ _ _ hy hi',
    call,e,he,hi,hs,heff,hss,t,cmd,ha,y',b,hp',hb,hj,hr.symm,congrArg payload hr,hl,a,hmat,?_⟩
  rw [hr]
  exact hcur

#print axioms origin
end AspisE2E.F2Average.Browser
