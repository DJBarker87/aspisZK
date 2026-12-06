import AspisCanonicalOracleRecording
import AspisPrivacyCertificate62b

/-! Actual installation and the analytic overwrite table agree off the
canonical programming event. Exact duplicate pairs are allowed. -/
noncomputable section
open Classical
namespace ManySpend.InstallOverwrite
open HonestCall HonestCall.Rev2 HonestCall.RevPublic
open PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate62
open PTOP.PrivacyGame
set_option autoImplicit false
variable {Q A : Type} [DecidableEq Q]

/-- Installation cannot alter an address absent from its proposed list. -/
theorem away (owner : Nat) (points : Patch Q A) (s : OracleState Q A)
    (H : Q → A) (q : Q) (absent : ∀ e ∈ points, e.1 ≠ q) :
    effective (install owner points s).1.patches H q = effective s.patches H q := by
  induction points generalizing s with
  | nil => rfl
  | cons e rest ih =>
    have tail := fun s => ih s (fun z hz => absent z (List.mem_cons_of_mem _ hz))
    cases hc : classify s e.1 with
    | installed =>
      change effective (install owner (e :: rest) s).1.patches H q = _
      rw [install,hc]
      change effective (install owner rest {s with patches := (e.1,e.2,owner)::s.patches}).1.patches H q = _
      rw [tail]
      simp only [effective,findPatch,if_neg (absent e List.mem_cons_self)]
    | readBefore o =>
      rw [install,hc]
      exact tail s
    | patchedBefore i =>
      rw [install,hc]
      exact tail s

/-- Recording every pair supplies consistency without a separate hypothesis.
The analytic decoder may omit any shared set disjoint from the patch list. -/
theorem recorded (owner : Nat) (points : Patch Q A) (s : OracleState Q A)
    (shared : Q → Prop) (safe : ∀ e ∈ points, ¬ shared e.1)
    (all : ∀ e ∈ points, findPatch (install owner points s).1.patches e.1 = some (e.2,owner))
    (H : Q → A) :
    effective (install owner points s).1.patches H =
      fun q => (detOfLog39 shared points q).getD (effective s.patches H q) := by
  funext q
  cases hd : detOfLog39 shared points q with
  | some a =>
    have mem := (detOfLog_some39 hd).2
    simp only [effective,all (q,a) mem,Option.getD_some]
  | none =>
    have absent : ∀ e ∈ points, e.1 ≠ q := by
      rcases detOfLog_none39.mp hd with hs | hn
      · intro e he eq
        exact safe e he (eq ▸ hs)
      · exact hn
    simpa only [Option.getD_none] using away owner points s H q absent

/-- The existing canonical ProgrammingBad event, rather than a new clean-list
condition, supplies the recorded-pair premise. -/
theorem of_no_bad [DecidableEq A] (owner : Nat) (points : Patch Q A)
    (s : OracleState Q A) (shared : Q → Prop)
    (safe : ∀ e ∈ points, ¬ shared e.1) (journal : List (Aux Q A))
    (included : ∀ e ∈ (install owner points.eraseDups s).2, e ∈ journal)
    (good : ¬ ProgrammingBad owner journal) (H : Q → A) :
    effective (install owner points s).1.patches H =
      fun q => (detOfLog39 shared points q).getD (effective s.patches H q) := by
  exact recorded owner points s shared safe
    (fun e he => (CanonicalRecording.raw_recorded_of_no_bad owner points s journal included good e he).1) H
end ManySpend.InstallOverwrite
end
#print axioms ManySpend.InstallOverwrite.away
#print axioms ManySpend.InstallOverwrite.recorded
#print axioms ManySpend.InstallOverwrite.of_no_bad
