import ProgBadInstall

/-! A programmed run depends on the oracle only at the points it reads, and the
campaign trace depends on the draw only through its coins, family and own
coins (never through the oracle). Generic; used for carrier invariance. -/
set_option autoImplicit false
namespace ManySpend.Carrier
open HonestCall HonestCall.Rev2 HonestCall.RevPublic ManySpend.CampaignSplice

variable {Public Request Publication Q A Ctx R : Type} [DecidableEq Q]

theorem run_congr_reads (D : Q → Prop) (H H' : Q → A) (agree : ∀ q, D q → H q = H' q)
    (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ s : OracleState Q A, (∀ o q a, Entry.read o q a ∈ entries (T.runFrom H s).journal → D q) →
      T.runFrom H s = T.runFrom H' s := by
  induction T with
  | done r => intros; rfl
  | read o q next ih =>
    intro s hyp
    have hq : D q := by
      apply hyp o q (effective s.patches H q)
      cases hp : findPatch s.patches q <;> simp [PTrace.runFrom, hp]
    have heff : effective s.patches H q = effective s.patches H' q := by
      unfold effective
      cases findPatch s.patches q with
      | none => exact agree q hq
      | some p => rfl
    have tail : ∀ o' q' a', Entry.read o' q' a' ∈ entries ((next (effective s.patches H q)).runFrom H
        {s with reads := (q,o) :: s.reads}).journal → D q' := by
      intro o' q' a' hm
      apply hyp o' q' a'
      cases hp : findPatch s.patches q <;>
        simp [PTrace.runFrom, hp, hm]
    have e := ih (effective s.patches H q) {s with reads := (q,o) :: s.reads} tail
    simp only [PTrace.runFrom]
    rw [e, heff]
  | mark e next ih =>
    intro s hyp
    have e' := ih s (fun o q a hm => hyp o q a (by simp [PTrace.runFrom, hm]))
    simp only [PTrace.runFrom]
    rw [e']
  | program i p next ih =>
    intro s hyp
    have e' := ih (install i p s).1 (fun o q a hm => hyp o q a (by
      simp only [PTrace.runFrom, entries_append, entries_map_inr, List.nil_append]; exact hm))
    simp only [PTrace.runFrom]
    rw [e']

variable {Secrets Witness Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

omit [DecidableEq Q] in
/-- The campaign trace never inspects the oracle field of the draw. -/
theorem pscheduled_draw_congr (mode : Nat → World) (d d' : Draw Secrets Q A Seed)
    (hf : d.family = d'.family) (ho : d.ownCoins = d'.ownCoins)
    (h1 : d.samplerCoins = d'.samplerCoins) (h2 : d.codeCoins = d'.codeCoins)
    (h3 : d.simSamplerCoins = d'.simSamplerCoins) (h4 : d.simCodeCoins = d'.simCodeCoins)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o, pscheduled RP E mode d C c st ss i j o = pscheduled RP E mode d' C c st ss i j o := by
  have hcall : ∀ w i c r st ss, pcheckedCall RP w d i c r st ss = pcheckedCall RP w d' i c r st ss := by
    intro w i c r st ss
    cases w <;> simp only [pcheckedCall, checkedCall, hf, h1, h2, h3, h4]
  induction C with
  | stop b => intros; rfl
  | ask q next ih => intros; simp only [pscheduled, ih]
  | call r deliver next ih => intros; simp only [pscheduled, hcall, ih]
  | prove x w next ih => intros; simp only [pscheduled, ho, ih]
  | submit code next ih => intros; simp only [pscheduled, ih]
  | advance proposed next ih => intros; simp only [pscheduled, ih]

variable [DecidableEq A]

/-- Two draws with the same coins whose oracles agree on a carrier containing
every point the canonical execution reads give the same canonical execution. -/
theorem canonical_carrier_congr (D : Q → Prop) (mode : Nat → World) (c : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx) (d d' : Draw Secrets Q A Seed)
    (hf : d.family = d'.family) (ho : d.ownCoins = d'.ownCoins)
    (h1 : d.samplerCoins = d'.samplerCoins) (h2 : d.codeCoins = d'.codeCoins)
    (h3 : d.simSamplerCoins = d'.simSamplerCoins) (h4 : d.simCodeCoins = d'.simCodeCoins)
    (agree : ∀ q, D q → d.oracle q = d'.oracle q)
    (cover : ∀ o q a, Entry.read o q a ∈ entries (canonicalExecution RP E mode c C d).journal → D q) :
    canonicalExecution RP E mode c C d = canonicalExecution RP E mode c C d' := by
  unfold canonicalExecution at cover ⊢
  rw [pscheduled_draw_congr RP E mode d d' hf ho h1 h2 h3 h4 C] at cover ⊢
  exact run_congr_reads D d.oracle d'.oracle agree _ OracleState.empty cover

end ManySpend.Carrier
#print axioms ManySpend.Carrier.run_congr_reads
#print axioms ManySpend.Carrier.pscheduled_draw_congr
#print axioms ManySpend.Carrier.canonical_carrier_congr
