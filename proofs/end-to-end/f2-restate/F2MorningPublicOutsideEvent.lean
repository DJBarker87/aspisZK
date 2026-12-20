import F2MorningProbeOracleReads

/-! The first raw read outside the retained SHA table is detectable on
the public table-only replay itself. No outside reply is needed. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall HonestCall.Rev2
open AspisRR.RealCoupling AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealSimSplit AspisRR.RealStatement
open AspisE2E.F2Count AspisE2E.F2WitnessIdeal
open AspisE2E.WitnessHardnessN1 (Key)
open AspisRR.Seam3.Generic

variable {Public Req Pub Q A Ctx R : Type} [DecidableEq Q]

def escapes (dom : Finset Q) (H : Q → A) (T : PTrace Public Req Pub Q A Ctx R)
    (s : OracleState Q A) : Prop :=
  ∃ q ∈ rawReadAddrs H T s, q ∉ dom

/-- Both executions take the same branch until the first raw query
outside the carrier, so they agree exactly on occurrence of that event. -/
theorem escapes_of_agree (dom : Finset Q) (H H' : Q → A)
    (h : ∀ q ∈ dom, H' q = H q) (T : PTrace Public Req Pub Q A Ctx R)
    (s : OracleState Q A) :
    escapes dom H T s ↔ escapes dom H' T s := by
  induction T generalizing s with
  | done => simp [escapes, rawReadAddrs]
  | mark _ _ ih => exact ih s
  | program _ _ _ ih => exact ih _
  | read o q k ih =>
    unfold escapes
    simp only [rawReadAddrs]
    cases hp : findPatch s.patches q with
    | some p =>
      simp only [hp, effective]
      exact ih p.1 _
    | none =>
      by_cases hc : q ∈ dom
      · simp only [hp, effective, h q hc, List.mem_cons]
        constructor
        · rintro ⟨r, he | hm, hr⟩
          · exact (hr (he ▸ hc)).elim
          · rcases (ih (H q) _).1 ⟨r,hm,hr⟩ with ⟨y,hy,hyd⟩
            exact ⟨y,Or.inr hy,hyd⟩
        · rintro ⟨r, he | hm, hr⟩
          · exact (hr (he ▸ hc)).elim
          · rcases (ih (H q) _).2 ⟨r,hm,hr⟩ with ⟨y,hy,hyd⟩
            exact ⟨y,Or.inr hy,hyd⟩
      · simp only [hp, List.mem_cons]
        exact ⟨fun _ => ⟨q,Or.inl rfl,hc⟩, fun _ => ⟨q,Or.inl rfl,hc⟩⟩

section Campaign
variable {Secrets Witness Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Req Pub Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Pub Q A Ctx Seed)

def campaignEscapes (ctx : Ctx) (C : Campaign Public Witness Req Pub Q A Ctx)
    (dom : Finset Q) (d : Draw Secrets Q A Seed) : Prop :=
  escapes dom d.oracle
    (pscheduled RP E (fun _ => World.simulated) d C ctx RP.base.initial RP.base.simInitial 0 0 0)
    OracleState.empty

/-- The additive loss in the table replacement theorem can use the
table-only execution's own escape probability. -/
theorem campaignEscapes_public_mass (ctx : Ctx) (C : Campaign Public Witness Req Pub Q A Ctx)
    (L : Law (Draw Secrets Q A Seed)) (dom : Finset Q) (replace : Draw Secrets Q A Seed → Q → A)
    (hReplace : ∀ d q, q ∈ dom → replace d q = d.oracle q) :
    L.mass (campaignEscapes RP E ctx C dom) =
      L.mass (fun d => campaignEscapes RP E ctx C dom {d with oracle := replace d}) := by
  apply congrArg L.mass
  funext d
  apply propext
  unfold campaignEscapes
  have ht := pscheduled_sim_congr RP E {d with oracle := replace d} d rfl rfl rfl rfl C
    ctx RP.base.initial RP.base.simInitial 0 0 0
  rw [ht]
  exact escapes_of_agree dom d.oracle (replace d) (hReplace d) _ _

end Campaign

#print axioms escapes_of_agree
#print axioms campaignEscapes_public_mass
end AspisE2E.F2Morning.Probe
