import F2MorningPublicOutsideEvent
import AspisRRTableEnv
import ProgrammedCampaignCarrier

/-! Finite full-execution SHA carrier of the actual replay provider,
using exactly the representative draws already in the release law. -/

set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning.Probe

open Classical HonestCall HonestCall.Rev2
open AspisRR.RealCoupling AspisRR.TableEnv
open AspisRR.Seam3.Generic ManySpend.FiniteTree ManySpend.TraceFold
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)

private theorem addresses_done_bind {Q A R S : Type} [Fintype A]
    (P : Program Q A R) (f : R → S) :
    addresses (P.bind (fun r => .done (f r))) = addresses P := by
  induction P with
  | done => rfl
  | ask q next ih => simp only [Program.bind, addresses, ih]

theorem rawReadAddrs_mem_fold {Public Req Pub Q A Ctx S : Type}
    [Fintype A] [DecidableEq Q] (T : PTrace Public Req Pub Q A Ctx S)
    (H : Q → A) (s : OracleState Q A) {q : Q} (hq : q ∈ rawReadAddrs H T s) :
    q ∈ addresses (fold T s) := by
  induction T generalizing s with
  | done r => simp [rawReadAddrs] at hq
  | mark e next ih =>
    simp only [rawReadAddrs] at hq
    rw [fold, addresses_done_bind]
    exact ih s hq
  | program i p next ih =>
    simp only [rawReadAddrs] at hq
    rw [fold, addresses_done_bind]
    exact ih _ hq
  | read o x next ih =>
    cases hp : findPatch s.patches x with
    | some p =>
      simp only [rawReadAddrs, effective, hp] at hq
      rw [fold, hp, addresses_done_bind]
      exact ih p.1 _ hq
    | none =>
      simp only [rawReadAddrs, effective, hp, List.mem_cons] at hq
      rw [fold, hp, addresses]
      rcases hq with rfl | hq
      · exact @Finset.mem_insert_self Q (Classical.decEq Q) _ _
      · letI : DecidableEq Q := Classical.decEq Q
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨H x, Finset.mem_univ _, by rw [addresses_done_bind]; exact ih (H x) _ hq⟩)

variable {Public Witness Req Pub Ctx Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Unit Public Witness Req Pub Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Pub Bytes State Ctx Seed)

private def replayTrace (ctx : Ctx) (C : Campaign Public Witness Req Pub Bytes State Ctx)
    (d : Draw Unit Bytes State Seed) :=
  pscheduled RP E (fun _ => World.simulated) d C ctx RP.base.initial RP.base.simInitial 0 0 0

def completeReplayCarrier (ctx : Ctx) (C : Campaign Public Witness Req Pub Bytes State Ctx)
    (L : TableLawSpec Seed) : Finset Bytes :=
  L.simReps.toFinset.biUnion (fun d => addresses (fold (replayTrace RP E ctx C d) OracleState.empty))

/-- For any table in the same law family, this single carrier covers all
raw SHA reads on supported simulated draws, with any background answers. -/
theorem completeReplayCarrier_covers (ctx : Ctx) (C : Campaign Public Witness Req Pub Bytes State Ctx)
    (L : TableLawSpec Seed) (dom : Finset Bytes) (d : Draw Unit Bytes State Seed)
    (hd : d ∈ (L.lawB dom).weights.map Prod.fst) (H : Bytes → State) :
    ∀ q ∈ rawReadAddrs H (replayTrace RP E ctx C d) OracleState.empty,
      q ∈ completeReplayCarrier RP E ctx C L := by
  obtain ⟨rep, hrep, hs, hc, ho⟩ := L.support_covered dom d hd
  intro q hq
  unfold completeReplayCarrier
  apply Finset.mem_biUnion.mpr
  refine ⟨rep, List.mem_toFinset.mpr hrep, rawReadAddrs_mem_fold _ H _ ?_⟩
  unfold replayTrace at hq ⊢
  rwa [← pscheduled_sim_congr RP E d rep rfl hs hc ho C ctx RP.base.initial RP.base.simInitial 0 0 0]

theorem no_escape_of_completeReplayCarrier (ctx : Ctx) (C : Campaign Public Witness Req Pub Bytes State Ctx)
    (L : TableLawSpec Seed) (dom : Finset Bytes)
    (hdom : completeReplayCarrier RP E ctx C L ⊆ dom)
    (d : Draw Unit Bytes State Seed) (hd : d ∈ (L.lawB dom).weights.map Prod.fst)
    (H : Bytes → State) :
    ¬ campaignEscapes RP E ctx C dom {d with oracle := H} := by
  rintro ⟨q, hq, he⟩
  change q ∈ rawReadAddrs H (replayTrace RP E ctx C {d with oracle := H}) OracleState.empty at hq
  have hTrace : replayTrace RP E ctx C {d with oracle := H} = replayTrace RP E ctx C d :=
    pscheduled_sim_congr RP E {d with oracle := H} d rfl rfl rfl rfl C ctx RP.base.initial RP.base.simInitial 0 0 0
  rw [hTrace] at hq
  exact he (hdom (completeReplayCarrier_covers RP E ctx C L dom d hd H q hq))

#print axioms rawReadAddrs_mem_fold
#print axioms completeReplayCarrier_covers
#print axioms no_escape_of_completeReplayCarrier
end AspisE2E.F2Morning.Probe
