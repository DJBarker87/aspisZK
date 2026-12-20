import F2MorningProbeCallTail
import AspisRRSeam3Generic

/-! Replacing the SHA background outside the actual raw-read addresses
preserves the exact first-contact probe and the handed statements. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall HonestCall.Rev2 AspisWX
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble
open AspisRR.Seam3.Generic AspisE2E.F2Count AspisE2E.F2WitnessIdeal
open AspisE2E.WitnessHardnessN1 (Key)

variable {Secrets Public Witness Req Pub Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable {Statement Nullifier W : Type} [DecidableEq Q]
variable (RP : ProgProvider Secrets Public Witness Req Pub Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Pub Q A Ctx Seed)
variable (V : PublicParser Public Statement Nullifier)

omit [DecidableEq Q] in
theorem scan_scrub_exact (x0 : Public) (ext : ExtractQ Q A Pub W)
    (J : List (Entry Public Req Pub Q A Ctx)) (tbl : Nat → List (Q × A)) :
    scan RP.base V ext (J.map (scrub x0)) tbl = scan RP.base V ext J tbl := by
  unfold scan
  rw [firstContactPos_scrub]
  cases h : firstContactPos RP.base V J with
  | none => rfl
  | some pos =>
    obtain ⟨j, pub, _, hx, _⟩ := firstContactPos_spec RP.base V J pos h
    have hs := (getElem?_scrub_submitted x0 J pos j pub true).mpr hx
    simp only [hx, hs]

/-- Only a raw read needs its reply from the retained table. A read
answered by an installed patch requires no background agreement. -/
theorem probe_sha_agree_raw (ctx : Ctx) (x0 : Public) (p : Explicit Public Witness Req Pub Q A Ctx)
    (F : Point → Key) (d : Draw Secrets Q A Seed) (H' : Q → A) (ext : ExtractQ Q A Pub W) :
    let C := forget F p
    let T := pscheduled RP E (fun _ => World.simulated) d C ctx RP.base.initial RP.base.simInitial 0 0 0
    let d' := {d with oracle := H'}
    let O := pubOracle RP.base d.family
    let z := (advTree RP E ctx x0 (wview d) p).eval (Function.uncurry O) F
    let z' := (advTree RP E ctx x0 (wview d') p).eval (Function.uncurry O) F
    (∀ q ∈ rawReadAddrs d.oracle T OracleState.empty, H' q = d.oracle q) →
    extTree RP V ext z' = extTree RP V ext z ∧ z'.2 = z.2 := by
  intro C T d' O z z' h
  have hp := pscheduled_sim_congr RP E d' d rfl rfl rfl rfl C ctx RP.base.initial RP.base.simInitial 0 0 0
  have hr := (runFrom_agree_raw T d.oracle H' OracleState.empty h).1
  have h' := qrunJ_sim RP E d' x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty
  have h₀ := qrunJ_sim RP E d x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty
  have hT : (pscheduled RP E (fun _ => World.simulated) d' C ctx RP.base.initial RP.base.simInitial 0 0 0).runFrom
      d'.oracle OracleState.empty = T.runFrom d.oracle OracleState.empty := by
    rw [hp]
    exact hr
  rw [hT] at h'
  have hJ : z'.1.journal.map (scrubJ x0) = z.1.journal.map (scrubJ x0) := by
    change ((advTree RP E ctx x0 (wview d') p).eval (Function.uncurry O) F).1.journal.map (scrubJ x0) = _
    rw [← qeval_erase O F]
    simp only [advTree, erase_compileJ]
    exact h'.1.trans (by
      dsimp only [z, advTree]
      rw [← qeval_erase O F, erase_compileJ]
      exact h₀.1.symm)
  refine ⟨?_, ?_⟩
  · have ht : cTbl z'.1.journal = cTbl z.1.journal := by
      rw [← cTbl_scrubJ x0 z'.1.journal, hJ, cTbl_scrubJ]
    have hl : (entries z'.1.journal).map (scrub x0) = (entries z.1.journal).map (scrub x0) := by
      rw [← entries_scrubJ, hJ, entries_scrubJ]
    change scan RP.base V ext (entries z'.1.journal) (cTbl z'.1.journal) =
      scan RP.base V ext (entries z.1.journal) (cTbl z.1.journal)
    rw [ht, ← scan_scrub_exact RP V x0 ext (entries z'.1.journal), hl, scan_scrub_exact]
  · dsimp only [z', z, advTree]
    rw [← qeval_erase O F, ← qeval_erase O F, erase_compileJ, erase_compileJ]
    exact h'.2.trans h₀.2.symm

/-- Pathwise comparison for a table-only replay. The exception is an
actual original raw read outside the table, regardless of its origin. -/
theorem probe_sha_table_mass (ctx : Ctx) (x0 : Public)
    (p : Explicit Public Witness Req Pub Q A Ctx) (F : Point → Key)
    (L : Law (Draw Secrets Q A Seed)) (ext : ExtractQ Q A Pub W)
    (dom : Finset Q) (replace : Draw Secrets Q A Seed → Q → A)
    (hReplace : ∀ d q, q ∈ dom → replace d q = d.oracle q)
    (test : KQ (List (Public × W)) → List Public → Prop) :
    let observe := fun (d : Draw Secrets Q A Seed) =>
      let z := (advTree RP E ctx x0 (wview d) p).eval (Function.uncurry (pubOracle RP.base d.family)) F
      test (extTree RP V ext z) z.2
    let outside := fun (d : Draw Secrets Q A Seed) =>
      let T := pscheduled RP E (fun _ => World.simulated) d (forget F p)
        ctx RP.base.initial RP.base.simInitial 0 0 0
      ∃ q ∈ rawReadAddrs d.oracle T OracleState.empty, q ∉ dom
    L.mass observe ≤ L.mass (fun d => observe {d with oracle := replace d}) + L.mass outside := by
  classical
  intro observe outside
  apply le_trans _ (AspisRR.RealComposition.mass_or_le L (fun d => observe {d with oracle := replace d}) outside)
  apply AspisRR.RealComposition.mass_mono
  intro d hd
  by_cases hb : outside d
  · exact Or.inr hb
  · apply Or.inl
    have h := probe_sha_agree_raw RP E V ctx x0 p F d (replace d) ext
        (fun q hq => hReplace d q (by
          by_contra hn
          exact hb ⟨q, hq, hn⟩))
    dsimp only [observe] at hd ⊢
    rw [h.1, h.2]
    exact hd

#print axioms probe_sha_agree_raw
#print axioms probe_sha_table_mass
end AspisE2E.F2Morning.Probe
