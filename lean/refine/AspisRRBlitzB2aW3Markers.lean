import AspisRRBlitzB2aW3Split
import AspisRRBlitzB2aW2Counter

/-! Recover actual patch markers from a frozen verifier snapshot. -/
set_option autoImplicit false
namespace AspisRR.BlitzB2aW3
open HonestCall HonestCall.Rev2 AspisRR.RealCoupling AspisRR.RealSimSplit
open AspisRR.RealAssemble AspisRR.RealKSBridge AspisRR.BlitzB2a AspisRR.BlitzB2aW2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}

/-- Reverse direction missing from the second-wave receipt. Every actual
read answered by a patch records its exact owner in this invocation. -/
theorem external_patch_marker [DecidableEq Q]
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (H : Q → A) (o : Origin) {R : Type} (p : HonestCall.Program Q A R) :
    ∀ (st : Store) (ss : SimStore) (s : OracleState Q A) (q : Q) (a : A) (k : Nat),
    q ∈ (progRun (effective s.patches H) p).2.map Prod.fst →
    findPatch s.patches q = some (a,k) →
    Aux.patchedRead o q k ∈ auxOf ((embed (external P o p st ss)).runFrom H s).journal := by
  induction p with
  | done r => intro st ss s q a k h; simp [progRun] at h
  | ask b next ih =>
    intro st ss s q a k h hp
    simp only [progRun,List.map_cons,List.mem_cons] at h
    simp only [external,embed,runFrom_read_eq,auxOf_append]
    rcases h with eq | h
    · subst q
      simp [hitList,hp,auxOf]
    · have ht := ih (effective s.patches H b) (P.observeRead b (effective s.patches H b) st)
        (P.simObserveRead b (effective s.patches H b) ss) {s with reads := (b,o) :: s.reads} q a k h hp
      cases hb : findPatch s.patches b with
      | none => simpa only [hitList,hb,List.nil_append,auxOf] using ht
      | some v =>
        simp only [hitList,hb,List.singleton_append,auxOf,List.mem_cons]
        exact Or.inr ht

/-- Segment syntax transports the marker into the full journal. No privacy,
classification, acceptance, or newness premise is needed. -/
theorem segment_patch_marker
    (P : Provider Secrets AspisR1.RawCutProverCompiler.Public Witness Request
      AspisR1.OraclePortStoredExperimentC4.Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (D : Decoder) (H : Bytes → State)
    (J : List (Entry AspisR1.RawCutProverCompiler.Public Request
      AspisR1.OraclePortStoredExperimentC4.Input Bytes State Ctx ⊕ Aux Bytes State))
    (pos j : Nat) (pub : AspisR1.OraclePortStoredExperimentC4.Input) (ps : List (Bytes × State × Nat))
    (segment : VerifierSegmentAt P D H J pos j pub ps)
    (q : Bytes) (a : State) (k : Nat)
    (read : q ∈ (verifierLog D (effective ps H) pub).map Prod.fst)
    (patch : findPatch ps q = some (a,k)) :
    Aux.patchedRead (.verifier j) q k ∈ auxOf J := by
  obtain ⟨st,ss,reads,pre,post,hJ,_,_,_⟩ := segment
  have localhit := external_patch_marker P H (.verifier j) (verifyI D pub) st ss
    ⟨ps,reads⟩ q a k (by simpa only [verifyI,progRun_toHC] using read) patch
  rw [hJ,auxOf_append,auxOf_append]
  exact List.mem_append_left _ (List.mem_append_right _ localhit)

/-- The earlier hidden-prefix example really records the hidden initial
read (owner 1). This is an operational event, without claiming acceptance. -/
theorem hidden_prefix_marker (x y : AspisRR.Public) (root s : State) (H : Bytes → State) :
    let trace : PTrace Unit Unit Unit Bytes State Unit Unit :=
      .mark (.replyReturned 0 (some ()) true) (plift (.verifier 0) (prefixProgram x root))
    let J := (trace.runFrom H ⟨mergeTable x y root s,[]⟩).journal
    Aux.patchedRead (.verifier 0) (AspisRR.Fixed.semanticStartAddress x root) 1 ∈ auxOf J ∧
      ∀ pub : Unit, Entry.event (.replyReturned 1 (some pub) true) ∉ entries J := by
  obtain ⟨hx,hz,hq⟩ := merge_lookup x y root s
  dsimp only
  simp [prefixProgram,plift,lift,embed,PTrace.runFrom,runFrom_read_eq,
    effective,hx,hz,hq,hitList,auxOf,entries]

end AspisRR.BlitzB2aW3
#check AspisRR.BlitzB2aW3.external_patch_marker
#print axioms AspisRR.BlitzB2aW3.external_patch_marker
#check AspisRR.BlitzB2aW3.segment_patch_marker
#print axioms AspisRR.BlitzB2aW3.segment_patch_marker
#check AspisRR.BlitzB2aW3.hidden_prefix_marker
#print axioms AspisRR.BlitzB2aW3.hidden_prefix_marker
