import AspisRR339Leaf
import AspisRR196_193Param
import AspisRR196_195Congr

/-! Round 339 (L1), part 2: the log strictly before the sampler of call `m` as a
pure function of the oracle, its decomposition against the actual block list
`blocksAt`, and its dependence on the tape and the oracle. Generic definition;
the congruence is for `sampleN` and the actual call code at any node grammar. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round339
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round318 AspisRR.Round320
open AspisRR.Round324 AspisRR.Round331 AspisRR.Round50
attribute [local instance] Classical.propDecidable

section CongrN
variable (node : NodeAddress) (σ σ' : Leaf → Nat → State) (b : Leaf) (hσ : ∀ i, σ b i = σ' b i)
include hσ

theorem value_congrN (K : Bytes → State) :
    ∀ n i, indexedValue node σ b K n i = indexedValue node σ' b K n i := by
  intro n
  induction n with
  | zero => intro i; simp only [indexedValue, Round196.address_congr σ σ' b hσ]
  | succ n ih => intro i; simp only [indexedValue, ih]

theorem build_congrN (K : Bytes → State) (root : State) :
    ∀ n i off, indexedBuild node σ b K root n i off = indexedBuild node σ' b K root n i off := by
  intro n
  induction n with
  | zero =>
    intro i off
    simp only [indexedBuild, Round196.leaf_congr σ σ' b hσ, value_congrN node σ σ' b hσ]
  | succ n ih => intro i off; simp only [indexedBuild, ih, value_congrN node σ σ' b hσ]

theorem events_congrN (K : Bytes → State) (root : State) :
    ∀ n i off, indexedEvents node σ b K root n i off = indexedEvents node σ' b K root n i off := by
  intro n
  induction n with
  | zero =>
    intro i off
    simp only [indexedEvents, Round196.leaf_congr σ σ' b hσ, value_congrN node σ σ' b hσ]
  | succ n ih =>
    intro i off
    simp only [indexedEvents, ih, build_congrN node σ σ' b hσ, value_congrN node σ σ' b hσ]

theorem run_congrN (K : Bytes → State) (n : Nat) :
    indexedRun node σ b K n = indexedRun node σ' b K n := by
  simp only [indexedRun, events_congrN node σ σ' b hσ, value_congrN node σ σ' b hσ,
    build_congrN node σ σ' b hσ]

theorem program_congrN :
    ∀ n i, indexedProgram node σ b n i = indexedProgram node σ' b n i := by
  intro n
  induction n with
  | zero => intro i; simp only [indexedProgram, Round196.address_congr σ σ' b hσ]
  | succ n ih => intro i; simp only [indexedProgram, ih]

theorem finish_congrN (n : Nat) (x : Public) (h : History) (tr chain : List (Bytes × State))
    (s v u w : State) :
    jointFinish node σ b n x h tr chain s v u w = jointFinish node σ' b n x h tr chain s v u w := by
  simp only [jointFinish, run_congrN node σ σ' b hσ, Round196.leaf_congr σ σ' b hσ,
    value_congrN node σ σ' b hσ]

theorem jointProgram_congrN (n : Nat) (x : Public) (h : History) :
    jointProgram node σ b n x h = jointProgram node σ' b n x h := by
  simp only [jointProgram, program_congrN node σ σ' b hσ, Round196.address_congr σ σ' b hσ,
    finish_congrN node σ σ' b hσ]

theorem published_congrN (n : Nat) (seed : Fin 1) (x : Public) (h : History) :
    publishedCodeAt node σ b n seed x h = publishedCodeAt node σ' b n seed x h := by
  simp only [publishedCodeAt, codeAt, jointCode, jointProgram_congrN node σ σ' b hσ,
    Round163Core.publish, Round163Core.rootOf]
end CongrN

/-- The actual call code at a history with `a` earlier replies depends on the tape
only through coordinate `a`, for every node grammar. -/
theorem callCodeN_congr_node (node : NodeAddress) (tape tape' : Nat → State) (hx : History)
    (h : tape hx.replies.length = tape' hx.replies.length) (seed : Fin 1) (x : Public) :
    callCodeN node tape seed x hx = callCodeN node tape' seed x hx := by
  unfold callCodeN publishedCode
  exact published_congrN node _ _ _ (Round196.salts_congr tape tape' _ h hx) 18 seed x hx

/-- The log strictly before the sampler of call `m`: every origin, no suffix. -/
def preLog {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (m : Nat) : {n k : Nat} → CampNK n k → Nat → History → List (Bytes × State)
  | _, _, .stop, _, _ => []
  | _, _, .ask a f, j, h => (a,H a) ::
      preLog sample code nc pc D d H m (f (H a)) j
        ⟨put h.table a (H a),h.log ++ [(a,H a)],h.replies⟩
  | _, _, .call f, j, h =>
      if j = m then [] else
      let P := eval H (sample j (nc j))
      let hx : History := ⟨P.1.foldl (fun tab av => put tab av.1 av.2) h.table,h.log ++ P.1,h.replies⟩
      let c := eval H (code (pc j) P.2 hx)
      let h' : History := ⟨c.1.foldl (fun tab av => put tab av.1 av.2) hx.table,hx.log ++ c.1,
        hx.replies ++ [c.2.reply]⟩
      P.1 ++ c.1 ++ preLog sample code nc pc D d H m (f c.2.reply) (j+1) h'
  | _, _, .submit P f, j, h =>
      let L := (eval H P).1
      let inp := (eval H P).2
      let h1 : History := ⟨L.foldl (fun tab av => put tab av.1 av.2) h.table,h.log ++ L,h.replies⟩
      let v := eval H (AspisR33.HitMass.verifier D d inp)
      let h2 : History := ⟨v.1.foldl (fun tab av => put tab av.1 av.2) h1.table,
        h1.log ++ v.1,h1.replies⟩
      L ++ v.1 ++ preLog sample code nc pc D d H m (f v.2) j h2

/-- What the call block of call `m` records about its invocation. -/
def CallData {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (H : Bytes → State) (m : Nat) (v : Invocation SRun) : Prop :=
  ∃ h1 : History, h1.replies.length = m ∧
    v.history = ⟨(eval H (sample m (nc m))).1.foldl (fun tab av => put tab av.1 av.2) h1.table,
      h1.log ++ (eval H (sample m (nc m))).1, h1.replies⟩ ∧
    v.publicInput = (eval H (sample m (nc m))).2 ∧
    v.call = (eval H (code (pc m) (eval H (sample m (nc m))).2 v.history)).2

theorem pre_decomp {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (m : Nat) {n k : Nat} (C : CampNK n k) :
    ∀ (j : Nat) (h : History), h.replies.length = j → j ≤ m →
    ∀ (before after : List KBlk) (S CL : List (Bytes × State)) (v : Invocation SRun),
      blocksAt sample code nc pc D d H C j h = before ++ KBlk.call S CL v :: after →
      (before.flatMap KBlk.vis).length = m - j →
      preLog sample code nc pc D d H m C j h = before.flatMap KBlk.log ∧
        CallData sample code nc pc H m v := by
  induction C with
  | stop => intro j h hr hjm before after S CL v split; simp [blocksAt] at split
  | ask a f ih =>
    intro j h hr hjm before after S CL v split cnt
    cases before with
    | nil => simp [blocksAt] at split
    | cons b before =>
      simp only [blocksAt, List.cons_append, List.cons.injEq] at split
      obtain ⟨hb, rest⟩ := split
      subst hb
      simp only [List.flatMap_cons, KBlk.vis, List.nil_append] at cnt
      obtain ⟨e1, e2⟩ := ih (H a) j _ (by simpa using hr) hjm before after S CL v rest cnt
      refine ⟨?_, e2⟩
      simp only [preLog, List.flatMap_cons, KBlk.log, List.singleton_append, e1]
  | call f ih =>
    intro j h hr hjm before after S CL v split cnt
    cases before with
    | nil =>
      simp only [blocksAt, List.nil_append, List.cons.injEq, KBlk.call.injEq] at split
      obtain ⟨⟨_, _, hv⟩, _⟩ := split
      simp only [List.flatMap_nil, List.length_nil] at cnt
      have jm : j = m := by omega
      subst jm
      subst hv
      exact ⟨by simp [preLog], h, hr, rfl, rfl, rfl⟩
    | cons b before =>
      simp only [blocksAt, List.cons_append, List.cons.injEq] at split
      obtain ⟨hb, rest⟩ := split
      subst hb
      simp only [List.flatMap_cons, KBlk.vis, List.singleton_append, List.length_cons] at cnt
      have jm : j ≠ m := by omega
      obtain ⟨e1, e2⟩ := ih _ (j+1) _ (by simp [hr]) (by omega) before after S CL v rest (by omega)
      refine ⟨?_, e2⟩
      simp only [preLog, if_neg jm, List.flatMap_cons, KBlk.log, e1]
  | submit P f ih =>
    intro j h hr hjm before after S CL v split cnt
    cases before with
    | nil => simp [blocksAt] at split
    | cons b before =>
      simp only [blocksAt, List.cons_append, List.cons.injEq] at split
      obtain ⟨hb, rest⟩ := split
      subst hb
      simp only [List.flatMap_cons, KBlk.vis, List.nil_append] at cnt
      obtain ⟨e1, e2⟩ := ih _ j _ (by simpa using hr) hjm before after S CL v rest cnt
      refine ⟨?_, e2⟩
      simp only [preLog, List.flatMap_cons, KBlk.log, e1]

#print axioms callCodeN_congr_node
#print axioms pre_decomp
end AspisRR.Round339
end
