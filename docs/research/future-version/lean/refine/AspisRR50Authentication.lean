import AspisRR50TreeCoverage
import BinCombinedMerkleCollision
import BinMerkle32Leaf

/-! Literal path authentication on the RR shared log. The generic path lemma
also binds every internal node input, not only the opened leaf. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round50
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
open AspisV8R19.CausalFirstHitUnionBound
attribute [local instance] Classical.propDecidable

/-- A word and its address really occur in the containing log. -/
def RecordedInputs (H : Bytes → State) (log : List (Bytes × State)) (inputs : List Bytes) : Prop :=
  ∀ a ∈ inputs, (a,H a) ∈ log

/-- Equal recorded outputs at unequal addresses are charged by the SAME
unrestricted-byte collision event used in kappa, not an uncharged ideal hash. -/
theorem recorded_equal_or_collision {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (a b : Bytes) (ha : (a,H a) ∈ v.1) (hb : (b,H b) ∈ v.1)
    (same : H a = H b) : a = b ∨ BinCombinedMerkleCollision.Coll iv Q v := by
  by_cases coll : BinCombinedMerkleCollision.Coll iv Q v
  · exact Or.inr coll
  left
  by_contra different
  exact AllAddressCollisionTrace.outputs_injective iv BinRawByteCollisionTargets.pred
    H v.1 Q consistent budget coll a b
    (List.mem_map.mpr ⟨(a,H a),ha,rfl⟩)
    (List.mem_map.mpr ⟨(b,H b),hb,rfl⟩) different same

/-- Below a common root every internal input and the starting digest agree,
unless the containing RR log has a charged collision. The slot list is exact. -/
theorem path_authentication {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    {slots : List (Fin 2)} (leftPath rightPath : Path slots)
    (left right : State)
    (leftRecorded : RecordedInputs H v.1 (inputTrace H leftPath left))
    (rightRecorded : RecordedInputs H v.1 (inputTrace H rightPath right))
    (sameRoot : foldPath H leftPath left = foldPath H rightPath right) :
    (left = right ∧ inputTrace H leftPath left = inputTrace H rightPath right) ∨
      BinCombinedMerkleCollision.Coll iv Q v := by
  by_cases coll : BinCombinedMerkleCollision.Coll iv Q v
  · exact Or.inr coll
  left
  induction slots generalizing left right with
  | nil =>
    cases leftPath
    cases rightPath
    exact ⟨sameRoot,rfl⟩
  | cons slot slots ih =>
    cases leftPath with
    | cons ls lt =>
      cases rightPath with
      | cons rs rt =>
        let a := nodeInput (fillChild slot ls left)
        let b := nodeInput (fillChild slot rs right)
        have tailLeft : RecordedInputs H v.1 (inputTrace H lt (H a)) := by
          intro q hq
          exact leftRecorded q (List.mem_cons_of_mem _ hq)
        have tailRight : RecordedInputs H v.1 (inputTrace H rt (H b)) := by
          intro q hq
          exact rightRecorded q (List.mem_cons_of_mem _ hq)
        obtain ⟨sameHash,sameTail⟩ := ih lt rt (H a) (H b) tailLeft tailRight sameRoot
        have sameInput : a = b := by
          rcases recorded_equal_or_collision iv Q H v consistent budget a b
            (leftRecorded a (List.mem_cons_self))
            (rightRecorded b (List.mem_cons_self)) sameHash with eq | hc
          · exact eq
          · exact False.elim (coll hc)
        have childEq := congrFun (nodeInput_injective sameInput) slot
        have start : left = right := by simpa [fillChild] using childEq
        exact ⟨start,by simpa only [inputTrace,a,b,sameInput] using congrArg (List.cons b) sameTail⟩

/-- Leaf bytes and EVERY path-node input bind simultaneously. No injectivity
of roots, salts or commitment instance identifiers is assumed. -/
theorem leaf_path_authentication {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    {slots : List (Fin 2)} (leftPath rightPath : Path slots) (a b : Bytes)
    (leftRecorded : RecordedInputs H v.1 (BinMerkle32Leaf.fullTrace H leftPath a))
    (rightRecorded : RecordedInputs H v.1 (BinMerkle32Leaf.fullTrace H rightPath b))
    (sameRoot : foldPath H leftPath (H a) = foldPath H rightPath (H b)) :
    (a = b ∧ inputTrace H leftPath (H a) = inputTrace H rightPath (H b)) ∨
      BinCombinedMerkleCollision.Coll iv Q v := by
  rcases path_authentication iv Q H v consistent budget leftPath rightPath (H a) (H b)
    (fun q hq => leftRecorded q (List.mem_cons_of_mem _ hq))
    (fun q hq => rightRecorded q (List.mem_cons_of_mem _ hq)) sameRoot with good | coll
  · rcases recorded_equal_or_collision iv Q H v consistent budget a b
      (leftRecorded a List.mem_cons_self) (rightRecorded b List.mem_cons_self) good.1 with eq | coll
    · exact Or.inl ⟨eq,good.2⟩
    · exact Or.inr coll
  · exact Or.inr coll

/-- A supported structured replay retains its independently recorded private
run and has exactly the corresponding replay log. -/
theorem supported_replay (runs : Public → History → Law SRun)
    (x : Public) (h : History) (call : JointCall SRun) (weight : ℚ)
    (supported : (call,weight) ∈ Round47.simulator runs x h) :
    call = Round47.replay x h call.privateRun := by
  obtain ⟨rw,_,eq⟩ := List.mem_map.mp supported
  have ec : Round47.replay x h rw.1 = call := congrArg Prod.fst eq
  have er : rw.1 = call.privateRun := congrArg (fun c : JointCall SRun => c.privateRun) ec
  rw [← er]
  exact ec.symm

/-- The replay shared log embeds into the ACTUAL RR VisitTrace log. This
transport is derived from the existing provider and joint-law rows. -/
theorem operational_shared_log (H : Bytes → State) (n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision) :
    let T := VisitTrace.experiment D d
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    ∀ v ∈ (VisitTrace.run H T).2.2.2,
      (Round49.sharedLog v.publicInput v.history v.call.privateRun).Sublist
        (eval H (VisitTrace.erase T)).1 := by
  intro T v member
  obtain ⟨weight,supported,_⟩ := VisitTrace.operational_visit_support H n sample
    (Round47.simulator runs) code law nc pc adv D d v member
  have same := supported_replay runs v.publicInput v.history v.call weight supported
  have logs : Round49.sharedLog v.publicInput v.history v.call.privateRun =
      v.history.log ++ v.call.log := by
    conv_rhs => rw [same]
    rfl
  rw [logs,← congrArg Prod.fst (VisitTrace.run_projection H T)]
  exact (VisitTrace.operational_visit_complete H n c sample code provider nc pc adv D d v member).2

/-- The common collision alternative is paid once by kappa for the actual
trace. Its budget counts all first reads, including honest-call work. -/
theorem collision_mass {O : Type} (iv : State) (Q : Nat) (T : VisitTrace.Trace SRun O)
    (budget : ∀ H : Bytes → State, firstReads emptyTable (eval H (VisitTrace.erase T)).1 ≤ Q) :
    lazyMean (VisitTrace.erase T) emptyTable
      (fun v => indicator (BinCombinedMerkleCollision.Coll iv Q v)) ≤
        BinCombinedMerkleCollision.kappa Q :=
  BinCombinedMerkleCollision.mass iv Q (VisitTrace.erase T) budget

#print axioms recorded_equal_or_collision
#print axioms path_authentication
#print axioms leaf_path_authentication
#print axioms supported_replay
#print axioms operational_shared_log
#print axioms collision_mass
end AspisRR.Round50
end
