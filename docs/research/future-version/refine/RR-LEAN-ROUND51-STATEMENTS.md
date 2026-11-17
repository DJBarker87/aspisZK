# Round 51 full source statements

All are model theorems, not Rust refinement or a security endpoint.
The surrounding namespace, opens and implicit variables are retained below.

## AspisRR51AcceptedPath.lean

```lean
import AspisRR51HistoricalPath
import AspisR33Run
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round51
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open AspisOneTx
open Round50

-- AspisRR51AcceptedPath.lean:21
theorem accepted_projection (D : LiteralByteProtocol.Decoder)
    (P : Program Bytes State Outcome) (H : Bytes → State) :
    AspisR33.Run.run40 D (forgeryProgram P) H =
      let r := eval H (AspisRR.experiment D AspisR33.dV_aspisR33 P)
      (r.1,(r.2.1.forgery,r.2.2))

-- AspisRR51AcceptedPath.lean:32
theorem accepted_paths (D : LiteralByteProtocol.Decoder)
    (P : Program Bytes State Outcome) (H : Bytes → State)
    (accepted : (eval H (AspisRR.experiment D AspisR33.dV_aspisR33 P)).2.2 = true) :
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144),
      parseSummed (eval H P).2.forgery.stored = some p ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          foldPath H path (H (leaf p kind pos)) = committedRoot p kind ∧
          RecordedInputs H (eval H (AspisRR.experiment D AspisR33.dV_aspisR33 P)).1
            (BinMerkle32Leaf.fullTrace H path (leaf p kind pos))
```

## AspisRR51AuthenticationInstance.lean

```lean
import AspisRR51OperationalPaths
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round51
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open Round50

-- AspisRR51AuthenticationInstance.lean:18
theorem operational_authentication (H : Bytes → State) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : HonestCodeWellFormed code)
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144),
      AspisOneTx.parseSummed (eval H (VisitTrace.erase G)).2.forgery.stored = some p ∧
      ∀ v ∈ (VisitTrace.run H T).2.2.2, ∀ t l,
        Round49.Saved v.call.privateRun t l →
        ∃ depth, ∃ hp : Path (BinMultiproof.slots depth l.position),
          foldPath H hp (H l.address) = l.root ∧
          RecordedInputs H (eval H (VisitTrace.erase T)).1
            (BinMerkle32Leaf.fullTrace H hp l.address) ∧
          ∀ kind, kind < 3 → ∀ pos, pos < 22 →
            ∃ ap : Path (BinMultiproof.slots 18 (index q kind pos)),
              foldPath H ap (H (leaf p kind pos)) = committedRoot p kind ∧
              RecordedInputs H (eval H (VisitTrace.erase T)).1
                (BinMerkle32Leaf.fullTrace H ap (leaf p kind pos)) ∧
              (depth = 18 → l.position = index q kind pos → l.root = committedRoot p kind →
                l.address = leaf p kind pos ∨
                  BinCombinedMerkleCollision.Coll iv Q (eval H (VisitTrace.erase T)))
```

## AspisRR51HistoricalPath.lean

```lean
import AspisRR50Authentication
import AspisHonestMerkleTree
import BinMultiproof
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round51
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 BinMerkle32Path
open Round50
open AspisRefine.HonestMerkleTree (appendPath fold_append)

-- AspisRR51HistoricalPath.lean:21
theorem position_slots (slots : List (Fin 2)) (i : Nat) :
    BinMultiproof.slots slots.length (position slots i) = slots

-- AspisRR51HistoricalPath.lean:35
theorem trace_append (H : Bytes → State) {ss ts : List (Fin 2)}
    (p : Path ss) (q : Path ts) (v : State) :
    inputTrace H (appendPath p q) v =
      inputTrace H p v ++ inputTrace H q (foldPath H p v)

-- AspisRR51HistoricalPath.lean:46
theorem node_address (a b : State) :
    nodeInput (![a,b] : Children) = Fixed.nodeAddress a b

-- AspisRR51HistoricalPath.lean:54
theorem build_path (H : Bytes → State) (x : Public) (h : History) (r : SRun)
    (consistent : ∀ q ∈ Round49.sharedLog x h r, q.2 = H q.1)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat}
    (b : TreeBuild n) (i j : Nat) (l : Leaf)
    (valid : b.valid x h r id t root i) (member : (j,l) ∈ b.leaves) :
    ∃ slots : List (Fin 2), slots.length = n ∧ l.position = position slots i ∧
      ∃ path : Path slots, foldPath H path (H l.address) = b.root ∧
        RecordedInputs H (Round49.sharedLog x h r)
          (BinMerkle32Leaf.fullTrace H path l.address)

-- AspisRR51HistoricalPath.lean:125
theorem historical_path (H : Bytes → State) (x : Public) (h : History) (r : SRun)
    (consistent : ∀ q ∈ Round49.sharedLog x h r, q.2 = H q.1)
    (good : WellFormedTree x h r) (t : Tree) (l : Leaf)
    (saved : Round49.Saved r t l) :
    ∃ n, ∃ path : Path (BinMultiproof.slots n l.position),
      foldPath H path (H l.address) = l.root ∧
      RecordedInputs H (Round49.sharedLog x h r)
        (BinMerkle32Leaf.fullTrace H path l.address)
```

## AspisRR51OperationalPaths.lean

```lean
import AspisRR51AcceptedPath
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round51
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
open AspisRR.Operational VisitTrace Round50
variable {Seed O R : Type}

-- AspisRR51OperationalPaths.lean:24
theorem wellformed_lift (H : Bytes → State) (origin : VisitTrace.Origin)
    (P : Program Bytes State O) (k : O → VisitTrace.Trace SRun R)
    (tail : WellFormedVisits H (k (eval H P).2)) :
    WellFormedVisits H (seq (lift origin P) k)

-- AspisRR51OperationalPaths.lean:32
theorem wellformed_seq (H : Bytes → State) (P : VisitTrace.Trace SRun O)
    (k : O → VisitTrace.Trace SRun R) (head : WellFormedVisits H P)
    (tail : WellFormedVisits H (k (eval H (VisitTrace.erase P)).2)) :
    WellFormedVisits H (seq P k)

-- AspisRR51OperationalPaths.lean:41
theorem wellformed_invoke (H : Bytes → State)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (honest : HonestCodeWellFormed code) (seed : Seed) (x : Public) (h : History)
    (agree : TableAgrees H h.table) (k : Reply → History → VisitTrace.Trace SRun O)
    (tail : ∀ reply hh, TableAgrees H hh.table → WellFormedVisits H (k reply hh)) :
    WellFormedVisits H (invoke (code seed) x h k)

-- AspisRR51OperationalPaths.lean:55
theorem wellformed_game (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (honest : HonestCodeWellFormed code)
    (nc pc : Nat → Seed) (adv : Adversary) (j : Nat)
    (xs hs : List Public) (q : Nat) (h : History) (agree : TableAgrees H h.table) :
    WellFormedVisits H (VisitTrace.game sample code nc pc adv j xs hs q h)

-- AspisRR51OperationalPaths.lean:84
theorem wellformed_member (H : Bytes → State) (T : VisitTrace.Trace SRun O)
    (good : WellFormedVisits H T) (v : Invocation SRun)
    (member : v ∈ (VisitTrace.run H T).2.2.2) :
    Round49.WellFormedCommit v.publicInput v.history v.call.privateRun ∧
      WellFormedTree v.publicInput v.history v.call.privateRun

-- AspisRR51OperationalPaths.lean:99
theorem operational_historical_paths (H : Bytes → State) (n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : HonestCodeWellFormed code)
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision) :
    let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    ∀ v ∈ (VisitTrace.run H T).2.2.2, ∀ t l,
      Round49.Saved v.call.privateRun t l →
      ∃ depth, ∃ path : Path (BinMultiproof.slots depth l.position),
        foldPath H path (H l.address) = l.root ∧
        RecordedInputs H (eval H (VisitTrace.erase T)).1
          (BinMerkle32Leaf.fullTrace H path l.address)
```
