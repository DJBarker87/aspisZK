# RR-SALT round 136

Proved that leaves of an actually visited installed swapped-world stage use its installed derivation answers, and proved conditional tree read-log and root transport. A1, the two-world probability bound, public replay, D0, A2, A3 and the composed RR end bound remain open. Out of scope: the real program; any bit figure.

Obligation note: these model lemmas advance RR obligation 15 toward obligation 13. They are not a source refinement or a composed security theorem.

`AspisRRSalt136Coordinate.lean:21`, `installed_swapped_stage_answers`, instantiates the actual-stage coordinate theorem for an oracle with installed derivation answers and a swapped background oracle. It identifies every bounded leaf salt with the corresponding installed value, including a changed entry. Its hypotheses are injective seeds, membership of the visit in that world's actual campaign, and membership of the stage in that visit. It does not construct a corresponding visit in the original world or prove equality of their histories.

`AspisRRSalt136Tree.lean:12`, `program_result`, identifies the evaluated tree result with its recursive value. `tree_read_swap` transports the complete tree read log by swapping addresses and preserves the root, assuming address correspondence for all leaf indices and separation of each internal node address from both swapped addresses. These are helper hypotheses, not a proof that actual paired stages satisfy them. In particular, the hypothesis over all natural indices needs a bounded version or a separate argument for indices outside the height-18 tree before applying it to actual stages.

Full theorem statements and proofs follow.

```lean
import AspisRRSalt132Stage
import AspisRRSalt126View

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt136
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt8
open AspisRR.RoundSalt11 AspisRR.RoundSalt13 AspisRR.RoundSalt15 AspisRR.RoundSalt17
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt65 AspisRR.RoundSalt70 AspisRR.RoundSalt74

/-- A leaf of an actually visited stage in the installed swapped world uses
    that world's installed derivation answer, including the replaced entry. -/
theorem installed_swapped_stage_answers {n : Nat} (D : R3Data)
    (seeds : Fin (8*n) → NZ) (distinct : Function.Injective seeds)
    (values : Fin (Fintype.card (DerivIndex n)) → State)
    (H : Bytes → State) (a b : Bytes) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder)
    (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D (tapeOf seeds) C dec
      (complete (Round102.install (derivAddress D seeds) values emptyTable) (H ∘ Equiv.swap a b)))
    (es : List SEvent)
    (mem : es ∈ RoundSalt82.visitStages D (tapeOf seeds)
      (complete (Round102.install (derivAddress D seeds) values emptyTable) (H ∘ Equiv.swap a b)) v) :
    ∃ (y : Yc) (mid root : State) (h24 : y.s < 24) (m : Fin n),
      es = completed nodeC (famT (stageFamily y)) (stageId v.history.replies.length y)
        (stageLeaf D (tapeOf seeds) v.history v.history.replies.length y mid
          (stageId v.history.replies.length y) root
          (complete (Round102.install (derivAddress D seeds) values emptyTable) (H ∘ Equiv.swap a b)))
        (complete (Round102.install (derivAddress D seeds) values emptyTable) (H ∘ Equiv.swap a b)) 18 ∧
      m.val = v.history.replies.length ∧ ∀ i : Fin 262144,
      (stageLeaf D (tapeOf seeds) v.history v.history.replies.length y mid
        (stageId v.history.replies.length y) root
        (complete (Round102.install (derivAddress D seeds) values emptyTable) (H ∘ Equiv.swap a b)) i.val).salt =
      values (Fintype.equivFin (DerivIndex n) (m, ⟨y.s,h24⟩, i)) := by
  obtain ⟨y,mid,root,h24,m,eq,hm,hs⟩ :=
    RoundSalt132.actual_stage_coordinates D seeds C dec _ v hv es mem
  refine ⟨y,mid,root,h24,m,eq,hm,?_⟩
  intro i
  rw [hs i]
  exact complete_cached _ _ _ _ (Round102.install_at _
    (RoundSalt131.derivation_inputs_distinct D seeds distinct) values emptyTable _)

#print axioms installed_swapped_stage_answers
end AspisRR.RoundSalt136
end

import AspisRRSalt128Tree

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt136
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt46

theorem program_result (H : Bytes → State) (leaf : Nat → Leaf) :
    ∀ n i, (eval H (program nodeC (fun j => (leaf j).address) n i)).2 =
      value nodeC leaf H n i := by
  intro n
  induction n with
  | zero => intro i; rfl
  | succ n ih => intro i; simp only [program, eval_bind, eval, value, ih]

/-- Tree-read transport from pointwise leaf correspondence and node
    separation. This is a helper, not the honest-stage coupling theorem. -/
theorem tree_read_swap (H : Bytes → State) (a b : Bytes)
    (leaf leaf' : Nat → Leaf)
    (leaf_addr : ∀ i, (leaf' i).address = Equiv.swap a b (leaf i).address)
    (node_unaffected : ∀ n i,
      nodeC (value nodeC leaf H n (2*i)) (value nodeC leaf H n (2*i+1)) ≠ a ∧
      nodeC (value nodeC leaf H n (2*i)) (value nodeC leaf H n (2*i+1)) ≠ b) :
    ∀ n i, eval (H ∘ Equiv.swap a b) (program nodeC (fun j => (leaf' j).address) n i) =
      ((eval H (program nodeC (fun j => (leaf j).address) n i)).1.map
        (fun p => (Equiv.swap a b p.1, p.2)),
       (eval H (program nodeC (fun j => (leaf j).address) n i)).2) := by
  intro n
  induction n with
  | zero =>
    intro i
    simp [program, eval, leaf_addr, Function.comp_def]
  | succ n ih =>
    intro i
    simp only [program, eval_bind, ih, eval, List.map_append, List.map_cons, List.map_nil,
      Function.comp_apply]
    rw [program_result H leaf n (2*i), program_result H leaf n (2*i+1)]
    have h := node_unaffected n i
    simp [Equiv.swap_apply_def, h.1, h.2]

#print axioms program_result
#print axioms tree_read_swap
end AspisRR.RoundSalt136
end

```

The requested A1 statement has not been formalized or submitted in Lean, so there are no Lean residual goals to quote. The missing step is an actual pairing of the two stages and their histories, including the unchanged leaves and replacement leaf, followed by transport of the full honest-stage output and log under the named structural premises and both worlds' collision exclusions. The existing coordinate lemma alone does not establish this. The two-world lazy-oracle law and doubled collision bound, public-replay factorisation, D0, A2, A3 and X4 have not been proved; the round 135 numerical figures remain proposed, not proved. The pinned prover's satisfaction of the eventual structural premises remains an open instance obligation. Earlier item status is unchanged.

The receipts record the two successful focused compiles and axioms audits. Landing check exits 0.

Status: target not yet established.
