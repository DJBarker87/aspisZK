import AspisRRKS66Propagation

/-! The child link between consecutive nodeC path inputs. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS68
open FS FS2 FS2.Duplex AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.BinRawByteCutRecovery
open AspisR1.OraclePortFrozenOrder AspisR1.OraclePortCompactDraft
open AspisR1.OraclePortSelectedDraft AspisR1.OraclePortBatchDraft
open AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisR1.OraclePortStoredDecisionDraftC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
attribute [local instance] Classical.propDecidable

 theorem node_child_link (H : Bytes → State) (slot : Fin 2) (sibling : Children)
    (child : Bytes) :
    AspisRR.RoundKS63.linked H
      [AspisRR.RoundKS23.node (fillChild slot sibling (H child)), child] := by
  simp only [AspisRR.RoundKS63.linked]
  refine ⟨⟨fillChild slot sibling (H child) 0,
    fillChild slot sibling (H child) 1, slot, rfl, ?_⟩, trivial⟩
  fin_cases slot <;> simp [fillChild]

theorem linked_snoc (H : Bytes → State) (xs : List Bytes) (child : Bytes)
    (h : xs ≠ []) (links : AspisRR.RoundKS63.linked H xs)
    (last : AspisRR.RoundKS63.linked H [xs.getLast h, child]) :
    AspisRR.RoundKS63.linked H (xs ++ [child]) := by
  induction xs with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil => simpa using last
    | cons b rest =>
      simp only [List.cons_append, AspisRR.RoundKS63.linked] at links ⊢
      refine ⟨links.1, ih (by simp) links.2 ?_⟩
      simpa using last

theorem path_chain_linked (H : Bytes → State) {slots : List (Fin 2)}
    (path : Path slots) (child : Bytes) :
    AspisRR.RoundKS63.linked H
      ((AspisRR.RoundKS23.trace path (H child) H).reverse ++ [child]) := by
  induction path generalizing child with
  | nil => simp [AspisRR.RoundKS23.trace, AspisRR.RoundKS63.linked]
  | @cons slot slots sibling tail ih =>
    let parent := AspisRR.RoundKS23.node (fillChild slot sibling (H child))
    let xs := (AspisRR.RoundKS23.trace tail (H parent) H).reverse ++ [parent]
    have nonempty : xs ≠ [] := by simp [xs]
    have hlinks : AspisRR.RoundKS63.linked H xs := ih parent
    have hlast : AspisRR.RoundKS63.linked H [xs.getLast nonempty, child] := by
      simpa [xs] using node_child_link H slot sibling child
    have res := linked_snoc H xs child nonempty hlinks hlast
    simpa [AspisRR.RoundKS23.trace, parent, xs, List.append_assoc] using res

theorem accepted_path_chain (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          AspisRR.RoundKS23.fold path (H (leaf p kind pos)) H = committedRoot p kind ∧
          ∀ frame : Bytes,
            (∀ a ∈ ((AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H).reverse ++
              [leaf p kind pos]).take 1,
              Read (cut (eval H (HitMass.original D (decision separatedNode) P)).1 frame) a) →
            hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
              (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
            ∀ a ∈ (leaf p kind pos :: AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H),
              Read (cut (eval H (HitMass.original D (decision separatedNode) P)).1 frame) a := by
  obtain ⟨p,q,hp,hq,paths⟩ := AspisRR.RoundKS66.terminal_chain_in_cut_or_collision D P H iv Q ha budget
  refine ⟨p,q,hp,hq,?_⟩
  intro kind hk pos hpos
  obtain ⟨path,root,propagate⟩ := paths kind hk pos hpos
  refine ⟨path,root,?_⟩
  intro frame first
  let chain := (AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H).reverse ++ [leaf p kind pos]
  have members : ∀ a, a ∈ chain ↔ a ∈ (leaf p kind pos :: AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H) := by
    intro a
    simp [chain, or_comm]
  rcases propagate frame chain (path_chain_linked H path (leaf p kind pos))
      (fun a h => (members a).mp h) first with collision | reads
  · exact Or.inl collision
  · exact Or.inr (fun a h => reads a ((members a).mpr h))

#print axioms accepted_path_chain
#print axioms path_chain_linked
#print axioms node_child_link
#print axioms linked_snoc
end AspisRR.RoundKS68
end
