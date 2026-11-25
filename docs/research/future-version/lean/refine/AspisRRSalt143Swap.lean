import AspisRRSalt143Ordered
import AspisRRSalt137Tree
import AspisRRSalt130Separation

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt143
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt46

theorem squeeze_ne_leaf (st : State) (l : Leaf) : bytes st ++ [1] ≠ l.address := by
  intro h
  exact leaf_rejects_challenge l ⟨st, h.symm⟩

/-- Domain separation also excludes every actual salt-derivation frame. -/
theorem squeeze_ne_derivation (st : State) (P : PubData) (m : Nat)
    (s : CallSeeds) (k : Nat) (f : Fin 3) (i : Fin 262144) :
    bytes st ++ [1] ≠ addrR P m s k f i := by
  intro h
  have hl := congrArg List.length h
  simp [addrR, Round121.saltFrame, AspisRR.Round123.salt_domain,
    Round84.privateTag, Round121.le32, bytes_length] at hl

/-- Every answer and its order are unchanged, for an arbitrary adaptive
squeeze plan. The plan need not have a fixed number of reads. -/
theorem receivedTranscript_swap (H : Bytes → State) (a b : Leaf)
    (plan : Program State State Unit) :
    eval (H ∘ Equiv.swap a.address b.address) (receivedTranscript plan) =
      eval H (receivedTranscript plan) := by
  induction plan with
  | done u => rfl
  | ask st next ih =>
      have hs : (H ∘ Equiv.swap a.address b.address) (bytes st ++ [1]) =
          H (bytes st ++ [1]) := by
        simp [Equiv.swap_apply_def, squeeze_ne_leaf st a,
          squeeze_ne_leaf st b]
      simp only [receivedTranscript, eval, hs, eval_bind, ih]

/-- The input actually collected after two trees, with no salt answer or
internal-address log passed to acceptance. -/
def treeInput {Private : Type} (p : Private)
    (transcript : Private → State → State → Program State State Unit)
    (leaf0 : Nat → Leaf) (leaf1 : State → Nat → Leaf) (height : Nat) :
    Program Bytes State (Private × List State) :=
  bind (program nodeC (fun i => (leaf0 i).address) height 0) fun r0 =>
  bind (program nodeC (fun i => (leaf1 r0 i).address) height 0) fun r1 =>
  bind (receivedTranscript (transcript p r0 r1)) fun cs => .done (p, cs)

/-- Round 137's actual bounded leaf correspondence implies equality of both
components of acceptance input. Internal-node separation is discharged from
the address grammar. The private component is the same supplied non-salt datum,
and is never used as an oracle address by this program. -/
theorem acceptance_input_swap {Private : Type} (p : Private)
    (transcript : Private → State → State → Program State State Unit)
    (H : Bytes → State) (a b : Leaf)
    (leaf0 leaf0' : Nat → Leaf) (leaf1 leaf1' : State → Nat → Leaf)
    (height : Nat)
    (h0 : ∀ i < 2^height,
      (leaf0' i).address = Equiv.swap a.address b.address (leaf0 i).address)
    (h1 : ∀ root i, i < 2^height →
      (leaf1' root i).address = Equiv.swap a.address b.address (leaf1 root i).address) :
    (eval (H ∘ Equiv.swap a.address b.address) (treeInput p transcript leaf0' leaf1' height)).2 =
      (eval H (treeInput p transcript leaf0 leaf1 height)).2 := by
  have e0 := congrArg Prod.snd (RoundSalt137.tree_read_swap_bounded H a.address b.address
    leaf0 leaf0' (RoundSalt128.leaf_nodes_unaffected H a b leaf0) height 0
      (by simpa only [zero_add, one_mul] using h0))
  have e1 (r : State) := congrArg Prod.snd (RoundSalt137.tree_read_swap_bounded H
    a.address b.address (leaf1 r) (leaf1' r)
      (RoundSalt128.leaf_nodes_unaffected H a b (leaf1 r)) height 0
        (by simpa only [zero_add, one_mul] using h1 r))
  simp only [treeInput, eval_bind, eval, e0, e1, receivedTranscript_swap]

/-- Acceptance is transported for every check of that collected input. -/
theorem acceptance_verdict_swap {Private : Type} (p : Private)
    (transcript : Private → State → State → Program State State Unit)
    (accept : Private → List State → Option Bool)
    (H : Bytes → State) (a b : Leaf)
    (leaf0 leaf0' : Nat → Leaf) (leaf1 leaf1' : State → Nat → Leaf)
    (height : Nat)
    (h0 : ∀ i < 2^height,
      (leaf0' i).address = Equiv.swap a.address b.address (leaf0 i).address)
    (h1 : ∀ root i, i < 2^height →
      (leaf1' root i).address = Equiv.swap a.address b.address (leaf1 root i).address) :
    let x := (eval (H ∘ Equiv.swap a.address b.address) (treeInput p transcript leaf0' leaf1' height)).2
    let y := (eval H (treeInput p transcript leaf0 leaf1 height)).2
    accept x.1 x.2 = accept y.1 y.2 := by
  dsimp only
  rw [acceptance_input_swap p transcript H a b leaf0 leaf0' leaf1 leaf1' height h0 h1]

#print axioms squeeze_ne_leaf
#print axioms squeeze_ne_derivation
#print axioms receivedTranscript_swap
#print axioms acceptance_input_swap
#print axioms acceptance_verdict_swap
end AspisRR.RoundSalt143
end
