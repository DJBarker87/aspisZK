import AspisRRSalt148Worlds

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt149
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt13 AspisRR.RoundSalt15 AspisRR.RoundSalt17 AspisRR.RoundSalt46
open AspisRR.RoundSalt143 AspisRR.RoundSalt144 AspisRR.RoundSalt145 AspisRR.RoundSalt146
open AspisRR.RoundSalt147 AspisRR.RoundSalt148
attribute [local instance] Classical.propDecidable

/-- The accepted-only opening exclusion, as an event rather than a premise. -/
def openingSafe {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (s : Fin (8*n) → NZ) (v : Values n)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144) (H : Bytes → State) : Prop :=
  (eval (RoundSalt147.installed D s v H) (enrichedCall D m.val (tapeOf s m.val))).2.exit =
    .accepted k.val →
    ∀ j ∈ shown m.val k.val (rootsOf (builtAt D v m k H)) f, j ≠ i

private theorem trace_payload (f : Fin 3) (p : Nat → Bytes)
    (v : Fin 262144 → State) (H : Bytes → State) :
    (installedTrace f p v H).payload = p := rfl
attribute [local irreducible] installedTrace

/-- The adaptive selector itself is invariant under the actual coupled swap. -/
theorem selected_payload_swap {Private : Type} {n : Nat} (D : OrderedData Private)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r)) :
    selectedPayload D (Function.update v (coordinate m k f i) r) m k f
      (H ∘ leafSwap D v m k f i r H) = selectedPayload D v m k f H := by
  unfold selectedPayload
  rw [built_swap D v m k f i r H old fresh]
  by_cases h0 : f = 0
  · subst f
    simp only [ite_true, familyAt, trace_payload, selectedPayload]
  · by_cases h1 : f = 1
    · subst f
      simp only [show (1 : Fin 3) ≠ 0 from by decide, ite_false, ite_true, familyAt,
        trace_payload, selectedPayload]
    · simp only [h0, h1, ite_false, familyAt, trace_payload, selectedPayload]

private theorem replace_roots (b : Built) (f : Fin 3) (t : FamilyTrace)
    (root : t.tree.2 = (familyAt b f).tree.2) :
    rootsOf (replaceFamily b f t) = rootsOf b := by
  by_cases h0 : f = 0
  · subst f
    simpa only [familyAt, replaceFamily, rootsOf, ite_true] using
      congrArg (fun x => [x,b.second.tree.2,b.folded.tree.2] ++ b.received) root
  · by_cases h1 : f = 1
    · subst f
      simpa only [familyAt, replaceFamily, rootsOf,
        show (1 : Fin 3) ≠ 0 from by decide, ite_false, ite_true] using
        congrArg (fun x => [b.first.tree.2,x,b.folded.tree.2] ++ b.received) root
    · simpa only [familyAt, replaceFamily, rootsOf, h0, h1, ite_false] using
        congrArg (fun x => [b.first.tree.2,b.second.tree.2,x] ++ b.received) root

private theorem replay_root (f : Fin 3) (xs : List (Fin 262144)) (t u : FamilyTrace)
    (eq : familyReplay f xs t = familyReplay f xs u) : t.tree.2 = u.tree.2 :=
  congrArg Prod.fst eq

private theorem selected_trace_root (f : Fin 3) (pay : Nat → Bytes)
    (v : Fin 262144 → State) (i : Fin 262144) (r : State) (H : Bytes → State)
    (old : Function.Injective v) (fresh : Function.Injective (Function.update v i r)) :
    (installedTrace f pay (Function.update v i r)
      (H ∘ Equiv.swap (familyLeaf f pay v i.val).address
        (familyLeaf f pay (Function.update v i r) i.val).address)).tree.2 =
      (installedTrace f pay v H).tree.2 := by
  exact replay_root f [] _ _ (family_replay_swap f pay v i r [] (by simp) old fresh H)

/-- All roots and received squeezes used to select openings are unchanged. -/
theorem roots_swap {Private : Type} {n : Nat} (D : OrderedData Private)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r)) :
    rootsOf (builtAt D (Function.update v (coordinate m k f i) r) m k
      (H ∘ leafSwap D v m k f i r H)) = rootsOf (builtAt D v m k H) := by
  have localNew : Function.Injective (Function.update (saltsAt v m k f) i r) := by
    rw [← salts_update_same]
    exact salts_injective _ fresh m k f
  have root := selected_trace_root f (selectedPayload D v m k f H) (saltsAt v m k f)
    i r H (salts_injective v old m k f) localNew
  have family := congrArg (fun t : FamilyTrace => t.tree.2) (built_family D v m k f H)
  exact (congrArg rootsOf (built_swap D v m k f i r H old fresh)).trans
    (replace_roots _ f _ (root.trans family.symm))

/-- The precise published-opening event is preserved; no rejected attempt is
required to hide a coordinate that it never publishes. -/
theorem opening_safe_swap {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r)) :
    openingSafe D shown s (Function.update v (coordinate m k f i) r) m k f i
      (H ∘ leafSwap D v m k f i r H) ↔ openingSafe D shown s v m k f i H := by
  unfold openingSafe
  rw [actual_call_exit_swap D s distinct v m k f i r H old fresh,
    roots_swap D v m k f i r H old fresh]

#print axioms selected_payload_swap
#print axioms roots_swap
#print axioms opening_safe_swap
end AspisRR.RoundSalt149
end
