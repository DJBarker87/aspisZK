import AspisRRSalt147Built

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt147
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt13 AspisRR.RoundSalt15 AspisRR.RoundSalt17 AspisRR.RoundSalt46
open AspisRR.RoundSalt143 AspisRR.RoundSalt144 AspisRR.RoundSalt145 AspisRR.RoundSalt146

private theorem installed_payload (f : Fin 3) (p : Nat → Bytes)
    (v : Fin 262144 → State) (H : Bytes → State) : (installedTrace f p v H).payload = p := rfl

attribute [local irreducible] installedTrace

/-- The selected materialised family really is the selected field of the
executed build. This is a characteristic equation, with no tree reduction. -/
theorem built_family {Private : Type} {n : Nat} (D : OrderedData Private)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (H : Bytes → State) :
    familyAt (builtAt D v m k H) f =
      installedTrace f (selectedPayload D v m k f H) (saltsAt v m k f) H := by
  by_cases hf0 : f = 0
  · subst f; simp only [familyAt, selectedPayload, builtAt, ite_true, installed_payload]
  · by_cases hf1 : f = 1
    · subst f; simp only [familyAt, selectedPayload, builtAt,
        show (1 : Fin 3) ≠ 0 from by decide, ite_false, ite_true, installed_payload]
    · have hf2 : f = 2 := Fin.ext (by omega)
      subst f; simp only [familyAt, selectedPayload, builtAt,
        show (2 : Fin 3) ≠ 0 from by decide, show (2 : Fin 3) ≠ 1 from by decide,
        ite_false, installed_payload]

def replaceFamily (b : Built) (f : Fin 3) (t : FamilyTrace) : Built :=
  if f = 0 then ⟨t,b.second,b.received,b.folded⟩
  else if f = 1 then ⟨b.first,t,b.received,b.folded⟩
  else ⟨b.first,b.second,b.received,t⟩

private theorem replay_root (f : Fin 3) (xs : List (Fin 262144)) (t u : FamilyTrace)
    (eq : familyReplay f xs t = familyReplay f xs u) : t.tree.2 = u.tree.2 :=
  congrArg Prod.fst eq

private theorem replace_received (b : Built) (f : Fin 3) (t : FamilyTrace) :
    (replaceFamily b f t).received = b.received := by
  unfold replaceFamily
  split <;> (try split) <;> rfl

private theorem replace_public (shown : ShowPlan) (m k : Nat) (b : Built)
    (f : Fin 3) (t : FamilyTrace) (verdict : Option Bool)
    (eq : familyReplay f (shown m k (rootsOf b) f) t =
      familyReplay f (shown m k (rootsOf b) f) (familyAt b f)) :
    attemptReplay shown m k ⟨verdict,some (replaceFamily b f t)⟩ =
      attemptReplay shown m k ⟨verdict,some b⟩ := by
  have root := replay_root f _ _ _ eq
  by_cases hf0 : f = 0
  · subst f
    simp only [familyAt, ite_true] at eq root
    simp only [attemptReplay, replaceFamily, ite_true, Option.map_some,
      show [b.first.tree.2,b.second.tree.2,b.folded.tree.2] ++ b.received = rootsOf b from rfl,
      root, eq]
  · by_cases hf1 : f = 1
    · subst f
      simp only [familyAt, show (1 : Fin 3) ≠ 0 from by decide, ite_false, ite_true] at eq root
      simp only [attemptReplay, replaceFamily, show (1 : Fin 3) ≠ 0 from by decide,
        ite_false, ite_true, Option.map_some,
        show [b.first.tree.2,b.second.tree.2,b.folded.tree.2] ++ b.received = rootsOf b from rfl,
        root, eq]
    · have hf2 : f = 2 := Fin.ext (by omega)
      subst f
      simp only [familyAt, show (2 : Fin 3) ≠ 0 from by decide,
        show (2 : Fin 3) ≠ 1 from by decide, ite_false] at eq root
      simp only [attemptReplay, replaceFamily, show (2 : Fin 3) ≠ 0 from by decide,
        show (2 : Fin 3) ≠ 1 from by decide, ite_false, Option.map_some,
        show [b.first.tree.2,b.second.tree.2,b.folded.tree.2] ++ b.received = rootsOf b from rfl,
        root, eq]

/-- Actual attempt replay swap. Selection is recomputed from the actual roots
and squeezes; it is not held fixed as an additional premise. -/
theorem attempt_replay_swap {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3)
    (i : Fin 262144) (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (unshown : ∀ j ∈ shown m.val k.val (rootsOf (builtAt D v m k H)) f, j ≠ i) :
    attemptReplay shown m.val k.val
      (attemptAt D (Function.update v (coordinate m k f i) r) m k
        (H ∘ leafSwap D v m k f i r H)) =
      attemptReplay shown m.val k.val (attemptAt D v m k H) := by
  let b := builtAt D v m k H
  let t := installedTrace f (selectedPayload D v m k f H)
    (Function.update (saltsAt v m k f) i r) (H ∘ leafSwap D v m k f i r H)
  have build : builtAt D (Function.update v (coordinate m k f i) r) m k
      (H ∘ leafSwap D v m k f i r H) = replaceFamily b f t :=
    built_swap D v m k f i r H old fresh
  have locNew : Function.Injective (Function.update (saltsAt v m k f) i r) := by
    rw [← salts_update_same]
    exact salts_injective _ fresh m k f
  have eq : familyReplay f (shown m.val k.val (rootsOf b) f) t =
      familyReplay f (shown m.val k.val (rootsOf b) f) (familyAt b f) := by
    rw [built_family]
    exact family_replay_swap f (selectedPayload D v m k f H) (saltsAt v m k f) i r
      _ unshown (salts_injective v old m k f) locNew H
  simp only [attemptAt, build, replace_received]
  cases he : D.early (D.privateInput m.val k.val) with
  | none => rfl
  | some early =>
      cases early with
      | false => rfl
      | true => exact replace_public shown m.val k.val b f t _ eq

#print axioms built_family
#print axioms attempt_replay_swap
end AspisRR.RoundSalt147
end
