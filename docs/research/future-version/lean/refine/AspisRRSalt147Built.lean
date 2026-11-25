import AspisRRSalt147Separation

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

def familyAt (b : Built) (f : Fin 3) : FamilyTrace :=
  if f = 0 then b.first else if f = 1 then b.second else b.folded

def rootsOf (b : Built) : List State :=
  [b.first.tree.2,b.second.tree.2,b.folded.tree.2] ++ b.received

/-- Actual selected payload, before changing the installed salt. -/
def selectedPayload {Private : Type} {n : Nat} (D : OrderedData Private)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (H : Bytes → State) : Nat → Bytes :=
  (familyAt (builtAt D v m k H) f).payload

def leafSwap {Private : Type} {n : Nat} (D : OrderedData Private)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) : Bytes ≃ Bytes :=
  Equiv.swap (familyLeaf f (selectedPayload D v m k f H) (saltsAt v m k f) i.val).address
    (familyLeaf f (selectedPayload D v m k f H)
      (Function.update (saltsAt v m k f) i r) i.val).address

private theorem replay_root (f : Fin 3) (xs : List (Fin 262144)) (t u : FamilyTrace)
    (eq : familyReplay f xs t = familyReplay f xs u) : t.tree.2 = u.tree.2 :=
  congrArg Prod.fst eq

private theorem installed_payload (f : Fin 3) (p : Nat → Bytes)
    (v : Fin 262144 → State) (H : Bytes → State) : (installedTrace f p v H).payload = p := rfl

attribute [local irreducible] installedTrace

/-- The selected stage root is unchanged under A1. -/
private theorem selected_root (f : Fin 3) (pay : Nat → Bytes) (v : Fin 262144 → State)
    (i : Fin 262144) (r : State) (H : Bytes → State)
    (old : Function.Injective v) (fresh : Function.Injective (Function.update v i r)) :
    (installedTrace f pay (Function.update v i r)
      (H ∘ Equiv.swap (familyLeaf f pay v i.val).address
        (familyLeaf f pay (Function.update v i r) i.val).address)).tree.2 =
      (installedTrace f pay v H).tree.2 := by
  have h := family_replay_swap f pay v i r [] (by simp) old fresh H
  exact replay_root f [] _ _ h

/-- The other two trees and all received squeezes are the actual old values.
The changed stage is still an actual evaluation, not an assumed context. -/
theorem built_swap {Private : Type} {n : Nat} (D : OrderedData Private)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r)) :
    let b := builtAt D v m k H
    let e := leafSwap D v m k f i r H
    let changed := installedTrace f (selectedPayload D v m k f H)
      (Function.update (saltsAt v m k f) i r) (H ∘ e)
    builtAt D (Function.update v (coordinate m k f i) r) m k (H ∘ e) =
      if f = 0 then ⟨changed,b.second,b.received,b.folded⟩
      else if f = 1 then ⟨b.first,changed,b.received,b.folded⟩
      else ⟨b.first,b.second,b.received,changed⟩ := by
  dsimp only
  let pay := selectedPayload D v m k f H
  let a := familyLeaf f pay (saltsAt v m k f) i.val
  let b := familyLeaf f pay (Function.update (saltsAt v m k f) i r) i.val
  have locOld := salts_injective v old m k f
  have locNew : Function.Injective (Function.update (saltsAt v m k f) i r) := by
    rw [← salts_update_same]
    exact salts_injective _ fresh m k f
  have root : (installedTrace f pay (Function.update (saltsAt v m k f) i r)
      (H ∘ leafSwap D v m k f i r H)).tree.2 =
      (installedTrace f pay (saltsAt v m k f) H).tree.2 :=
    selected_root f pay (saltsAt v m k f) i r H locOld locNew
  have other (g : Fin 3) (p : Nat → Bytes) (ne : g ≠ f) :
      installedTrace g p (saltsAt (Function.update v (coordinate m k f i) r) m k g)
        (H ∘ leafSwap D v m k f i r H) = installedTrace g p (saltsAt v m k g) H := by
    have hn : (m,k,g) ≠ (m,k,f) := fun eq => ne (congrArg (fun x => x.2.2) eq)
    rw [salts_update_other v m m k k f g i r hn]
    exact other_trace_fixed v m m k k f g i r old fresh hn p pay H
  have trans (p : Program State State Unit) :
      eval (H ∘ leafSwap D v m k f i r H) (receivedTranscript p) =
        eval H (receivedTranscript p) := receivedTranscript_swap H a b p
  by_cases hf0 : f = 0
  · subst f
    have o1 := other 1 (D.pay m.val k.val (D.privateInput m.val k.val) 1
        [(builtAt D v m k H).first.tree.2]) (by decide)
    have o2 := other 2 (D.pay m.val k.val (D.privateInput m.val k.val) 2
        ([(builtAt D v m k H).first.tree.2,(builtAt D v m k H).second.tree.2] ++
          (builtAt D v m k H).received)) (by decide)
    simp only [pay, builtAt, salts_update_same, selectedPayload, familyAt,
      ite_true, installed_payload] at root o1 o2 ⊢
    simp only [root, o1, trans, o2]
  · by_cases hf1 : f = 1
    · subst f
      have o0 := other 0 (D.pay m.val k.val (D.privateInput m.val k.val) 0 []) (by decide)
      have o2 := other 2 (D.pay m.val k.val (D.privateInput m.val k.val) 2
          ([(builtAt D v m k H).first.tree.2,(builtAt D v m k H).second.tree.2] ++
            (builtAt D v m k H).received)) (by decide)
      simp only [pay, builtAt, salts_update_same, selectedPayload, familyAt,
        show (1 : Fin 3) ≠ 0 from by decide, ite_false, ite_true,
        installed_payload] at root o0 o2 ⊢
      simp only [o0, root, trans, o2]
    · have hf2 : f = 2 := Fin.ext (by omega)
      subst f
      have o0 := other 0 (D.pay m.val k.val (D.privateInput m.val k.val) 0 []) (by decide)
      have o1 := other 1 (D.pay m.val k.val (D.privateInput m.val k.val) 1
          [(builtAt D v m k H).first.tree.2]) (by decide)
      simp only [pay, builtAt, salts_update_same, selectedPayload, familyAt,
        show (2 : Fin 3) ≠ 0 from by decide, show (2 : Fin 3) ≠ 1 from by decide,
        ite_false, installed_payload] at root o0 o1 ⊢
      simp only [o0, o1, trans]

#print axioms built_swap
end AspisRR.RoundSalt147
end
