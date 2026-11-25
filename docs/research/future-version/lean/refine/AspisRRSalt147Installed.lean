import AspisRRSalt146Reply
import AspisRRSalt144Worlds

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

abbrev Coord (n : Nat) := Fin (Fintype.card (DerivIndex n))
abbrev Values (n : Nat) := Coord n → State

def coordinate {n : Nat} (m : Fin n) (k : Fin 8) (f : Fin 3)
    (i : Fin 262144) : Coord n :=
  Fintype.equivFin (DerivIndex n) (m, ⟨3*k.val+f.val,by omega⟩, i)

theorem coordinate_injective {n : Nat} :
    Function.Injective (fun x : Fin n × (Fin 8 × (Fin 3 × Fin 262144)) =>
      coordinate x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  rintro ⟨m,k,f,i⟩ ⟨m',k',f',i'⟩ h
  have eq := (Fintype.equivFin (DerivIndex n)).injective h
  have hm := congrArg Prod.fst eq
  have hi := congrArg (fun x : DerivIndex n => x.2.2) eq
  have hj := congrArg (fun x : DerivIndex n => x.2.1.val) eq
  have hk : k = k' := Fin.ext (by dsimp only at hj; omega)
  have hf : f = f' := Fin.ext (by dsimp only at hj; omega)
  cases hm; cases hk; cases hf; cases hi
  rfl

def saltsAt {n : Nat} (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) :
    Fin 262144 → State := fun i => v (coordinate m k f i)

def installed {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (v : Values n) (H : Bytes → State) : Bytes → State :=
  complete (Round102.install (derivAddress (inventoryData D) s) v emptyTable) H

theorem coordinate_address {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144) :
    derivAddress (inventoryData D) s (coordinate m k f i) =
      addrR D.P m.val (tapeOf s m.val) k.val f i := by
  have hd : (3*k.val+f.val)/3 = k.val := by omega
  have hf : fin3 (3*k.val+f.val) = f := Fin.ext (by simp only [fin3]; omega)
  simp only [coordinate, derivAddress, Equiv.symm_apply_apply, derivAll, derivA,
    inventoryData, hd, hf]

private theorem node_ne_global {n : Nat} (R : R3Data) (s : Fin (8*n) → NZ)
    (i : Coord n) (l r : State) : nodeC l r ≠ derivAddress R s i := by
  intro h
  have e := congrArg List.head? h
  simp [nodeC, derivAddress, derivAll, derivA, addrR, Round121.saltFrame,
    AspisRR.Round123.salt_domain, Round84.privateTag] at e

/-- Global installed values supply every derivation read of the actual family.
All global derivation entries are disjoint from every tree input. -/
theorem global_family {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s) (v : Values n)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (pay : Nat → Bytes) (H : Bytes → State) :
    (eval (installed D s v H) (family D.P m.val (tapeOf s m.val) k.val f pay)).2 =
      installedTrace f pay (saltsAt v m k f) H := by
  let K := installed D s v H
  have hk (i : Fin 262144) : K (addrR D.P m.val (tapeOf s m.val) k.val f i) =
      saltsAt v m k f i := by
    rw [← coordinate_address D s m k f i]
    exact complete_cached _ H _ _ (Round102.install_at _
      (RoundSalt131.derivation_inputs_distinct (inventoryData D) s distinct) v emptyTable _)
  have vals : (famInputs D.P m.val (tapeOf s m.val) k.val f).map K =
      List.ofFn (saltsAt v m k f) := by
    simp only [famInputs, List.map_ofFn, Function.comp_def, hk]
  have lookup : (fun i => (List.ofFn (saltsAt v m k f))[i]?.getD 0) =
      familySalt (saltsAt v m k f) := by
    funext i
    by_cases hi : i < 262144
    · simp only [familySalt, List.getElem?_ofFn, dite_eq_left hi, Option.getD_some]
    · simp only [familySalt, List.getElem?_ofFn, dite_eq_right hi, Option.getD_none]
  have tree := tree_eval_congr H K (familyLeaf f pay (saltsAt v m k f))
    (fun i => by
      simp only [K, installed, complete, Round102.install_outside _ _ _ _
        (fun j => Ne.symm (RoundSalt128.leaf_ne_derivAddress _ _ j _)),
        emptyTable, Option.getD_none])
    (fun l r => by
      simp only [K, installed, complete, Round102.install_outside _ _ _ _
        (fun j => Ne.symm (node_ne_global _ _ j l r)), emptyTable, Option.getD_none]) 18 0
  rw [family_leaf_address] at tree
  change (eval K _).2 = _
  simp only [family, eval_bind, readList_eval, vals, lookup, retainTree,
    Round87.capture_eval, eval, tree, installedTrace]

#print axioms coordinate_injective
#print axioms coordinate_address
#print axioms global_family
end AspisRR.RoundSalt147
end
