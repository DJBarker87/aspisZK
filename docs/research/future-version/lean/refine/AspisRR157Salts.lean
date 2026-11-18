import AspisRR157Tree

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round157
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84
open Round89 (cellCount)
attribute [local instance] Classical.propDecidable

theorem salt_position (b c : Leaf) (i j : Nat) (hi : i < 16777216) (hj : j < 16777216)
    (eq : salt b i = salt c j) : i = j := by
  have h0 := congrArg Fin.val (congrFun eq (0 : Fin 32))
  have h1 := congrArg Fin.val (congrFun eq (1 : Fin 32))
  have h2 := congrArg Fin.val (congrFun eq (2 : Fin 32))
  simp only [salt,Fin.val_zero,Fin.val_one,Fin.reduceFinMk,ite_true,ite_false] at h0 h1 h2
  omega

theorem salt_call (a b i j : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (eq : salt (Round156.base a) i = salt (Round156.base b) j) : a = b := by
  have h := congrFun eq (3 : Fin 32)
  simp only [salt,Fin.reduceFinMk,ite_false,Round156.base] at h
  split_ifs at h <;> simp_all <;> omega

theorem address_salt (l m : Leaf) (eq : l.address = m.address) : l.salt = m.salt := by
  have suffix := congrArg (fun a : Bytes => a.reverse.take 32) eq
  have last (l : Leaf) : l.address.reverse.take 32 = (bytes l.salt).reverse := by
    change (([16,l.tag] ++ l.payload) ++ bytes l.salt).reverse.take 32 = _
    rw [List.reverse_append]
    simp [List.take_append,bytes_length]
  rw [last,last] at suffix
  have byteEq := congrArg List.reverse suffix
  simp only [List.reverse_reverse] at byteEq
  funext k
  have point := congrArg (fun xs : Bytes => xs[k.val]?) byteEq
  simpa [bytes,List.getElem?_ofFn,k.isLt] using point

#print axioms salt_position
#print axioms salt_call
#print axioms address_salt
end AspisRR.Round157
end
