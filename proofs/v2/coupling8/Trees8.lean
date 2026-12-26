import Lists8
noncomputable section
namespace V2.Coupling.R3.Builder
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.IOP Sound.RO
open Sound.RO.Exchange.Strict.Run
open ProverRefine2 ProverRefine4 Prover8.Encoding aspis_core.field
open aspis_statement.pool_v1.f5w24_types ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 200000

def pad (n : ℕ) := List.replicate n 0#u8

theorem write (a b c : ℕ) (xs ys : List U8) (hx : xs.length = a) (hc : a ≤ b) :
    (xs ++ pad c).take a ++ ys ++ (xs ++ pad c).drop b =
      xs ++ ys ++ pad (c - (b-a)) := by
  subst a
  rw [List.take_left,List.drop_append,List.drop_eq_nil_of_le hc,List.nil_append,pad,pad,
    List.drop_replicate]

theorem dl (x : Row) : (digestList x).length = 40 := by
  obtain ⟨_,_,h⟩ := digest_exact x
  rw [← h]
  exact Array.property _

def tree (n : U64) (d : Payment.Digest) (f : ℕ → Payment.Digest) : IncrementalMerkleTree24 :=
  ⟨n,row d,front f⟩

attribute [local irreducible] digestList row
variable (idx : U64) (d : Payment.Digest) (f : ℕ → Payment.Digest)
local notation "T" => (tree idx d f)
private theorem suffix (n i : ℕ) (hi : i+n = 20)
    (xs : List U8) (hx : xs.length = 48+40*i) :
    bytes (treeLoop T n i (xs ++ pad (40*n))) =
      bytes xs ++ (List.ofFn fun j : Fin n => encodeWords (f (i+j.val))).flatten := by
  induction n generalizing i xs with
  | zero => simp [treeLoop,pad]
  | succ n ih =>
    have lt : i < (T).frontier.val.length := by rw [Array.property]; exact (show i < 20 by omega)
    have eq : (T).frontier.val[i]'lt = row (f i) := by simp only [tree,front,valArr,List.getElem_ofFn]
    rw [treeLoop,dite_eq_left lt,eq,write _ _ _ _ _ hx (by omega),
      show 40*n.succ - (88+40*i-(48+40*i)) = 40*n by omega,ih _ (by omega) _
      (by rw [List.length_append,hx,dl]; omega),bytes_append,digestBytes,List.ofFn_succ
      (f := fun j : Fin (n+1) => encodeWords (f (i+j.val))),List.flatten_cons,List.append_assoc]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
    congr 4
    funext j
    rw [show i+(j.val+1) = i+1+j.val by omega]

theorem flat :
    (List.ofFn fun j : Fin 20 => encodeWords (f j.val)).flatten =
    encodeWords (fun i : Fin (20*10) =>
      let j := (finProdFinEquiv (m := 20) (n := 10)).symm i
      f j.1.val j.2) := by
  unfold encodeWords
  conv_rhs => rw [List.ofFn_mul,List.flatten_flatten,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  simp only [finProdFinEquiv,Equiv.coe_fn_symm_mk]
  congr 3 <;> simp [Fin.divNat,Fin.modNat,Fin.ext_iff] <;> omega

theorem treeBytes : bytes (treeList T) = state idx.val d f := by
  let a := (core.num.U64.to_le_bytes idx).val
  have len : a.length = 8 := Array.property _
  have init : (List.replicate 848 0#u8).take 0 ++ a ++ (List.replicate 848 0#u8).drop 8 =
      a ++ pad 840 := by rw [List.take_zero,List.nil_append,List.drop_replicate]; rfl
  unfold treeList
  dsimp only [tree]
  rw [init,write _ _ _ _ _ len (by decide)]
  have h := suffix idx d f 20 0 rfl (a ++ digestList (row d)) (by rw [List.length_append,len,dl])
  simp only [Nat.zero_add,bytes_append,digestBytes,flat,a,u64_word_bytes] at h
  exact h

#print axioms suffix
#print axioms flat
#print axioms treeBytes
end V2.Coupling.R3.Builder
