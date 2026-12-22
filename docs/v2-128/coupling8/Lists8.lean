import Both8
import Context7
noncomputable section
namespace V2.Coupling.R3.Builder
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.IOP Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine4 Prover8.Encoding aspis_core.field
open aspis_statement.pool_v1.f5w24_types ZK3.Campaign.Seeded.Online
open Strict.Run
open ProverRefine2 (bytes)
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 100000

abbrev Row := Array M31 10#usize
def word (x : M) : U32 := UScalar.ofNatCore x.val (by
  have h := ZMod.val_lt x
  change x.val < 2^32
  exact h.trans (by decide))

def arr {T : Type} (n : Usize) (f : Fin n.val → T) : Array T n :=
  Array.from (List.ofFn f) List.length_ofFn
def row (x : Payment.Digest) : Row := arr 10#usize (fun j => word (x j))
def front (x : ℕ → Payment.Digest) := arr 20#usize (fun j => row (x j.val))
def addr32 (x : Payment.Address) : Block :=
  arr 32#usize (fun j => UScalar.ofNatCore (x j).val (x j).isLt)

theorem valArr {T : Type} (n : Usize) (f : Fin n.val → T) : (arr n f).val = List.ofFn f :=
  Array.from_val _ _

theorem address (x : Payment.Address) : bytes (addr32 x).val = addr x := by
  rw [addr32,valArr,ProverRefine2.bytes,List.map_ofFn]
  rfl

theorem scalar (x : M) : bytes (core.num.U32.to_le_bytes (word x)).val = le32 x.val :=
  word_bytes _

private theorem set4 (xs : List U8) (i : ℕ) (h : xs.length = 4*i)
    (n : ℕ) (b : Array U8 4#usize) :
    let z := xs ++ List.replicate (4*n+4) 0#u8
    (((z.set (4*i) (b.val[0]'(by rw [b.property]; decide))).set (4*i+1)
      (b.val[1]'(by rw [b.property]; decide))).set (4*i+2)
      (b.val[2]'(by rw [b.property]; decide))).set (4*i+3)
      (b.val[3]'(by rw [b.property]; decide)) = xs ++ b.val ++ List.replicate (4*n) 0#u8 := by
  have eq : b.val = [b.val[0]'(by rw [b.property]; decide),b.val[1]'(by rw [b.property]; decide),
    b.val[2]'(by rw [b.property]; decide),b.val[3]'(by rw [b.property]; decide)] := by
    apply List.ext_getElem
    · exact b.property
    intro j hj _
    rw [b.property] at hj
    change j < 4 at hj
    interval_cases j <;> rfl
  dsimp only
  conv_rhs => rw [eq,List.append_assoc]
  rw [← h]
  simp only [List.set_append_right _ _ le_rfl,List.set_append_right _ _ (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,Nat.sub_self]
  rfl

private theorem digestFrom (d : Payment.Digest) (n i : ℕ) (hi : i+n = 10)
    (xs : List U8) (hx : xs.length = 4*i) :
    bytes (digestLoop (row d) n i (xs ++ List.replicate (4*n) 0#u8)) =
      bytes xs ++ encodeWords (fun k : Fin n => d ⟨i+k.val,by omega⟩) := by
  induction n generalizing i xs with
  | zero => simp [digestLoop,encodeWords]
  | succ n ih =>
    have eq : (row d).val[i]? = some (word (d ⟨i,by omega⟩)) := by
      rw [row,valArr,List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact (show i < 10 by omega)),
        List.getElem_ofFn]
    simp only [digestLoop,eq,Option.getD_some]
    let b := core.num.U32.to_le_bytes (word (d ⟨i,by omega⟩))
    rw [Nat.mul_succ,set4 xs i hx n b,ih (i+1) (by omega) _
      (by rw [List.length_append,hx,b.property]; change 4*i+4 = _; omega)]
    rw [bytes_append,show bytes b.val = _ from scalar _,encodeWords,encodeWords,List.ofFn_succ
      (f := fun k : Fin (n+1) => le32 (d ⟨i+k.val,by omega⟩).val),List.flatten_cons,List.append_assoc]
    simp only [Fin.val_zero,Fin.val_succ,Nat.add_zero]
    congr 4
    funext k
    exact congrArg (fun j => le32 (d j).val) (Fin.ext (by dsimp; omega))

theorem digestBytes (d : Payment.Digest) : bytes (digestList (row d)) = encodeWords d := by
  simpa only [digestList,Nat.zero_add,List.nil_append,show bytes [] = [] from rfl,Fin.eta] using
    digestFrom d 10 0 rfl [] rfl

#print axioms address
#print axioms digestBytes
end V2.Coupling.R3.Builder
