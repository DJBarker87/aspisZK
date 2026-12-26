import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Prod

noncomputable section
namespace V2.KeysProof.R13.Identity
open scoped Classical
set_option maxHeartbeats 500000

abbrev Octet := Fin 256
abbrev Quad := Fin 4 → Octet

def cons (n : Nat) : (Fin (n+1) → Octet) ≃ (Fin n → Octet) × Octet :=
  (Fin.consEquiv (fun _ : Fin (n+1) => Octet)).symm.trans (Equiv.prodComm _ _)

def little : Quad ≃ Fin 4294967296 :=
  let one : (Fin 1 → Octet) ≃ Fin 256 := Equiv.funUnique _ _
  let two : (Fin 2 → Octet) ≃ Fin 65536 :=
    ((cons 1).trans (one.prodCongr (Equiv.refl _))).trans finProdFinEquiv
  let three : (Fin 3 → Octet) ≃ Fin 16777216 :=
    ((cons 2).trans (two.prodCongr (Equiv.refl _))).trans finProdFinEquiv
  ((cons 3).trans (three.prodCongr (Equiv.refl _))).trans finProdFinEquiv

theorem littleEndian (b : Quad) :
    (little b).val = (b 0).val + 256 * ((b 1).val + 256 * ((b 2).val + 256 * (b 3).val)) := by
  rfl

/-- The low 31 bits contain p residues and a refusal code. -/
def unpack (p : Nat) : Fin (2*(p+1)) ≃ Fin 2 × Option (Fin p) :=
  finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr finSuccEquivLast)

theorem mask (p : Nat) (x : Fin (2*(p+1))) :
    ((unpack p x).2.map Fin.val).getD p = x.val % (p+1) := by
  obtain ⟨⟨hi,lo⟩,rfl⟩ := (finProdFinEquiv (m := 2) (n := p+1)).surjective x
  simp only [unpack, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply,
    finProdFinEquiv_apply_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lo.isLt]
  cases lo using Fin.lastCases with
  | last => simp
  | cast i => simp

#print axioms littleEndian
#print axioms mask
end V2.KeysProof.R13.Identity
