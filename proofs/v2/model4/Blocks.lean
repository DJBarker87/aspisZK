import Priv3.WitnessBase
import model4.Wire

noncomputable section
namespace V2Model.Withdrawal
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK.P15
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096

theorem poseidonBlockNat_steps2
    {init abs s0 s1 s2 s3a s3b s4a s4b s5a s5b s6a s6b s7 s8 s9 s10 s11 : List ℕ}
    (h0 : externalNat (List.ofFn fun i : Fin 24 =>
      if i.val < 14 then (init.getD i.val 0 + abs.getD i.val 0) % pNat
      else init.getD i.val 0 % pNat) = s0)
    (h1 : fullNat 1 (fullNat 0 s0) = s1)
    (h2 : fullNat 3 (fullNat 2 s1) = s2)
    (h3a : partialNat 1 (partialNat 0 s2) = s3a)
    (h3b : partialNat 3 (partialNat 2 s3a) = s3b)
    (h4a : partialNat 5 (partialNat 4 s3b) = s4a)
    (h4b : partialNat 7 (partialNat 6 s4a) = s4b)
    (h5a : partialNat 9 (partialNat 8 s4b) = s5a)
    (h5b : partialNat 11 (partialNat 10 s5a) = s5b)
    (h6a : partialNat 13 (partialNat 12 s5b) = s6a)
    (h6b : partialNat 15 (partialNat 14 s6a) = s6b)
    (h7 : partialNat 17 (partialNat 16 s6b) = s7)
    (h8 : partialNat 19 (partialNat 18 s7) = s8)
    (h9 : partialNat 21 (partialNat 20 s8) = s9)
    (h10 : fullNat 5 (fullNat 4 s9) = s10)
    (h11 : fullNat 7 (fullNat 6 s10) = s11) :
    poseidonBlockNat init abs = s11 := by
  unfold poseidonBlockNat
  dsimp only
  rw [h0, h1, h2, h3a, h3b, h4a, h4b, h5a, h5b, h6a, h6b, h7, h8, h9, h10, h11]

abbrev Table := ℕ → List ℕ

def row (a : Table) (r c : ℕ) : M := ((a r).getD c 0 : ℕ)

def raw (a : Table) (r c : ℕ) : M :=
  if r / 16 < 57 then
    blockRowM (row a (16*(r/16))) (row a (16*(r/16)+12)) (r%16) c
  else row a r c

def witness (a : Table) : Witness M := fun c i => raw a (number i).val c.val

def certified (a : Table) (b : ℕ) :=
  poseidonBlockNat (a (16*b)) (a (16*b+12)) = a (16*b+11)

def boundary (r : ℕ) := r / 16 ≥ 57 ∨ r % 16 = 0 ∨ r % 16 = 11 ∨ r % 16 = 12

theorem atBoundary (a : Table) (ok : ∀ b < 57, certified a b)
    {r c : ℕ} (hr : boundary r) (hc : c < 24) :
    raw a r c = row a r c := by
  unfold raw
  split
  · rename_i h
    rcases hr with h0|h0|h0|h0
    · omega
    · rw [h0, V2.ZK3.P15.blockRowM_lt24 _ _ _ (by decide) _ hc,
        V2.ZK3.P15.blockState_zero, show 16*(r/16) = r by omega]
    · rw [h0, V2.ZK3.P15.blockRowM_lt24 _ _ _ (by decide) _ hc]
      have eq := blockState_eq_poseidonBlockNat
        (initM := row a (16*(r/16))) (absM := row a (16*(r/16)+12))
        (initL := a (16*(r/16))) (absL := a (16*(r/16)+12))
        (fun _ _ => rfl) (fun _ _ => rfl)
      have e := ok (r/16) h
      unfold certified at e
      rw [e, show 16*(r/16)+11 = r by omega] at eq
      exact eq c hc
    · rw [h0, show 16*(r/16)+12 = r by omega]
      simp [blockRowM, hc]
  · rfl

variable (a : Table)

local notation "A" => Payment.ordered V2.Sound.Geom.v2Geometry (witness a)

theorem cellRaw (r c : ℕ) (hr : r < 1024) (hc : c < 27) :
    Payment.cell A r c = algebraMap M F (raw a r c) := by
  simp only [Payment.cell, Payment.ordered, witness, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hc]
  rfl

theorem cellBoundary (ok : ∀ b < 57, certified a b)
    {r c : ℕ} (hr : r < 1024) (hb : boundary r) (hc : c < 24) :
    Payment.cell A r c = algebraMap M F (row a r c) := by
  rw [cellRaw _ _ _ hr (by omega), atBoundary a ok hb hc]

open V2.ZK3.P15 (poseidon_state_congr blockRowM_poseidon liftState)
private theorem wCell_block_eq (b lr c : ℕ) (hb : b < 57) (hlr : lr < 16) (hc : c < 27) :
    Payment.cell A (16 * b + lr) c =
      algebraMap M F (blockRowM (row a (16*b)) (row a (16*b+12)) lr c) := by
  rw [cellRaw a (16 * b + lr) c (by omega) hc]
  unfold raw
  have hdiv : (16 * b + lr) / 16 = b := by omega
  have hmod : (16 * b + lr) % 16 = lr := by omega
  rw [hdiv, hmod, ite_eq_left hb]

private theorem xor12_fin : ∀ b : Fin 64, ∀ lr : Fin 16,
    (16 * b.val + lr.val) ^^^ 12 = 16 * b.val + (lr.val ^^^ 12) := by
  decide

private theorem xor12_lt16 : ∀ lr : Fin 16, lr.val ^^^ 12 < 16 := by
  decide

theorem poseidon_zero (r g : ℕ) (_hr : r < 1024) :
    Payment.poseidon r
      (Payment.cell A r)
      (Payment.cell A (r + 1))
      (Payment.cell A (r ^^^ 12)) g = 0 := by
  by_cases hcond : r / 16 < 57 ∧ r % 16 < 11
  · rcases hcond with ⟨hb, hlr⟩
    let b := r / 16
    let lr := r % 16
    have hr_eq : r = 16 * b + lr := by omega
    have hr1_eq : r + 1 = 16 * b + (lr + 1) := by omega
    have hrx_eq : r ^^^ 12 = 16 * b + (lr ^^^ 12) := by
      conv_lhs => rw [hr_eq]
      exact xor12_fin ⟨b, by omega⟩ ⟨lr, by omega⟩
    have hxr_lt : lr ^^^ 12 < 16 := xor12_lt16 ⟨lr, by omega⟩
    rw [poseidon_state_congr r g
      (z₂ := liftState (blockRowM (row a (16*b)) (row a (16*b+12)) lr))
      (y₂ := liftState (blockRowM (row a (16*b)) (row a (16*b+12)) (lr + 1)))
      (x₂ := liftState (blockRowM (row a (16*b)) (row a (16*b+12)) (lr ^^^ 12)))
      (fun c hc => by rw [hr_eq, wCell_block_eq a b lr c hb (by omega) hc]; rfl)
      (fun c hc => by rw [hr1_eq, wCell_block_eq a b (lr + 1) c hb (by omega) (by omega)]; rfl)
      (fun c hc => by rw [hrx_eq, wCell_block_eq a b (lr ^^^ 12) c hb hxr_lt (by omega)]; rfl)]
    rw [hr_eq]
    exact blockRowM_poseidon _ _ b lr g hb hlr
  · unfold Payment.poseidon; rw [ite_eq_right hcond]


#print axioms poseidon_zero
#print axioms atBoundary
end V2Model.Withdrawal
