import nkwallet.join.ClientConservationNK
import nkwallet.join.ClientCopiesNK
import ClientFamilies

noncomputable section
namespace V2.ClientProof.Construction.NK
open Sound Sound.IOP Sound.IOP.Payment
open ZK3.Campaign.Seeded.Online
open V2.ClientProof V2.ClientProof.NK V2.ClientProof.Construction
open V2.ClientProof.Construction.Request V2.ClientProof.Construction.Request.NK
open V2.ClientProof.Construction.Value.NK
open V2Model.NK
open scoped V2.Sound.Concrete Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

def FamiliesNK (s : Statement) (D : Geometry M F G) (t : CTrace) :=
  ∀ i : Row, ∀ j : Fin 31, pending s (number i).val j.val → lanesNK s (matrix D t) i j = 0

def OtherCopiesNK (s : Statement) (t : CTrace) := ∀ i : LinkNK, i.val ≠ 14 → enabledNK s i = true →
  let e := edgeNK i
  ∀ k < e.src.width, actual t (Fin.ofNat 27 (e.src.start + k)) (Fin.ofNat 1024 e.src.r) =
    actual t (Fin.ofNat 27 (e.dst.start + k)) (Fin.ofNat 1024 e.dst.r)

attribute [local irreducible] actual madeNK matrix edgeNK edgesNK enabledNK carry

theorem includeBalanceNK (s : Statement) (a : ArgsNK) (h : ValidInputNK a)
    (rest : OtherCopiesNK s (madeNK a h)) : CopiesNK s (madeNK a h) := by
  intro i on
  by_cases hi : i.val = 14
  · have eq : i = ⟨14, by decide⟩ := Fin.ext hi
    subst i
    have edge : edgeNK ⟨14, by decide⟩ = ⟨0, 0, ⟨1014, 0, 2, 1⟩, ⟨1015, 1, 0, 1⟩⟩ := by
      rw [edgeNK_lt ⟨14, by decide⟩]; rfl
    rw [edge]
    dsimp only
    intro k hk
    have : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    subst k
    exact copiedNK a h
  exact rest i hi on

theorem dormantNK (s : Statement) (r j k : Nat) (z y x : Payment.State)
    (req : required r) (skip : ¬pending s r j) (high : 7 ≤ j) (upper : j < 31)
    (slot : k < 4) (balance : r = 1014 → ∀ n, conservation s z y n = 0) :
    paymentNK s r z y x (4 * (j - 7) + k) = 0 := by
  unfold pending at skip
  rw [ite_eq_right (by omega : ¬j < 7)] at skip
  unfold required at req
  unfold paymentNK
  split
  · split
    · omega
    split
    · have large : 57 ≤ r / 16 := by
        by_contra! small
        rw [ite_eq_left small] at skip
        exact skip (.inl (by assumption))
      unfold initialNK fixedNK Payment.note Payment.node
      split
      · omega
      split
      · omega
      split
      · omega
      rfl
    rfl
  split
  · split
    · split_ifs at skip <;> omega
    split
    · split_ifs at skip <;> omega
    rfl
  split
  · split
    · split_ifs at skip <;> omega
    split
    · exact balance (by assumption) _
    rfl
  split
  · unfold digests
    dsimp only
    split
    · have off : ¬digestBlock s (r / 16) := by
        intro on
        have small : r / 16 < 57 := by omega
        rw [ite_eq_left small] at skip
        exact skip (.inr (.inr ⟨by assumption, on, by omega⟩))
      unfold digestBlock at off
      push Not at off
      obtain ⟨a, b, c, d, e, f⟩ := off
      simp only [a, b, d, e, ite_false, show ¬(r / 16 = 28 ∧ s.transfer = true) from
        fun h => c h.1 h.2, show ¬(carry s < 20 ∧ r / 16 = 33 + carry s) from
        fun h => f h.1 h.2, add_zero]
    split
    · split <;> split
      all_goals first | rfl | split_ifs at skip <;> omega
    rfl
  unfold scalar
  split
  · split
    · split_ifs at skip <;> omega
    rfl
  split
  · rename_i r0
    rcases r0 with e | ⟨_, e⟩ <;> subst r <;> split_ifs at skip <;> omega
  split
  · rename_i r1
    obtain ⟨t, e⟩ := r1
    subst r
    apply False.elim
    apply skip
    rw [ite_eq_right (by decide : ¬1010 / 16 < 57), ite_eq_right (by decide : ¬1010 / 16 < 63)]
    exact ⟨.inr (.inl rfl), .inr ⟨by omega, rfl, t⟩⟩
  rfl

theorem allFamiliesNK (a : ArgsNK) (h : ValidInputNK a) (p : Wire.PublicPayment)
    (fields : fieldsNK a = inputs p) (D : Geometry M F G)
    (rest : FamiliesNK p.data.toStatement D (madeNK a h)) :
    RemainingLanesNK p.data.toStatement D (madeNK a h) := by
  intro i req j
  by_cases on : pending p.data.toStatement (number i).val j.val
  · exact rest i j on
  unfold lanesNK
  dsimp only
  split
  · rename_i low
    unfold poseidon
    exact ite_eq_right (by simpa only [pending, low, ite_true] using on)
  rename_i high
  unfold pack
  apply Finset.sum_eq_zero
  intro k _
  apply mul_eq_zero_of_right
  apply dormantNK _ _ _ _ _ _ _ req on (Nat.le_of_not_lt high) j.isLt k.isLt
  intro eq n
  rw [eq]
  exact equationNK a h p fields D n

#print axioms allFamiliesNK
#print axioms includeBalanceNK
#print axioms dormantNK
end V2.ClientProof.Construction.NK
