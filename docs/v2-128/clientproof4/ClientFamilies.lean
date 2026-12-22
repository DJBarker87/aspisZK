import ClientConservation
noncomputable section
namespace V2.ClientProof.Construction
open Sound Sound.IOP Sound.IOP.Payment
open ZK3.Campaign.Seeded.Online
open scoped V2.Sound.Concrete Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

def digestBlock (s : Statement) (b : Nat) :=
  b = 56 ∨ b = 26 ∨ (b = 28 ∧ s.transfer = true) ∨ b = 31 ∨ b = 53 ∨
  (carry s < 20 ∧ b = 33 + carry s)

def pending (s : Statement) (r j : Nat) :=
  if j < 7 then r/16 < 57 ∧ r%16 < 11
  else if r/16 < 57 then r%16 = 0 ∨ r%16 = 12 ∨
    (r%16 = 11 ∧ digestBlock s (r/16) ∧ 28 ≤ j)
  else if r/16 < 63 then r%4 = 1 ∧ 13 ≤ j ∧ j < 19
  else (r = 1008 ∨ r = 1010 ∨ r = 1012) ∧
    ((19 ≤ j ∧ j < 28) ∨ (j = 30 ∧ r = 1010 ∧ s.transfer = false))

def Families (s : Statement) (D : Geometry M F G) (t : CTrace) :=
  ∀ i : Row, ∀ j : Fin 31, pending s (number i).val j.val → Pin3.lanes s (matrix D t) i j = 0

def OtherCopies (s : Statement) (t : CTrace) := ∀ i : Link3, i.val ≠ 14 → Pin3.enabled s i = true →
  let e := Pin3.edge i
  ∀ k < e.src.width, actual t (Fin.ofNat 27 (e.src.start+k)) (Fin.ofNat 1024 e.src.r) =
    actual t (Fin.ofNat 27 (e.dst.start+k)) (Fin.ofNat 1024 e.dst.r)

attribute [local irreducible] actual made matrix Pin3.edge Pin3.edges Pin3.enabled carry

theorem includeBalance (s : Statement) (a : Args) (h : ValidInput a)
    (rest : OtherCopies s (made a h)) : Copies s (made a h) := by
  intro i on
  by_cases hi : i.val = 14
  · have eq : i = 14 := Fin.ext hi
    subst i
    have edge : Pin3.edge 14 = ⟨0,0,⟨1014,0,2,1⟩,⟨1015,1,0,1⟩⟩ := by
      unfold Pin3.edge Pin3.edges; rfl
    rw [edge]
    dsimp only
    intro k hk
    have : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    subst k
    exact Value.copied a h
  exact rest i hi on

theorem dormant (s : Statement) (r j k : Nat) (z y x : Payment.State)
    (req : required r) (skip : ¬pending s r j) (high : 7 ≤ j) (upper : j < 31)
    (slot : k < 4) (balance : r = 1014 → ∀ n, conservation s z y n = 0) :
    paymentD1 s r z y x (4*(j-7)+k) = 0 := by
  unfold pending at skip
  rw [ite_eq_right (by omega : ¬j < 7)] at skip
  unfold required at req
  unfold paymentD1
  split
  · split
    · omega
    split
    · have large : 57 ≤ r/16 := by
        by_contra! small
        rw [ite_eq_left small] at skip
        exact skip (.inl (by assumption))
      unfold initialD1 fixedD1 Payment.note Payment.node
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
    · have off : ¬digestBlock s (r/16) := by
        intro on
        have small : r/16 < 57 := by omega
        rw [ite_eq_left small] at skip
        exact skip (.inr (.inr ⟨by assumption,on,by omega⟩))
      unfold digestBlock at off
      push Not at off
      obtain ⟨a,b,c,d,e,f⟩ := off
      simp only [a,b,d,e,ite_false,show ¬(r/16 = 28 ∧ s.transfer = true) from
        fun h => c h.1 h.2,show ¬(carry s < 20 ∧ r/16 = 33+carry s) from
        fun h => f h.1 h.2,add_zero]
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
    rcases r0 with e|⟨_,e⟩ <;> subst r <;> split_ifs at skip <;> omega
  split
  · rename_i r1
    obtain ⟨t,e⟩ := r1
    subst r
    apply False.elim
    apply skip
    rw [ite_eq_right (by decide : ¬1010/16 < 57),ite_eq_right (by decide : ¬1010/16 < 63)]
    exact ⟨.inr (.inl rfl),.inr ⟨by omega,rfl,t⟩⟩
  rfl

theorem allFamilies (a : Args) (h : ValidInput a) (p : Wire.PublicPayment)
    (fields : Request.fields a = Request.inputs p) (D : Geometry M F G)
    (rest : Families p.data.toStatement D (made a h)) :
    RemainingLanes p.data.toStatement D (made a h) := by
  intro i req j
  by_cases on : pending p.data.toStatement (number i).val j.val
  · exact rest i j on
  unfold Pin3.lanes
  dsimp only
  split
  · rename_i low
    unfold poseidon
    exact ite_eq_right (by simpa only [pending,low,ite_true] using on)
  rename_i high
  unfold pack
  apply Finset.sum_eq_zero
  intro k _
  apply mul_eq_zero_of_right
  apply dormant _ _ _ _ _ _ _ req on (Nat.le_of_not_lt high) j.isLt k.isLt
  intro eq n
  rw [eq]
  exact Value.equation a h p fields D n

#print axioms allFamilies
#print axioms includeBalance
#print axioms dormant
end V2.ClientProof.Construction
