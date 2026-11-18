import AspisRR123SeedGuessBound
import AspisRR120AliasDesign

/-! Partial obligation 12: exact salted-address birthday kernel. This does not
identify the semantic MissingLabelSHA2 event with a hidden-salt guess. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round124
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment PVSim.Round23
attribute [local instance] Classical.propDecidable

def honestLeaves (S_h : Nat) : Nat := 16*S_h*3*2^18

def epsilon12 (S_h Q_H Q_S : Nat) (seedGuess : ℚ) : ℚ :=
  (Nat.choose (honestLeaves S_h) 2 : ℚ)/(2:ℚ)^256 +
  ((Q_H+Q_S : Nat) : ℚ)*honestLeaves S_h/(2:ℚ)^256 + seedGuess

variable {A : Type} [Fintype A] [Nonempty A]

theorem coordinate {n : Nat} (i : Fin n) (f : A → ℚ) :
    mean (fun v : Fin n → A => f (v i)) = mean f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [Round102.mean_fin_succ]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Fin.cons,mean_const]
    · simp only [Fin.cons_succ]
      rw [ih j,mean_const]

/-- Pair law for distinct coordinates of the product-uniform vector. -/
theorem pair_mass {n : Nat} (i j : Fin n) (ne : i ≠ j) :
    mean (fun salt : Fin n → A => if salt i = salt j then (1:ℚ) else 0) =
      1/(Fintype.card A : ℚ) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [Round102.mean_fin_succ]
    revert ne
    refine Fin.cases ?_ (fun i => ?_) i <;>
      refine Fin.cases ?_ (fun j => ?_) j
    · intro ne; exact False.elim (ne rfl)
    · intro _
      simp only [Fin.cons_zero,Fin.cons_succ]
      calc
        _ = mean (fun a : A => mean (fun b : A => if a = b then (1:ℚ) else 0)) := by
          apply mean_congr; intro a
          exact coordinate j (fun b => if a = b then (1:ℚ) else 0)
        _ = _ := by simp [mean]
    · intro _
      simp only [Fin.cons_zero,Fin.cons_succ]
      calc
        _ = mean (fun a : A => mean (fun b : A => if b = a then (1:ℚ) else 0)) := by
          apply mean_congr; intro a
          exact coordinate i (fun b => if b = a then (1:ℚ) else 0)
        _ = _ := by simp [mean]
    · intro ne
      have different : i ≠ j := fun h => ne (congrArg Fin.succ h)
      simp only [Fin.cons_succ,ih i j different,mean_const]

abbrev Pair (n : Nat) := {p : Fin n × Fin n // p.1 < p.2}

theorem pair_count (n : Nat) : Fintype.card (Pair n) = Nat.choose n 2 := by
  change Fintype.card {p : Fin n × Fin n // p.1 < p.2} = _
  rw [Fintype.card_subtype]
  have h := Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin n)))
  simpa using h

/-- No independence premise is hidden in this event: its law is explicitly
mean over the entire finite vector. Count each unordered pair exactly once. -/
theorem birthday_generic (n : Nat) :
    mean (fun salt : Fin n → A =>
      if ∃ i j, i < j ∧ salt i = salt j then (1:ℚ) else 0) ≤
        (Nat.choose n 2 : ℚ)/(Fintype.card A : ℚ) := by
  have union : mean (fun salt : Fin n → A =>
      if ∃ p : Pair n, salt p.val.1 = salt p.val.2 then (1:ℚ) else 0) ≤
      ∑ p : Pair n, mean (fun salt : Fin n → A =>
        if salt p.val.1 = salt p.val.2 then (1:ℚ) else 0) :=
    Round123.finite_union (T := Fin n → A) (U := Pair n)
      (fun salt p => salt p.val.1 = salt p.val.2)
  have eq : ∀ salt : Fin n → A,
      (∃ i j, i < j ∧ salt i = salt j) ↔
        ∃ p : Pair n, salt p.val.1 = salt p.val.2 := by
    intro salt
    constructor
    · rintro ⟨i,j,lt,hit⟩; exact ⟨⟨(i,j),lt⟩,hit⟩
    · rintro ⟨p,hit⟩; exact ⟨p.val.1,p.val.2,p.property,hit⟩
  simp_rw [← eq] at union
  apply le_trans union
  have each : ∀ p : Pair n,
      mean (fun salt : Fin n → A => if salt p.val.1 = salt p.val.2 then (1:ℚ) else 0) =
        1/(Fintype.card A : ℚ) := fun p => pair_mass _ _ (ne_of_lt p.property)
  apply le_of_eq
  calc
    _ = ∑ _p : Pair n, 1/(Fintype.card A : ℚ) := by
      apply Finset.sum_congr rfl
      intro p _
      exact each p
    _ = _ := by simp [pair_count,div_eq_mul_inv]

theorem birthday (n : Nat) :
    mean (fun salt : Fin n → State =>
      if ∃ i j, i < j ∧ salt i = salt j then (1:ℚ) else 0) ≤
        (Nat.choose n 2 : ℚ)/(2:ℚ)^256 := by
  have card : Fintype.card State = 2^256 := by
    simp [State,AspisV8R19.DuplexFrames.Byte]
  have den : (Fintype.card State : ℚ) = (2:ℚ)^256 := by
    rw [card]
    norm_cast
  have h := birthday_generic (A := State) n
  trace_state
  calc
    _ = mean (fun salt : Fin n → State => if ∃ i j, i < j ∧ salt i = salt j then (1:ℚ) else 0) := rfl
    _ ≤ (Nat.choose n 2 : ℚ)/(Fintype.card State : ℚ) := h
    _ = _ := by rw [den]

/-- Exact address equality implies equal last-32-byte salts, even with
arbitrary variable-length payloads. Equality of salts alone is not sufficient. -/
theorem address_salt (l m : Leaf) (eq : l.address = m.address) : l.salt = m.salt := by
  have suffix (l : Leaf) : Round123.seedSuffix l.address = bytes l.salt := by
    simp [Round123.seedSuffix,Leaf.address,AspisRR.Fixed.saltedLeafAddress,
      AspisR1.BinMerkle32Leaf.leafInput,List.append_assoc,bytes_length,List.drop_append]
  exact AspisRR.ReadScope.bytes_injective (by
    rw [← suffix l,← suffix m,eq])

/-- Payloads, tags and all other template fields may depend on the whole
salt vector. The event still compares the EXACT Leaf.address bytes. -/
def ExactAddressDuplicate {n : Nat} (template : (Fin n → State) → Fin n → Leaf)
    (salt : Fin n → State) : Prop :=
  ∃ i j, i < j ∧
    ({template salt i with salt := salt i} : Leaf).address =
      ({template salt j with salt := salt j} : Leaf).address

theorem exact_address_birthday {n : Nat}
    (template : (Fin n → State) → Fin n → Leaf) :
    mean (fun salt => if ExactAddressDuplicate template salt then (1:ℚ) else 0) ≤
      (Nat.choose n 2 : ℚ)/(2:ℚ)^256 := by
  apply le_trans (FS.mean_mono (fun salt => ?_)) (birthday n)
  by_cases hit : ExactAddressDuplicate template salt
  · obtain ⟨i,j,lt,eq⟩ := hit
    have same : salt i = salt j := address_salt _ _ eq
    simp [if_pos (show ExactAddressDuplicate template salt from ⟨i,j,lt,eq⟩),
      if_pos (show ∃ i j, i < j ∧ salt i = salt j from ⟨i,j,lt,same⟩)]
  · simp only [if_neg hit]
    split <;> norm_num

/-- A tree is explicit inventory data, independent of the leaf's tag. -/
def SaveInventory {n : Nat} (z : AspisRR.Round56.Observation)
    (tree : Fin n → PVSim.Round23.Provenance.Tree) (leaves : Fin n → Leaf) : Prop :=
  ∀ t l, Round67.HonestSave z.2.2.2 t l → ∃ i,
    Round67.coordinate t l = Round67.coordinate (tree i) (leaves i) ∧
    l.address = (leaves i).address

theorem duplicate_inventory {n : Nat} (z : AspisRR.Round56.Observation)
    (tree : Fin n → PVSim.Round23.Provenance.Tree) (leaves : Fin n → Leaf)
    (inventory : SaveInventory z tree leaves) (hit : Round67.DuplicateHonestLeaf z) :
    ∃ i j, i < j ∧ (leaves i).address = (leaves j).address := by
  obtain ⟨t,u,l,m,hl,hm,diff,eq⟩ := hit
  obtain ⟨i,ci,ai⟩ := inventory t l hl
  obtain ⟨j,cj,aj⟩ := inventory u m hm
  have ne : i ≠ j := by
    intro same; subst j
    exact diff (ci.trans cj.symm)
  have same : (leaves i).address = (leaves j).address := ai.symm.trans (eq.trans aj)
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨i,j,lt,same⟩
  · exact ⟨j,i,gt,same.symm⟩

theorem duplicateHonestLeaf_bound (S_h : Nat)
    (z : (Fin (honestLeaves S_h) → State) → AspisRR.Round56.Observation)
    (tree : Fin (honestLeaves S_h) → PVSim.Round23.Provenance.Tree)
    (template : (Fin (honestLeaves S_h) → State) → Fin (honestLeaves S_h) → Leaf)
    (inventory : ∀ salt, SaveInventory (z salt) tree
      (fun i => {template salt i with salt := salt i})) :
    mean (fun salt => if Round67.DuplicateHonestLeaf (z salt) then (1:ℚ) else 0) ≤
      (Nat.choose (16*S_h*3*2^18) 2 : ℚ)/(2:ℚ)^256 := by
  have point : ∀ salt,
      (if Round67.DuplicateHonestLeaf (z salt) then (1:ℚ) else 0) ≤
      (if ExactAddressDuplicate template salt then (1:ℚ) else 0) := by
    intro salt
    by_cases h : Round67.DuplicateHonestLeaf (z salt)
    · have inc : ExactAddressDuplicate template salt :=
        duplicate_inventory _ tree _ (inventory salt) h
      simp only [if_pos h,if_pos inc,le_refl]
    · simp only [if_neg h]; split <;> norm_num
  exact le_trans (FS.mean_mono point) (exact_address_birthday template)

/-- Fixed-list hidden-salt guessing kernel. This is NOT an identification of
MissingLabelSHA2 with salt guessing, nor a posterior entropy assertion. -/
theorem hidden_salt_guesses (S_h Q_H Q_S : Nat) (qs : List Bytes)
    (budget : qs.length ≤ Q_H+Q_S) :
    mean (fun salt : Fin (honestLeaves S_h) → State =>
      if ∃ i q, q ∈ qs ∧ bytes (salt i) = Round123.seedSuffix q then (1:ℚ) else 0) ≤
        ((Q_H+Q_S : Nat) : ℚ)*honestLeaves S_h/(2:ℚ)^256 := by
  apply le_trans (Round123.campaign_seed_guess qs)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast budget

#print axioms duplicate_inventory
#print axioms duplicateHonestLeaf_bound
#print axioms hidden_salt_guesses
#print axioms coordinate
#print axioms birthday_generic
#print axioms pair_mass
#print axioms pair_count
#print axioms birthday
#print axioms address_salt
#print axioms exact_address_birthday
end AspisRR.Round124
end
