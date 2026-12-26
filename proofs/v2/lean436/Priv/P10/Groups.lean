import Priv.P10.Shared
import Priv.P9.Visible

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open Sound.RO Sound.RO.Exchange
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 2048

/-- Old derivations, private tags, tree streams, new seeds and expansion
streams. Counter values within a stream have the same protecting field. -/
abbrev Group := Fin 80 ⊕ Extra ⊕ Tree ⊕ Seeds ⊕ (Fin 8 × Fin 5)

theorem countGroups : Fintype.card Group = 200 := by
  simp only [Group,Extra,Tree,Seeds,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]

def position : Group → Fin internal
  | .inl i => prior (old (source (order.symm i)))
  | .inr (.inl j) => prior (old (order (j.1,1)))
  | .inr (.inr (.inl t)) => prior (old (treeIndex t))
  | .inr (.inr (.inr (.inl j))) => seedSource j
  | .inr (.inr (.inr (.inr (i,j)))) => if j = 1 then tagAt (i,0) else seedAt (i,j)

def readField (k : Bytes) : Group → Digest
  | .inl i => digest k (positionInKey (order.symm i).2)
  | .inr (.inl _) => digest k (domain.length+32)
  | .inr (.inr (.inl _)) => field k
  | .inr (.inr (.inr (.inl j))) => digest k (seedDomain j.2).length
  | .inr (.inr (.inr (.inr (_,j)))) =>
      digest k (if j = 0 then legacy.length else if j = 1 then noise.length else 0)

def checkWord (g : Group) := prior (old (Sum.elim id (fun _ => 0) g))

theorem concealed (g : Group) : hide (position g) := by
  rcases g with i|i|i|i|⟨i,j⟩
  · exact oldHidden _
  · exact oldHidden _
  · exact oldHidden _
  · rw [position,seedSource]; split
    · exact oldHidden _
    · exact tagHidden _
  · rw [position]; split
    · exact tagHidden _
    · exact seedHidden _

theorem classify (f : Fin 8 → Frames) (i : Input) (k : Bytes)
    (h : ¬ savedSlot (address i)) (active : kind i ≠ 4) :
    ∃ g, sourceAt f i = position g ∧ fieldAt f k i = readField k g := by
  rcases i with i|i|i|i|i
  · obtain ⟨c,rfl⟩ := clock.surjective i
    rw [sourceAt,fieldAt,Equiv.symm_apply_apply]
    rcases c with j|j|⟨t,j|j|j⟩
    · exact ⟨.inl j,rfl,rfl⟩
    · exact ⟨.inr (.inl j),rfl,rfl⟩
    · exact ⟨.inr (.inr (.inl t)),rfl,rfl⟩
    · exact (h (.inl ⟨t,base j,rfl⟩)).elim
    · exact (h (.inl ⟨t,⟨j.val,by unfold Sound.N at *; omega⟩,rfl⟩)).elim
  · exact ⟨.inr (.inr (.inr (.inl i))),rfl,rfl⟩
  · obtain ⟨u,j|j|j⟩ := i
    · exact ⟨.inr (.inr (.inr (.inr (u,0)))),rfl,rfl⟩
    · exact ⟨.inr (.inr (.inr (.inr (u,1)))),rfl,rfl⟩
    · refine ⟨.inr (.inr (.inr (.inr (u,col j.1)))),?_⟩
      have nz : col j.1 ≠ 0 := by intro e; have z := congrArg Fin.val e; simp [col] at z
      have ne : col j.1 ≠ 1 := by intro e; have z := congrArg Fin.val e; simp [col] at z; omega
      simp only [sourceAt,blockSource,position,readField,fieldAt,blockPrefix,nz,ne,if_false]
      exact ⟨trivial,rfl⟩
  · exact (h (.inr ⟨i,rfl⟩)).elim
  · exact (active rfl).elim

variable (p : Public) (d : Digest) (b : Payload) (f : Fin 8 → Frames)
local notation "pg" => program p d b f

/-- Keep every private derivation. Supply independent tape positions
for the public tree nodes and transcript in this experiment. -/
def privatePart : Program Bytes radix internal where
  input i x := if savedSlot i then none else (pg).input i x
  causal i x y h := by rw [(pg).causal i x y h]

theorem protectedKey (w : AllWords) (i : Fin internal) (k : Bytes)
    (h : (privatePart p d b f).input i w = some k) :
    ∃ j, w (position j) = readField k j := by
  change (if savedSlot i then none else (pg).input i w) = some k at h
  split at h
  · contradiction
  rename_i ne
  have act : kind (address.symm i) ≠ 4 := by
    change input _ _ _ _ _ (address.symm i) = _ at h
    cases e : address.symm i with
    | inl => exact (by decide : (0:ℕ) ≠ 4)
    | inr j =>
      rcases j with j|j|j|j
      · exact (by decide : (1:ℕ) ≠ 4)
      · exact (by decide : (2:ℕ) ≠ 4)
      · exact (by decide : (3:ℕ) ≠ 4)
      · rw [e] at h; contradiction
  obtain ⟨j,hj,hk⟩ := classify f (address.symm i) k (by rwa [Equiv.apply_symm_apply]) act
  exact ⟨j,by rw [← hj,← hk,pinAt p d b f w i k h]⟩

theorem separated (w : AllWords) (hw : Function.Injective w) (i j : Fin internal) (k : Bytes)
    (hi : (privatePart p d b f).input i w = some k)
    (hj : (privatePart p d b f).input j w = some k) : i = j := by
  simp only [privatePart] at hi hj
  split at hi <;> try contradiction
  split at hj <;> try contradiction
  exact address.symm.injective (distinctKeys p d b f w hw _ _ k hi hj)

#print axioms countGroups
#print axioms concealed
#print axioms classify
#print axioms protectedKey
#print axioms separated
end V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
