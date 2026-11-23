import AspisRR216Node
import AspisRR216Ks

/-! Round 216, item 1 (the probability of the class): the decodable byte class of an honest node
input, `node_decodes_class` (`AspisRR216Node.lean`), has probability `39 / 65536` when the two
children are independent uniform states.

* `nodeClass l r`: byte 31 of `l` is 0 and byte 0 of `r` lies in `161 .. 199`.
* `nodeClass_mean`: the mean over `l` of the mean over `r` of the indicator of `nodeClass l r` is
  `1/256 * 39/256 = 39/65536`.

This is the probability for two INDEPENDENT UNIFORM children.  It is a statement about two free
states, not about the run: in the run the children are oracle answers at addresses that are
themselves answers or tape-derived, and no claim is made here that they are independent of the
adversary's view.  The run-level statement used by the endpoint is `Ev` (`AspisRR216Shift.lean`),
which does not need the class probability. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round216
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound

/-- The decodable class of a node input with children `l` and `r`. -/
def nodeClass (l r : State) : Prop :=
  l ⟨31, by norm_num⟩ = 0 ∧ 161 ≤ (r ⟨0, by norm_num⟩).val ∧ (r ⟨0, by norm_num⟩).val ≤ 199

theorem card_coord (k : Fin 32) (p : AspisV8R19.DuplexFrames.Byte → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun s : State => p (s k))).card =
      (Finset.univ.filter p).card * 256 ^ 31 := by
  have h : (Finset.univ.filter (fun s : State => p (s k))) =
      Fintype.piFinset (fun j : Fin 32 => if j = k then Finset.univ.filter p else Finset.univ) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hs j
      by_cases hj : j = k
      · subst hj; simpa using hs
      · simp [hj]
    · intro hs
      have := hs k
      simpa using this
  rw [h, Fintype.card_piFinset]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  rw [if_pos rfl]
  congr 1
  rw [Finset.prod_congr rfl (g := fun _ => 256)]
  · simp [Finset.card_erase_of_mem]
  · intro j hj
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    simp [hjk]

theorem mean_coord (k : Fin 32) (p : AspisV8R19.DuplexFrames.Byte → Prop) [DecidablePred p] :
    mean (fun s : State => indicator (p (s k))) =
      ((Finset.univ.filter p).card : ℚ) / 256 := by
  classical
  rw [mean_indicator_card (fun s : State => p (s k)), card_coord, AspisV8R19.UniformStateFirstHit.state_card]
  push_cast
  field_simp
  ring

theorem indicator_and' (p q : Prop) : indicator (p ∧ q) = indicator p * indicator q := by
  classical
  unfold indicator
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem nodeClass_mean :
    mean (fun l : State => mean (fun r : State => indicator (nodeClass l r))) = 39 / 65536 := by
  classical
  have hA : mean (fun l : State => indicator (l ⟨31, by norm_num⟩ = 0)) = 1 / 256 := by
    rw [mean_coord ⟨31, by norm_num⟩ (fun b => b = 0)]
    have : (Finset.univ.filter (fun b : AspisV8R19.DuplexFrames.Byte => b = 0)).card = 1 := by decide
    rw [this]; norm_num
  have hB : mean (fun r : State => indicator
      (161 ≤ (r ⟨0, by norm_num⟩).val ∧ (r ⟨0, by norm_num⟩).val ≤ 199)) = 39 / 256 := by
    rw [mean_coord ⟨0, by norm_num⟩ (fun b => 161 ≤ b.val ∧ b.val ≤ 199)]
    have : (Finset.univ.filter (fun b : AspisV8R19.DuplexFrames.Byte =>
        161 ≤ b.val ∧ b.val ≤ 199)).card = 39 := by decide
    rw [this]; norm_num
  have hin : ∀ l : State, mean (fun r : State => indicator (nodeClass l r)) =
      indicator (l ⟨31, by norm_num⟩ = 0) * (39 / 256) := by
    intro l
    have e : ∀ r : State, indicator (nodeClass l r) = indicator (l ⟨31, by norm_num⟩ = 0) *
        indicator (161 ≤ (r ⟨0, by norm_num⟩).val ∧ (r ⟨0, by norm_num⟩).val ≤ 199) := by
      intro r
      unfold nodeClass
      rw [indicator_and']
    rw [mean_congr e, mean_const_mul', hB]
  rw [mean_congr hin]
  have e2 : ∀ l : State, indicator (l ⟨31, by norm_num⟩ = 0) * (39 / 256 : ℚ) =
      (39 / 256 : ℚ) * indicator (l ⟨31, by norm_num⟩ = 0) := fun l => mul_comm _ _
  rw [mean_congr e2, mean_const_mul', hA]
  norm_num

#print axioms card_coord
#print axioms mean_coord
#print axioms nodeClass_mean
end AspisRR.Round216
end
