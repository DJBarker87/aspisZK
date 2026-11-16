import AspisMerkleKeyGeneration
import AspisOneTxMergedSlot

/-! Packed-key equality to the existing model's sortedAll. This keeps all query
positions, including equal indices. No changes to the model are made. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1 Aeneas.Std.WP
open AspisR1.OraclePortSelectedDraft

def queriesOf (q : Fin 22 → Fin 262144) : Queries :=
  Array.from (List.ofFn fun p : Fin 22 =>
    U32.ofNatCore (q p).val (by have h := (q p).isLt; scalar_tac)) (by simp)

def modelKey (q : Fin 22 → Fin 262144) (kind pos : Nat) : Nat :=
  index q kind pos * 256 + pos

theorem queryKeyValue_model (q : Fin 22 → Fin 262144) (kind pos : Nat)
    (bound : pos < 22) :
    queryKeyValue (queriesOf q) (decide (kind = 2)) pos = modelKey q kind pos := by
  have hlen : pos < (queriesOf q).val.length := by simpa using bound
  unfold queryKeyValue
  rw [getElem!_pos (queriesOf q).val pos hlen]
  simp only [
    queriesOf, Array.from_val, List.getElem_ofFn, U32.ofNatCore_val_eq,
    decide_eq_true_eq, modelKey, index, Nat.mod_eq_of_lt bound]

theorem modelKey_order (q : Fin 22 → Fin 262144) (kind a b : Nat)
    (ha : a < 22) (hb : b < 22) :
    modelKey q kind a ≤ modelKey q kind b ↔
      index q kind a < index q kind b ∨
        index q kind a = index q kind b ∧ a ≤ b := by
  unfold modelKey
  omega

theorem sortedAll_packed (q : Fin 22 → Fin 262144) (kind : Nat) :
    (AspisOneTx.sortedAll q kind).map (modelKey q kind) =
      ((List.range 22).map (modelKey q kind)).mergeSort (fun a b => decide (a ≤ b)) := by
  let r := fun a b : Nat =>
    index q kind a < index q kind b ∨ index q kind a = index q kind b ∧ a ≤ b
  have htrans : ∀ a b c, r a b → r b c → r a c := by
    intro a b c hab hbc
    dsimp [r] at *
    omega
  have htotal : ∀ a b, r a b ∨ r b a := by
    intro a b
    dsimp [r]
    omega
  have hs : (AspisOneTx.sortedAll q kind).Pairwise r := by
    unfold AspisOneTx.sortedAll
    simpa only [decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun a b => decide (r a b))
        (by
          intro a b c hab hbc
          simp only [decide_eq_true_eq] at hab hbc ⊢
          exact htrans a b c hab hbc)
        (by intro a b; simpa only [Bool.or_eq_true, decide_eq_true_eq] using htotal a b)
        (List.range 22))
  have sorted : ((AspisOneTx.sortedAll q kind).map (modelKey q kind)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    apply hs.imp_of_mem
    intro a b ha hb hab
    have ba : a < 22 := by simpa [AspisOneTx.sortedAll] using ha
    have bb : b < 22 := by simpa [AspisOneTx.sortedAll] using hb
    exact (modelKey_order q kind a b ba bb).mpr hab
  have perm := (List.mergeSort_perm (List.range 22)
    (fun a b => decide (r a b))).map (modelKey q kind)
  have perm' : ((AspisOneTx.sortedAll q kind).map (modelKey q kind)).Perm
      ((List.range 22).map (modelKey q kind)) := perm
  exact (perm'.trans (List.mergeSort_perm _ (fun a b => decide (a ≤ b))).symm).eq_of_pairwise'
    sorted (List.pairwise_mergeSort' (· ≤ ·) _)

/-- Exact packed values of the emitted key list equal the model's positions in
its actual lexicographic order. No deduplication is performed by either sort. -/
theorem merged_keys_model (q : Fin 22 → Fin 262144) (kind : Nat) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.merged_keys
      (queriesOf q) (decide (kind = 2))
      ⦃ out => out.val.map UScalar.val =
        (AspisOneTx.sortedAll q kind).map (modelKey q kind) ⦄ := by
  apply spec_mono (merged_keys_values (queriesOf q) (decide (kind = 2)))
  intro out hout
  rw [sortedAll_packed]
  rw [hout]
  apply congrArg (fun xs : List Nat => xs.mergeSort (fun a b => decide (a ≤ b)))
  apply List.map_congr_left
  intro pos hp
  exact queryKeyValue_model q kind pos (List.mem_range.mp hp)

/-- Decoded low-byte positions agree with the model's entire position list. -/
theorem merged_keys_positions (q : Fin 22 → Fin 262144) (kind : Nat) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.merged_keys
      (queriesOf q) (decide (kind = 2))
      ⦃ out => out.val.map (fun key => key.val % 256) = AspisOneTx.sortedAll q kind ⦄ := by
  apply spec_mono (merged_keys_model q kind)
  intro out hout
  have mapped := congrArg (List.map (fun n : Nat => n % 256)) hout
  simp only [List.map_map, Function.comp_def] at mapped
  rw [mapped]
  conv_rhs => rw [← List.map_id (AspisOneTx.sortedAll q kind)]
  apply List.map_congr_left
  intro pos hp
  have bound : pos < 22 := by simpa [AspisOneTx.sortedAll] using hp
  dsimp only [modelKey, id]
  omega

#print axioms merged_keys_positions

#print axioms queryKeyValue_model
#print axioms modelKey_order
#print axioms sortedAll_packed
#print axioms merged_keys_model
end AspisRefine.Merkle
end
