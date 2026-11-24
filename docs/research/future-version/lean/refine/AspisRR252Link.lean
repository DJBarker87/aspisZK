import AspisRR249First

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round252
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Operational AspisRR.VisitTrace OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round227 AspisRR.Round228 AspisRR.Round249

/-- A classified least reader in a prefix is the first-entry witness in the
aligned whole log. This applies to either prefix or selected-pass readers. -/
theorem classified_reader_eq_first {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (before rest : List (Bytes × State))
    (hp : (run H (genNK tape C D)).1 = before ++ rest)
    (a : Bytes) (i : Nat) (u : State) (o : VisitTrace.Origin)
    (read : before[i]? = some (a,u))
    (origin : (run H (genNK tape C D)).2.2.1[i]? = some o)
    (least : ∀ j, j < i → ∀ v, before[j]? ≠ some (a,v))
    (first later : List Ent) (e : Ent)
    (split : (run H (genNK tape C D)).1.zip (run H (genNK tape C D)).2.2.1 =
      first ++ e :: later)
    (address : entAddr e = a) (fresh : a ∉ first.map entAddr) :
    i = first.length ∧ e = ((a,u),o) := by
  have hi : i < before.length := (List.getElem?_eq_some_iff.mp read).1
  have full : (run H (genNK tape C D)).1[i]? = some (a,u) := by
    rw [hp, List.getElem?_append_left hi]; exact read
  have ri : ((run H (genNK tape C D)).1.zip (run H (genNK tape C D)).2.2.1)[i]? =
      some ((a,u),o) := List.getElem?_zip_eq_some.mpr ⟨full, origin⟩
  have rf : ((run H (genNK tape C D)).1.zip (run H (genNK tape C D)).2.2.1)[first.length]? = some e := by
    rw [split]; simp
  have mi : ∀ j, j < i → ∀ x,
      ((run H (genNK tape C D)).1.zip (run H (genNK tape C D)).2.2.1)[j]? = some x → entAddr x ≠ a := by
    intro j hj x hx he
    have hb : before[j]? = some x.1 := by
      rw [← List.getElem?_append_left (Nat.lt_trans hj hi), ← hp]
      exact (List.getElem?_zip_eq_some.mp hx).1
    cases h : x.1 with
    | mk b v =>
      have ba : b = a := by simpa [entAddr, h] using he
      subst b
      exact least j hj v (by simpa [h] using hb)
  have mf : ∀ j, j < first.length → ∀ x,
      ((run H (genNK tape C D)).1.zip (run H (genNK tape C D)).2.2.1)[j]? = some x → entAddr x ≠ a := by
    intro j hj x hx he
    rw [split, List.getElem?_append_left hj] at hx
    exact fresh (List.mem_map.mpr ⟨x, List.mem_of_getElem? hx, he⟩)
  have eq := least_index_unique entAddr _ i first.length ((a,u),o) e a ri rf rfl address mi mf
  refine ⟨eq, ?_⟩
  rw [eq] at ri
  exact Option.some.inj (rf.symm.trans ri)

/-- A repeated hit cannot be summed once per submission and bounded by a
single address charge without an additional multiplicity condition. -/
theorem repeated_hit_sum_exceeds_address_charge :
    ([1, 1] : List ℚ).sum > fscore (fun x : Nat => x) (fun _ => (1 : ℚ)) [] [0, 0] := by
  norm_num [fscore]

#print axioms classified_reader_eq_first
#print axioms repeated_hit_sum_exceeds_address_charge
end AspisRR.Round252
end
