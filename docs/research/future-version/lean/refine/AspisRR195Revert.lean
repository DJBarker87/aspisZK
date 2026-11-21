import AspisRR195Presample

/-! Round 195, item 1 (fresh answers): the oracle `Hh H tau m` is the pre-sampled
oracle of `tau` with the answers at the derivation addresses of call `m`
reverted to the background oracle. It does not depend on coordinate `m` of `tau`
(`Hh_update`), so the view before call `m` under it, `What`, is a function of the
other coordinates (`What_update`). The view before call `m` under the pre-sampled
oracle itself is `What` unless an entry of `What` is a derivation address of call
`m` (`view_eq_of_no_hit`). Every log entry of a view is consistent with its
oracle. Nothing restricts what the adversary submits or queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round195
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round193 AspisRR.Round194
attribute [local instance] Classical.propDecidable

/-- Derivation addresses of two different tapes, for two calls below 256 and two
positions below 262144, coincide only for the same call and position. -/
theorem deriveN_inj2 (tape tape' : Nat → State) (a b i j : Nat) (ha : a < 256) (hb : b < 256)
    (hi : i < 262144) (hj : j < 262144) (eq : deriveN tape a i = deriveN tape' b j) :
    a = b ∧ i = j := by
  have suffix := congrArg (fun x : Bytes => (x.drop (Round84.privateTag 6).length).take 32) eq
  have same : Round157.salt (baseN a) i = Round157.salt (baseN b) j := by
    apply ReadScope.bytes_injective
    have take32 (s : State) : (bytes s).take 32 = bytes s := by
      rw [← bytes_length s,List.take_length]
    simpa only [deriveN,List.append_assoc,List.drop_left,List.take_append,bytes_length,
      Nat.sub_self,Nat.zero_sub,List.take_zero,List.append_nil,List.nil_append,take32] using suffix
  have pos := Round157.salt_position _ _ i j (by omega) (by omega) same
  have byte3 := congrArg Fin.val (congrFun same (3 : Fin 32))
  simp [Round157.salt, baseN] at byte3
  exact ⟨by omega, pos⟩

/-- Every log entry of the view before call `m` is consistent with the oracle. -/
theorem view_consistent {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (m : Nat) :
    ∀ e ∈ (viewN tape H C m).1, e.2 = H e.1 := by
  intro e he
  obtain ⟨V, lg, _⟩ := genN_canon tape C D H
  obtain ⟨r, hr⟩ := before_prefix m (cb tape H C)
  have mem : e ∈ (run H (genN tape C D)).1 := by
    rw [lg]
    apply List.mem_append_left
    rw [hr, List.flatMap_append]
    exact List.mem_append_left _ he
  have eq : (run H (genN tape C D)).1 = (eval H (erase (genN tape C D))).1 :=
    congrArg Prod.fst (run_projection H (genN tape C D))
  rw [eq] at mem
  exact FS.eval_consistent H _ e mem

/-- The address is a derivation address of call `m` for the tape of `tau`. -/
def inD {n : Nat} (τ : Fin n → Coord) (m : Nat) (x : Bytes) : Prop :=
  ∃ i : Fin KK, x = deriveN (tapeOf τ) m i

/-- The pre-sampled oracle with the answers at call `m`'s derivation addresses
reverted to the background oracle. -/
def Hh {n : Nat} (H : Bytes → State) (τ : Fin n → Coord) (m : Nat) : Bytes → State :=
  fun x => if inD τ m x then H x else Ktau H τ x

theorem tapeOf_update_ne {n : Nat} (τ : Fin n → Coord) (m : Fin n) (c : Coord) (j : Nat)
    (hj : j ≠ m.val) : tapeOf (Function.update τ m c) j = tapeOf τ j := by
  simp only [tapeOf, extTape]
  by_cases hjn : j < n
  · rw [dif_pos hjn, dif_pos hjn]
    have : (⟨j, hjn⟩ : Fin n) ≠ m := fun e => hj (congrArg Fin.val e)
    simp [Function.update_of_ne this]
  · rw [dif_neg hjn, dif_neg hjn]

theorem tapeOf_update_at {n : Nat} (τ : Fin n → Coord) (m : Fin n) (c : Coord) :
    tapeOf (Function.update τ m c) m.val = c.1 := by
  have := extTape_at (fun j => ((Function.update τ m c) j).1) m
  simp only [tapeOf]
  rw [this]
  simp

theorem Hh_update {n : Nat} (hn : n ≤ 256) (H : Bytes → State) (τ : Fin n → Coord) (m : Fin n)
    (c : Coord) : Hh H (Function.update τ m c) m.val = Hh H τ m.val := by
  funext x
  have dv : ∀ j i, j ≠ m.val →
      deriveN (tapeOf (Function.update τ m c)) j i = deriveN (tapeOf τ) j i :=
    fun j i hj => deriveN_congr _ _ j (tapeOf_update_ne τ m c j hj) i
  unfold Hh
  by_cases h1 : inD τ m.val x
  · by_cases h2 : inD (Function.update τ m c) m.val x
    · rw [if_pos h1, if_pos h2]
    · rw [if_pos h1, if_neg h2]
      apply Ktau_off
      intro j i e
      by_cases hj : (j : Nat) = m.val
      · exact h2 ⟨i, by rw [← hj]; exact e⟩
      · obtain ⟨i0, e0⟩ := h1
        rw [dv j i hj] at e
        have := deriveN_inj2 (tapeOf τ) (tapeOf τ) m.val j i0 i (by omega) (by omega)
          i0.isLt i.isLt (e0.symm.trans e)
        exact hj this.1.symm
  · by_cases h2 : inD (Function.update τ m c) m.val x
    · rw [if_pos h2, if_neg h1]
      symm
      apply Ktau_off
      intro j i e
      by_cases hj : (j : Nat) = m.val
      · exact h1 ⟨i, by rw [← hj]; exact e⟩
      · obtain ⟨i0, e0⟩ := h2
        have := deriveN_inj2 (tapeOf τ) (tapeOf (Function.update τ m c)) j m.val i i0
          (by omega) (by omega) i.isLt i0.isLt (e.symm.trans e0)
        exact hj this.1
    · rw [if_neg h2, if_neg h1]
      by_cases ex : ∃ (j : Fin n) (i : Fin KK), x = deriveN (tapeOf τ) j i
      · obtain ⟨j, i, e⟩ := ex
        have hj : (j : Nat) ≠ m.val := by
          intro hj
          exact h1 ⟨i, by rw [← hj]; exact e⟩
        have jm : j ≠ m := fun h => hj (congrArg Fin.val h)
        have a1 : Ktau H (Function.update τ m c) x = (Function.update τ m c j).2 i := by
          rw [e, ← dv j i hj]; exact Ktau_at hn H _ j i
        have a2 : Ktau H τ x = (τ j).2 i := by rw [e]; exact Ktau_at hn H τ j i
        rw [a1, a2, Function.update_of_ne jm]
      · push_neg at ex
        rw [Ktau_off H τ x ex]
        apply Ktau_off
        intro j i e
        by_cases hj : (j : Nat) = m.val
        · exact h2 ⟨i, by rw [← hj]; exact e⟩
        · exact ex j i (by rw [← dv j i hj]; exact e)

/-- The view before call `m` under `Hh`. -/
def What {n m : Nat} (C : CampN m) (H : Bytes → State) (τ : Fin n → Coord) (j : Nat) :
    List (Bytes × State) × List VisitTrace.Origin :=
  viewN (tapeOf τ) (Hh H τ j) C j

theorem What_update {n m : Nat} (hn : n ≤ 256) (C : CampN m) (H : Bytes → State)
    (τ : Fin n → Coord) (j : Fin n) (c : Coord) :
    What C H (Function.update τ j c) j.val = What C H τ j.val := by
  unfold What
  rw [Hh_update hn H τ j c]
  exact viewN_congr _ _ _ C j.val (fun k hk => tapeOf_update_ne τ j c k (by omega))

/-- Unless an entry of `What` is a derivation address of call `m`, the view before
call `m` under the pre-sampled oracle is `What`. -/
theorem view_eq_of_no_hit {n m : Nat} (C : CampN m) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (τ : Fin n → Coord) (j : Nat)
    (nohit : ∀ e ∈ (What C H τ j).1, ¬ inD τ j e.1) :
    viewN (tapeOf τ) (Ktau H τ) C j = What C H τ j := by
  unfold What
  symm
  apply viewN_oracle (tapeOf τ) (tapeOf τ) (Hh H τ j) (Ktau H τ) C j (fun _ _ => rfl)
  intro e he
  have cons := view_consistent (tapeOf τ) C D (Hh H τ j) j e he
  have h : Hh H τ j e.1 = Ktau H τ e.1 := by
    unfold Hh; rw [if_neg (nohit e he)]
  rw [cons, h]

#print axioms deriveN_inj2
#print axioms view_consistent
#print axioms Hh_update
#print axioms What_update
#print axioms view_eq_of_no_hit
end AspisRR.Round195
end
