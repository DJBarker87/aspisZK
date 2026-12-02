import GuardBridgeEarlyMGEncode2

/-! D-side initial cube constants from the actual extraL functional. The
coefficient-to-physical-row permutation is left visible, not identified with
coverage_tau by an added dictionary hypothesis. -/
noncomputable section
namespace PTOP.GuardBridgeEarlyDCube3
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.GuardBridgeEarlySuffix2
open scoped BigOperators
variable {F : Type*} [Field F]

theorem cube_const (n : Nat) (c : F) : cube n (fun _ : List F => c)=(2:F)^n*c := by
  induction n with
  | zero => simp [cube]
  | succ n ih => rw [cube,ih,pow_succ]; ring

theorem cube_index (n : Nat) (i : Fin n) (f : F → F) :
    cube n (fun x => f (x.getD i.val 0)) = (2:F)^(n-1)*(f 0+f 1) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change cube (n+1) (fun x => f (x.getD 0 0)) = _
      rw [cube]
      change cube n (fun _ => f 0)+cube n (fun _ => f 1) = _
      rw [cube_const,cube_const]
      simp only [Nat.add_sub_cancel]
      ring
    · cases n with
      | zero => exact Fin.elim0 j
      | succ n =>
        rw [cube]
        change cube (n+1) (fun x => f (x.getD j.val 0))+
          cube (n+1) (fun x => f (x.getD j.val 0)) = _
        rw [ih j]
        simp only [Nat.add_sub_cancel]
        rw [pow_succ]
        ring

theorem cube_monomial_ten (i : Fin 10) (k : Nat) :
    cube 10 (fun x : List F => (x.getD i.val 0)^k) =
      if k=0 then 1024 else 512 := by
  rw [cube_index 10 i (fun z : F => z^k)]
  by_cases h : k=0
  · subst k; norm_num
  · norm_num [h,zero_pow h]

theorem cube_sum {I : Type*} (s : Finset I) (f : I → List F → F) (n : Nat) :
    cube n (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, cube n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cube_zero]
  | @insert i s hi ih => simp [Finset.sum_insert,hi,cube_add,ih]

theorem extra_single {n r : Nat} (order : Fin r ≃ (Fin n → Bool))
    (first : Fin 56 → Fin r) (row : Fin n → Bool) (v a b : F) :
    extraL (extraCoefficients order first) a b (Pi.single row v) =
      ∑ i : Fin 28,
        ((if order (first ⟨i.val,by omega⟩)=row then v else 0)*a^i.val+
        (if order (first ⟨28+i.val,by omega⟩)=row then v else 0)*b^i.val) := by
  classical
  simp [extraL,extraCoefficients,coefficient,Pi.single_apply]

/-- Exactly the 1024/512 constants in coverage_d_semantics, expressed with
the ACTUAL order/first coefficient lookup. No transport equation is assumed. -/
theorem cube_extra_single {r : Nat} (order : Fin r ≃ (Fin 10 → Bool))
    (first : Fin 56 → Fin r) (row : Fin 10 → Bool) (v : F) :
    cube 10 (fun x => extraL (extraCoefficients order first)
      (x.getD 8 0) (x.getD 9 0) (Pi.single row v)) =
      ∑ i : Fin 28,
        ((if order (first ⟨i.val,by omega⟩)=row then v else 0)+
        (if order (first ⟨28+i.val,by omega⟩)=row then v else 0))*
          (if i.val=0 then 1024 else 512) := by
  classical
  simp_rw [extra_single]
  rw [cube_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [cube_add,cube_mul,cube_mul]
  have h8 : cube 10 (fun x : List F => (x.getD 8 0)^i.val) =
      if i.val=0 then 1024 else 512 :=
    cube_monomial_ten (F:=F) ⟨8,by omega⟩ i.val
  have h9 : cube 10 (fun x : List F => (x.getD 9 0)^i.val) =
      if i.val=0 then 1024 else 512 :=
    cube_monomial_ten (F:=F) ⟨9,by omega⟩ i.val
  rw [h8,h9]
  ring

#print axioms cube_const
#print axioms cube_index
#print axioms cube_monomial_ten
#print axioms cube_sum
#print axioms extra_single
#print axioms cube_extra_single
end PTOP.GuardBridgeEarlyDCube3
