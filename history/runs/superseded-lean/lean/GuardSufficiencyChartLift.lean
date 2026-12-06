import GuardSufficiencyChart
import GuardSufficiencyPrefix

/-! The base-field chart stays scheduled over the extension. The two checked
charts then supply the196-dimensional prefix under explicit column identities. -/
noncomputable section
namespace PTOP.GuardSufficiencyChartLift
open PTOP.EndLink PTOP.GuardSufficiencyChart PTOP.GuardSufficiencyPrefix Module
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Pure fold transport, isolated before its use in the scheduled recurrence. -/
theorem fold_transport {A B I : Type*} (F : A → B) (s : A → I → A) (t : B → I → B)
    (commute : ∀ v i, F (s v i) = t (F v) i) :
    ∀ (L : List I) (v : A), F (L.foldl s v) = L.foldl t (F v)
  | [], _ => rfl
  | i::L, v => by rw [List.foldl_cons,List.foldl_cons,fold_transport F s t commute L,commute]

variable {f E : Type*} [Field f] [Field E] {n : Nat}

/-- Field embedding preserves the scheduled nonzero pivot. -/
theorem pivot_map_nonzero (σ : f →+* E) {x : f} (hx : x ≠ 0) : σ x ≠ 0 :=
  (map_ne_zero σ).mpr hx

/-- No extra challenge premise is needed to lift a passed base-field chart. -/
theorem scheduled_map (σ : f →+* E) (cols : Fin n → Fin n → f)
    (passed : scheduledChart cols) : scheduledChart (fun d j => σ (cols d j)) := by
  obtain ⟨piv,hpiv⟩ := passed
  refine ⟨fun d j => σ (piv d j),?_⟩
  intro d
  let F := fun v : Fin n → f => fun j => σ (v j)
  let s := fun (v : Fin n → f) (p : Fin d.val) =>
    fun j => if p.val ≤ j.val then v j - v ⟨p.val,by omega⟩ * piv ⟨p.val,by omega⟩ j else v j
  let t := fun (v : Fin n → E) (p : Fin d.val) =>
    fun j => if p.val ≤ j.val then v j - v ⟨p.val,by omega⟩ * σ (piv ⟨p.val,by omega⟩ j) else v j
  let w := (List.finRange d.val).foldl s (cols d)
  let we := (List.finRange d.val).foldl t (F (cols d))
  have hc : ∀ v p, F (s v p) = t (F v) p := by
    intro v p
    funext j
    dsimp [F,s,t]
    split_ifs <;> simp only [map_sub,map_mul]
  have hw : F w = we := fold_transport F s t hc _ _
  have hj (j : Fin n) : we j = σ (w j) := congrFun hw.symm j
  have hpass : w d ≠ 0 ∧ piv d = fun j =>
      if d.val ≤ j.val then (w d)⁻¹*w j else w j := hpiv d
  change we d ≠ 0 ∧ (fun j => σ (piv d j)) =
    fun j => if d.val ≤ j.val then (we d)⁻¹ * we j else we j
  constructor
  · rw [hj]
    exact pivot_map_nonzero σ hpass.1
  · funext j
    rw [congrFun hpass.2 j]
    split_ifs <;> simp only [map_mul,map_inv₀,hj]

/-- Both actual abstract charts give prefix rank196. The source directions are
low-coefficient unit columns; AddedEval0Entries/AddedEval1Entries are exactly
where the native basis/permutation/evaluation attachment must be supplied. -/
theorem prefix_rank196_from_charts (σ : f →+* E) (a0 a1 : Fin 3 → E)
    (eval0 : Four (B E) →ₗ[E] (Fin 22 → E))
    (eval1 : B E →ₗ[E] (Fin 22 → E))
    (directions0 : Fin 22 → Four (B E)) (directions1 : Fin 22 → B E)
    (cols0 cols1 : Fin 22 → Fin 22 → f)
    (AddedEval0Entries : ∀ d, eval0 (directions0 d) = fun j => σ (cols0 d j))
    (AddedEval1Entries : ∀ d, eval1 (directions1 d) = fun j => σ (cols1 d j))
    (passed0 : scheduledChart cols0) (passed1 : scheduledChart cols1) :
    finrank E (prefixMap a0 a1 eval0 eval1).range = 196 :=
  prefix_rank196 a0 a1 eval0 eval1
    (evaluation_onto eval0 directions0 _ AddedEval0Entries (scheduled_map σ cols0 passed0))
    (evaluation_onto eval1 directions1 _ AddedEval1Entries (scheduled_map σ cols1 passed1))

#print axioms fold_transport
#print axioms scheduled_map
#print axioms prefix_rank196_from_charts
end PTOP.GuardSufficiencyChartLift
