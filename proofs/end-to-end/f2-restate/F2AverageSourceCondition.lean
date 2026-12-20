import F2AverageSourceRows

/-! Normalize the exact ready portion of a finite preparation law.
Retain zero-weight list entries. The zero-ready case needs no witness. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Source
open Classical F2Morning HonestCall ManySpend.FiniteLaw
open ManySpend.RrFinalM2 (tableLawExp)

variable {E I : Type}

def weight (prep : Law (Except E I)) := ((preparedWeights prep.weights).map Prod.snd).sum

theorem included (ws : List (Except E I × ℚ)) (z : I × ℚ)
    (h : z ∈ preparedWeights ws) : (Except.ok z.1,z.2) ∈ ws := by
  induction ws with
  | nil => contradiction
  | cons x xs ih =>
    rcases x with ⟨_|a,p⟩
    · exact List.mem_cons_of_mem _ (ih h)
    · rcases List.mem_cons.mp h with rfl|ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih ht)

def scaled (ws : List (I × ℚ)) (w : ℚ) :=
  ws.map fun z => (z.1,z.2 / w)

theorem scale_expect (ws : List (I × ℚ)) (w : ℚ) (g : I → ℚ) :
    listExpect (scaled ws w) g = listExpect ws g / w := by
  induction ws with
  | nil => simp [listExpect,scaled]
  | cons x xs ih =>
    simp only [listExpect,scaled,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem one (ws : List (I × ℚ)) :
    listExpect ws (fun _ => 1) = (ws.map Prod.snd).sum := by
  simp [listExpect]

variable (prep : Law (Except E I))

def readyLaw (hw : 0 < weight prep) : Law I where
  weights := scaled (preparedWeights prep.weights) (weight prep)
  nonnegative := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact div_nonneg (prep.nonnegative _ (included _ y hy)) hw.le
  normalized := by
    rw [← one,scale_expect,one]
    exact div_self hw.ne'

theorem ready_identity (hw : 0 < weight prep) (g : I → ℚ) :
    listExpect (preparedWeights prep.weights) g =
      weight prep * tableLawExp (readyLaw prep hw) g := by
  change _ = weight prep * listExpect (scaled (preparedWeights prep.weights) (weight prep)) g
  rw [scale_expect,mul_div_cancel₀ _ hw.ne']

theorem ready_zero (hw : ¬ 0 < weight prep) (g : I → ℚ) :
    listExpect (preparedWeights prep.weights) g = 0 := by
  have h : ∀ z ∈ preparedWeights prep.weights, 0 ≤ z.2 :=
    fun z hz => prep.nonnegative _ (included _ z hz)
  unfold weight at hw
  generalize preparedWeights prep.weights = ws at *
  induction ws with
  | nil => rfl
  | cons z zs ih =>
    have hz := h z List.mem_cons_self
    have ht : ∀ y ∈ zs, 0 ≤ y.2 := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hs : 0 ≤ (zs.map Prod.snd).sum := by
      apply List.sum_nonneg
      intro q hq
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
      exact ht y hy
    simp only [List.map_cons,List.sum_cons] at hw
    have he : z.2 = 0 := by linarith
    have hi := ih (by linarith) ht
    simp only [listExpect,List.map_cons,List.sum_cons,he,zero_mul,zero_add]
    exact hi

theorem split_mass {D : I → Type} (L : ∀ i, Law (D i))
    (abort : E → Prop) (win : ∀ i, D i → Prop) :
    (preparationJointLaw prep L).mass (fun ω => preparationTest abort win ω.1 ω.2) =
      prep.mass (fun out => match out with
        | .error e => abort e
        | .ok _ => False) +
      if hw : 0 < weight prep then
        weight prep * tableLawExp (readyLaw prep hw) (fun i => (L i).mass (win i))
      else 0 := by
  rw [preparation_event_mass]
  split
  · rename_i hw
    exact congrArg (_ + ·) (ready_identity prep hw _)
  · exact congrArg (_ + ·) (ready_zero prep (by assumption) _)

#print axioms split_mass
#print axioms included
#print axioms scale_expect
#print axioms one
#print axioms ready_identity
#print axioms ready_zero
end AspisE2E.F2Average.Source
