import P8.Degree

noncomputable section
namespace V2.Sound.IOP.Payment.Degree
open scoped Classical V2.Sound.Concrete

def Vector (n : ℕ) (v : F → State) := ∀ j, Degree n (fun t => v t j)
variable {v c : F → State} {n : ℕ}

theorem packD (h : Vector n v) (g : ℕ) : Degree n (fun t => pack (v t) g) :=
  sum _ (fun _ => scale _ (h _))

theorem externalD (h : Vector n v) : Vector n (fun t => external (v t)) := by
  let mix := fun t i =>
    let j := 4*(i/4)
    let a := v t j
    let b := v t (j+1)
    let c := v t (j+2)
    let d := v t (j+3)
    match i%4 with
    | 0 => 2*a+3*b+c+d
    | 1 => a+2*b+3*c+d
    | 2 => a+b+2*c+3*d
    | _ => 3*a+b+c+2*d
  have hm : Vector n mix := by
    intro i
    dsimp only [mix]
    split <;> repeat first | apply add | apply scale | exact h _
  intro i
  exact (hm i).add (sum _ fun j : Fin 6 => hm (4*j.val+i%4))

theorem extStep (hc : Vector n c) (hv : Vector n v) :
    Vector (n*5) (fun t => externalRound (c t) (v t)) :=
  externalD (fun j => ((hv j).add (hc j)).pow 5)

theorem intStep {a u : F → F} (ha : Degree n a) (hu : Degree n u)
    (hv : Vector (n*5) v) :
    Vector (n*5) (fun t => internalRound (a t) (v t) (u t)) := by
  let y := fun t i => if i = 0 then (u t + a t)^5 else v t i
  have hy : Vector (n*5) y := by
    intro j
    unfold y
    split
    · exact (hu.add ha).pow 5
    · exact hv j
  have hs : Degree (n*5) (fun t => ∑ j : Fin 24, y t j.val) := sum _ fun j => hy j.val
  intro i
  by_cases e : i = 0
  · subst i; exact hs.sub (scale 2 (hy 0))
  · simp only [internalRound,if_neg e]
    exact hs.add (scale _ (hv i))

theorem widen {k : ℕ} (h : Vector n v) (le : n ≤ k) : Vector k v :=
  fun j => (h j).weaken le

theorem quadD (hc : Vector 1 c) (hv : Vector 1 v) :
    Vector 5 (fun t => (fourRounds (c t) (v t)).1) ∧
    Vector 5 (fun t => (fourRounds (c t) (v t)).2) := by
  have h := widen hv (by decide : 1 ≤ 5)
  have a := intStep (hc 0) (hv 0) h
  have b := intStep (hc 1) (hv 24) a
  have d := intStep (hc 2) (hv 25) b
  refine ⟨intStep (hc 3) (hv 26) d,?_⟩
  intro i
  cases i with
  | zero => exact (h 24).sub (a 0)
  | succ i =>
    cases i with
    | zero => exact (h 25).sub (b 0)
    | succ i =>
      cases i with
      | zero => exact (h 26).sub (d 0)
      | succ i => exact const 0

theorem localD (r : Point) (i : Fin 10) :
    Vector (if i.val < 6 then 0 else 1) (fun t => localSelector (Function.update r i t)) := by
  intro k
  unfold localSelector
  apply oneVariable (fun j : Fin 4 => ⟨6+j.val,by omega⟩) _ i
  · exact fun j => chooseSide _ (atVar _ _ _)
  · intro j hj
    rw [← hj,if_neg (by simp)]
  · intro a b h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem blockD (r : Point) (i : Fin 10) :
    Degree (if i.val < 6 then 1 else 0) (fun t => block (Function.update r i t)) := by
  unfold block
  apply sum
  intro k
  unfold blockSelector
  apply oneVariable (fun j : Fin 6 => ⟨j.val,by omega⟩) _ i
  · exact fun j => chooseSide _ (atVar _ _ _)
  · intro j hj
    rw [← hj,if_pos j.isLt]
  · intro a b h
    exact Fin.ext (congrArg (@Fin.val 10) h)

set_option maxRecDepth 2048 in
theorem roundD {z y x : F → State} (r : Point) (i : Fin 10) (hz : Vector 1 z)
    (hy : Vector 10 y) (hx : Vector 1 x) (g : ℕ) :
    Degree 26 (fun t => evaluatePoseidon24Quad (localSelector (Function.update r i t))
      (block (Function.update r i t)) (z t) (y t) (x t) g) := by
  let l := fun t => localSelector (Function.update r i t)
  have hl := localD r i
  have h : Vector 1 l := widen hl (by split <;> decide)
  have he (d) : Vector 1 (fun t => fullRC (l t) d) :=
    fun _ => (((h 1).right _).add ((h 9).right _)).add ((h 10).right _)
  have hq : Vector 1 (fun t => quadRC (l t)) :=
    fun _ => ((((h 2).right _).add ((h 3).right _)).add ((h 4).right _)).add ((h 5).right _)
  have hd : Vector 1 (fun t => doubleRC (l t)) :=
    fun _ => (((h 6).right _).add ((h 7).right _)).add ((h 8).right _)
  have start : Vector 1 (fun t j => if j < 14 then z t j + x t j else z t j) := by
    intro j; dsimp only; split
    · exact (hz j).add (hx j)
    · exact hz j
  have lead : Vector 25 (fun t => (step 0 (z t) (x t)).1) :=
    extStep (c := fun _ => extRC 1) (fun _ => const _)
      (extStep (c := fun _ => extRC 0) (fun _ => const _) (externalD start))
  have dbl : Vector 25 (fun t => twoRounds (doubleRC (l t)) (z t)) := by
    have u := intStep (hd 0) (hz 0) (widen hz (by decide))
    exact intStep ((hd 1).weaken (by decide : 1 ≤ 5)) (u 0) (widen u (by decide))
  have target := packD (widen hy (by decide : 10 ≤ 25)) g
  have fullD := extStep (widen (he 1) (by decide : 1 ≤ 5)) (extStep (he 0) hz)
  have q := quadD hq hz
  have w := (((hl 2).add (hl 3)).add (hl 4)).add (hl 5)
  unfold evaluatePoseidon24Quad
  split
  · exact ((blockD r i).mul
      ((((hl 0).mul (target.sub (packD lead g))).add
        ((((hl 1).add (hl 9)).add (hl 10)).mul (target.sub (packD fullD g)))).add
        (w.mul (target.sub (packD (widen q.1 (by decide)) g))) |>.add
        ((((hl 6).add (hl 7)).add (hl 8)).mul (target.sub (packD dbl g))))).weaken
          (by split <;> decide)
  · exact ((blockD r i).mul (w.mul (packD q.2 0))).weaken (by split <;> decide)

#print axioms externalD
#print axioms quadD
#print axioms roundD
end V2.Sound.IOP.Payment.Degree
