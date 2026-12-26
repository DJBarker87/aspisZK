import P9.History

noncomputable section
namespace V2.Sound.RO.Exchange.Strict.Sequential
open IOP
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

variable {Q : ℕ} {u : User} {e : Fin orderF ≃ F} {t : Exchange.Trace}
  {D : Geometry M F G} {packing : Packing (v2 e) (Game D Record.excluded)}
  {c : Claim D Q} {l : Log Bytes (Raw (v2 e))}
  (v : Lift e u Q t l) (hr : Read e D packing t c) (ho : ordered t c.script)
  {i : Test} {k : ℕ} (hk : k < arity i)
local notation "S" => Game D Record.excluded
local notation "sample" => grouped (v2 e) S packing
local notation "a" => calls D c v
local notation "path₀" => Absorption.path (a i k)

include ho hk in
theorem remembered (j : Test) (n : ℕ) (hn : n < arity j) (p : prior i k j n)
    (y : (S j).coins) (hy : sample j (v.calls (c.script j n).pos).2 = some y) :
    drawAt D sample path₀ j n = y := by
  rw [drawAt,foundEarlier v ho hk j n hn p,Option.bind_some]
  simp only [cellAt,hy,Option.getD_some]

include hr ho hk in
theorem semCoin (j : Fin 10) (p : prior i k .masked j.val) :
    (previous D sample path₀ .masked : Fin 10 → F) j = (c.w .masked : Fin 10 → F) j := by
  obtain ⟨y,h,e⟩ := drawn D packing v _ _ (hr.sem j).2
  exact (congrFun (remembered v ho hk _ _ j.isLt p y h) j).trans e

include hr ho hk in
theorem lastCoin (j : Fin 6) (p : prior i k .finalRounds j.val) :
    (previous D sample path₀ .finalRounds : Fin 6 → F) j = (c.w .finalRounds : Fin 6 → F) j := by
  obtain ⟨y,h,e⟩ := drawn D packing v _ _ (hr.last j).2
  exact (congrFun (remembered v ho hk _ _ j.isLt p y h) j).trans e

include hr ho hk in
theorem pastCoin (j : Test) (hj : j.ctorIdx < i.ctorIdx) :
    previous D sample path₀ j = c.w j := by
  by_cases hm : j = .masked
  · subst j; exact funext fun z => semCoin v hr ho hk z (.inl hj)
  by_cases hf : j = .finalRounds
  · subst j; exact funext fun z => lastCoin v hr ho hk z (.inl hj)
  have prev_single : ∀ {X : Type} (D : Geometry M F G) (pick : Sampler (Game D Record.excluded) X)
      (p : List (Cell X)) (j : Test), j ≠ .masked → j ≠ .finalRounds →
      previous D pick p j = drawAt D pick p j 0 := by
    intro X D pick p j hm hf
    cases j <;> first | exact absurd rfl hm | exact absurd rfl hf | rfl
  obtain ⟨y,h,rfl⟩ := drawn D packing v _ _ (hr.single j hm hf).2
  exact (prev_single D sample path₀ j hm hf).trans
    (remembered v ho hk j 0 (by cases j <;> decide) (.inl hj) _ h)

include hr ho hk in
theorem agreement (layout : Layout M F G Bytes) :
    Agrees D (view layout D packing c v i k) i k (whole layout D c v) := by
  refine ⟨?_,?_,?_,?_,pastCoin v hr ho hk,?_,?_⟩
  · intro j n h
    change bodyAt _ _ _ j n = bodies _ _ j n
    unfold bodyAt bodies
    by_cases hn : n < arity j
    · rw [if_pos hn,if_pos hn,located v hr ho hk j n hn h]
      rfl
    · rw [if_neg hn,if_neg hn]
  · exact funext fun x => seen layout v hr ho hk .copy (by cases i <;> decide) (layout.path x)
  · exact fun h => funext fun x => seen layout v hr ho hk .theta h (layout.path x)
  · exact fun h => funext fun x => seen layout v hr ho hk .fold₁ h (layout.foldedPath x)
  · rintro rfl j hj
    exact semCoin v hr ho hk j (.inr ⟨rfl,hj⟩)
  · rintro rfl j hj
    exact lastCoin v hr ho hk j (.inr ⟨rfl,hj⟩)

#print axioms remembered
#print axioms semCoin
#print axioms lastCoin
#print axioms pastCoin
#print axioms agreement
end V2.Sound.RO.Exchange.Strict.Sequential
