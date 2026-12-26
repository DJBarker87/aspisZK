import extract8.Selection

noncomputable section
namespace V2Model.Extract8.Selection
open V2Model.FG V2Model.FG.Routed V2Model.FG.Chain V2Model.Redirect3 V2Model.B3 V2Model.B3.Hist
open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2 V2.Sound.RO
open V2Model.Extract7
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

def select (S : Finset Tail) (d : Tail) (a : V2.Redirect2.Key) :=
  pad (h := 1) 0 (if D1.part a ∈ S then D1.part a else d) 0

theorem image (S : Finset Tail) (d : Tail) (hd : d ∈ S) :
    Set.range (D1.part ∘ select S d) = (S : Set Tail) := by
  have p (u : Tail) : D1.part (pad (h := 1) 0 u 0) = u := part_pad (h := 1) 0 u
  ext a
  constructor
  · rintro ⟨b,rfl⟩
    simp only [Function.comp_apply,select,p,Finset.mem_coe]
    split <;> assumption
  · intro ha
    refine ⟨pad (h := 1) 0 a 0,?_⟩
    simp only [Function.comp_apply,select,p,ite_eq_left (show a ∈ S from ha)]

theorem forget {A B : Type} (μ : PMF A) (ν : PMF B) (p : A → Prop) :
    mass (μ.bind fun x => ν.map (Prod.mk x)) (fun z => p z.1) = mass μ p := by
  unfold V2.Campaign.mass
  rw [PMF.map_bind]
  simp only [PMF.map_comp,Function.comp_def]
  congr 1
  rw [← PMF.bind_pure_comp]
  apply congrArg (PMF.bind μ)
  funext x
  exact PMF.map_const ν (decide (p x))

private theorem oneCard {A : Type} [Fintype A] (s : Finset A) :
    (V2.Sound.event (fun u : Fin 1 → A => u 0 ∈ s)).card = s.card := by
  apply Finset.card_bij (fun x _ => x 0)
  · intro x hx
    simp only [V2.Sound.event,Finset.mem_filter] at hx
    exact hx.2
  · exact fun _ _ _ _ e => (Equiv.funUnique (Fin 1) A).injective e
  · exact fun a ha => ⟨fun _ => a,by simp [V2.Sound.event,ha],rfl⟩

theorem frequency (S : Finset Tail) (d : Tail) (hd : d ∈ S) :
    mass (Live.simTapeJoint (Extract7.keys 1) 0 0) (fun z =>
      Ideal.matchKey (projKeys z.1) (candidates (output (select S d) z))) =
    S.card / (V2.Sound.p : ℝ)^6 := by
  let E := fun a : Accounts 1 => a 0 ∈ S
  have eq : (fun z => Ideal.matchKey (projKeys z.1) (candidates (output (select S d) z))) =
      (fun z : Sample 1 0 0 => E (projKeys z.1)) := by
    funext z
    apply propext
    rw [event]
    have p (u : Tail) : D1.part (pad (h := 1) 0 u 0) = u := part_pad (h := 1) 0 u
    change _ ↔ D1.part (z.1 0) ∈ S
    rw [select,p]
    by_cases hm : D1.part (z.1 0) ∈ S
    · rw [ite_eq_left hm]
      exact iff_of_true rfl hm
    · rw [ite_eq_right hm]
      exact iff_of_false (fun h => hm (h ▸ hd)) hm
  have card : (V2.Sound.event E).card = S.card := by
    exact oneCard S
  rw [eq]
  have aux : mass (Live.simTapeJoint (Extract7.keys 1) 0 0)
      (fun z => E (projKeys z.1)) = mass (Extract7.keys 1) (fun x => E (projKeys x)) := by
    exact forget (Extract7.keys 1) (simWorldLaw v2EquivF_comp 0 0) (fun x => E (projKeys x))
  rw [aux,marginal,card,Fintype.card_congr (Equiv.funUnique (Fin 1) Tail),limbs,Nat.cast_pow]

/-- A contrasting instance with a key-dependent output in every slot. -/
def twice (a : V2.Redirect2.Key) := a + a

theorem separateTwice {O : Type} {m : ℕ} {c : Reader m 1 O} (path : Plan c)
    (guess : Ideal.Guess (PubView m 1) O Tail 1) :
    Local path guess (output twice) := by
  intro w _ i j x y a b hx hy eq
  have value (u : Keys 1) (v : Tail) (e : candidates (output twice (u,w)) i = some v) :
      v = projKeys u j + projKeys u j := by
    rw [Subsingleton.elim j 0]
    have he := congrArg (Option.map D1.part) (correct twice (u,w) i).2.2.2
    rw [Option.map_map] at he
    exact Option.some.inj (e.symm.trans he)
  have ha := value x a hx.2.1
  have hb := value y b hy.2.1
  have diff := congrFun (congrArg (fun z => projKeys z) eq) j
  simp only [map_sub,Pi.sub_apply,part_pad,ha,hb,sub_add_cancel_left] at diff
  have ab : a = b := by rw [ha,hb,neg_inj.mp diff]
  rw [ab] at eq
  exact sub_left_injective eq

#print axioms image
#print axioms forget
#print axioms frequency
#print axioms separateTwice
end V2Model.Extract8.Selection
