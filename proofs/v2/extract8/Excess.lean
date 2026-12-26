import extract8.Accepted

noncomputable section
namespace V2Model.Extract8
open V2Model.FG V2Model.FG.Routed V2Model.FG.Chain V2Model.Redirect3 V2Model.B3 V2Model.B3.Hist
open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2 V2.Sound.RO
open V2Model.Extract7
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {I V O : Type} {h n r k m t : ℕ} {c : Reader m h O}
    (path : Plan c) (guess : Ideal.Guess (PubView m h) O Tail k)
    (out : Sample h n r → Answers k)

/-- Order the keys independently of the experiment. Count a sampled key
once if any of its differences has an earlier preimage in the same slot.
The definition makes no test for a zero difference. -/
def duplicate (z : Sample h n r) :=
  ∃ i j a y b, unlisted path guess out z.2 z.1 i a ∧ unlisted path guess out z.2 y i b ∧
    z.1 - pad j a = y - pad j b ∧ Fintype.equivFin (Keys h) y < Fintype.equivFin (Keys h) z.1

def excess :=
  mass (Live.simTapeJoint (Extract7.keys h) n r) (duplicate path guess out)

private def keep (z : Sample h n r) : Answers k :=
  if duplicate path guess out z then fun _ => none else out z

theorem retained : Local path guess (keep path guess out) := by
  intro w _ i j x y a b hx hy eq
  have orig (u : Keys h) (d : Tail)
      (e : unlisted path guess (keep path guess out) w u i d) :
      unlisted path guess out w u i d ∧ ¬ duplicate path guess out (u,w) := by
    obtain ⟨ok,got,miss⟩ := e
    unfold Extract7.candidates keep at got
    split at got
    · contradiction
    · exact ⟨⟨ok,got,miss⟩,by assumption⟩
  obtain ⟨ax,nx⟩ := orig _ _ hx
  obtain ⟨ay,ny⟩ := orig _ _ hy
  let e := Fintype.equivFin (Keys h)
  rcases lt_trichotomy (e x) (e y) with lt | same | gt
  · exact (ny ⟨i,j,b,x,a,ay,ax,eq.symm,lt⟩).elim
  · exact e.injective same
  · exact (nx ⟨i,j,a,y,b,ax,ay,eq,gt⟩).elim

theorem zero (sep : Local path guess out) : excess path guess out = 0 := by
  apply le_antisymm _ (by unfold excess V2.Campaign.mass V2.ZK.yes; positivity)
  unfold excess V2.Campaign.mass Live.simTapeJoint
  rw [PMF.map_bind]
  simp only [PMF.map_comp]
  change V2.ZK.yes ((Extract7.keys h).bind fun x => (simWorldLaw v2EquivF_comp n r).bind fun w =>
    PMF.pure (decide (duplicate path guess out (x,w)))) ≤ _
  rw [PMF.bind_comm]
  apply yes_bind_le _ _ _ le_rfl
  intro w hw
  have empty : (fun x : Keys h => duplicate path guess out (x,w)) = fun _ => False := by
    funext x
    apply propext
    refine iff_false_intro ?_
    rintro ⟨i,j,a,y,b,hx,hy,eq,lt⟩
    exact lt.ne (congrArg (Fintype.equivFin (Keys h)) (sep w hw i j x y a b hx hy eq).symm)
  change mass (Extract7.keys h) (fun x => duplicate path guess out (x,w)) ≤ _
  rw [empty]
  simp [V2.Campaign.mass,V2.ZK.yes,PMF.map_apply]

private theorem discard {A : Type} (μ : PMF A) (all kept dropped : A → Prop)
    {u v : ℝ} (bound : mass μ kept ≤ u + v)
    (sub : ∀ z, all z → kept z ∨ dropped z) :
    mass μ all ≤ u + (v + mass μ dropped) := by
  rw [← add_assoc]
  exact (splitMass μ all kept dropped sub).trans (add_le_add bound le_rfl)

attribute [local irreducible] duplicate
theorem unrestricted [NeZero h] (paid : Budget c t k) :
    mass (Live.simTapeJoint (Extract7.keys h) n r) (fun z => guessed z.1 (out z)) ≤
      keyCost (h+5*m) h k t 6 + (loss h k + excess path guess out) := by
  have main := charge _ _ (Extract8.route path guess (keep path guess out) paid
    (retained path guess out))
  refine discard (Live.simTapeJoint (Extract7.keys h) n r) (fun z => guessed z.1 (out z))
    (fun z => guessed z.1 (keep path guess out z)) (duplicate path guess out) main ?_
  intro z hz
  by_cases dup : duplicate path guess out z
  · exact .inr dup
  · left
    rw [keep,ite_eq_right dup]
    exact hz

theorem acceptedCost [NeZero h] {Q u : ℕ}
    (g : Game d1 I V h n r k) (send : Submit g)
    (P : ReplayLog (I × Option V) V n r k)
    (valid : ∀ z a, g.accept z a → V2.Sound.IOP.Payment.validPublic a.pay)
    (paid : Budget c (budget Q u n k) k) :
    mass (Live.simTapeJoint (Extract7.keys h) n r) (hit g send P valid) ≤
      keyCost (h+5*m) h k (budget Q u n k) 6 +
        (loss h k + excess path guess (accepted g send P valid)) := by
  refine (yes_pure_decide_le _ _ _ ?_).trans
    (unrestricted path guess (accepted g send P valid) paid)
  exact fun z => (exactEvent g send P valid z).mp

#print axioms retained
#print axioms zero
#print axioms unrestricted
#print axioms acceptedCost
end V2Model.Extract8
