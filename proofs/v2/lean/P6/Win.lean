import P6.Merkle
import P6.Data
import P4.Transform

noncomputable section
namespace V2.Sound.RO.Metered
open IOP
open scoped Classical V2.Sound.Concrete

variable {P X : Type} (D : Geometry M F G)
local notation "m" => Record.excluded
local notation "S" => Game D m
variable (layout : Layout M F G P) (scan : Scan)

def recover (u : Submission D P X) :=
  let t := collect layout u.roots
  let T := fill layout u.messages t.1
  let r := Dense.Metered.run (Dense.Metered.data D T u.w u.perm u.air) scan
  (r.1,r.2,t.2)

theorem counts (u : Submission D P X) :
    (recover D layout scan u).2.1.bounded ∧
    (recover D layout scan u).2.2 ≤ comparisons u.roots :=
  ⟨(Dense.Metered.runSpec _ _).2,count _ _⟩

variable (submit : Log P X → Submission D P X → Prop)
  (sample : Sampler (Game D Record.excluded) X)
  (book : Book (Game D Record.excluded) P X)

def win (l : Log P X) : Prop :=
  ∃ u, submit l u ∧ Paths D m u.w layout u.roots u.leaves l ∧
    Accept D u.A m (fill layout u.messages u.leaves) u.w ∧
    ¬ ∃ a, (recover D layout scan u).1 = some a ∧ Valid u.air a

theorem same (C : Codes D) (restore : Restoration D layout submit sample book C)
    (l : Log P X) (ok : Clean (fault S sample book) l)
    (u : Submission D P X) (hs : submit l u)
    (hp : Paths D m u.w layout u.roots u.leaves l)
    (ha : Accept D u.A m (fill layout u.messages u.leaves) u.w) :
    ∃ a, (recover D layout scan u).1 = some a ∧ Valid u.air a ∧
      extract D m (fill layout u.messages (complete layout u.roots)) u.w
        scan u.perm u.air = some a := by
  obtain ⟨rows,reg⟩ := restore.recover l u hs hp (unmarked ok)
  have accept := replace D u.A m u.w layout u.messages u.roots u.leaves ok hp ha
  have he := explained D m sample book l u.w u.A scan u.perm u.air C rows ok reg
  by_contra fail
  apply he
  refine ⟨accept,?_⟩
  rintro ⟨v,a,hv,ea,_,ha'⟩
  obtain ⟨b,eb,valid,hb⟩ := Dense.extract_solution u.A
    (Dense.Metered.agreement D _ u.w u.perm u.air) C rows scan hv
  have eq : a = b := funext fun j => funext fun i =>
    D.b.injective ((ha' j i).trans (hb j i).symm)
  subst a
  apply fail
  refine ⟨b,?_,valid,ea⟩
  dsimp only [recover]
  rw [collects layout u.roots D m u.w ok hp]
  exact (Dense.Metered.runSpec _ _).1.trans eb

theorem excluded (C : Codes D) (restore : Restoration D layout submit sample book C)
    (l : Log P X) (ok : Clean (fault S sample book) l) :
    ¬(RO.win D layout scan submit l ∨ win D layout scan submit l) := by
  rintro (e|⟨u,hs,hp,ha,hx⟩)
  · exact extractable D layout scan submit sample book C restore l ok e
  obtain ⟨a,h,v,_⟩ := same D layout scan submit sample book C restore l ok u hs hp ha
  exact hx ⟨a,h,v⟩

theorem transform [Fintype X] [Nonempty X]
    (C : Codes D) (restore : Restoration D layout submit sample book C)
    (bch : BCH25_Theorem_4_6 G)
    (b : Test → ℚ) (nonneg : ∀ i, 0 ≤ b i)
    (density : ∀ i, Density (sample i) (b i))
    {ε : ℚ} (cap : ∀ i, b i * Sound.cost i ≤ ε) (policy : Policy P X) (Q : ℕ) :
    prob (event fun w => let l := RO.run policy Q [] w
      RO.win D layout scan submit l ∨ win D layout scan submit l) ≤ Q * ε + J Q :=
  budget _ (local_error S sample book b nonneg density (per_stage D bch) cap)
    policy Q (fun l => RO.win D layout scan submit l ∨ win D layout scan submit l)
    (excluded D layout scan submit sample book C restore)

#print axioms counts
#print axioms same
#print axioms excluded
#print axioms transform
end V2.Sound.RO.Metered
