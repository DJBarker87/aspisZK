import P6.Paths

open scoped Classical V2.Sound.Concrete
noncomputable section
namespace V2.Sound.RO.Exchange
open IOP

structure RecordBytes where
  data : Bytes
  state : Digest
  root : Digest

def acceptedRecord (t : Exchange.Trace) (i : Test) (r : RecordBytes) :=
  36 ≤ r.data.length ∧ parse r.data = .ask i 0 r.data r.state r.root ∧
  ∃ y, (r.data,y) ∈ t

variable {Q : ℕ} {u : User} {e : Fin orderF ≃ F} {t : Exchange.Trace}
  {l : Log Bytes (Raw (v2 e))} (v : Lift e u Q t l)

include v in
theorem absorb {i : Test} {r : RecordBytes} (a : acceptedRecord t i r) :
    ∃ root : Root Bytes (Raw (v2 e)), root.absorbed l i ∧ root.digest = r.root ∧
    root.payload = r.data ∧ root.state = r.state := by
  obtain ⟨len,parseEq,_,hit⟩ := a
  obtain ⟨pre,z,logged⟩ := ordinary v hit len
  rw [parseEq] at logged
  exact ⟨⟨pre,_,_,_,_,z⟩,logged,rfl,rfl,rfl⟩

variable (D : Geometry M F G) (layout : Layout M F G Bytes)
    (w : Coins D Record.excluded) (leaves : Leaves Bytes)

include v in
theorem bytePaths (a b c : RecordBytes) (first : acceptedRecord t .copy a)
    (second : acceptedRecord t .theta b) (folded : acceptedRecord t .fold₁ c)
    (opened : ∀ j : Fin 21, let i := index D Record.excluded w j
      Checked t a.root (layout.path i) (leaves.first i) ∧
      Checked t b.root (layout.path i) (leaves.second i) ∧
      Checked t c.root (layout.foldedPath i.1) (leaves.folded i.1)) :
    ∃ roots, Paths D Record.excluded w layout roots leaves l ∧
      roots.first.payload = a.data ∧ roots.second.payload = b.data ∧
      roots.folded.payload = c.data := by
  obtain ⟨r,ar,er,pr,_⟩ := absorb v first
  obtain ⟨s,as',es,ps,_⟩ := absorb v second
  obtain ⟨z,az,ez,pz,_⟩ := absorb v folded
  refine ⟨⟨r,s,z⟩,⟨ar,as',az,?_⟩,pr,ps,pz⟩
  intro j
  dsimp only
  rw [er,es,ez]
  obtain ⟨x,y,h⟩ := opened j
  exact ⟨path v x,path v y,path v h⟩

/-- Recover only words with an actual reservation. -/
def reserved (e : Fin orderF ≃ F) (u : User) (x : Words Q) (i : Fin Q) :=
  once (proposed e u) i (past i x)

theorem reservedWord (i : Fin Q) (r : Reservoir e Q)
    (h : reserved e u v.offers i = some r) :
    r.1 < i ∧ v.offers i = bundle e ((v.calls r.1).2,v.noise r.1) r.2 := by
  unfold reserved at h
  exact ⟨previous e u h,by rw [v.link,h]; rfl⟩

/-- If any index proposes a particular slot, exactly one index takes it. -/
theorem assigned {J : Type} (g : Route Q J) (x : Words Q) (k : J)
    (hit : ∃ i, g i (past i x) = some k) : ∃! i, once g i (past i x) = some k := by
  classical
  let S := Finset.univ.filter (fun i => g i (past i x) = some k)
  have ne : S.Nonempty := by simpa [Finset.Nonempty,S] using hit
  let i := S.min' ne
  have mem := (Finset.mem_filter.mp (S.min'_mem ne)).2
  have hi : once g i (past i x) = some k := by
    unfold once
    rw [if_neg _,mem]
    rintro ⟨j,lt,eq⟩
    exact (not_lt_of_ge (S.min'_le j (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,eq.trans mem⟩))) lt
  refine ⟨i,hi,?_⟩
  intro j hj
  exact le_antisymm (le_of_not_gt fun h => unused g x j i h k hj hi)
    (le_of_not_gt fun h => unused g x i j h k hi hj)

#print axioms absorb
#print axioms bytePaths
#print axioms reservedWord
#print axioms assigned
end V2.Sound.RO.Exchange
