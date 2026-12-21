import histext.Checkpoint

noncomputable section
namespace V2Model.B3.Hist
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2.Security
open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

def book (xs : List Action) : CampaignLedgerB3 :=
  ⟨xs.filterMap Sum.getLeft?,(payments xs).map PaymentAt.e⟩

def markers (xs : List Action) := ((book xs).spends.map fun e => e.pub.nullifier).Nodup

theorem grew {xs : List Action} {i j : ℕ} (hi : i < xs.length) (lt : i < j) :
    (snapshot xs i (dest xs[i])).length < (snapshot xs j (dest xs[i])).length := by
  let l := dest xs[i]
  have pref : xs.take (i+1) <+: xs.take j := by
    have p := List.take_prefix (i+1) (xs.take j)
    rwa [List.take_take,Nat.min_eq_left lt] at p
  have le : (snapshot xs (i+1) l).length ≤ (snapshot xs j l).length := by
    unfold snapshot forest
    simp only [List.length_map]
    exact (pref.filter _).length_le
  rw [snapshot,List.take_succ_eq_append_getElem hi,append,ite_eq_left (show dest xs[i] = l from rfl),
    List.length_append,List.length_singleton] at le
  exact le

theorem deposit {xs : List Action} (ok : ordered xs) {i : ℕ} (hi : i < xs.length)
    {d : DepositNote} (hd : xs[i].getLeft? = some d) :
    depositOK d ∧ d.lane = (dest xs[i]).val ∧
    d.pairIdx = (snapshot xs i (dest xs[i])).length := by
  have s := (ok i hi).2
  cases h : xs[i] with
  | inl u =>
    rw [h] at hd s
    obtain rfl := Option.some.inj hd
    exact ⟨s.1,rfl,s.2⟩
  | inr => rw [h] at hd; contradiction

theorem distinct {xs : List Action} (ok : ordered xs) :
    (book xs).deposits.Pairwise fun a b => (a.lane,a.pairIdx) ≠ (b.lane,b.pairIdx) := by
  apply List.pairwise_filterMap.mpr
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt a ha b hb eq
  obtain ⟨_,l,r⟩ := deposit ok hi ha
  obtain ⟨_,m,s⟩ := deposit ok hj hb
  obtain ⟨u,v⟩ := Prod.mk.inj eq
  have same : dest xs[i] = dest xs[j] := Fin.ext (l.symm.trans (u.trans m))
  rw [← same] at s
  exact (grew hi lt).ne (r.symm.trans (v.trans s))

theorem valid {xs : List Action} (ok : ordered xs) (unused : markers xs) :
    LedgerValidB3 d1 (book xs) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨a,ha,eq⟩ := List.mem_filterMap.mp (List.getElem_mem hi)
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem ha
    exact (deposit ok hj eq).1
  · intro i j hi hj ne
    have d := List.pairwise_iff_getElem.mp (distinct ok)
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact d i j hi hj lt
    · exact (d j i hj hi gt).symm
  · intro i hi
    obtain ⟨p,_,eq⟩ := List.mem_map.mp (List.getElem_mem hi)
    rw [← eq]
    exact p.valid
  · intro i j hi hj ne eq
    have inj := List.nodup_iff_injective_get.mp unused
    have same := @inj ⟨i,by simpa using hi⟩ ⟨j,by simpa using hj⟩ (by simpa using eq)
    exact ne (congrArg Fin.val same)

variable {I V : Type} {h n r k : ℕ} (g : Game d1 I V h n r k) (R : Recovery g)
    (E : SpendsB3 g R)

/-- On a good tape, the slots consist of the previous entries and precisely
the accepted indices in settlement order. -/
structure Journal where
  actions : Sample h n r → List Action
  previous : Sample h n r → List SpendEntryB3
  indices : Sample h n r → List (Fin k)
  slots : ∀ z, R.ok z.1 z.2 → (book (actions z)).spends =
    previous z ++ (indices z).map (E.extractB3 z)
  accepted : ∀ z, R.ok z.1 z.2 → ∀ i, i ∈ indices z ↔
    g.accept (view g R z).1 ((plan g z.1).submit (view g R z) i)
  run : ∀ z, R.ok z.1 z.2 → executed (actions z)
  register : ∀ z, R.ok z.1 z.2 → ∀ b ∈ targets g z.1 (view g R z),
    backed d1 z.1 (book (actions z)) b

variable {g R E}
theorem Journal.order (j : Journal g R E) (z : Sample h n r) (ok : R.ok z.1 z.2) :
    ordered (j.actions z) := by
  obtain ⟨_,_,trace⟩ := j.run z ok
  exact (invariant trace).2.2.1

theorem Journal.unique (j : Journal g R E) (z : Sample h n r) (ok : R.ok z.1 z.2) :
    markers (j.actions z) := by
  obtain ⟨_,_,trace⟩ := j.run z ok
  simpa only [markers,book,List.map_map,Function.comp_def,used] using (invariant trace).2.2.2

def Journal.history (j : Journal g R E) : HistoryB3 g R :=
  ⟨book ∘ j.actions,fun z ok => valid (j.order z ok) (j.unique z ok),j.register⟩

theorem Journal.settled (j : Journal g R E) (z : Sample h n r) (ok : R.ok z.1 z.2)
    (i : Fin k) (acc : g.accept (view g R z).1 ((plan g z.1).submit (view g R z) i)) :
    E.extractB3 z i ∈ (j.history.ledger z).spends := by
  change _ ∈ (book (j.actions z)).spends
  rw [j.slots z ok]
  exact List.mem_append_right _ (List.mem_map_of_mem ((j.accepted z ok i).mpr acc))

#print axioms grew
#print axioms distinct
#print axioms valid
#print axioms Journal.order
#print axioms Journal.unique
#print axioms Journal.history
#print axioms Journal.settled
end V2Model.B3.Hist
