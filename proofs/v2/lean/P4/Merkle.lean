import P4.Oracle

open Finset
open scoped Classical
noncomputable section
namespace V2.Sound.RO

variable {P X : Type} {bad : Fault P X} {l : Log P X} {k : Key P} {a : Answer X}

theorem recorded (h : (k,a) ∈ l) :
    a.1 ∈ marked l ∧ refs k ⊆ marked l := by
  induction l with
  | nil => contradiction
  | cons e l ih =>
    rcases e with ⟨key,d,x⟩
    rw [marked]
    rcases List.mem_cons.mp h with he|ht
    · cases he
      exact ⟨mem_insert_self _ _,fun _ hi => mem_insert_of_mem (mem_union_left _ hi)⟩
    obtain ⟨hd,hr⟩ := ih ht
    exact ⟨mem_insert_of_mem (mem_union_right _ hd),
      fun _ hi => mem_insert_of_mem (mem_union_right _ (hr hi))⟩

theorem binding (ok : Clean bad l) (ha : (k,a) ∈ l) {k' : Key P} {b : Answer X}
    (hb : (k',b) ∈ l) (eq : a.1 = b.1) : k = k' := by
  induction l with
  | nil => contradiction
  | cons e l ih =>
    rcases e with ⟨key,d,x⟩
    rw [Clean] at ok
    rcases List.mem_cons.mp ha with h|h <;> rcases List.mem_cons.mp hb with g|g
    · cases h; cases g; rfl
    · cases h
      exact (ok.2.1 (mem_union_right _ (eq.symm ▸ (recorded g).1))).elim
    · cases g
      exact (ok.2.1 (mem_union_right _ (eq ▸ (recorded h).1))).elim
    · exact ih ok.1 h g

/-- Membership of the individual parent and leaf inputs in the shared log.
The path runs from the root towards the leaf. -/
def Opens (log : Log P X) (r : Digest) : List Bool → P → Prop
  | [], v => ∃ x, (Key.leaf v,r,x) ∈ log
  | b::bs, v => ∃ u w x, (Key.parent u w,r,x) ∈ log ∧ Opens log (if b then w else u) bs v

theorem unique (ok : Clean bad l) {r : Digest} {bs : List Bool} {v w : P}
    (h : Opens l r bs v) (g : Opens l r bs w) : v = w := by
  induction bs generalizing r with
  | nil =>
    obtain ⟨_,hv⟩ := h
    obtain ⟨_,hw⟩ := g
    exact Key.leaf.inj (binding ok hv hw rfl)
  | cons b bs ih =>
    obtain ⟨u,t,_,hp,hv⟩ := h
    obtain ⟨u',t',_,hp',hw⟩ := g
    obtain ⟨rfl,rfl⟩ := Key.parent.inj (binding ok hp hp' rfl)
    exact ih hv hw

theorem drop_new (safe : Safe l k a) {r : Digest} (hr : r ∈ refs k ∪ marked l)
    {bs : List Bool} {v : P} (op : Opens ((k,a)::l) r bs v) : Opens l r bs v := by
  induction bs generalizing r with
  | nil =>
    obtain ⟨x,h⟩ := op
    refine ⟨x, (List.mem_cons.mp h).resolve_left ?_⟩
    rintro he
    cases he
    exact safe hr
  | cons b bs ih =>
    obtain ⟨u,w,x,h,ht⟩ := op
    have old := (List.mem_cons.mp h).resolve_left (by rintro he; cases he; exact safe hr)
    refine ⟨u,w,x,old,ih (mem_union_right _ ((recorded old).2 ?_)) ht⟩
    cases b <;> simp [refs]

/-- An occurrence records precisely the table before the fresh call. -/
def At (log prior : Log P X) (key : Key P) (ans : Answer X) :=
  ∃ newer, log = newer ++ (key,ans)::prior

theorem prior_clean {pre : Log P X} (ok : Clean bad l) (atCall : At l pre k a) :
    Clean bad pre ∧ ¬bad pre k a.2 := by
  obtain ⟨newer,rfl⟩ := atCall
  induction newer with
  | nil => exact ⟨ok.1,ok.2.2⟩
  | cons e es ih => exact ih ok.1

theorem frozen {pre : Log P X} (ok : Clean bad l) (atCall : At l pre k a)
    {r : Digest} (hr : r ∈ refs k) {bs : List Bool} {v : P}
    (op : Opens l r bs v) : Opens pre r bs v := by
  obtain ⟨newer,rfl⟩ := atCall
  induction newer with
  | nil => exact drop_new ok.2.1 (mem_union_left _ hr) op
  | cons e es ih =>
    have old : (k,a) ∈ es ++ (k,a)::pre := by simp
    exact ih ok.1 (drop_new ok.2.1 (mem_union_right _ ((recorded old).2 hr)) op)

/-- Missing branches receive the designated default payload. -/
def read (log : Log P X) (r : Digest) (bs : List Bool) (fallback : P) : P :=
  if h : ∃ v, Opens log r bs v then Classical.choose h else fallback

theorem authenticated {pre : Log P X} (ok : Clean bad l) (atCall : At l pre k a)
    {r : Digest} (hr : r ∈ refs k) {bs : List Bool} {v : P}
    (op : Opens l r bs v) (fallback : P) : read pre r bs fallback = v := by
  have old := frozen ok atCall hr op
  unfold read
  rw [dif_pos (show ∃ v, Opens pre r bs v from ⟨_,old⟩)]
  exact unique (prior_clean ok atCall).1 (Classical.choose_spec _) old

#print axioms recorded
#print axioms binding
#print axioms unique
#print axioms drop_new
#print axioms prior_clean
#print axioms frozen
#print axioms authenticated
end V2.Sound.RO
