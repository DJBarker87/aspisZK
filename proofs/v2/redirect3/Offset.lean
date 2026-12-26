import redirect3.Owner

noncomputable section
namespace V2Model.Redirect3.Offset
open FG.Capacity V2.Sound
open FG.Chain (Head Tail)
open V2.Redirect2 (Key)
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Group lanes 10..13, 0..5, 6..9 and 14..23. Grant the entire
capacity to the reader, including the change salt on PIN-3. -/
abbrev Visible := Tail × Head × Key
abbrev W := Head × Visible
inductive Phase | owner | mid | serial deriving DecidableEq
instance : Fintype Phase := ⟨{.owner,.mid,.serial}, by intro i; cases i <;> simp⟩
open Phase
abbrev RowId (h : ℕ) := Fin h × Phase
abbrev Slot (h : ℕ) := Fin h ⊕ RowId h
abbrev Hidden (h : ℕ) := Slot h → Head
abbrev View (h : ℕ) := RowId h → Visible
abbrev Secret (h : ℕ) := Fin h → Head

def tag (d len : M) : Key := fun i => if i = 0 then d else if i = 1 then len else 0
def part (x : Key) : Head := fun j => x ⟨6+j.val,by omega⟩

variable {h : ℕ} {O : Type}

def rank : RowId h → ℕ
  | (_,owner) => 0
  | (i,mid) => 2*i.val+1
  | (i,serial) => 2*i.val+2

structure Reader (h : ℕ) (O : Type) where
  play : View h → Equiv.Perm W → O
  log : O → List (Row W)
  recorded : ∀ v π e, e ∈ log (play v π) → agrees π e
  stable : ∀ v π ρ, (∀ e ∈ log (play v π), agrees ρ e) → play v ρ = play v π
  head : Fin h → Tail
  atKey : View h → O → (Fin h ↪ Fin h)
  salt : View h → O → Fin h → Head × Tail
  before : ∀ v w π i, (∀ j, rank j < rank (i,mid) → v j = w j) →
    atKey v (play v π) i = atKey w (play w π) i ∧
    salt v (play v π) i = salt w (play w π) i

variable (a : Reader h O)

def request (v : View h) (o : O) (u : Hidden h) : RowId h → W
  | (i,owner) => (0,a.head i,u (.inl i),tag 0x41530001 10)
  | (i,mid) => ((a.salt v o i).1,a.head (a.atKey v o i),u (.inl (a.atKey v o i)),tag 0x41530002 20)
  | (i,serial) => (u (.inr (i,mid)),(v (i,mid)).1 + (a.salt v o i).2,(v (i,mid)).2)

def reply (v : View h) (u : Hidden h) (i : RowId h) : W := (u (.inr i),v i)

def rows : FG.Capacity.Game W (RowId h) (Slot h) Head (View h) (Secret h) O where
  play := a.play
  log := a.log
  keys u i := u (.inl i)
  x := request a
  y := reply
  win _ _ _ := False
  rank := rank
  recorded := a.recorded
  stable := a.stable
  causal π v w u b j eq old := by
    have prev (i) (l : rank (i,mid) ≤ rank j) :=
      a.before v w π i (fun t ht => (Prod.mk.inj (old t (ht.trans_le l))).2)
    have key (i) : u (.inl i) = b (.inl i) := congrFun eq i
    rcases j with ⟨i,s⟩
    cases s with
    | owner => rw [request,request,key]
    | mid => rw [request,request,(prev i le_rfl).1,(prev i le_rfl).2,key]
    | serial =>
      have l : rank (i,mid) < rank (i,serial) := by simp [rank]
      obtain ⟨x,y⟩ := Prod.mk.inj (old _ l)
      rw [request,request,x,y,(prev i l.le).2]
  decode v w u b eq e := by
    refine ⟨funext fun i => (Prod.mk.inj (congrFun e i)).2,funext fun i => ?_⟩
    cases i with
    | inl j => exact congrFun eq j
    | inr j => exact (Prod.mk.inj (congrFun e j)).1

private theorem single {p : Hidden h → Prop} (j : Slot h)
    (test : ∀ x y, (∀ i, i ≠ j → x i = y i) → p x → p y → x j = y j) : Single p := by
  refine ⟨j,fun x y e u v => funext fun i => ?_⟩
  by_cases hi : i = j
  · subst i; exact test x y e u v
  · exact e _ hi

variable (v : View h) (o : O)
def coord : RowId h → Slot h
  | (i,owner) => .inl i
  | (i,mid) => .inl (a.atKey v o i)
  | (i,serial) => .inr (i,mid)

def read (p : Phase) (w : W) : Head := if p = serial then w.1 else w.2.2.1

theorem projection (u : Hidden h) (j : RowId h) :
    read j.2 (request a v o u j) = u (coord a v o j) := by
  rcases j with ⟨i,s⟩
  cases s <;> rfl

theorem apart (u : Hidden h) (i j : RowId h) (e : coord a v o i = coord a v o j)
    (m : request a v o u i = request a v o u j) : i = j := by
  have cap := congrFun (congrArg (fun w : W => w.2.2.2) m) 0
  have d : (0x41530001 : M) ≠ 0x41530002 := by decide
  rcases i with ⟨i,s⟩
  rcases j with ⟨j,t⟩
  cases s <;> cases t <;> simp only [coord,Sum.inl.injEq,Sum.inr.injEq,
    (a.atKey v o).injective.eq_iff] at e
  all_goals cases e; try rfl
  · exact (d cap).elim
  · exact (d cap.symm).elim

theorem regular [NeZero h] : Regular (request a v o) (reply v) (fun _ => False) where
  input i w := by
    apply single (coord a v o i)
    intro x y _ m n
    simpa only [projection] using congrArg (read i.2) (m.trans n.symm)
  output i w := by
    apply single (.inr i)
    intro x y _ m n
    exact congrArg Prod.fst (m.trans n.symm)
  inputs i j := by
    apply single (coord a v o i)
    intro x y e m n
    have ne : coord a v o j ≠ coord a v o i := fun b => m.1 (apart a v o x i j b.symm m.2)
    have keep : request a v o x j = request a v o y j := by
      have same := e _ ne
      rcases j with ⟨p,s⟩
      cases s <;> simp only [coord] at same <;> simp only [request,same]
    simpa only [projection] using congrArg (read i.2) (m.2.trans (keep.trans n.2.symm))
  outputs i j := by
    apply single (.inr i)
    intro x y e m n
    have ne : (Sum.inr j : Slot h) ≠ .inr i := fun b => m.1 (Sum.inr.inj b).symm
    exact (congrArg Prod.fst m.2).trans ((e _ ne).trans (congrArg Prod.fst n.2.symm))
  guess := single (.inl 0) (fun _ _ _ m => m.elim)

#print axioms projection
#print axioms apart
#print axioms regular
end V2Model.Redirect3.Offset
