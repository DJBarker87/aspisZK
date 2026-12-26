import keysproof.KeyTreeModel

namespace V2.KeysProof.Scan
variable {K O : Type} [DecidableEq O]

structure Candidate (O : Type) where
  event : Nat
  payload : Bool
  opening : Opening O
  commitment : Bytes
  value : Nat
  asset : Nat

structure Book (K O : Type) where
  high : Nat
  seen : List Nat := []
  notes : List (Candidate O × Ref × K) := []
  unresolved : List (Candidate O) := []

def initial (high : Nat) : Table := ⟨min (high + gapLimit + 1) maxAddress,64⟩
def size (t : Table) := t.w + t.wi
def bounded (t : Table) := t.w ≤ maxAddress ∧ t.wi ≤ maxAddress - issueBase

def grow (t : Table) : Option (Ref × K) → Table
  | some (.addr d,_) => {t with w := max t.w (min (d+gapLimit+1) maxAddress)}
  | some (.issue k,_) =>
    {t with wi := max t.wi (min (max 64 (k+gapLimit+1)) (maxAddress-issueBase))}
  | _ => t

def record (b : Book K O) (c : Candidate O) : Option (Ref × K) → Book K O
  | none => if c.payload then {b with unresolved := b.unresolved ++ [c]} else b
  | some (r,k) =>
    {b with
     high := match r with | .addr d => max b.high d | _ => b.high
     seen := if c.payload then c.event :: b.seen else b.seen
     notes := b.notes ++ [(c,r,k)]}

variable (H : Bytes → Bytes → B32) (dk : B32 → K) (own : K → O) (ps : B32)

def step (s : Table × Book K O) (c : Candidate O) : Table × Book K O :=
  if !c.payload && s.2.seen.contains c.event then s
  else
    let m := resolve H dk own ps s.1 c.opening
    (grow s.1 m, record s.2 c m)

/-- Classification with the final table fixed, in instruction order. -/
def classify (t : Table) (b : Book K O) (c : Candidate O) :=
  if !c.payload && b.seen.contains c.event then b
  else record b c (resolve H dk own ps t c.opening)

abbrev pass := List.foldl (step H dk own ps)

private theorem progress (s : Table × Book K O) (c : Candidate O) :
    let u := (step H dk own ps s c).1
    s.1.w ≤ u.w ∧ s.1.wi ≤ u.wi ∧ (bounded s.1 → bounded u) := by
  dsimp [step]
  split
  · exact ⟨le_rfl,le_rfl,id⟩
  cases resolve H dk own ps s.1 c.opening with
  | none => exact ⟨le_rfl,le_rfl,id⟩
  | some z =>
    rcases z with ⟨_|_|_,k⟩ <;> simp only [grow,bounded] <;> omega

theorem passGrowth (xs : List (Candidate O)) (s : Table × Book K O) :
    let u := (pass H dk own ps s xs).1
    s.1.w ≤ u.w ∧ s.1.wi ≤ u.wi ∧ (bounded s.1 → bounded u) := by
  induction xs generalizing s with
  | nil => exact ⟨le_rfl,le_rfl,id⟩
  | cons c xs ih =>
    obtain ⟨a,b,h⟩ := progress H dk own ps s c
    obtain ⟨e,f,g⟩ := ih (step H dk own ps s c)
    exact ⟨a.trans e,b.trans f,g ∘ h⟩

theorem stable (xs : List (Candidate O)) (s : Table × Book K O)
    (stop : size (pass H dk own ps s xs).1 = size s.1) :
    pass H dk own ps s xs =
      (s.1,xs.foldl (classify H dk own ps s.1) s.2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons c xs ih =>
    let z := step H dk own ps s c
    obtain ⟨a,b,_⟩ := progress H dk own ps s c
    obtain ⟨e,f,_⟩ := passGrowth H dk own ps xs z
    change size (pass H dk own ps z xs).1 = size s.1 at stop
    change s.1.w ≤ z.1.w at a
    change s.1.wi ≤ z.1.wi at b
    unfold size at stop
    have same : z.1 = s.1 := by
      have l : z.1.w = s.1.w := by omega
      have r : z.1.wi = s.1.wi := by omega
      exact congrArg₂ Table.mk l r
    have out : z.2 = classify H dk own ps s.1 s.2 c := by
      simp only [z,step,classify]
      split <;> rfl
    change pass H dk own ps z xs = _
    rw [ih z (by rw [same]; exact stop),same,out]
    rfl

def scan (xs : List (Candidate O)) : Nat → Table → Nat → Option (Table × Book K O)
  | 0,_,_ => none
  | fuel+1,t,h =>
    let u := pass H dk own ps (t,{high := h}) xs
    if size u.1 = size t then some u else scan xs fuel u.1 u.2.high

/-- Each additional pass grows at least one bounded window. Preserve
the high-water mark and discard the previous pass's matches. -/
theorem finish (xs : List (Candidate O)) (fuel : Nat) (t : Table) (h : Nat)
    (bound : bounded t) (room : maxAddress + (maxAddress-issueBase) < fuel + size t) :
    ∃ u high, bounded u ∧ scan H dk own ps xs fuel t h =
      some (u,xs.foldl (classify H dk own ps u) {high := high}) := by
  induction fuel generalizing t h with
  | zero => unfold bounded at bound; unfold size at room; omega
  | succ k ih =>
    let s : Table × Book K O := (t,{high := h})
    let z := pass H dk own ps s xs
    obtain ⟨l,r,b⟩ := passGrowth H dk own ps xs s
    rw [scan]
    by_cases e : size z.1 = size t
    · refine ⟨t,h,bound,?_⟩
      exact (ite_eq_left e).trans (congrArg some (stable H dk own ps xs s e))
    · have le : size t ≤ size z.1 := Nat.add_le_add l r
      obtain ⟨u,h',hu,eq⟩ := ih z.1 z.2.high (b bound) (by omega)
      exact ⟨u,h',hu,(ite_eq_right e).trans eq⟩

theorem scanHistory (xs : List (Candidate O)) (h : Nat) :
    ∃ u high, bounded u ∧ scan H dk own ps xs (2*maxAddress+1) (initial h) h =
      some (u,xs.foldl (classify H dk own ps u) {high := high}) := by
  apply finish
  · exact ⟨min_le_right _ _,by change 64 ≤ maxAddress - issueBase; decide⟩
  · omega

def owned (b : Book K O) := ∀ e ∈ b.notes, own e.2.2 = e.1.opening.owner

theorem classifiedOwners (xs : List (Candidate O)) (t : Table) (b : Book K O)
    (ok : owned own b) : owned own (xs.foldl (classify H dk own ps t) b) := by
  induction xs generalizing b with
  | nil => exact ok
  | cons c xs ih =>
    apply ih
    unfold classify
    split
    · exact ok
    cases e : resolve H dk own ps t c.opening with
    | none => simp only [record]; split <;> exact ok
    | some z =>
      rcases z with ⟨r,k⟩
      intro a ha
      simp only [record,List.mem_append,List.mem_singleton] at ha
      rcases ha with h | rfl
      · exact ok _ h
      · exact resolve_sound H dk own ps t c.opening e

#print axioms stable
#print axioms scanHistory
#print axioms classifiedOwners
end V2.KeysProof.Scan
