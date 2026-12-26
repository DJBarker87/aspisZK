import Std

namespace V2.KeysProof.R13.History
variable {K V E : Type} [DecidableEq K]

def insert (entry : E → Option (K × V)) (m : K → Option V) (x : E) : K → Option V :=
  match entry x with
  | none => m
  | some (k,v) => fun y => if k = y then some v else m y

def search (entry : E → Option (K × V)) (k : K) : List E → Option V
  | [] => none
  | x::xs => match entry x with
    | none => search entry k xs
    | some (j,v) => if j = k then some v else search entry k xs

theorem lastWrite (entry : E → Option (K × V)) (k : K) (xs : List E) (m : K → Option V) :
    xs.foldl (insert entry) m k = (search entry k xs.reverse).or (m k) := by
  generalize h : xs.reverse = ys
  rw [← List.reverse_reverse xs,h]
  clear h
  induction ys with
  | nil => rfl
  | cons x ys ih =>
    simp only [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    cases h : entry x with
    | none => simpa [insert,search,h] using ih
    | some z =>
      rcases z with ⟨j,v⟩
      by_cases e : j = k <;> simp [insert,search,h,e,ih]

variable {N T C : Type} [DecidableEq T] [DecidableEq C]
    (decode : N → Option C) (tag : C → T)

def noteEntry (n : N) := (decode n).map fun cm => (tag cm,cm)

def eventEntry (byTag : T → Option C) (x : Nat × Option T) :=
  (x.2.bind byTag).map fun cm => (cm,x.1)

def spentInputs (notes : List N) (events : List (Option T)) :=
  let byTag := notes.foldl (insert (noteEntry decode tag)) (fun _ => none)
  events.zipIdx.map Prod.swap |>.foldl (insert (eventEntry byTag)) (fun _ => none)

/-- A later insertion at a repeated tag replaces the earlier commitment.
A later spend of the selected commitment replaces the earlier event index. -/
theorem lookupSpent (notes : List N) (events : List (Option T)) (cm : C) :
    spentInputs decode tag notes events cm =
    search (eventEntry (fun t => search (noteEntry decode tag) t notes.reverse))
      cm (events.zipIdx.map Prod.swap).reverse := by
  have byTag : notes.foldl (insert (noteEntry decode tag)) (fun _ => none) =
      fun t => search (noteEntry decode tag) t notes.reverse := by
    funext t
    rw [lastWrite]
    cases search (noteEntry decode tag) t notes.reverse <;> rfl
  unfold spentInputs
  rw [byTag]
  rw [lastWrite]
  cases search (eventEntry (fun t => search (noteEntry decode tag) t notes.reverse))
    cm (events.zipIdx.map Prod.swap).reverse <;> rfl

/-- The note lookup uses exact stored text, independently of hex decoding. -/
theorem firstNote (stored : N → Option String) (hex : String) (before after : List N) (hit : N)
    (skip : ∀ n ∈ before, stored n ≠ some hex) (matchHit : stored hit = some hex) :
    (before ++ hit :: after).find? (fun n => stored n == some hex) = some hit := by
  induction before with
  | nil => simp [matchHit]
  | cons n ns ih =>
    have miss := skip n List.mem_cons_self
    simp [miss,ih (fun x hx => skip x (List.mem_cons_of_mem n hx))]

#print axioms lastWrite
#print axioms lookupSpent
#print axioms firstNote
end V2.KeysProof.R13.History
