import Scan
import Tags

namespace V2.KeysProof.History
open Correspondence

variable {A I X : Type} [DecidableEq I]

/-- Insertions overwrite the old value. Missing fields cause no insertion. -/
def index (row : A → Option (I × X)) (m : I → Option X) (a : A) :=
  match row a with
  | none => m
  | some (i,x) => Function.update m i (some x)

def lookupRow (row : A → Option (I × X)) (i : I) (a : A) :=
  match row a with
  | none => none
  | some (j,x) => if i = j then some x else none

theorem lastWrite (row : A → Option (I × X)) (xs : List A) (m : I → Option X) (i : I) :
    xs.foldl (index row) m i = (xs.reverse.findSome? (lookupRow row i)).or (m i) := by
  induction xs generalizing m with
  | nil => rfl
  | cons a xs ih =>
    rw [List.foldl_cons,ih,List.reverse_cons,List.findSome?_append]
    cases xs.reverse.findSome? (lookupRow row i) with
    | some => rfl
    | none =>
      simp only [List.findSome?_cons,List.findSome?_nil,index,lookupRow]
      cases row a with
      | none => rfl
      | some v =>
        by_cases h : i = v.1
        · simp [h]
        · simp [h]

abbrev Note := Option Cm
abbrev Event := Option Tag
def label (tag : Cm → Tag) (n : Note) := n.map fun cm => (tag cm,cm)
def join (byTag : Tag → Option Cm) (e : Event × Nat) :=
  (e.1.bind byTag).map fun cm => (cm,e.2)

def spent (tag : Cm → Tag) (notes : List Note) (events : List Event) :=
  let byTag := notes.foldl (index (label tag)) (fun _ => none)
  events.zipIdx.foldl (index (join byTag)) (fun _ => none)

def latest (row : A → Option (I × X)) (xs : List A) (i : I) :=
  xs.reverse.findSome? (lookupRow row i)

theorem mapModel (row : A → Option (I × X)) (xs : List A) :
    xs.foldl (index row) (fun _ => none) = latest row xs := by
  funext i
  rw [lastWrite]
  unfold latest
  cases xs.reverse.findSome? (lookupRow row i) <;> rfl

/-- The last decodable note for a tag wins, followed by the last
event for that commitment. No collision assumption enters the calculation. -/
theorem spentHistory (tag : Cm → Tag) (notes : List Note) (events : List Event) :
    spent tag notes events = latest (join (latest (label tag) notes)) events.zipIdx := by
  unfold spent
  rw [mapModel,mapModel]

theorem latestIff (row : A → Option (I × X)) (xs : List A) (i : I) (x : X) :
    latest row xs i = some x ↔
      ∃ pre a post, xs = pre ++ a :: post ∧ lookupRow row i a = some x ∧
        ∀ b ∈ post, lookupRow row i b = none := by
  rw [latest,List.findSome?_eq_some_iff]
  constructor
  · rintro ⟨l,a,r,h,e,k⟩
    refine ⟨r.reverse,a,l.reverse,?_,e,by simpa using k⟩
    simpa using congrArg List.reverse h
  · rintro ⟨l,a,r,rfl,e,k⟩
    exact ⟨r.reverse,a,l.reverse,by simp,e,by simpa using k⟩

inductive Kind | recipient | change | withdrawal | deposit
inductive Body
  | transfer (domain : Bytes) (recipient change : Cm)
  | withdrawal (domain : Bytes) (change : Cm)
  | deposit (recomputed : Option Cm)
  | skip

structure Instruction where
  program : Option Nat
  account : Option Nat
  data : Option Body

structure Request where
  program : Bytes
  account : Bytes
  domain : Bytes
  want : Option Cm

def matchBody (r : Request) : Body → Option Kind
  | .transfer d rc cc =>
      if d ≠ r.domain then none else if r.want = some rc then some .recipient
      else if r.want = some cc then some .change else none
  | .withdrawal d cc =>
      if d ≠ r.domain then none else if r.want = none then some .withdrawal
      else if r.want = some cc then some .change else none
  | .deposit cm => if r.want.isSome && r.want == cm then some .deposit else none
  | .skip => none

/-- A missing index or invalid base58 stops the loop only if control reaches
the corresponding read. An undecodable payment is represented by Body.skip. -/
def inspect (r : Request) (keys : List (Option Bytes)) (ix : Instruction) :
    Option (Except Unit Kind) :=
  match ix.program with
  | none => some (.error ())
  | some p =>
    if keys[p]?.join ≠ some r.program then none else
    match ix.account with
    | none => some (.error ())
    | some i =>
      if keys[i]?.join ≠ some r.account then none else
      match ix.data with
      | none => some (.error ())
      | some b => (matchBody r b).map Except.ok

def verify (r : Request) (keys : List (Option Bytes)) : List Instruction → Except Unit Kind
  | [] => .error ()
  | i :: is => match inspect r keys i with
    | some v => v
    | none => verify r keys is

theorem disclosureScan (r : Request) (base writable readonly : List (Option Bytes))
    (xs : List Instruction) (v : Kind) :
    let keys := base ++ writable ++ readonly
    verify r keys xs = .ok v ↔ ∃ pre i post, xs = pre ++ i :: post ∧
      inspect r keys i = some (.ok v) ∧ ∀ j ∈ pre, inspect r keys j = none := by
  intro keys
  rw [← List.findSome?_eq_some_iff]
  induction xs with
  | nil => simp [verify]
  | cons i xs ih =>
    rw [verify,List.findSome?_cons]
    cases inspect r keys i <;> simp [ih]

#print axioms spentHistory
#print axioms latestIff
#print axioms disclosureScan
end V2.KeysProof.History
