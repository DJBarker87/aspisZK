import nkwallet.join.Projection14NK

noncomputable section
namespace V2.Coupling.NK.R3
open Aeneas Aeneas.Std AspisV2Prover AspisV2ProverPin8 AspisV2ProverPin8.f5w24_prover AspisV2Prover.f5w24_prover
open Sound.RO Sound.RO.Exchange ZK3.Hybrid.Lazy ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

abbrev Key := Digest × Digest
abbrev Ledger := List Key

/-- Newest first. A successful append changes no previous entry. -/
def reserve (z : Ledger) (k : Key) := if k ∈ z then none else some (k::z)

theorem fresh (z : Ledger) (k : Key) :
    reserve z k = some (k::z) ↔ k ∉ z := by simp [reserve]

theorem reopen (legacy current : Ledger) (k : Key) :
    reserve (current ++ legacy) k = none ↔ k ∈ current ∨ k ∈ legacy := by
  simp [reserve]; tauto

structure Step where
  key : Key
  index : U8
  result : Retry5.NK.Trial
  retry : List Bytes
  body : List Bytes

def item (a : Step) := (a.index,a.result)
structure Run where
  out : Retry5.NK.Output
  store : Ledger
  queries : List Bytes

def prepend (l : List Bytes) (r : Run) : Run := {r with queries := l ++ r.queries}

def exhausted : Retry5.NK.Output := .ok (.Err .AttemptsExhausted)
def refused : Retry5.NK.Output := .ok (.Err .Entropy)

/-- Read the retry hash before reservation. A duplicate issues no body queries. -/
def walk : (n : ℕ) → (Fin n → Step) → Ledger → Run
  | 0,_,z => ⟨exhausted,z,[]⟩
  | n+1,x,z =>
    let a := x 0
    match reserve z a.key with
    | none => ⟨refused,z,a.retry⟩
    | some z' =>
      match Retry5.NK.classify (item a) with
      | .inl _ => prepend (a.retry ++ a.body) (walk n (Fin.tail x) z')
      | .inr o => ⟨o.getD exhausted,z',a.retry ++ a.body⟩

/-- Unwrapped schedule through the first terminal result, inclusive. -/
def reached : (n : ℕ) → (Fin n → Step) → List Step
  | 0,_ => []
  | n+1,x => x 0 :: match Retry5.NK.classify (item (x 0)) with
    | .inl _ => reached n (Fin.tail x)
    | .inr _ => []

def inserted (as' : List Step) (z : Ledger) := (as'.map Step.key).reverse ++ z
def ordered (as' : List Step) := as'.flatMap fun a => a.retry ++ a.body

theorem retain (n : ℕ) (x : Fin n → Step) (z : Ledger) :
    ∀ k ∈ z, k ∈ (walk n x z).store := by
  induction n generalizing z with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro k hk
    rw [walk]
    by_cases h : (x 0).key ∈ z
    · rw [reserve,ite_eq_left h]; exact hk
    · simp only [(fresh _ _).mpr h]
      split
      · exact ih _ _ k (List.mem_cons_of_mem _ hk)
      · exact List.mem_cons_of_mem _ hk

theorem first (n : ℕ) (x : Fin (n+1) → Step) (z : Ledger) :
    (x 0).key ∈ (walk (n+1) x z).store := by
  rw [walk]
  by_cases h : (x 0).key ∈ z
  · rw [reserve,ite_eq_left h]; exact h
  · simp only [(fresh _ _).mpr h]
    split
    · exact retain n _ _ _ (List.mem_cons_self ..)
    · exact List.mem_cons_self ..

theorem compare (n : ℕ) (x : Fin n → Step) (z : Ledger) (past : List U8)
    (ok : (inserted (reached n x) z).Nodup) :
    PMF.pure (walk n x z).out = stop Retry5.NK.classify Retry5.NK.finish n (item ∘ x) past ∧
    (walk n x z).store = inserted (reached n x) z ∧
    (walk n x z).queries = ordered (reached n x) := by
  induction n generalizing z past with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    rw [walk,stop,reached]
    rw [reached] at ok
    dsimp only [Function.comp_apply] at *
    cases h : Retry5.NK.classify (item (x 0)) with
    | inl a =>
      rw [h] at ok
      simp only [inserted,List.map_cons,List.reverse_cons,List.append_assoc,
        List.singleton_append] at ok
      have hz := List.nodup_cons.mp (List.Nodup.of_append_right ok)
      rw [(fresh _ _).mpr hz.1]
      obtain ⟨e,s,q⟩ := ih (Fin.tail x) _ (past ++ [a]) ok
      refine ⟨e,?_,?_⟩
      · simp only [prepend,s,inserted,List.map_cons,List.reverse_cons,List.append_assoc,
          List.singleton_append]
      · simp only [prepend,q,ordered,List.flatMap_cons]
    | inr o =>
      rw [h] at ok
      simp only [inserted,List.map_cons,List.map_nil,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.singleton_append,List.nodup_cons] at ok
      rw [(fresh _ _).mpr ok.1]
      exact ⟨rfl,rfl,by simp [ordered]⟩

#print axioms fresh
#print axioms reopen
#print axioms retain
#print axioms first
#print axioms compare
end V2.Coupling.NK.R3
