import V1MaterialTail
import AspisPrivacyCertificate57cP

/-! Symbolic native address reachability. All recurrences below are over an
abstract program or path; no concrete call tree is evaluated. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open PTOP PTOP.ComposeFactor33P PTOP.ComposeInstance44P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Native labelled programs use the byte address, not the occurrence label. -/
def readSet {O : Type} (n : Nat) (p : Code33 O) : Finset Bytes :=
  ComposeP.addresses n (erase33 p)

theorem readSet_done {O : Type} (n : Nat) (o : O) : readSet n (.done o) = ∅ := by
  cases n <;> rfl

theorem readSet_ask {O : Type} (n : Nat) (ra : Occurrence33 × Bytes)
    (k : State → Code33 O) :
    readSet (n+1) (.ask ra k) = insert ra.2 (Finset.univ.biUnion fun v => readSet n (k v)) := rfl

theorem readSet_mono {O : Type} (p : Code33 O) {m n : Nat} (h : m ≤ n) :
    readSet m p ⊆ readSet n p := by
  induction m generalizing n p with
  | zero => exact Finset.empty_subset _
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases p with
      | done o => simp only [readSet_done]; exact Finset.Subset.refl _
      | ask ra k =>
        rw [readSet_ask, readSet_ask]
        apply Finset.insert_subset_insert
        intro q hq
        obtain ⟨v,hv,hq⟩ := Finset.mem_biUnion.mp hq
        exact Finset.mem_biUnion.mpr ⟨v,hv,ih (k v) (by omega) hq⟩

theorem readSet_bind_left {O R : Type} (n : Nat) (p : Code33 O) (f : O → Code33 R) :
    readSet n p ⊆ readSet n (bind p f) := by
  induction n generalizing p with
  | zero => exact Finset.empty_subset _
  | succ n ih =>
    cases p with
    | done o => rw [readSet_done]; exact Finset.empty_subset _
    | ask ra k =>
      change insert ra.2 (Finset.univ.biUnion fun v => readSet n (k v)) ⊆
        insert ra.2 (Finset.univ.biUnion fun v => readSet n (bind (k v) f))
      apply Finset.insert_subset_insert
      intro q hq
      obtain ⟨v,hv,hq⟩ := Finset.mem_biUnion.mp hq
      exact Finset.mem_biUnion.mpr ⟨v,hv,ih (k v) hq⟩

theorem readSet_bind_cont {O R : Type} {p : Code33 O} {L : Nat} {o : O}
    (path : PPath p L o) (f : O → Code33 R) (n : Nat) :
    readSet n (f o) ⊆ readSet (L+n) (bind p f) := by
  induction path with
  | done o => simpa only [Nat.zero_add, AspisV8R19.OracleProgramOps.bind] using (Finset.Subset.refl (readSet n (f o)))
  | ask ra k v path ih =>
    rename_i len out
    intro q hq
    have eq : len + 1 + n = (len+n)+1 := by omega
    rw [eq]
    change q ∈ insert ra.2 (Finset.univ.biUnion fun w => readSet (len+n) (bind (k w) f))
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,ih hq⟩)

theorem readSet_map {O R : Type} (n : Nat) (p : Code33 O) (f : O → R) :
    readSet n (bind p (fun o => .done (f o))) = readSet n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    cases p with
    | done o => rfl
    | ask ra k =>
      change insert ra.2 (Finset.univ.biUnion fun v => readSet n (bind (k v) (fun o => .done (f o)))) =
        insert ra.2 (Finset.univ.biUnion fun v => readSet n (k v))
      simp only [ih]

theorem readSet_record {O : Type} (n : Nat) (p : Code33 O) :
    readSet n (record33 p) = readSet n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    cases p with
    | done o => rfl
    | ask ra k =>
      change insert ra.2 (Finset.univ.biUnion fun v =>
        readSet n (bind (record33 (k v)) (fun r => .done ((ra.2,v)::r.1,r.2)))) =
        insert ra.2 (Finset.univ.biUnion fun v => readSet n (k v))
      simp only [readSet_map, ih]

end ManySpend.Cover
end
#print axioms ManySpend.Cover.readSet_mono
#print axioms ManySpend.Cover.readSet_bind_left
#print axioms ManySpend.Cover.readSet_bind_cont
#print axioms ManySpend.Cover.readSet_record
