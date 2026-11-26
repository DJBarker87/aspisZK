import AspisPrivacyCertificate63_68a

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Exactly the blindness consumed by selected_windows_w55: output equality
on good, same-class endpoints in one full extension cell. No comparison of
physical cached slots, path shapes, or cache-consumption flags is required. -/
def CellOutputGood68 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (ext : (↥(AD57 s0 store) → State) → GuardedClass21 s0 → (J57 → State) → Finset J57) : Prop :=
  ∀ x u v, Good65 s0 store publish0 Dc x u → Good65 s0 store publish0 Dc x v →
    classMap62 s0 store x u = classMap62 s0 store x v →
    AspisRR.Round150.StableSelection.Cell (ext x (classMap62 s0 store x u)) u v →
    (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 =
      (sim62 s0 store publish0 (sharedHash62 s0 store x) v).2

/-- Open construction interface, not an adopted row. Fields are explicitly
named ADDED. Stable and Cover retain precisely their consumed clauses. -/
structure HitInterface68 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57)
    (ext : (↥(AD57 s0 store) → State) → GuardedClass21 s0 → (J57 → State) → Finset J57) : Prop where
  stable_added : StableGood65 s0 store publish0 Dc actual ext
  cover_added : SelectedCoverGood65 s0 store publish0 Dc actual
  output_added : CellOutputGood68 s0 store publish0 Dc ext

/-- Earliest chronological read of an address, not the last cache write. -/
def firstAnswer68 (a : Bytes) : List (Bytes × State) → Option State
  | [] => none
  | e :: es => if e.1 = a then some e.2 else firstAnswer68 a es

/-- The producer has an empty address-prefix; every premise is a local
membership fact, named ADDED, rather than a protocol hypothesis. -/
theorem firstAnswer_split68 (a : Bytes) (rs : List (Bytes × State)) (b : State)
    (producer_added : firstAnswer68 a rs = some b) :
    ∃ before after_reads, rs = before ++ (a,b) :: after_reads ∧
      ∀ e ∈ before, e.1 ≠ a := by
  induction rs with
  | nil => simp [firstAnswer68] at producer_added
  | cons e es ih =>
    by_cases same_added : e.1 = a
    · have value_added : e.2 = b := by simpa [firstAnswer68,same_added] using producer_added
      refine ⟨[],es,?_,by simp⟩
      simp only [List.nil_append]
      congr 1
      exact Prod.ext same_added value_added
    · obtain ⟨before,after_reads,split_added,absent_added⟩ :=
        ih (by simpa [firstAnswer68,same_added] using producer_added)
      refine ⟨e :: before,after_reads,by simp only [List.cons_append,split_added],?_⟩
      intro f member_added
      rcases List.mem_cons.mp member_added with rfl | member_added
      · exact same_added
      · exact absent_added f member_added

/-- A native oracle log's earliest producer answer is the oracle answer. -/
theorem firstAnswer_eval68 (H : Hash) (a : Bytes) (rs : List (Bytes × State))
    (consistent_added : ∀ e ∈ rs, H e.1 = e.2)
    (member_added : ∃ b, (a,b) ∈ rs) : firstAnswer68 a rs = some (H a) := by
  induction rs with
  | nil => simp at member_added
  | cons e es ih =>
    by_cases same_added : e.1 = a
    · have value_added := consistent_added e (by simp)
      simp only [firstAnswer68,if_pos same_added]
      rw [← value_added,same_added]
    · have tail_added : ∃ b, (a,b) ∈ es := by
        obtain ⟨b,hb⟩ := member_added
        exact ⟨b,(List.mem_cons.mp hb).resolve_left (fun eq => same_added (congrArg Prod.fst eq.symm))⟩
      simpa [firstAnswer68,same_added] using
        ih (fun f hf => consistent_added f (List.mem_cons_of_mem e hf)) tail_added

/-- Within each run a reread answer equals its own earliest producer. No
cross-run answer agreement is assumed, and no slot is selected here. -/
theorem eval_reread_producer68 {O : Type} (H : Hash) (p : Program Bytes State O)
    (a : Bytes) (b : State) (member_added : (a,b) ∈ (eval H p).1) :
    firstAnswer68 a (eval H p).1 = some b := by
  have value_added := eval_value65 H p (a,b) member_added
  change H a = b at value_added
  rw [← value_added]
  exact firstAnswer_eval68 H a (eval H p).1 (fun e he => eval_value65 H p e he) ⟨b,member_added⟩

/-- Producer agreement is exactly the cross-run fact needed for rereads.
All ADDED facts are local log membership or producer agreement. -/
theorem reread_compare68 {O O' : Type} (H H' : Hash)
    (p : Program Bytes State O) (p' : Program Bytes State O')
    (a a' : Bytes) (b b' : State)
    (member_left_added : (a,b) ∈ (eval H p).1)
    (member_right_added : (a',b') ∈ (eval H' p').1)
    (producer_equal_added : firstAnswer68 a (eval H p).1 = firstAnswer68 a' (eval H' p').1) : b = b' := by
  rw [eval_reread_producer68 H p a b member_left_added,
    eval_reread_producer68 H' p' a' b' member_right_added] at producer_equal_added
  exact Option.some.inj producer_equal_added

#print axioms firstAnswer_split68
#print axioms firstAnswer_eval68
#print axioms eval_reread_producer68
#print axioms reread_compare68
end PTOP.AspisPrivacyCertificate62
