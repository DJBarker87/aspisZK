import F2NightPatchAttempts

/-! Meter address equality tests in the installer. A successful reader
lookup suppresses the patch lookup. Each failed lookup charges every
visited list cell. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night
open HonestCall HonestCall.Rev2

variable {Q A R : Type} [DecidableEq Q]

def lookupAddress (q : Q) : List (Q × R) → Option R × Nat
  | [] => (none, 0)
  | (address, value) :: tail =>
    if address = q then (some value, 1)
    else
      let rest := lookupAddress q tail
      (rest.1, 1 + rest.2)

theorem lookupAddress_reader (q : Q) (l : List (Q × Origin)) :
    (lookupAddress q l).1 = findReader l q := by
  induction l with
  | nil => rfl
  | cons entry tail ih =>
    obtain ⟨address, value⟩ := entry
    by_cases h : address = q <;> simp only [lookupAddress, findReader, h, ite_true, ite_false, ih]

theorem lookupAddress_patch (q : Q) (l : List (Q × A × Nat)) :
    (lookupAddress q l).1 = findPatch l q := by
  induction l with
  | nil => rfl
  | cons entry tail ih =>
    obtain ⟨address, value⟩ := entry
    by_cases h : address = q <;> simp only [lookupAddress, findPatch, h, ite_true, ite_false, ih]

theorem lookupAddress_le (q : Q) (l : List (Q × R)) :
    (lookupAddress q l).2 ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons entry tail ih =>
    obtain ⟨address, value⟩ := entry
    by_cases h : address = q
    · simp only [lookupAddress, h, ite_true, List.length_cons]; omega
    · simp only [lookupAddress, h, ite_false, List.length_cons]; omega

def classifyMetered (s : OracleState Q A) (q : Q) : PatchOutcome × Nat :=
  let read := lookupAddress q s.reads
  match read.1 with
  | some origin => (.readBefore origin, read.2)
  | none =>
    let patch := lookupAddress q s.patches
    (match patch.1 with
      | some (_, owner) => .patchedBefore owner
      | none => .installed, read.2 + patch.2)

theorem classifyMetered_fst (s : OracleState Q A) (q : Q) :
    (classifyMetered s q).1 = classify s q := by
  simp only [classifyMetered, classify, lookupAddress_reader, lookupAddress_patch]
  cases findReader s.reads q <;> try rfl
  cases findPatch s.patches q <;> rfl

def oracleSize (s : OracleState Q A) : Nat := s.reads.length + s.patches.length

theorem classifyMetered_le (s : OracleState Q A) (q : Q) :
    (classifyMetered s q).2 ≤ oracleSize s := by
  have hr := lookupAddress_le q s.reads
  have hp := lookupAddress_le q s.patches
  cases h : (lookupAddress q s.reads).1 <;> simp only [classifyMetered, oracleSize, h]
  · exact Nat.add_le_add hr hp
  · exact hr.trans (Nat.le_add_right _ _)

/-- Reuse the original installer on one entry at a time, charging the
comparison count at the actual state immediately before each attempt. -/
def installComparisons (owner : Nat) : Patch Q A → OracleState Q A → Nat
  | [], _ => 0
  | (q, a) :: tail, s =>
    (classifyMetered s q).2 + installComparisons owner tail (install owner [(q, a)] s).1

theorem install_cons_step (owner : Nat) (q : Q) (a : A) (tail : Patch Q A)
    (s : OracleState Q A) :
    install owner ((q, a) :: tail) s =
      let head := install owner [(q, a)] s
      let rest := install owner tail head.1
      (rest.1, head.2 ++ rest.2) := by
  cases h : classify s q <;> simp only [install, h, List.singleton_append]

theorem install_one_log (owner : Nat) (q : Q) (a : A) (s : OracleState Q A) :
    (install owner [(q, a)] s).2 = [.patch owner q a (classify s q)] := by
  cases h : classify s q <;> simp only [install, h]

theorem install_one_size_le (owner : Nat) (q : Q) (a : A) (s : OracleState Q A) :
    oracleSize (install owner [(q, a)] s).1 ≤ oracleSize s + 1 := by
  cases h : classify s q <;> simp only [install, h, oracleSize, List.length_cons] <;> omega

theorem installComparisons_le (owner : Nat) (p : Patch Q A) (s : OracleState Q A) :
    installComparisons owner p s ≤ p.length * (oracleSize s + p.length - 1) := by
  induction p generalizing s with
  | nil => simp [installComparisons]
  | cons entry tail ih =>
    obtain ⟨q, a⟩ := entry
    have hcap := install_one_size_le owner q a s
    have hhead := classifyMetered_le s q
    have htail := (ih (install owner [(q, a)] s).1).trans
      (Nat.mul_le_mul_left tail.length (show
        oracleSize (install owner [(q, a)] s).1 + tail.length - 1 ≤
          oracleSize s + tail.length from by omega))
    simp only [installComparisons, List.length_cons, ← Nat.add_assoc, Nat.add_sub_cancel,
      Nat.add_mul, Nat.one_mul]
    exact (Nat.add_le_add hhead htail).trans (by omega)

theorem installComparisons_refusals :
    installComparisons 0 [(true, ()), (false, ()), (false, ())]
      (⟨[], [(true, .requester)]⟩ : OracleState Bool Unit) = 4 := by rfl

#print axioms lookupAddress_reader
#print axioms lookupAddress_patch
#print axioms lookupAddress_le
#print axioms classifyMetered_fst
#print axioms classifyMetered_le
#print axioms install_cons_step
#print axioms install_one_log
#print axioms install_one_size_le
#print axioms installComparisons_le
#print axioms installComparisons_refusals
end AspisE2E.F2Night
