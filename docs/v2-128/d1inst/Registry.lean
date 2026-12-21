import d1inst.Ledger
noncomputable section
namespace V2Model.D1Inst.Chain
open V2.Redirect2 FG Redirect3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

def original : Note 1 := ⟨.deposit 3 0,0,.deposit 0 3 0⟩
def returned : Note 1 := ⟨.output original.path 0 false,0,.spendChange 0⟩
def remaining : Note 1 := ⟨.output returned.path 0 false,0,.spendChange 1⟩
def registry := [original,returned,remaining]

theorem originalSalt : original.path.salt d1 keys = dig dep := depEq
theorem returnedSalt : returned.path.salt d1 keys = dig changeA := by
  change d1 false (dig sk) (original.path.salt d1 keys) = _
  rw [originalSalt]
  exact changeAEq

theorem remainingSalt : remaining.path.salt d1 keys = dig changeB := by
  change d1 false (dig sk) (returned.path.salt d1 keys) = _
  rw [returnedSalt]
  exact changeBEq

/-- Deposit, recipient, transfer change and withdrawal change in creation order. -/
def created (i : Fin 4) : CreatedNote := (notes history)[i.val]'(by
  change i.val < 4
  exact i.isLt)

theorem listed : notes history = [created 0,created 1,created 2,created 3] := rfl

theorem present : ∀ b ∈ registry, b.backed d1 keys history := by
  intro b h
  unfold Note.backed
  rw [listed]
  simp only [registry,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact ⟨created 0,by simp,rfl,originalSalt.symm,pkEq.symm⟩
  · exact ⟨created 2,by simp,rfl,returnedSalt.symm,pkEq.symm⟩
  · exact ⟨created 3,by simp,rfl,remainingSalt.symm,pkEq.symm⟩

theorem complete : ∀ c ∈ notes history, ∀ j, c.owner = owner (keys j) →
    ∃ b ∈ registry, b.origin = c.origin ∧ b.key = j ∧ b.path.salt d1 keys = c.salt := by
  rw [listed]
  intro c hc j eq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl
  · exact ⟨original,List.mem_cons_self,rfl,Subsingleton.elim _ _,originalSalt⟩
  · have diff : dig recipient 0 ≠ dig pk 0 := by decide
    exact (diff (congrFun (eq.trans pkEq) 0)).elim
  · exact ⟨returned,by simp [registry],rfl,Subsingleton.elim _ _,returnedSalt⟩
  · exact ⟨remaining,by simp [registry],rfl,Subsingleton.elim _ _,remainingSalt⟩

theorem twoSpends :
    LedgerValid (profile d1) history ∧ history.spends.length = 2 ∧
    (∀ b ∈ registry, b.backed d1 keys history) ∧
    (∀ c ∈ notes history, ∀ j, c.owner = owner (keys j) →
      ∃ b ∈ registry, b.origin = c.origin ∧ b.key = j ∧ b.path.salt d1 keys = c.salt) :=
  ⟨valid,rfl,present,complete⟩

#print axioms present
#print axioms complete
#print axioms twoSpends
end V2Model.D1Inst.Chain
