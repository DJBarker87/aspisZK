import AspisRolloverShape30

/-! Round 30. Structural facts about the System part of the entry body, from the
shape `PrefixShape26` and the candidate row S (`SystemBodies26`, NOT adopted):
every System child is a successful call whose body is a chain of atoms framed
by the instruction's addressed accounts. Such a body satisfies the structural
clauses `Endpoints4`, `Nested4`, `TokenEffects4`, `Scope4`, has no receipts and,
for a key outside the instruction's metas, `Frames4`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix30
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix26
attribute [local instance] Classical.propDecidable

theorem sysBodies_foldr30 (system : solana_pubkey.Pubkey) :
    ∀ (xs : List Execution21) (r : Execution21),
      SysBodies26 system (xs.foldr Execution21.seq r) → (∀ p ∈ xs, SysBodies26 system p) ∧ SysBodies26 system r
  | [], r, h => ⟨by simp,h⟩
  | p :: ps, r, h => by
    obtain ⟨hp,hrest⟩ := h
    obtain ⟨hps,hr⟩ := sysBodies_foldr30 system ps r hrest
    exact ⟨by intro q hq; rcases List.mem_cons.mp hq with rfl | hq; exact hp; exact hps q hq,hr⟩

/-- Each System child of the prefix is a successful call whose body is a framed
chain of atoms from its own pre-state to its own post-state. -/
theorem sys_info30 (system : solana_pubkey.Pubkey) (payer page : solana_account_info.AccountInfo)
    (infos : Slice solana_account_info.AccountInfo) (sys : List Execution21)
    (shape : PrefixShape26 system payer page infos .CreateOrAllocateSystemOwned sys)
    (rowS : ∀ p ∈ sys, SysBodies26 system p) :
    ∀ p ∈ sys, ∃ (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
      (b c : PhysicalAccountState) (body : Execution21),
      p = Execution21.call ix infos signers b c true body ∧ ix.program_id = system ∧
      body.pre = b ∧ body.post = c ∧ AtomsFrame26 ix body := by
  intro p member
  obtain ⟨-,all⟩ := shape
  obtain ⟨ix,signers,b,c,body,rfl,program,-⟩ := all p member
  have row := rowS _ member
  exact ⟨ix,signers,b,c,body,rfl,program,row program rfl⟩

theorem atoms_endpoints30 (pool token : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction) (anc : List solana_pubkey.Pubkey) :
    ∀ body : Execution21, AtomsFrame26 ix body → Endpoints4 pool token anc body
  | .atom _ _, _ => trivial
  | .seq x y, h => ⟨h.2.2,atoms_endpoints30 pool token ix anc x h.1,atoms_endpoints30 pool token ix anc y h.2.1⟩
  | .call .., h => h.elim

theorem atoms_nested30 (pool token : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction) (anc : List solana_pubkey.Pubkey) :
    ∀ body : Execution21, AtomsFrame26 ix body → Nested4 pool token anc body
  | .atom _ _, _ => trivial
  | .seq x y, h => ⟨atoms_nested30 pool token ix anc x h.1,atoms_nested30 pool token ix anc y h.2.1⟩
  | .call .., h => h.elim

theorem atoms_effects30 (pool token key : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (anc : List solana_pubkey.Pubkey) :
    ∀ body : Execution21, AtomsFrame26 ix body → TokenEffects4 pool token key anc body
  | .atom _ _, _ => trivial
  | .seq x y, h => ⟨atoms_effects30 pool token key ix anc x h.1,atoms_effects30 pool token key ix anc y h.2.1⟩
  | .call .., h => h.elim

theorem atoms_scope30 (pool token key : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (anc : List solana_pubkey.Pubkey) :
    ∀ body : Execution21, AtomsFrame26 ix body → Scope4 pool token key anc body
  | .atom _ _, _ => trivial
  | .seq x y, h => ⟨atoms_scope30 pool token key ix anc x h.1,atoms_scope30 pool token key ix anc y h.2.1⟩
  | .call .., h => h.elim

theorem atoms_receipts30 (token : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (anc : List solana_pubkey.Pubkey) :
    ∀ body : Execution21, AtomsFrame26 ix body → scopedReceipts16 token anc body = []
  | .atom _ _, _ => rfl
  | .seq x y, h => by simp [scopedReceipts16,atoms_receipts30 token ix anc x h.1,atoms_receipts30 token ix anc y h.2.1]
  | .call .., h => h.elim

/-- A key outside the instruction's metas keeps its data across the atoms. -/
theorem atoms_frames30 (pool token key : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (anc : List solana_pubkey.Pubkey) (unpassed : ∀ m ∈ ix.accounts.val, m.pubkey ≠ key) :
    ∀ body : Execution21, AtomsFrame26 ix body → Frames4 pool token key anc body
  | .atom b a, h => by
    have := h key unpassed
    simp [Frames4,this]
  | .seq x y, h => ⟨atoms_frames30 pool token key ix anc unpassed x h.1,
      atoms_frames30 pool token key ix anc unpassed y h.2.1⟩
  | .call .., h => h.elim

/-- Conjunctive predicates distribute over the right fold of `seq`. -/
theorem foldr_pred30 (P : Execution21 → Prop) (hseq : ∀ x y, P (.seq x y) ↔ P x ∧ P y) :
    ∀ (xs : List Execution21) (r : Execution21), P (xs.foldr Execution21.seq r) ↔ (∀ p ∈ xs, P p) ∧ P r
  | [], r => by simp
  | p :: ps, r => by
    rw [List.foldr_cons,hseq,foldr_pred30 P hseq ps r]
    simp only [List.mem_cons,forall_eq_or_imp]
    tauto

/-- Endpoint linking through the chain of System calls. -/
theorem endpoints_foldr30 (pool token : solana_pubkey.Pubkey) (anc : List solana_pubkey.Pubkey) :
    ∀ (sys : List Execution21) (s t : PhysicalAccountState) (r : Execution21),
      Chain26 s t sys → r.pre = t → (∀ p ∈ sys, Endpoints4 pool token anc p) → Endpoints4 pool token anc r →
      Endpoints4 pool token anc (sys.foldr Execution21.seq r) ∧ (sys.foldr Execution21.seq r).pre = s
  | [], s, t, r, chain, pre, _, hr => by
    simp only [List.foldr_nil]
    exact ⟨hr,by rw [pre]; exact chain.symm⟩
  | p :: ps, s, t, r, chain, pre, hall, hr => by
    obtain ⟨hpre,hchain⟩ := chain
    obtain ⟨hrest,hrestPre⟩ := endpoints_foldr30 pool token anc ps p.post t r hchain pre
      (fun q hq => hall q (List.mem_cons_of_mem _ hq)) hr
    simp only [List.foldr_cons]
    refine ⟨⟨?_,hall p (List.mem_cons_self ..),hrest⟩,?_⟩
    · exact hrestPre.symm
    · simpa [Execution21.pre] using hpre

#print axioms sys_info30
#print axioms foldr_pred30
#print axioms endpoints_foldr30
end AspisRefine.BorrowFix30
end
