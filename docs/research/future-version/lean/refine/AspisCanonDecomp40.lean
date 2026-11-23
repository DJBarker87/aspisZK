import AspisDepositLayer1Statement26

/-! Round 40. The canonical decomposition of the entry body.

The entry body of a fresh-page deposit is `Body26 sys tok rest`, the System calls `sys`,
then the Token settlement `tok`, then `rest`. The canonical decomposition is the one in
which `sys` is the MAXIMAL prefix of System calls of the body, equivalently `tok` is the
first element of the body that is not a call to the System program.

* `CanonicalSplit40 system sys tok`: every element of `sys` is a call to the System
  program and `tok` is not.
* `body_unique40`: two canonical decompositions of the same body coincide.
* `canonical_of_shape40`: the prefix shape gives the first half; `tok` a call to a
  program other than the System program gives the second.

Rounds 31 to 38 stated the helper link, the read-back and the copy-out row for EVERY
decomposition `Body26 sys tok rest` whose prefix has the System-call shape; when the helper
makes two or three System calls, a shorter prefix is also such a decomposition, and the
link then demands two different lengths at once (round 39,
`helperLink_prefix_false38`). Round 40 states those premises on the canonical decomposition
only. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix40
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix26

/-- An execution node that is a call to the System program. -/
def IsSystemCall40 (system : solana_pubkey.Pubkey) : Execution21 → Prop
  | .call ix _ _ _ _ _ _ => ix.program_id = system
  | _ => False

/-- `sys` is a maximal prefix of System calls and `tok` is the first non-System node. -/
def CanonicalSplit40 (system : solana_pubkey.Pubkey) (sys : List Execution21) (tok : Execution21) : Prop :=
  (∀ p ∈ sys, IsSystemCall40 system p) ∧ ¬ IsSystemCall40 system tok

theorem body_unique40 (system : solana_pubkey.Pubkey) :
    ∀ (sys sys' : List Execution21) (tok tok' rest rest' : Execution21),
      Body26 sys tok rest = Body26 sys' tok' rest' →
      CanonicalSplit40 system sys tok → CanonicalSplit40 system sys' tok' →
      sys = sys' ∧ tok = tok' ∧ rest = rest' := by
  intro sys
  induction sys with
  | nil =>
    intro sys' tok tok' rest rest' h c c'
    cases sys' with
    | nil =>
      simp only [Body26,List.foldr_nil,Execution21.seq.injEq] at h
      exact ⟨rfl,h.1,h.2⟩
    | cons p ps =>
      simp only [Body26,List.foldr_nil,List.foldr_cons,Execution21.seq.injEq] at h
      exact absurd (h.1 ▸ c'.1 p (List.mem_cons_self ..)) c.2
  | cons p ps ih =>
    intro sys' tok tok' rest rest' h c c'
    cases sys' with
    | nil =>
      simp only [Body26,List.foldr_nil,List.foldr_cons,Execution21.seq.injEq] at h
      exact absurd (h.1 ▸ c.1 p (List.mem_cons_self ..)) c'.2
    | cons p' ps' =>
      simp only [Body26,List.foldr_cons,Execution21.seq.injEq] at h
      have r0 := ih ps' tok tok' rest rest' (by simpa [Body26] using h.2)
        ⟨fun x hx => c.1 x (List.mem_cons_of_mem _ hx),c.2⟩
        ⟨fun x hx => c'.1 x (List.mem_cons_of_mem _ hx),c'.2⟩
      obtain ⟨e1,e2,e3⟩ := r0
      subst e1
      exact ⟨by rw [h.1],e2,e3⟩

theorem canonical_of_shape40 {system : solana_pubkey.Pubkey} {payer page : solana_account_info.AccountInfo}
    {infos : Slice solana_account_info.AccountInfo} {sys : List Execution21} {tok : Execution21}
    (shape : PrefixShape26 system payer page infos .CreateOrAllocateSystemOwned sys)
    (tokNot : ¬ IsSystemCall40 system tok) : CanonicalSplit40 system sys tok := by
  refine ⟨?_,tokNot⟩
  intro p hp
  obtain ⟨ix,signers,b,c,body,rfl,hprog,-⟩ := shape.2 p hp
  exact hprog

/-- A call to a program other than the System program is not a System call. -/
theorem notSystem_call40 {system program : solana_pubkey.Pubkey} (hne : program ≠ system)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (b c : PhysicalAccountState) (success : Bool) (body : Execution21)
    (hp : ix.program_id = program) : ¬ IsSystemCall40 system (.call ix infos signers b c success body) := by
  intro h
  exact hne (hp.symm.trans h)

/-- The occurrence's own decomposition is canonical when its Token node calls a program other
than the System program. -/
theorem split_unique40 {system : solana_pubkey.Pubkey} {sys sys' : List Execution21}
    {tok tok' rest rest' : Execution21}
    (h : Body26 sys tok rest = Body26 sys' tok' rest')
    (c : CanonicalSplit40 system sys tok) (c' : CanonicalSplit40 system sys' tok') :
    sys = sys' ∧ tok = tok' ∧ rest = rest' := body_unique40 system sys sys' tok tok' rest rest' h c c'

#print axioms body_unique40
#print axioms canonical_of_shape40
#print axioms notSystem_call40
end AspisRefine.BorrowFix40
end
