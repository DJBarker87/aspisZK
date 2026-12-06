import ModelJoin40a

noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.ComposeArithmetic22P

/-- ADDED transport: Embedding39 alone provides neither an extension-field
isomorphism nor an emitted representative of lambda. These compatibility
fields are obligations, not derived from Embedding39. -/
structure TerminalTransport40 (F : Type) [Field F] (base : Subfield F)
    (embedding : Embedding39 F base) where
  exact : F ≃+* QM31Exact
  lambdaRep : F → aspis_core.field.QM31
  lambda_correct : ∀ x, absQM31 (lambdaRep x) = exact x
  base_correct : ∀ w, CanonM31 w → exact (embedding.toF w) = (w.val : QM31Exact)

/-- Complete emitted polynomial fed from the 3 by 17 model trace claims.
The unused claim positions receive zero; composition reads only the first
16 at each point and the H1 at position 26 of the first point. -/
def claims40 {F : Type} [Field F] {base : Subfield F} {embedding : Embedding39 F base}
    (tr : TerminalTransport40 F base embedding) (q : Fin 3 → Fin 17 → F)
    (k : Nat) : Polynomial QM31Exact :=
  if hp : k / 28 < 3 then
    if hl : k % 28 < 16 then C (tr.exact (q ⟨k / 28, hp⟩ ⟨k % 28, by omega⟩))
    else if k % 28 = 26 then C (tr.exact (q ⟨k / 28, hp⟩ 16)) else 0
  else 0

/-- Emitted terminal polynomial evaluated on constant model claims and point,
transported through the explicitly ADDED extension-field interface. -/
def terminal40 {F : Type} [Field F] {base : Subfield F} {embedding : Embedding39 F base}
    (tr : TerminalTransport40 F base embedding) (sp : DigestPublic)
    (q : Fin 3 → Fin 17 → F) (point : List F) (c : SemanticChallenges22 F) : F :=
  tr.exact.symm ((completeTerminalPolynomial sp (tr.lambdaRep c.lambda)
    (tr.exact c.chi) (tr.exact c.theta) (tr.exact c.mu) (fun i => tr.exact (c.zc i))
    (claims40 tr q) (fun i => C (tr.exact (point.getD i 0)))).eval 0)

def TerminalIsEmitted40 {F : Type} [Field F] {base : Subfield F} {embedding : Embedding39 F base}
    (tr : TerminalTransport40 F base embedding) (sp : DigestPublic) : Prop :=
  ∀ q point c, terminal40 tr sp q point c =
    tr.exact.symm ((completeTerminalPolynomial sp (tr.lambdaRep c.lambda)
      (tr.exact c.chi) (tr.exact c.theta) (tr.exact c.mu) (fun i => tr.exact (c.zc i))
      (claims40 tr q) (fun i => C (tr.exact (point.getD i 0)))).eval 0)

theorem terminal_is_emitted40 {F : Type} [Field F] {base : Subfield F} {embedding : Embedding39 F base}
    (tr : TerminalTransport40 F base embedding) (sp : DigestPublic) : TerminalIsEmitted40 tr sp := by
  intro q point c
  rfl

#print axioms terminal_is_emitted40
#check terminal40
#check PTOP.SpecAttemptPivot.terminalDegree
end I3
