import I3PublicDigestModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

structure DigestPublicCanonical (sp : DigestPublic) : Prop where
  anchor : ∀ q ∈ sp.anchor.val, CanonM31 q
  nullifier : ∀ q ∈ sp.nullifier.val, CanonM31 q
  recipient : ∀ a, sp.recipient=some a → ∀ q ∈ a.val, CanonM31 q
  change : ∀ q ∈ sp.change.val, CanonM31 q
  frontier : ∀ a ∈ sp.transition.live_snapshot.frontier.val, ∀ q ∈ a.val, CanonM31 q
  next_root : ∀ q ∈ sp.transition.candidate_afterstate.next_root.val, CanonM31 q
  next_frontier : ∀ a ∈ sp.transition.candidate_afterstate.next_frontier.val, ∀ q ∈ a.val, CanonM31 q

def digestPublicRow (block lane : Usize) := Usize.wrapping_add (Usize.wrapping_mul block 16#usize) lane

def digestPublicBindingPolynomial (high low z old : Nat → Polynomial QM31Exact)
    (block lane : Usize) (expected : Array aspis_core.field.M31 8#usize) :=
  digestPrefixPolynomial old z (rowSelectorPolynomial high low (digestPublicRow block lane)) 0 expected false 8

def digestAnchorPolynomial (sp : DigestPublic) (high low z : Nat → Polynomial QM31Exact) :=
  digestPublicBindingPolynomial high low z (fun _ => 0) 56#usize 11#usize sp.anchor

def digestNullifierPolynomial (sp : DigestPublic) (high low z : Nat → Polynomial QM31Exact) :=
  digestPublicBindingPolynomial high low z (digestAnchorPolynomial sp high low z) 26#usize 11#usize sp.nullifier

def digestRecipientPolynomial (sp : DigestPublic) (high low z : Nat → Polynomial QM31Exact) :=
  match sp.recipient with
  | none => digestNullifierPolynomial sp high low z
  | some a => digestPublicBindingPolynomial high low z (digestNullifierPolynomial sp high low z) 29#usize 11#usize a

def digestPublicPrefixPolynomial (sp : DigestPublic) (high low z : Nat → Polynomial QM31Exact) :=
  digestPublicBindingPolynomial high low z (digestRecipientPolynomial sp high low z) 32#usize 11#usize sp.change

theorem digestPublicBindingPolynomial_degree (high low z old : Nat → Polynomial QM31Exact)
    (hh : ∀ i, (high i).natDegree ≤ 1) (hl : ∀ i, (low i).natDegree ≤ 1)
    (hz : ∀ i, (z i).natDegree ≤ 1) (ho : ∀ i, (old i).natDegree ≤ 3)
    (block lane : Usize) (expected : Array aspis_core.field.M31 8#usize) (j : Nat) :
    (digestPublicBindingPolynomial high low z old block lane expected j).natDegree ≤ 3 :=
  digestPrefixPolynomial_degree old z _ 0 expected false ho hz
    (rowSelectorPolynomial_degree high low _ 1 1 hh hl) 8 j

theorem digestPublicPrefixPolynomial_degree (sp : DigestPublic) (high low z : Nat → Polynomial QM31Exact)
    (hh : ∀ i, (high i).natDegree ≤ 1) (hl : ∀ i, (low i).natDegree ≤ 1)
    (hz : ∀ i, (z i).natDegree ≤ 1) (j : Nat) :
    (digestPublicPrefixPolynomial sp high low z j).natDegree ≤ 3 := by
  have ha : ∀ i, (digestAnchorPolynomial sp high low z i).natDegree ≤ 3 :=
    digestPublicBindingPolynomial_degree high low z _ hh hl hz (by intro i; simp) _ _ _
  have hn : ∀ i, (digestNullifierPolynomial sp high low z i).natDegree ≤ 3 :=
    digestPublicBindingPolynomial_degree high low z _ hh hl hz ha _ _ _
  have hr : ∀ i, (digestRecipientPolynomial sp high low z i).natDegree ≤ 3 := by
    intro i
    cases er : sp.recipient with
    | none => simpa only [digestRecipientPolynomial,er] using hn i
    | some a => simpa only [digestRecipientPolynomial,er] using
        digestPublicBindingPolynomial_degree high low z _ hh hl hz hn 29#usize 11#usize a i
  exact digestPublicBindingPolynomial_degree high low z _ hh hl hz hr _ _ _ j

#print axioms digestPublicPrefixPolynomial_degree
end I3
