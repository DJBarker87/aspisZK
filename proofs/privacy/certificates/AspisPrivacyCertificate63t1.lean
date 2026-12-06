import AspisPrivacyCertificate63t0

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate57cP PTOP.ComposeTerminal31P
open PVSim PVSim.Causal PVSim.Prelude
open PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
open PTOP.AspisPrivacyCertificate58dP
open AspisV8PairedCommitment
/-- Pure alias core for all-memo source programs. ADDED `domain_added` only names the current own-domain invariant. -/
theorem memo_noalias_core63 {O : Type} (S : Bytes → Prop) (H : Hash) (u : Nat → State)
    (p : Program Bytes State O) :
    ∀ (seen : Bytes → Prop) (own : Table Bytes State) (j : Nat),
      (∀ a, seen a ↔ own a ≠ none) →
      ¬AspisRR.Round146.Core.Alias S H u (AspisRR.Round146.lower (toCode58 p) seen) own j := by
  induction p with
  | done o => intro seen own j domain_added; simp [toCode58,AspisRR.Round146.lower,AspisRR.Round146.Core.Alias,AspisRR.Round146.Core.event]
  | ask a next ih =>
    intro seen own j domain_added
    by_cases ha : seen a
    · have existsVal : ∃ v, own a = some v := Option.ne_none_iff_exists'.mp ((domain_added a).mp ha)
      obtain ⟨v,hv⟩ := existsVal
      simp only [toCode58,AspisRR.Round146.lower,if_pos ha,AspisRR.Round146.Core.Alias,AspisRR.Round146.Core.event,hv]
      exact ih v seen own (j+1) domain_added
    · have hn : own a = none := by by_contra h; exact ha ((domain_added a).mpr h)
      have updated (v : State) : ∀ b, (b = a ∨ seen b) ↔ put own a v b ≠ none := by
        intro b
        by_cases hb : b = a
        · subst b; simp [put]
        · simp [put,hb,domain_added b]
      simp only [toCode58,AspisRR.Round146.lower,if_neg ha,AspisRR.Round146.Core.Alias,AspisRR.Round146.Core.event,hn,ne_eq,not_true_eq_false,and_false,false_or]
      exact ih _ (fun b => b = a ∨ seen b) (put own a _) (j+1) (updated _)

/-- No alias event arises from any source program translated entirely in memo mode. -/
theorem memo_noalias63 {O : Type} (S : Bytes → Prop) (H : Hash) (u : Nat → State)
    (p : Program Bytes State O) : ¬AspisRR.Round146.Alias S H u (toCode58 p) :=
  memo_noalias_core63 S H u p (fun _ => False) (fun _ => none) 0 (by intro a; simp)

#print axioms memo_noalias_core63
#print axioms memo_noalias63
end PTOP.AspisPrivacyCertificate62
