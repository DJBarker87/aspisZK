import AspisPrivacyCertificate63t3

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
open PTOP.ComposeFactor33P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57fP
open PTOP.ComposeFactor38P
/-- Fold compatibility under a coordinate encoding injective on the log support.
ADDED `injective_added`, `support_added` and `cache_added` name only encoding data. -/
theorem fold_recode63 {Addr : Type} [DecidableEq Addr] (ad : Bytes → Addr) (D : Set Bytes)
    (injective_added : ∀ b ∈ D, ∀ b' ∈ D, ad b = ad b' → b = b')
    (log : List (Bytes × State)) (support_added : ∀ e ∈ log, e.1 ∈ D) :
    ∀ (raw : AspisV8PairedCommitment.Table Bytes State) (encoded : Cache Addr State),
      (∀ b ∈ D, raw b = encoded (ad b)) →
      ∀ b ∈ D, (log.foldl (fun t e => AspisV8PairedCommitment.put t e.1 e.2) raw) b =
        (log.foldl (fun t e => Function.update t (ad e.1) (some e.2)) encoded) (ad b) := by
  induction log with
  | nil => intro raw encoded cache_added b hb; exact cache_added b hb
  | cons e rest ih =>
    intro raw encoded cache_added b hb
    apply ih (fun e he => support_added e (List.mem_cons_of_mem _ he)) _ _ _ b hb
    intro b' hb'
    by_cases he : b' = e.1
    · subst b'
      simp [AspisV8PairedCommitment.put]
    · have hn : ad b' ≠ ad e.1 := fun h => he (injective_added b' hb' e.1 (support_added e (by simp)) h)
      simp only [AspisV8PairedCommitment.put,if_neg he,Function.update_of_ne hn]
      exact cache_added b' hb'

#print axioms fold_recode63
end PTOP.AspisPrivacyCertificate62
