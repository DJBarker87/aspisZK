import AspisRRBlitzB3fixW3Inclusion
import AspisRRBlitzB3fixHidden

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option pp.maxSteps 15
namespace AspisRR.BlitzB3fix.W3Mass
open HonestCall HonestCall.Rev2 AspisRR.RealHidden AspisRR.RealSimSplit AspisRR.RealSwap AspisRR.RealCoupling
open AspisRR.RealComposition AspisRR.RealDelivered AspisRR.BlitzGlue
open AspisRR.BlitzB3fix.Quotient AspisRR.BlitzB3fix.Forward
attribute [local instance] Classical.propDecidable
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample K : Type}
variable [DecidableEq Q]

/-- Independent replacement randomness cannot add an original draw to support. -/
theorem pairW_left {X Y : Type} (r : List (Y × ℚ)) :
    ∀ (l : List (X × ℚ)) (z : (X × Y) × ℚ), z ∈ pairW r l → z.1.1 ∈ l.map Prod.fst := by
  intro l
  induction l with
  | nil => intro z hz; simp [pairW] at hz
  | cons a l ih =>
    intro z hz
    simp only [pairW,List.mem_append,List.mem_map] at hz
    rcases hz with ⟨b,hb,rfl⟩ | hz
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih z hz)

theorem pairLaw_support_left {X Y : Type} (law : HonestCall.Law X) (klaw : HonestCall.Law Y)
    (z : X × Y) (hz : z ∈ (pairLaw law klaw).weights.map Prod.fst) : z.1 ∈ law.weights.map Prod.fst := by
  obtain ⟨w,hw,he⟩ := List.mem_map.mp hz
  have h := pairW_left klaw.weights law.weights w hw
  simpa only [he] using h

variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
variable (C : Campaign Public Witness Request Publication Q A Ctx)

/-- Three bounded unions. A later call is charged once against the whole prior
simulator-read list, so there is no pairwise n-squared forward term. -/
theorem hidden_read_le (law : HonestCall.Law (Draw Secrets Q A Seed))
    (slaw : Nat → HonestCall.Law (Seed × Seed)) (klaw : HonestCall.Law K)
    (scrub : Nat → K → SimStore → SimStore) (zero : Seed × Seed)
    (n B S : Nat) (eps deltaFresh epsFwd deltaScrub : ℚ)
    (hfwdNonneg : 0 ≤ epsFwd) (hC : CoinResample law slaw)
    (hFresh : Scrubbed.ReachablePatchFreshQ RP E ctx C law klaw scrub zero n eps deltaFresh)
    (hFwd : Forward.ForwardFreshBelow RP n slaw epsFwd)
    (hScrub : Scrubbed.StoreScrubBelow RP E ctx C law klaw scrub zero n deltaScrub)
    (hb : ∀ d ∈ law.weights.map Prod.fst,
      requestCount (entries (simJournal RP E ctx C d)) ≤ n ∧
      nReads (entries (simJournal RP E ctx C d)) ≤ B ∧
      readsFrom (entries (simJournal RP E ctx C d)) simSide ≤ S) :
    law.mass (fun d => HiddenRead RP (simJournal RP E ctx C d)) ≤
      n * ((B : ℚ) * eps + deltaFresh + deltaScrub) + n * ((S : ℚ) * epsFwd) := by
  let Qev := fun i => Scrubbed.quotientHitAt RP E ctx C scrub zero i
    (fun d (_ : K) v => suffixList RP E ctx C i B d v)
  let Fev := fun i (z : Draw Secrets Q A Seed × K) =>
    forwardHitAt RP E ctx C zero i (priorSimList RP E ctx C i S) z.1
  let Sev := fun i => Scrubbed.StoreScrubClash RP E ctx C scrub zero i
  let qu := fun z => ∃ i, i < n ∧ Qev i z
  let fu := fun z => ∃ i, i < n ∧ Fev i z
  let su := fun z => ∃ i, i < n ∧ Sev i z
  have hQ : (pairLaw law klaw).mass qu ≤ n * ((B : ℚ) * eps + deltaFresh) := by
    apply Hidden.mass_exists_below
    intro i hi
    apply hFresh i hi B (fun d (_ : K) v => suffixList RP E ctx C i B d v)
    intro d η v
    unfold suffixList
    split
    · exact Nat.zero_le _
    · exact List.length_take_le _ _
  have hF' := conditioned_forward_le RP E ctx C law slaw zero n epsFwd hfwdNonneg hC hFwd
  have hF : (pairLaw law klaw).mass fu ≤ n * ((S : ℚ) * epsFwd) := by
    apply Hidden.mass_exists_below
    intro i hi
    change (pairLaw law klaw).mass (fun z => forwardHitAt RP E ctx C zero i (priorSimList RP E ctx C i S) z.1) ≤ _
    rw [Scrubbed.pairLaw_left_mass]
    exact hF' i hi S (priorSimList RP E ctx C i S) (fun d => List.length_take_le _ _)
  have hS : (pairLaw law klaw).mass su ≤ n * deltaScrub := by
    exact Hidden.mass_exists_below _ _ _ n hScrub
  rw [← Scrubbed.pairLaw_left_mass law klaw]
  have hm : (pairLaw law klaw).mass (fun z => HiddenRead RP (simJournal RP E ctx C z.1)) ≤
      (pairLaw law klaw).mass (fun z => qu z ∨ fu z ∨ su z) := by
    apply mass_mono_support
    intro z hz hh
    obtain ⟨hr,hn,hs⟩ := hb z.1 (pairLaw_support_left law klaw z hz)
    exact W3Inclusion.hiddenReadScrubbedInclusion RP E ctx C scrub zero n B S z hr hn hs hh
  have hu := mass_or_le (pairLaw law klaw) qu (fun z => fu z ∨ su z)
  have hv := mass_or_le (pairLaw law klaw) fu su
  nlinarith

#check @hidden_read_le
#print axioms hidden_read_le
end AspisRR.BlitzB3fix.W3Mass
