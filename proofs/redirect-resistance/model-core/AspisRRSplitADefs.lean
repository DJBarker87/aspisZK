import AspisRRBlitzAll4Core

/-! Delivery-only reclassification ("Option A") of shown vs withheld patch points.

Under delivery classification, a patch point of call `k` is SHOWN iff call `k`'s
successful reply was delivered (`ShownByD`); `RP.exposed` plays no part.
Branch B3 (`WithheldPatchFailureC`) consists solely of verifier contacts with
patch points of withheld or failed calls, bounded by the plug `HiddenReadBoundW`
and its natural campaign/verifier-free superset `WithheldPointRead`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.SplitA
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble
  AspisRR.RealKSBridge AspisRR.RealAssembleFinal AspisRR.RealHidden AspisRR.RealReuse AspisRR.RealReuseKS
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.OracleResampling (mean)
attribute [local instance] Classical.propDecidable

section Generic
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable {Statement Nullifier W' : Type}

/-- Boolean delivery-only shown predicate: the call's reply is delivered and
successful (`some _`). `RP.exposed` plays no part. -/
def shownD (deliver : Bool) (reply : HonestCall.Reply Publication) : Bool :=
  deliver && match reply with
    | some _ => true
    | none => false

/-- Call `k` is SHOWN by delivery: its successful reply was delivered in `J`.
Every patch point of call `k` is then in branch B2; `exposed` plays no part. -/
def ShownByD (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) (k : Nat) : Prop :=
  ∃ pub, Entry.event (.replyReturned k (some pub) true) ∈ entries J

theorem shownD_shownByD (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A))
    (k : Nat) (deliver : Bool) (reply : HonestCall.Reply Publication)
    (hJ : Entry.event (.replyReturned k reply deliver) ∈ entries J)
    (h : shownD deliver reply = true) : ShownByD J k := by
  unfold shownD at h
  cases deliver with
  | false => simp at h
  | true =>
    cases reply with
    | none => simp at h
    | some pub => exact ⟨pub, hJ⟩

theorem shownBy_imp_shownByD
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) (k : Nat) (q : Q)
    (h : ShownBy RP J k q) : ShownByD J k := by
  obtain ⟨pub, hJ, _⟩ := h
  exact ⟨pub, hJ⟩

/-- Address `q` was installed as a patch by call `k` in journal `J`. -/
def InstalledBy (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) (k : Nat) (q : Q) : Prop :=
  ∃ a, Aux.patch k q a .installed ∈ auxOf J

/-- Submission `j`'s verifier met a patch point of a delivered successful call. -/
def VerifierMeetsShownPatchD (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) (j : Nat) : Prop :=
  ∃ q k, Aux.patchedRead (.verifier j) q k ∈ auxOf J ∧ ShownByD J k

/-- Submission `j`'s verifier met a patch point of a withheld or failed call. -/
def VerifierMeetsWithheldPatch (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) (j : Nat) : Prop :=
  ∃ q k, Aux.patchedRead (.verifier j) q k ∈ auxOf J ∧ ¬ ShownByD J k

/-- Natural superset of the withheld-call hidden branch: ANY read by ANY origin
of a patch point belonging to a withheld or failed call (no reference to the
verifier, submission, or extractor). -/
def WithheldPointRead (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) : Prop :=
  ∃ o q k, Aux.patchedRead o q k ∈ auxOf J ∧ ¬ ShownByD J k

variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (V : PublicParser Public Statement Nullifier) (Rel : Public → W' → Prop)
variable (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))

/-- Branch 2 (B2, delivery classification): a failing new-statement submission
whose verifier met a patch point of a delivered successful call. -/
def ShownReuseFailureD (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) : Prop :=
  ∃ pos j pub, FailAtC RP V Rel extract J pos j pub ∧ VerifierMeetsShownPatchD J j

/-- Branch 3 (B3, delivery classification): a failing new-statement submission
whose verifier met a patch point of a withheld or failed call. -/
def WithheldPatchFailureC (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) : Prop :=
  ∃ pos j pub, FailAtC RP V Rel extract J pos j pub ∧ VerifierMeetsWithheldPatch J j

/-- Submission `j`'s verifier met a patch point of kind `κ` owned by a delivered
successful call. -/
def VerifierMeetsShownKindD (cls : Classification Q) (κ : PatchKind)
    (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) (j : Nat) : Prop :=
  ∃ q k, Aux.patchedRead (.verifier j) q k ∈ auxOf J ∧ ShownByD J k ∧ cls κ q

/-- B2 restricted to delivered-call patches of kind `κ`. -/
def ShownKindFailureD (cls : Classification Q) (κ : PatchKind)
    (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) : Prop :=
  ∃ pos j pub, FailAtC RP V Rel extract J pos j pub ∧ VerifierMeetsShownKindD cls κ J j

/-- Three-branch split under delivery classification: no patch (B1), patch of a
delivered successful call (B2), or patch of a withheld or failed call (B3). -/
theorem split3D (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    FreshFailureC RP V Rel extract J →
      VPFailC RP V Rel extract J ∨
      ShownReuseFailureD RP V Rel extract J ∨
      WithheldPatchFailureC RP V Rel extract J := by
  rintro ⟨pos, j, pub, s, h1, h2, h3, h4, h5⟩
  have hat : FailAtC RP V Rel extract J pos j pub := ⟨h1, s, h2, h3, h4, h5⟩
  by_cases hv : VerifierMeetsPatch J j
  · obtain ⟨q, k, hm⟩ := hv
    by_cases hs : ShownByD J k
    · exact Or.inr (Or.inl ⟨pos, j, pub, hat, q, k, hm, hs⟩)
    · exact Or.inr (Or.inr ⟨pos, j, pub, hat, q, k, hm, hs⟩)
  · exact Or.inl ⟨pos, j, pub, hat, hv⟩

theorem split3D_mass {T : Type} (law : HonestCall.Law T)
    (jour : T → List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    law.mass (fun t => FreshFailureC RP V Rel extract (jour t)) ≤
      law.mass (fun t => VPFailC RP V Rel extract (jour t)) +
      law.mass (fun t => ShownReuseFailureD RP V Rel extract (jour t)) +
      law.mass (fun t => WithheldPatchFailureC RP V Rel extract (jour t)) := by
  have h0 := mass_mono law _ _ (fun t h => split3D RP V Rel extract (jour t) h)
  have h1 := mass_or_le law (fun t => VPFailC RP V Rel extract (jour t))
    (fun t => ShownReuseFailureD RP V Rel extract (jour t) ∨ WithheldPatchFailureC RP V Rel extract (jour t))
  have h2 := mass_or_le law (fun t => ShownReuseFailureD RP V Rel extract (jour t))
    (fun t => WithheldPatchFailureC RP V Rel extract (jour t))
  linarith

theorem shownReuseD_split (cls : Classification Q)
    (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A))
    (hJ : ∀ o q k, Aux.patchedRead o q k ∈ auxOf J → Classified cls q) :
    ShownReuseFailureD RP V Rel extract J →
      ShownKindFailureD RP V Rel extract cls .transcript J ∨
      ShownKindFailureD RP V Rel extract cls .head J ∨
      ShownKindFailureD RP V Rel extract cls .root J := by
  rintro ⟨pos, j, pub, hat, q, k, hm, hs⟩
  obtain ⟨κ, hκ⟩ := hJ _ q k hm
  cases κ with
  | transcript => exact Or.inl ⟨pos, j, pub, hat, q, k, hm, hs, hκ⟩
  | head => exact Or.inr (Or.inl ⟨pos, j, pub, hat, q, k, hm, hs, hκ⟩)
  | root => exact Or.inr (Or.inr ⟨pos, j, pub, hat, q, k, hm, hs, hκ⟩)

/-- Pointwise inclusion of B3 into the verifier-free superset `WithheldPointRead`. -/
theorem withheldPatchFailureC_imp_withheldPointRead
    (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    WithheldPatchFailureC RP V Rel extract J → WithheldPointRead J := by
  rintro ⟨_, j, _, _, q, k, hm, hns⟩
  exact ⟨.verifier j, q, k, hm, hns⟩

end Generic

section Plug
/-- THE PLUG (delivery classification). The coin-averaged mass that the failing
submission's verifier meets a patch point of a withheld or failed call. -/
def HiddenReadBoundW
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx)
    (ext : Coins → Extractor (Witness := AspisR1.SpendRelation.Wspend) (Publication := Publication)
      (Q := Bytes) (A := State))
    (law : HonestCall.Law (Draw Secrets Bytes State Seed))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx) (B3 : ℚ) : Prop :=
  mean (fun c : Coins => law.mass (fun d =>
    WithheldPatchFailureC RPL V RelS (ext c) (simJournal RPL E ctx C d))) ≤ B3

/-- Trivial inclusion: any privacy-lane bound on `WithheldPointRead` (with no
reference to the verifier or extractor) supplies `HiddenReadBoundW`. -/
theorem hiddenReadBoundW_of_withheldPointRead
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx)
    (ext : Coins → Extractor (Witness := AspisR1.SpendRelation.Wspend) (Publication := Publication)
      (Q := Bytes) (A := State))
    (law : HonestCall.Law (Draw Secrets Bytes State Seed))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx) (B3 : ℚ)
    (hW : law.mass (fun d => WithheldPointRead (simJournal RPL E ctx C d)) ≤ B3) :
    HiddenReadBoundW RPL E V ctx ext law C B3 := by
  have h1 : ∀ c : Coins,
      law.mass (fun d => WithheldPatchFailureC RPL V RelS (ext c) (simJournal RPL E ctx C d)) ≤
        law.mass (fun d => WithheldPointRead (simJournal RPL E ctx C d)) :=
    fun c => mass_mono law _ _ (fun d h => withheldPatchFailureC_imp_withheldPointRead RPL V RelS (ext c) _ h)
  calc mean (fun c : Coins => law.mass (fun d =>
          WithheldPatchFailureC RPL V RelS (ext c) (simJournal RPL E ctx C d)))
      = cmean (fun c : Coins => law.mass (fun d =>
          WithheldPatchFailureC RPL V RelS (ext c) (simJournal RPL E ctx C d))) := rfl
    _ ≤ cmean (fun _ : Coins => law.mass (fun d => WithheldPointRead (simJournal RPL E ctx C d))) := cmean_mono h1
    _ = law.mass (fun d => WithheldPointRead (simJournal RPL E ctx C d)) := cmean_const _
    _ ≤ B3 := hW

end Plug
end AspisRR.SplitA

set_option pp.maxSteps 20 in
#check @AspisRR.SplitA.shownD_shownByD
#print axioms AspisRR.SplitA.shownD_shownByD
set_option pp.maxSteps 20 in
#check @AspisRR.SplitA.split3D
#print axioms AspisRR.SplitA.split3D
set_option pp.maxSteps 20 in
#check @AspisRR.SplitA.split3D_mass
#print axioms AspisRR.SplitA.split3D_mass
set_option pp.maxSteps 20 in
#check @AspisRR.SplitA.shownReuseD_split
#print axioms AspisRR.SplitA.shownReuseD_split
set_option pp.maxSteps 20 in
#check @AspisRR.SplitA.withheldPatchFailureC_imp_withheldPointRead
#print axioms AspisRR.SplitA.withheldPatchFailureC_imp_withheldPointRead
set_option pp.maxSteps 20 in
#check @AspisRR.SplitA.hiddenReadBoundW_of_withheldPointRead
#print axioms AspisRR.SplitA.hiddenReadBoundW_of_withheldPointRead
end
