import F2MorningCountedDriver

/-! Project an explicitly counted driver through the original ordered
page wrapper. The page-completion continuation and the opaque SHA
answers stay on their original branches. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning.Driver.OwnDriver

open HonestCall HonestCall.Rev2 AspisRR.RealCoupling AspisRRIdxGame AspisRROwnFree
open AspisRRPageOut AspisRRPageOut2Call AspisRRPage AspisRRIdxFinal AspisRREmit
open AspisE2E.F2Count (Point)
open AspisE2E.WitnessHardnessN1 (Key)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open ManySpend.Multi (CompiledPayment compiledRows)
open PTOP.R2L.Fix31Live
open PTOP.R2L.Fix32Core (pubFinishQueriesCore)
open AspisRefine.Stage2 (EntryContext)

variable {W Sub C R UA : Type}

private def inlinePage (fallback : R) : Nat → Program Bytes State R →
    (R → OwnDriver W Sub C) → OwnDriver W Sub C
  | _, .done r, k => k r
  | 0, .ask _ _, k => k fallback
  | n+1, .ask q next, k => .ask q (fun a => inlinePage fallback n (next a) k)

private theorem project_inlinePage (F : Point → Key) (fallback : R) (p : Program Bytes State R)
    (n : Nat) (k : R → OwnDriver W Sub C) :
    (inlinePage fallback n p k).project F =
      inlineProgFuel fallback n p (fun r => (k r).project F) := by
  induction p generalizing n with
  | done => cases n <;> rfl
  | ask q next ih => cases n <;> simp only [inlinePage, project, inlineProgFuel, ih]

private theorem within_inlinePage (own : Nat → C → AspisRR.Public → W → Script Bytes State (Reply WireI))
    (fallback : R) (p : Program Bytes State R) (n : Nat) (k : R → OwnDriver W Sub C)
    (m : Nat) (hk : ∀ r, Within own (k r) m) : Within own (inlinePage fallback n p k) m := by
  induction p generalizing n with
  | done r => cases n <;> exact hk r
  | ask q next ih =>
    cases n with
    | zero => exact hk fallback
    | succ n => exact fun a => ih a n

variable (post : CompiledPayment → WireI → Program Bytes State (Reply WireI))
variable (schedule : List CompiledPayment) (fallback : Fin schedule.length)
variable (allowed : Unit → ManySpend.Request → Prop) (dec : ∀ c r, Decidable (allowed c r))
variable (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA)

/-- The same call-counter, availability and page-read wrapper, with an
explicit driver KDF step forwarded at its original position. -/
def pageWrap : OwnDriver W EntryContext Unit → Nat → UA → OwnDriver W EntryContext Unit
  | .stop b, _, _ => .stop b
  | .ask q k, i, s => .ask q (fun a => pageWrap (k a) i s)
  | .call r deliver k, i, s =>
    if @decide (allowed () r) (dec () r) then
      .call r true (fun a =>
        let rep : Reply WireI := match a with | some rep => rep | none => none
        let rc := min (rngCap i) aC
        let sc := storeCapFrom ioOk ioNext 8 s
        let vis := truncateReply (min rc sc) rep
        let s' := nextAvailState ioNext rc sc rep s
        match vis with
        | none => pageWrap (k (if deliver then some none else none)) (i+1) s'
        | some w =>
          let j := ManySpend.Multi.lookup (compiledRows schedule) fallback r.publicInput
          let row := schedule[j.val]'j.isLt
          inlinePage none pubFinishQueriesCore (post row w) (fun out =>
            pageWrap (k (if deliver then some out else none)) (i+1) s'))
    else .call r deliver (fun a => pageWrap (k a) i s)
  | .prove x w k, i, s => .prove x w (fun a => pageWrap (k a) i s)
  | .submit p k, i, s => .submit p (fun a => pageWrap (k a) i s)
  | .advance c k, i, s => .advance c (pageWrap k i s)
  | .derive q k, i, s => .derive q (fun a => pageWrap (k a) i s)

theorem pageWrap_projection (F : Point → Key) (p : OwnDriver W EntryContext Unit) (i : Nat) (s : UA) :
    (pageWrap post schedule fallback allowed dec rngCap aC ioOk ioNext p i s).project F =
      pageOutMaskWrap2 post schedule fallback allowed dec rngCap aC ioOk ioNext (p.project F) i s := by
  induction p generalizing i s with
  | stop => rfl
  | ask _ k ih | prove _ _ k ih | submit _ k ih | advance _ k ih =>
    simp only [pageWrap, project, pageOutMaskWrap2, ih]
  | derive q k ih => exact ih (F q) i s
  | call r deliver k ih =>
    simp only [pageWrap, project, pageOutMaskWrap2]
    split
    · simp only [project]
      congr 1
      funext a
      cases a <;> dsimp only <;>
        split <;> simp only [project_inlinePage, *]
    · simp only [project, ih]

theorem pageWrap_within (own : Nat → Unit → AspisRR.Public → W → Script Bytes State (Reply WireI))
    (p : OwnDriver W EntryContext Unit) (i : Nat) (s : UA) (m : Nat) (h : Within own p m) :
    Within own (pageWrap post schedule fallback allowed dec rngCap aC ioOk ioNext p i s) m := by
  induction p generalizing i s m with
  | stop => trivial
  | ask q k ih => exact fun a => ih a i s m (h a)
  | prove x w k ih | submit p k ih =>
    obtain ⟨first, rest, hsum, hfirst, htail⟩ := h
    exact ⟨first, rest, hsum, hfirst, fun a => ih a i s rest (htail a)⟩
  | advance c k ih => exact ih i s m h
  | derive q k ih => exact ⟨h.1,fun a => ih a i s (m-1) (h.2 a)⟩
  | call r deliver k ih =>
    rw [pageWrap]
    split
    · intro a
      dsimp only
      split
      · exact ih _ _ _ m (h _)
      · exact within_inlinePage own _ _ _ _ m (fun out => ih _ _ _ m (h _))
    · exact fun a => ih a i s m (h a)

/-- The counted page wrapper driven by the admitted request's public
post-reply program. Refusal is represented by an absent route. -/
def pageWrapPublic (route : ManySpend.Request → Option (WireI → Program Bytes State (Reply WireI))) :
    OwnDriver W EntryContext Unit → Nat → UA → OwnDriver W EntryContext Unit
  | .stop b, _, _ => .stop b
  | .ask q k, i, s => .ask q (fun a => pageWrapPublic route (k a) i s)
  | .call r deliver k, i, s =>
    match route r with
    | none => .call r deliver (fun a => pageWrapPublic route (k a) i s)
    | some finish =>
      .call r true (fun a =>
        let rep : Reply WireI := match a with | some rep => rep | none => none
        let rc := min (rngCap i) aC
        let sc := storeCapFrom ioOk ioNext 8 s
        let vis := truncateReply (min rc sc) rep
        let s' := nextAvailState ioNext rc sc rep s
        match vis with
        | none => pageWrapPublic route (k (if deliver then some none else none)) (i+1) s'
        | some w => inlinePage none pubFinishQueriesCore (finish w) (fun out =>
            pageWrapPublic route (k (if deliver then some out else none)) (i+1) s'))
  | .prove x w k, i, s => .prove x w (fun a => pageWrapPublic route (k a) i s)
  | .submit p k, i, s => .submit p (fun a => pageWrapPublic route (k a) i s)
  | .advance c k, i, s => .advance c (pageWrapPublic route k i s)
  | .derive q k, i, s => .derive q (fun a => pageWrapPublic route (k a) i s)

/-- Equality as counted driver syntax, preserving every KDF branch
and every potentially queried page program. -/
theorem pageWrap_eq_public
    (route : ManySpend.Request → Option (WireI → Program Bytes State (Reply WireI)))
    (h : ∀ r, route r =
       if @decide (allowed () r) (dec () r) then
         some (post schedule[(ManySpend.Multi.lookup (compiledRows schedule) fallback r.publicInput).val])
       else none)
    (p : OwnDriver W EntryContext Unit) (i : Nat) (s : UA) :
    pageWrap post schedule fallback allowed dec rngCap aC ioOk ioNext p i s =
      pageWrapPublic rngCap aC ioOk ioNext route p i s := by
  induction p generalizing i s with
  | stop => rfl
  | ask _ _ ih | prove _ _ _ ih | submit _ _ ih | advance _ _ ih | derive _ _ ih =>
    simp only [pageWrap, pageWrapPublic, ih]
  | call r deliver k ih =>
    simp only [pageWrap, pageWrapPublic, h]
    split
    · congr 1
      funext a
      cases a <;> dsimp only <;> split <;> simp only [ih]
    · simp only [ih]

/-- A prepared page route performs only SHA work. It does not
consume the explicit KDF budget even on counterfactual replies. -/
theorem pageWrapPublic_within
    (route : ManySpend.Request → Option (WireI → Program Bytes State (Reply WireI)))
    (own : Nat → Unit → AspisRR.Public → W → Script Bytes State (Reply WireI))
    (p : OwnDriver W EntryContext Unit) (i : Nat) (s : UA) (m : Nat) (h : Within own p m) :
    Within own (pageWrapPublic rngCap aC ioOk ioNext route p i s) m := by
  induction p generalizing i s m with
  | stop => trivial
  | ask q k ih => exact fun a => ih a i s m (h a)
  | prove x w k ih | submit p k ih =>
    obtain ⟨first, rest, hsum, hfirst, htail⟩ := h
    exact ⟨first, rest, hsum, hfirst, fun a => ih a i s rest (htail a)⟩
  | advance c k ih => exact ih i s m h
  | derive q k ih => exact ⟨h.1,fun a => ih a i s (m-1) (h.2 a)⟩
  | call r deliver k ih =>
    rw [pageWrapPublic]
    split
    · exact fun a => ih a i s m (h a)
    · intro a
      dsimp only
      split
      · exact ih _ _ _ m (h _)
      · exact within_inlinePage own _ _ _ _ m (fun out => ih _ _ _ m (h _))

#print axioms pageWrap_projection
#print axioms pageWrap_within
#print axioms pageWrap_eq_public
#print axioms pageWrapPublic_within
end AspisE2E.F2Morning.Driver.OwnDriver
