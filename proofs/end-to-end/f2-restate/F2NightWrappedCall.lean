import AspisRRPageOut2Call
import AspisRRIdxFinalTable

/-! Exact call continuation of the wrapper used by the F2 witness observation. -/
set_option autoImplicit false
noncomputable section

namespace AspisE2E.F2Night

open HonestCall HonestCall.Rev2
open AspisRREnv AspisRROwnFree AspisRR.RustGame
open AspisRRIdxGame (WireI ctxToOwn untagCtx untag)
open AspisRRIdxFinal (ownTriv)
open AspisRRPageOut (inlineProgFuel)
open AspisRRPageOut2Call (pageOutMaskWrap2 campInlineProgFuel)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisRefine.Stage2 (EntryContext)
open PTOP.R2L.Fix31Live (storeCapFrom truncateReply nextAvailState)
open PTOP.R2L.Fix32Core (pubFinishQueriesCore)
open ManySpend.Multi (CompiledPayment compiledRows)

abbrev WrappedSource (W : Type) :=
  OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit

abbrev WrappedWire := ManySpend2.AspisPublication.Publication

abbrev WrappedModel (W : Type) :=
  Campaign AspisRR.Public W ManySpend.Request WrappedWire Bytes State Unit

abbrev WrapperOwn (W : Type) :=
  Nat → Unit → AspisRR.Public → W → Program Bytes State (Reply WireI)

private theorem inlineFree_ctxToOwn_unit
    {P Request Publication Sub Q A : Type}
    (own : Nat → Unit → P → Unit → Program Q A (Reply Publication))
    (C : CtxCampaign P Request Publication Sub Q A Unit) (o : Nat) :
    inlineFree (fun _ _ => ()) own (ctxToOwn C) () o = C := by
  induction C with
  | stop => rfl
  | ask q next ih => simp only [ctxToOwn, inlineFree, ih]
  | call r deliver next ih => simp only [ctxToOwn, inlineFree, ih]
  | submit code next ih => simp only [ctxToOwn, inlineFree, ih]
  | advance proposed next ih => simp only [ctxToOwn, inlineFree, ih]

/-- The model projection in the supported branch of the witness observation. -/
def wrappedModel {W V : Type} (own : WrapperOwn W) (tag : State → Nat)
    (pubOf : EntryContext → WrappedWire) (adm : EntryContext → Bool)
    (A : WrappedSource W) : WrappedModel V :=
  toModel pubOf adm (inlineFree (fun _ _ => ()) ownTriv
    (untag (W' := Unit) tag (fun _ _ => ()) own () A) () 0)

theorem wrappedModel_eq {W V : Type} (own : WrapperOwn W) (tag : State → Nat)
    (pubOf : EntryContext → WrappedWire) (adm : EntryContext → Bool)
    (A : WrappedSource W) :
    wrappedModel (V := V) own tag pubOf adm A =
      toModel pubOf adm (untagCtx tag (inlineFree (fun _ _ => ()) own A () 0)) := by
  unfold wrappedModel untag
  rw [inlineFree_ctxToOwn_unit]

/-- Only the visited bounded program reads are emitted. Exhaustion and normal return
    take the same continuation in the two presentations, including at fuel zero. -/
theorem wrappedModel_inlineProgFuel {W V R : Type}
    (own : WrapperOwn W) (tag : State → Nat)
    (pubOf : EntryContext → WrappedWire) (adm : EntryContext → Bool)
    (fallback : R) :
    ∀ (fuel : Nat) (p : Program Bytes State R) (cont : R → WrappedSource W),
      wrappedModel (V := V) own tag pubOf adm (inlineProgFuel fallback fuel p cont) =
        campInlineProgFuel fallback fuel p
          (fun rep => wrappedModel (V := V) own tag pubOf adm (cont rep))
  | fuel, .done _, _ => by cases fuel <;> rfl
  | 0, .ask _ _, _ => rfl
  | fuel + 1, .ask q next, cont => by
    simp only [wrappedModel_eq, inlineProgFuel, inlineFree, untagCtx, toModel, campInlineProgFuel]
    congr 1
    funext answer
    simpa only [wrappedModel_eq] using
      wrappedModel_inlineProgFuel (V := V) own tag pubOf adm fallback fuel (next answer) cont

section Call

variable {W V U : Type} (own : WrapperOwn W) (tag : State → Nat)
variable (pubOf : EntryContext → WrappedWire) (adm : EntryContext → Bool)
variable (post : CompiledPayment → WireI → Program Bytes State (Reply WireI))
variable (schedule : List CompiledPayment) (fallback : Fin schedule.length)
variable (allowed : Unit → ManySpend.Request → Prop)
variable (allowedDec : ∀ c r, Decidable (allowed c r))
variable (rngCap : Nat → Nat) (aCap : Nat) (ioOk : U → Bool) (ioNext : U → U)

theorem wrappedModel_call (r : ManySpend.Request) (deliver : Bool)
    (next : Option (Reply WireI) → WrappedSource W) (idx : Nat) (u : U) :
    let wrap := pageOutMaskWrap2 post schedule fallback allowed allowedDec rngCap aCap ioOk ioNext
    let model := wrappedModel (V := V) own tag pubOf adm
    let retag := fun (rep : Option (Reply WrappedWire)) =>
      rep.map (Option.map fun w => (w, tag w.usedKey))
    model (wrap (.call r deliver next) idx u) =
      if @decide (allowed () r) (allowedDec () r) then
        .call r true (fun reply =>
          let rep := (retag reply).getD none
          let rC := min (rngCap idx) aCap
          let sC := storeCapFrom ioOk ioNext 8 u
          let u' := nextAvailState ioNext rC sC rep u
          let cont := fun page => model (wrap (next (if deliver then some page else none)) (idx + 1) u')
          match truncateReply (min rC sC) rep with
          | none => cont none
          | some wire =>
            let j := ManySpend.Multi.lookup (compiledRows schedule) fallback r.publicInput
            campInlineProgFuel none pubFinishQueriesCore
              (post (schedule[j.val]'j.isLt) wire) cont)
      else
        .call r deliver (fun reply => model (wrap (next (retag reply)) idx u)) := by
  dsimp only
  rw [pageOutMaskWrap2]
  split
  · simp only [wrappedModel_eq, inlineFree, untagCtx, toModel]
    congr 1
    funext reply
    cases reply with
    | none => rfl
    | some rep =>
      dsimp only [Option.map_some, Option.getD_some]
      split <;> rename_i hbranch <;> rw [hbranch]
      simp only [← wrappedModel_eq]
      apply wrappedModel_inlineProgFuel
  · simp only [wrappedModel_eq, inlineFree, untagCtx, toModel]

end Call

#print axioms wrappedModel_eq
#print axioms wrappedModel_inlineProgFuel
#print axioms wrappedModel_call
end AspisE2E.F2Night
