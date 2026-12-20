import F2MorningPreparedPageKernel
import F2MorningCountedPageDriver

/-! The actual counted page wrapper is reconstructed from the prepared
typed public rows and the allowed request's ordinal. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall ManySpend ManySpend.Multi ManySpend.RrFix ManySpend.AdaptivePublic
open AspisRRPage AspisRRPageOut3PrepProg AspisRRPageOut3Final7 AspisRRPageOut3Call
open AspisE2E.F2Morning.Driver
open AspisE2E.WitnessHardnessN1 (Key)
open AspisRefine.Stage2 (EntryContext)
open PTOP.R2L PTOP.Satisfier
open F2Fac F2Night F2Average Aeneas.Std
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open PVSim.Causal

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  publicPagePost walletPostProg

def preparedPageRoute (p : PreparedWalletPlan) (nfs : List Key) (r : Request) :
    Option (WireI → Program Bytes State (Reply WireI)) :=
  (routedRow p nfs r).map fun j => publicPagePost prepareViewProgTracked (restoreRow p nfs j)

theorem preparedPageRoute_traceMask (cs : List CompiledPayment) (hn : 0 < cs.length) (key : Key)
    (hReturn : ∀ j : Fin cs.length, I3.CompileReturn32 cs[j].payment cs[j].compiled)
    (hdistinct : Function.Injective (fun j : Fin cs.length => (compiledRows cs j).publicInput))
    (r : Request) (dec : Decidable (Allowed (schedulePolicy (compiledRows cs) (fixedEntry cs.length hn)) r)) :
    preparedPageRoute ⟨traceMaskSalts cs, mask cs hn (traceMaskIndex cs key)⟩
        ((traceMaskSalts cs).map (R0P.nullifierHash key)) r =
      if @decide _ dec then some
        (walletPostProg7Map cs[(lookup (compiledRows cs) (fixedFallback cs.length hn) r.publicInput).val])
      else none := by
  letI := dec
  unfold preparedPageRoute
  rw [routedRow_traceMask cs hn key hReturn r]
  by_cases h : Allowed (schedulePolicy (compiledRows cs) (fixedEntry cs.length hn)) r
  · have e := allowed_lookup (compiledRows cs) (fixedFallback cs.length hn) (fixedEntry cs.length hn) hdistinct r h
    rw [ite_eq_left h, ite_eq_left (decide_eq_true h)]
    exact (congrArg some (funext (preparedPagePost_traceMask cs hn key hReturn
      (fixedEntry cs.length hn r.note)))).trans
        (congrArg (fun j : Fin cs.length => some (walletPostProg7Map cs[j])) e.symm)
  · have hn' : ¬ @decide _ dec = true := fun ht => h (of_decide_eq_true ht)
    rw [ite_eq_right h, ite_eq_right hn']
    rfl

theorem preparedPageWrap_traceMask {W UA : Type} (cs : List CompiledPayment) (hn : 0 < cs.length) (key : Key)
    (hReturn : ∀ j : Fin cs.length, I3.CompileReturn32 cs[j].payment cs[j].compiled)
    (hdistinct : Function.Injective (fun j : Fin cs.length => (compiledRows cs j).publicInput))
    (dec : ∀ r, Decidable (Allowed (schedulePolicy (compiledRows cs) (fixedEntry cs.length hn)) r))
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA)
    (driver : OwnDriver W EntryContext Unit) (i : Nat) (s : UA) :
    OwnDriver.pageWrap walletPostProg7Map cs (fixedFallback cs.length hn)
      (fun _ r => Allowed (schedulePolicy (compiledRows cs) (fixedEntry cs.length hn)) r)
      (fun _ => dec) rngCap aC ioOk ioNext driver i s =
    OwnDriver.pageWrapPublic rngCap aC ioOk ioNext
      (preparedPageRoute ⟨traceMaskSalts cs, mask cs hn (traceMaskIndex cs key)⟩
        ((traceMaskSalts cs).map (R0P.nullifierHash key))) driver i s := by
  apply OwnDriver.pageWrap_eq_public
  intro r
  exact preparedPageRoute_traceMask cs hn key hReturn hdistinct r (dec r)

#print axioms preparedPageRoute_traceMask
#print axioms preparedPageWrap_traceMask
end AspisE2E.F2Morning.Probe
