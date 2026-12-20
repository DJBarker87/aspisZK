import F2AverageLivePlan
import F2MorningProbeView

/-! The challenge-filled prepared mask yields typed public rows, not
just serialized oracle answers. This exposes the exact simulator
protocol descriptor without inspecting a compiler witness. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning.Probe

open F2Fac F2Night AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisE2E.WitnessHardnessN1 (Key)
open ManySpend ManySpend.Multi ManySpend.RrFix
open PTOP.R2L PTOP.Satisfier PVSim.Causal
open V1Close (PublicProtocol)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

/-- One direct typed-row lookup. The salt nullifiers are inputs already
supplied by the existing key-recovery challenge. -/
def restoreRow (p : PreparedWalletPlan) (nfs : List Key) (j : Fin p.plan.size) : TypedPublic :=
  let r := p.plan.row j
  fill nfs r.1 r.2

def restoreRows (p : PreparedWalletPlan) (nfs : List Key) : List TypedPublic :=
  List.ofFn (restoreRow p nfs)

def restoreProtocols (eg : List Q4 → Bool) (tg g4 : PublicChallenges7 → Bool)
    (p : PreparedWalletPlan) (nfs : List Key) : ProtSig :=
  ⟨p.plan.size, fun j => protOfPublic eg tg g4 (restoreRow p nfs j)⟩

/-- On a canonical mask every restored typed field agrees with the
original compiler statement. This includes the terminal's snapshot,
index and variant rather than only the serialized nullifier. -/
theorem restoreRow_traceMask (cs : List CompiledPayment) (hn : 0 < cs.length) (key : Key)
    (hReturn : ∀ j : Fin cs.length, I3.CompileReturn32 cs[j].payment cs[j].compiled)
    (j : Fin cs.length) :
    restoreRow ⟨traceMaskSalts cs, mask cs hn (traceMaskIndex cs key)⟩
      ((traceMaskSalts cs).map (R0P.nullifierHash key)) j = typed cs[j] := by
  exact fill_erase _ _ _ _ (traceMask_matches cs key hReturn j)

theorem restoreRows_traceMask (cs : List CompiledPayment) (hn : 0 < cs.length) (key : Key)
    (hReturn : ∀ j : Fin cs.length, I3.CompileReturn32 cs[j].payment cs[j].compiled) :
    restoreRows ⟨traceMaskSalts cs, mask cs hn (traceMaskIndex cs key)⟩
      ((traceMaskSalts cs).map (R0P.nullifierHash key)) = publicSchedule cs := by
  apply List.ext_getElem
  · simp only [restoreRows, List.length_ofFn, publicSchedule_length]
    rfl
  · intro i hp hc
    simp only [restoreRows, List.getElem_ofFn, publicSchedule, List.getElem_map]
    exact restoreRow_traceMask cs hn key hReturn ⟨i, by simpa only [publicSchedule_length] using hc⟩

theorem restoreProtocols_traceMask (eg : List Q4 → Bool) (tg g4 : PublicChallenges7 → Bool)
    (cs : List CompiledPayment) (hn : 0 < cs.length) (key : Key)
    (hReturn : ∀ j : Fin cs.length, I3.CompileReturn32 cs[j].payment cs[j].compiled)
    (hGuards : ∀ j : Fin cs.length, cs[j].effects.earlyGuard = eg ∧
      cs[j].effects.traceGuard = tg ∧ cs[j].effects.guard4 = g4) :
    restoreProtocols eg tg g4 ⟨traceMaskSalts cs, mask cs hn (traceMaskIndex cs key)⟩
      ((traceMaskSalts cs).map (R0P.nullifierHash key)) = protSigOfCompiled cs := by
  refine congrArg (Sigma.mk cs.length) (funext fun j => ?_)
  change protOfPublic eg tg g4 (restoreRow _ _ j) = (compiledRows cs j).protocol
  rw [restoreRow_traceMask cs hn key hReturn j]
  exact (compiledRow_protocol_eq_protOfPublic eg tg g4 cs[j]
    (hGuards j).1 (hGuards j).2.1 (hGuards j).2.2).symm

def publicEq (a b : AspisRR.Public) : Bool :=
  decide (a.pubBytes = b.pubBytes) && decide (a.tag = b.tag)

theorem publicEq_true (a b : AspisRR.Public) : publicEq a b = true ↔ a = b := by
  cases a; cases b
  simp only [publicEq, Bool.and_eq_true, decide_eq_true_eq, AspisR1.UnifiedSampler.Public.mk.injEq]

/-- Public dispatch uses the note ordinal and one restored row. The
byte and tag equality test uses the same arguments as `Allowed`. -/
def routedRow (p : PreparedWalletPlan) (nfs : List Key) (r : Request) : Option (Fin p.plan.size) :=
  let j := fixedEntry p.plan.size p.plan.pos r.note
  if sourcePublicCheck r.publicInput && publicEq r.publicInput (Compile.sourcePublic (restoreRow p nfs j))
    then some j else none

open Classical in
theorem routedRow_traceMask (cs : List CompiledPayment) (hn : 0 < cs.length) (key : Key)
    (hReturn : ∀ j : Fin cs.length, I3.CompileReturn32 cs[j].payment cs[j].compiled)
    (r : Request) :
    routedRow ⟨traceMaskSalts cs, mask cs hn (traceMaskIndex cs key)⟩
      ((traceMaskSalts cs).map (R0P.nullifierHash key)) r =
      if Allowed (schedulePolicy (compiledRows cs) (fixedEntry cs.length hn)) r then
        some (fixedEntry cs.length hn r.note) else none := by
  let j := fixedEntry cs.length hn r.note
  let p : PreparedWalletPlan := ⟨traceMaskSalts cs, mask cs hn (traceMaskIndex cs key)⟩
  let nfs := (traceMaskSalts cs).map (R0P.nullifierHash key)
  change (if (sourcePublicCheck r.publicInput && publicEq r.publicInput
      (Compile.sourcePublic (restoreRow p nfs j))) = true then some j else none) =
    (if Allowed (schedulePolicy (compiledRows cs) (fixedEntry cs.length hn)) r then some j else none)
  have hrow : restoreRow p nfs j = typed cs[j] := restoreRow_traceMask cs hn key hReturn j
  rw [hrow]
  have htest : (sourcePublicCheck r.publicInput && publicEq r.publicInput
      (Compile.sourcePublic (typed cs[j]))) = true ↔
      Allowed (schedulePolicy (compiledRows cs) (fixedEntry cs.length hn)) r := by
    rw [Bool.and_eq_true, publicEq_true]
    rfl
  by_cases h : Allowed (schedulePolicy (compiledRows cs) (fixedEntry cs.length hn)) r
  · rw [ite_eq_left (htest.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun hh => h (htest.mp hh)), ite_eq_right h]

/-- The protocol descriptor uses no additional KDF oracle requests. This
counts oracle requests, leaving the public list processing explicit. -/
theorem restoreProtocols_noQueries (eg : List Q4 → Bool) (tg g4 : PublicChallenges7 → Bool)
    (p : PreparedWalletPlan) (nfs : List Key) (F : Key × Option Key → Key) :
    qs F (.ret (restoreProtocols eg tg g4 p nfs) : KQ ProtSig) = [] := rfl

#print axioms restoreRows_traceMask
#print axioms restoreProtocols_traceMask
#print axioms routedRow_traceMask
#print axioms restoreProtocols_noQueries
end AspisE2E.F2Morning.Probe
