import CausalOneTxEncoderFacts12c

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open PVSim.Prelude
attribute [local instance] Classical.propDecidable

theorem pack_success_slots12c (a : ArithFinal13p) (x : Public) (p : Publication)
    (H : Hash) (cert : Certificate13p) (slots : MergedSlots13p)
    (h : (eval H (packPost13p a x p)).2 = .packed13p cert slots) :
    mergedSlots13p p = .ok slots := by
  simp only [packPost13p,eval_bind] at h
  cases replay : (eval H (replayCode13p a x p 115 0 [])).2 with
  | error why => simp [replay,eval] at h
  | ok vs =>
    simp only [replay,eval_bind] at h
    cases hm : mergedSlots13p p with
    | error why => simp [hm,eval] at h
    | ok ss =>
      simp only [hm,eval,PackResult13p.packed13p.injEq] at h
      exact congrArg Except.ok h.2

theorem pack_success_wellshaped12c (a : ArithFinal13p) (x : Public) (p : Publication)
    (H : Hash) (cert : Certificate13p) (slots : MergedSlots13p)
    (h : (eval H (packPost13p a x p)).2 = .packed13p cert slots) :
    SuccessfulPack12c p (.packed13p cert slots) :=
  ⟨cert,slots,rfl,pack_success_slots12c a x p H cert slots h⟩

/-- No self-check is inserted. Both programs' chronological reads are retained. -/
theorem honestPublishedBytes_eval12c {C D : Type} (s : CallInputs7 C D)
    (a : ArithFinal13p) (store : Store) (H : Hash) (k : Nat) (p : Publication)
    (cert : Certificate13p) (slots : MergedSlots13p)
    (call : (eval H (honestCallGuarded s store)).2.outcome = .published k p)
    (packed : (eval H (packPost13p a s.publicInput p)).2 = .packed13p cert slots) :
    eval H (honestPublishedBytes12c s a store) =
      ((eval H (honestCallGuarded s store)).1 ++
        (eval H (packPost13p a s.publicInput p)).1,
       .published12c k p (encodeSummed12c s.publicInput p (.packed13p cert slots))) := by
  simp [honestPublishedBytes12c,eval_bind,call,packed,eval]

#print axioms pack_success_slots12c
#print axioms pack_success_wellshaped12c
#print axioms honestPublishedBytes_eval12c
end PVSim.Causal
end
