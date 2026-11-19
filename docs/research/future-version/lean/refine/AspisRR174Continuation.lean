import AspisRR174Terminal

set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace AspisRR.Round174
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round168.Fixed.callCode Round168.Fixed.sample
  Round163Core.indexedValue Round163Core.indexedLog

/-- The exact honest prefix, exposing only its two public replies to the
continuation. Every sampler and honest read remains in chronological order. -/
def honestPair (tape : Nat → State) : Program Bytes State (Reply × Reply) :=
  bind (track (Round168.Fixed.sample tape 0 0) Round168.Fixed.initial) fun xh =>
    bind (track (Round168.Fixed.callCode tape 0 xh.1 xh.2) xh.2) fun rh =>
      bind (track (Round168.Fixed.sample tape 1 0)
        ⟨rh.2.table,rh.2.log,rh.2.replies ++ [rh.1.reply]⟩) fun yh =>
        bind (track (Round168.Fixed.callCode tape 0 yh.1 yh.2) yh.2) fun sh =>
          .done (rh.1.reply,sh.1.reply)

def pairLog (tape : Nat → State) (H : Bytes → State) :=
  Round168.Fixed.sampleLog tape H 0 ++ (Round168.Fixed.firstTrack tape H).1 ++
    Round168.Fixed.sampleLog tape H 1 ++ (Round168.Fixed.secondTrack tape H).1

theorem honest_pair_eval (tape : Nat → State) (H : Bytes → State) :
    eval H (honestPair tape) =
      (pairLog tape H,((Round168.Fixed.firstTrack tape H).2.1.reply,
        (Round168.Fixed.secondTrack tape H).2.1.reply)) := by
  simp only [honestPair,eval_bind,Round168.Fixed.sampled_eval,eval,List.append_nil]
  simp only [pairLog,Round168.Fixed.firstTrack,Round168.Fixed.secondTrack,
    Round168.Fixed.firstHistory,Round168.Fixed.nextHistory,Round168.Fixed.afterFirst,
    List.append_assoc]

/-- A public, unrestricted oracle program follows the honest prefix. It can
include the terminal verifier; neither inputs nor answers are constrained. -/
def twoCallProgram {O : Type} (tape : Nat → State)
    (post : Reply → Reply → Program Bytes State O) : Program Bytes State O :=
  bind (honestPair tape) fun replies => post replies.1 replies.2

theorem two_call_eval {O : Type} (tape : Nat → State)
    (post : Reply → Reply → Program Bytes State O) (H : Bytes → State) :
    eval H (twoCallProgram tape post) =
      let suffix := eval H (post (Round168.Fixed.firstTrack tape H).2.1.reply
        (Round168.Fixed.secondTrack tape H).2.1.reply)
      (pairLog tape H ++ suffix.1,suffix.2) := by
  simp only [twoCallProgram,eval_bind,honest_pair_eval]

/-- Both actual call logs split into tree, public semantics and openings.
The two sampler logs, including the public empty read, are retained intact. -/
theorem honest_pair_phases (tape : Nat → State) (H : Bytes → State) :
    pairLog tape H =
      Round168.Fixed.sampleLog tape H 0 ++
      (Round163Core.indexedLog (Round168.Fixed.saltAt tape H (Round156.base 0))
        (Round156.base 0) H 18 0 ++
       Round173.semanticLog H Round155.fixedPublic
         (Round168.Fixed.indexedValue tape (Round156.base 0) H 18 0) ++
       [(Round168.Fixed.indexedAddress tape (Round156.base 0) H 0,
          H (Round168.Fixed.indexedAddress tape (Round156.base 0) H 0)),
        (Round168.Fixed.indexedAddress tape (Round156.base 0) H 1,
          H (Round168.Fixed.indexedAddress tape (Round156.base 0) H 1))]) ++
      Round168.Fixed.sampleLog tape H 1 ++
      (Round163Core.indexedLog (Round168.Fixed.saltAt tape H (Round156.base 1))
        (Round156.base 1) H 18 0 ++
       Round173.semanticLog H Round155.fixedPublic
         (Round168.Fixed.indexedValue tape (Round156.base 1) H 18 0) ++
       [(Round168.Fixed.indexedAddress tape (Round156.base 1) H 0,
          H (Round168.Fixed.indexedAddress tape (Round156.base 1) H 0)),
        (Round168.Fixed.indexedAddress tape (Round156.base 1) H 1,
          H (Round168.Fixed.indexedAddress tape (Round156.base 1) H 1))]) := by
  rw [pairLog,(Round173.campaign_call_phases tape H).1,(Round173.campaign_call_phases tape H).2]

/-- Equality for every continuation and every full-view score, using exactly
B unopened second-stage coordinates and reconstructing all cache hits. -/
theorem two_call_phase_law {O : Type} (coins : Fin Round168.coinCount)
    (post : Reply → Reply → Program Bytes State O)
    (score : View Bytes State O → ℚ) :
    let p := twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post
    lazyMean p emptyTable score = mean (fun salt : Fin Round168.Fixed.N → State =>
      if Function.Injective salt then mean (fun labels : Fin B → State =>
        Round171.renewalMean (Round172.logicalReads (stagedTable coins salt labels) p)
          (fun r => score r.2))
      else Round171.renewalMean
        (Round172.logicalReads (Round102.install (Round168.address coins) salt emptyTable) p)
        (fun r => score r.2)) := by
  intro p
  exact continuation_phase_law coins p score

#print axioms honest_pair_eval
#print axioms two_call_eval
#print axioms honest_pair_phases
#print axioms two_call_phase_law
end AspisRR.Round174
end
