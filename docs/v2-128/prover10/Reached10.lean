import Conflict10
import Special9

namespace V2.Prover10
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP
open V2.Prover9 V2.Prover7 V2.Prover7.Withdrawal V2.Prover8.Witness
open V2.ProverRefine2 V2.ProverRefine4
open aspis_core.field.decic
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
attribute [local irreducible] body Events.combined trial Prover9.replayCall Prover9.sumCall rounds

/-- Failure already occurs in the prefix, independently of the certificate frames. -/
theorem incompatible (lib : PinnedAt Events.combined) (counts : Fill.Counts)
    {r : ReplayIn} (reached : @Prover9.replayCall Events.tape lib = Result.ok (.Ok r))
    (pre : bytes r.buf.val = body) (ord : Ordered r.queries) (can : Canonical r)
    {rel query : Decic} (arith : @Arithmetic Events.tape r rel query)
    (rows : ∀ a, @Prover9.sumCall Events.tape lib = .ok (.Ok a) → ∀ i j,
      Payment.Pin3.rows statement (copyCoins (wideOf a)) (fromCols a.cols) i j = 0)
    (sums : ∀ a, @Prover9.sumCall Events.tape lib = .ok (.Ok a) → ∀ j,
      Payment.Pin3.sums (fromCols a.cols) j = 0) : False := by
  obtain ⟨a,atSum⟩ := @sum_reached Events.tape lib r reached
  obtain ⟨p,k,ok,_,out⟩ := @execution Events.tape lib counts r reached pre ord can rel query arith
  obtain ⟨p',k',also,wire,_⟩ := @wire_layout Events.tape lib counts r reached pre ord can rel query
    arith a atSum (rows a atSum) (sums a atSum)
  have eq := (Prod.mk.inj (core.result.Result.Ok.inj
    (Result.ok_injective (also.symm.trans ok)))).1
  subst p'
  rw [List.append_assoc] at out
  exact no_prefix wire _ out

#print axioms incompatible
end
end V2.Prover10
