import rev.TopReverse

namespace V2.Refine.Rev
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false

local notation "m" => Record.excluded
local notation "bF" => V2.Refine.OnlineProof.basisF
local notation "D₀" => v2Geometry
local notation "pack₀" => V2.Refine.OnlineProof.v2Packing v2Geometry

/-- Extraction failure with exactly the V2-PIN-3 acceptance predicate of `TopIff.ModelAccepted`
(evaluated on raw `V2-PIN-3` wire traces `t` and proofs `x` via `Pin3Wire.mapTrace` and
`Pin3Wire.swapMagic`). -/
def wireMiss (p : Payment.Public) (env : Envelope) (Q : ℕ) (t : Exchange.Trace) : Prop :=
  Payment.validate p = some p.toStatement ∧
  let t' := Pin3Wire.mapTrace t
  ∃ (l : List (Fin Q)) (log : Run.Recorded t' bF l)
    (success : ∀ i, (Online.readCoins bF D₀ pack₀ t' log i).isSome)
    (leaves : Leaves Bytes) (x claims : Bytes) (stops : Stops),
    WireAcceptance log success leaves p env (Pin3Wire.swapMagic x) claims stops ∧
    let a := Online.attempt bF D₀ pack₀ t' log success leaves
    let c := Sequential.claim D₀ v2Layout t' a
    ¬ ∃ y, extract D₀ m (fillScaled v2Layout c.messages (allLeaves D₀ v2Layout t' c))
        a.w v2Scan Payment.perm (Payment.Pin3.relation p.toStatement D₀) = some y ∧
      Valid (Payment.Pin3.relation p.toStatement D₀) y ∧
      V2Model.Pin3AirRelation p.toStatement D₀ y

/-- Dropping the two wire restrictions preserves the witness to an extraction failure. -/
theorem wireMiss_included (p : Payment.Public) (env : Envelope) (Q : ℕ) (t : Exchange.Trace) :
    wireMiss p env Q t → OnlineV2.wireFailure p env v2Scan Q t := by
  rintro ⟨valid,l,log,success,leaves,x,claims,stops,accept,miss⟩
  exact ⟨valid,l,log,success,leaves,x,claims,stops,accept.1,miss⟩

theorem wire_bound (p : Payment.Public) (env : Envelope) (u : Exchange.User)
    (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (V2.Sound.event fun y : Exchange.Words Q =>
        wireMiss p env Q (byteRun u Q [] y)) ≤ Q * (RO.factor * readLimit) + J Q := by
  apply le_trans _ (v2_online_byteOracle_scanOrder p env u bch Q).1
  apply prob_mono
  intro y hy
  rw [occurs] at hy ⊢
  exact wireMiss_included p env Q _ hy

#print axioms wireMiss_included
#print axioms wire_bound
end
end V2.Refine.Rev
