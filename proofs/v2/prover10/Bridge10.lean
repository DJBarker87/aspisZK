import Answers10
import Special9

namespace V2.Prover10
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP
open V2.Prover9 V2.Prover7 V2.Prover7.Withdrawal V2.Prover8.Witness
open V2.ProverRefine2 V2.ProverRefine4 V2.Compose
open V2.ZK3.Campaign.Seeded.Online hiding body
open aspis_core.field.decic f5w24_prover
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
attribute [local irreducible] log proofVec body cert
  Prover9.rounds Events.combined

def Inputs (k : RO.Exchange.Bytes) := Initial k ∨ Frames.Needs Frames.fixture k

theorem input_iff {O P : Oracle} (a : Answers O) (f : Frames.Reads Frames.fixture O) :
    Answers P ∧ Frames.Reads Frames.fixture P ↔ Agrees Inputs O P := by
  rw [initial_iff a,Frames.reads_iff _ f]
  exact ⟨fun ⟨l,r⟩ k h => h.elim (l k) (r k),
    fun h => ⟨fun k e => h k (.inl e),fun k e => h k (.inr e)⟩⟩

abbrev realTape (t : Tape) (agree : Agrees Inputs t.O sha256Real) : Tape :=
  ⟨sha256Real,(initial_iff t.answers).mpr fun k e => agree k (.inl e)⟩

theorem transfer_frames (t : Tape) (f : Frames.Reads Frames.fixture t.O)
    (agree : Agrees Inputs t.O sha256Real) (r : ReplayIn) (rel query : Decic)
    (hs : r.state = Frames.fixture.state 0)
    (hc : decicBytes rel ++ decicBytes query = Frames.fixture.claims) :
    @rounds t r rel query = cert ↔ @rounds (realTape t agree) r rel query = cert := by
  have real : Frames.Reads Frames.fixture (realTape t agree).O :=
    ((input_iff t.answers f).mpr agree).2
  exact (Frames.six_iff f r rel query hs hc).trans (Frames.six_iff real r rel query hs hc).symm

/-- Only calls answered by the recording in this proof require agreement.
The translated prefix and padded arithmetic are premises at the pinned host. -/
theorem bridge (lib : Prover8.Pinned) (t : Tape) (f : Frames.Reads Frames.fixture t.O)
    (agree : Agrees Inputs t.O sha256Real) (counts : Fill.Counts)
    {r : ReplayIn} (reached : Withdrawal.replayCall lib.toContracts = .ok (.Ok r))
    (pre : bytes r.buf.val = body) (ord : Ordered r.queries) (can : Canonical r)
    {rel query : Decic} (arith : @Arithmetic (realTape t agree) r rel query)
    (hs : r.state = Frames.fixture.state 0)
    (hc : decicBytes rel ++ decicBytes query = Frames.fixture.claims)
    (six : @rounds t r rel query = cert)
    (rows : ∀ a, Withdrawal.sumCall lib.toContracts = .ok (.Ok a) → ∀ i j,
      Payment.Pin3.rows statement (copyCoins (wideOf a)) (fromCols a.cols) i j = 0)
    (sums : ∀ a, Withdrawal.sumCall lib.toContracts = .ok (.Ok a) → ∀ j,
      Payment.Pin3.sums (fromCols a.cols) j = 0) :
    ProverRefinesModel5 ∧ Fixture.Issued proofVec ∧ bytes proofVec.val = Wire.encode log 0 ∧
      ∃ ranks, prove_f5w24_with_master_seed stmt (trace recovered) .S2 master =
        .ok (.Ok (proofVec,ranks,0#u8)) := by
  have actual := (transfer_frames t f agree r rel query hs hc).mp six
  have fixed := Prover9.pinned_iff.mpr lib
  have iss := @Prover9.issued (realTape t agree) fixed counts r reached pre ord can
    rel query arith actual rows sums rfl
  obtain ⟨hp,enc,k,_,driver⟩ := @Prover9.withdrawal (realTape t agree) fixed counts r
    reached pre ord can rel query arith actual
  exact ⟨hp,iss,enc,k,driver⟩

theorem selected_iff : Answers sha256Real ∧ Frames.Reads Frames.fixture sha256Real ↔
    Agrees Inputs Events.combined sha256Real := input_iff Events.initial Frames.answered

#print axioms input_iff
#print axioms transfer_frames
#print axioms bridge
#print axioms selected_iff
end
end V2.Prover10
