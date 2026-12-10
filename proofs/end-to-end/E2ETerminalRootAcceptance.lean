import E2EAppendDischarge
import E2ELeafProvenanceInvariant

/-!
# E2ETerminalRootAcceptance — `TerminalRootAppendSound` from verifier acceptance

Fifth pass.  `TerminalRootAcceptanceSupport` is the per-root premise that replaces `TerminalRootAppendSound`
in the class predicate of Headline 2: for the root's own forward run it asks for the extractor output on every
verifier context of that run (`ExtractedAt`, supplied on the event `¬ rustFails` of M-F1-3) and for the
shared lane-account bytes (`SharedAt`, a runtime Rc/RefCell identity).  Current pin only.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.TerminalRootAcceptance

open Aeneas Aeneas.Std
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open AspisBlitzRustConv AspisBlitzRustConvW5
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisE2E.LeafTreeCore AspisE2E.AppendDischarge AspisE2E.LaneCodec
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.InvocationEnv7
open AspisX2

/-- Extractor output for every verifier context of the run. -/
def ExtractedAt (dc : DataCells) (lc : LamportCells) (run : PaymentRun19) : Prop :=
  ∀ c : EntryContext, RunContext19 dc lc run c →
    ∃ (input : Input) (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) (w : Wspend),
      EntryImage c input ∧ SemanticPublicWire.parsePublic input.statement.pubBytes = some decoded ∧
      Rspend decoded w

/-- Pool lane account guard bytes equal the verifier's lane snapshot bytes, for every verifier context of the run. -/
def SharedAt (dc : DataCells) (lc : LamportCells) (run : PaymentRun19) : Prop :=
  ∀ c : EntryContext, RunContext19 dc lc run c →
    ∀ ai2 la, Slice.index_usize run.accounts 2#usize = .ok ai2 →
      Slice.index_usize c.accounts 3#usize = .ok la → LaneBytesShared ai2 la

/-- Per-root premise replacing `TerminalRootAppendSound` in the class predicate of Headline 2. -/
def TerminalRootAcceptanceSupport (dc : DataCells) (lc : LamportCells)
    (pool : solana_pubkey.Pubkey) (env : InvocationSyscalls7) (r : Execution21) : Prop :=
  match r with
  | .call ix infos _ _ _ _ _ =>
    ix.program_id = pool →
    ∀ (clock : solana_clock.Clock) (rent : solana_rent.Rent),
      env.clock = .ok (.Ok clock) → env.rent = .ok (.Ok rent) →
      ExtractedAt dc lc ⟨pool, infos, ix.data.slice, clock.slot, rent, (), ()⟩ ∧
      SharedAt dc lc ⟨pool, infos, ix.data.slice, clock.slot, rent, (), ()⟩
  | _ => True

theorem terminalRootAppendSound_of_acceptance
    (D : LiteralByteProtocol.Decoder)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (dc : DataCells) (lc : LamportCells) (response : AspisX2.InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (H : Bytes → AspisV8R19.SourceDuplexStep.State) (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (env : InvocationSyscalls7) (pool : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (r : Execution21) (hS : TerminalRootAcceptanceSupport dc lc pool env r) :
    TerminalRootAppendSound env pool masterBytes r := by
  cases r with
  | call ix infos sg b a ok body =>
    intro hPool clock rent inputs layout marker plan feePlan created rt1 l1 verified host1 l2 result
      hClock hRent hLoad _ _ hVer hAuth
    obtain ⟨hEx, hSh⟩ := hS hPool clock rent hClock hRent
    exact terminalAppendVerified_of_forward_run_acceptance D ContractAny ContractReserve dc lc response
      boundary eqContract H runtime pool infos ix.data.slice clock.slot rent inputs layout verified host1 l1 l2
      result hLoad hVer hAuth hEx hSh
  | _ => trivial

#print axioms terminalRootAppendSound_of_acceptance

end AspisE2E.TerminalRootAcceptance
end
