import MultiProvider

/-! Pure privacy-lane real-code statement alignment for `MultiTable.provider`:
every successful `code` evaluation returns a wire whose `Publication.statement`
equals the request's public input `x`. Zero soundness-lane imports. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
open Classical
namespace ManySpend.MultiRplTr

open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open ManySpend.AdaptivePublic ManySpend.PrefixCandidates ManySpend.PublicProvider

local notation "Wire" => ManySpend2.AspisPublication.Publication

section TableAlignCode

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : Serializer8)
    (exposed : Wire → List Bytes)

set_option hygiene false in
local notation "RP_tbl" =>
  MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed

theorem multiTable_code_statement
    (i : Nat) (c : Unit) (r : ManySpend.Request) (x : AspisRR.Public) (w : ManySpend.Witness F)
    (pc : PC50) (st : WalletStore) (seed : MultiTable.Seed rows)
    (H : Bytes → State) (pub : Wire) (st' : WalletStore)
    (h : ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := Wire) (Ctx := Unit) (.code i)
      ((RP_tbl).base.code i c r x w pc st seed)).run H).1 = (some pub, st')) :
    (RP_tbl).base.publicationStatement pub = x := by
  cases c
  let j := Multi.lookup rows fallback x
  let row := rows j
  let P := row.protocol
  have hrun := ManySpend.PublicProvider.nativeCode_run pivot P.g P.base P.words (protocolLayout P)
    P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
    P.domain row.aw row.ae serialize i r x w pc st
    (Multi.projectSeed (MultiTable.protocols rows) j seed) H
  change ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
    (Publication := Wire) (Ctx := Unit) (.code i)
    (ManySpend.PublicProvider.nativeCode pivot P.g P.base P.words (protocolLayout P)
      P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
      P.domain row.aw row.ae serialize i () r x w pc st
      (Multi.projectSeed (MultiTable.protocols rows) j seed))).run H).1 = (some pub, st') at h
  rw [hrun] at h
  dsimp only at h
  have hrep : ManySpend.PublicProvider.nativeReply serialize x pc
      (AspisV8R19.MemoizedProgramLaw.eval H
        (honestCallGuarded21 (withCoins50
          (input pivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.terminal P.domain
            P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 row.aw row.ae w x st.history) pc)
          st.nonces)).2 = some pub :=
    congrArg Prod.fst h
  unfold ManySpend.PublicProvider.nativeReply at hrep
  split at hrep
  · cases hrep; rfl
  · cases hrep

end TableAlignCode
end ManySpend.MultiRplTr
end
