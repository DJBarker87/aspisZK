import Multi2Camp
import CampOwnArithmetic

/-! Core side-parameterized theorem combining `Multi2` (finite table of
protocols with distinct public inputs) + `CampOwn` (own proving with
`CBounded C q k n p` and arbitrary initial wallet store `st0`), split off
`MultiCompiled` (`AllPayA`) so peak RSS stays well below `-M 5000`. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
open Classical

namespace ManySpend.Main

open ManySpend.OnePayment ManySpend.Multi ManySpend.Multi2 V1Close
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.AdaptivePublic ManySpend.PublicProvider

local notation "Wire" => ManySpend2.AspisPublication.Publication
local notation "Pw" => ManySpend.Capacity.providerReadCap

/-- Model-verifier + row-dispatched honest-prover environment for a finite table
of protocols `rows`, using `Multi.lookup rows fallback x` to match `MultiTable.provider`. -/
def environment {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m)
    (serialize : Serializer8) (ownWallet : WalletStore)
    (D : AspisR1.LiteralByteProtocol.Decoder) :
    HonestCall.Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit
      (MultiTable.Seed rows) where
  verify := fun pub =>
    (@ManySpend.Camp.environment (ManySpend.Witness F) (MultiTable.Seed rows) D).verify pub
  ownProve := fun _ x w seed =>
    let j := Multi.lookup rows fallback x
    let row := rows j
    let P := row.protocol
    (ManySpend.convert
      (honestCallGuarded21
        (withCoins50
          (input pivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.terminal P.domain
            P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 row.aw row.ae w x ownWallet.history)
          seed.realCoins)
        ownWallet.nonces)).bind fun r =>
      .done (PublicProvider.nativeReply serialize x seed.realCoins r)
  contextStep := fun _ _ => ()

theorem verifyReads {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m)
    (serialize : Serializer8) (ownWallet : WalletStore)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (pub : Wire) (H : Bytes → State) :
    ManySpend.FiniteTree.queries H ((environment rows fallback serialize ownWallet D).verify pub) ≤ 1111 :=
  @ManySpend.Camp.verifyReads (ManySpend.Witness F) (MultiTable.Seed rows) D pub H

private theorem queries_bind_done {Q A R S : Type} (H : Q → A)
    (p : HonestCall.Program Q A R) (f : R → S) :
    ManySpend.FiniteTree.queries H (p.bind fun r => .done (f r)) =
      ManySpend.FiniteTree.queries H p := by
  induction p with
  | done r => rfl
  | ask q next ih =>
    simp only [HonestCall.Program.bind, ManySpend.FiniteTree.queries, ih]

theorem ownReads {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m)
    (serialize : Serializer8) (ownWallet : WalletStore)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (ctx : Unit) (pub : AspisRR.Public) (w : ManySpend.Witness F)
    (seed : MultiTable.Seed rows) (H : Bytes → State) :
    ManySpend.FiniteTree.queries H ((environment rows fallback serialize ownWallet D).ownProve ctx pub w seed) ≤ Pw := by
  change ManySpend.FiniteTree.queries H ((ManySpend.convert _).bind _) ≤ Pw
  rw [queries_bind_done, ManySpend.Camp.convert_queries]
  exact ManySpend.Capacity.native_read_envelope H _ _

section MultiOwnCore

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
variable (st0 ownWallet : WalletStore) (cost : ManySpend.Request → CallCost)
variable (charges : ManySpend.Request → CallCharges) (serialize : Serializer8)
variable (exposed : Wire → List Bytes)
variable (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
variable (rest : MultiCampaign.Rest (MultiTable.protocols rows))
variable (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)

theorem multiOwn_unrounded
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side0 : Multi.ScheduleSide rows fallback entry mu nu 0)
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let RP0 := MultiTable.provider rows fallback entry side0 st0 st0 cost charges serialize exposed
    let env := environment rows fallback serialize ownWallet D
    let L0 := MultiCut.campaignLaw rows fallback entry side0 st0 st0 cost charges serialize exposed
      env n rest C (PublicCampaign.walletLaw mu nu side0.keys)
    distributionDistance
      (L0.mass (fun d => test (pobservation (pexecution RP0 env .real () C d))))
      (L0.mass (fun d => test (pobservation (pexecution RP0 env .simulated () C d)))) ≤
      ManySpend.Arithmetic.manyPaymentBound n n PTOP.CallLawPivot.K
        (st0.nonces.length + st0.nonces.length)
        (ManySpend.CampOwn.phase q k n p) (ManySpend.CampOwn.phase q k n p) 0
        ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved
        (ManySpend.CampOwn.footprintT 1111 Pw p (ManySpend.CampOwn.budget Pw q k n p)) := by
  intro RP0 env L0
  have hB : ManySpend.CampaignBound.CBounded C (q + p * Pw) k n p :=
    ManySpend.CampaignBound.cbounded_mono C q k n p (q + p * Pw) k n p hclass
      (Nat.le_add_right q (p * Pw)) le_rfl le_rfl le_rfl
  have hV := verifyReads rows fallback serialize ownWallet D
  have hO := ownReads rows fallback serialize ownWallet D
  have budgets := ManySpend.CampOwn.endpoint_budgets RP0 env Pw hO () L0 C q k n p hclass
  have app : MultiCut.Applicability rows fallback entry side0 st0 st0 cost charges serialize exposed
      env n rest C (ManySpend.CampOwn.phase q k n p) (ManySpend.CampOwn.phase q k n p) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro kF _ other outside h
      exact ManySpend.CampaignBound.prefix_capacity RP0 env 1111 Pw Pw hV hO
        (fun world d i x r st ss H s => multi_call_reads rows fallback entry side0 st0 st0
          cost charges serialize exposed world d i x r st ss H s)
        _ _ _ _ _ _ _ _ hB _
    · intro kF _ other outside h obs
      exact ManySpend.CampaignBound.after_capacity RP0 env 1111 Pw Pw hV hO
        (fun world d i x r st ss H s => multi_call_reads rows fallback entry side0 st0 st0
          cost charges serialize exposed world d i x r st ss H s)
        _ _ _ _ _ _ _ _ hB _ _ _ _ _
    · exact multi_coverSim rows fallback entry side0 st0 st0 cost charges serialize exposed
        env n rest C distinct
    · intro kF _ other outside h r deliver next st ss j o _ σ tape
      exact ManySpend.CampaignBound.after_capacity RP0 env 1111 Pw Pw hV hO
        (fun world d i x r st ss H s => multi_call_reads rows fallback entry side0 st0 st0
          cost charges serialize exposed world d i x r st ss H s)
        _ _ _ _ _ _ _ _ hB _ _ _ _ _
  have logH : ∀ (mode : Nat → World) (d : Draw Unit Bytes State (MultiTable.Seed rows))
      (j : Nat) (r : ManySpend.Request) x,
      Entry.event (.request j r x) ∈ entries (HonestCall.RevPublic.canonicalExecution RP0 env mode () C d).journal →
        j < n := by
    intro mode d j r x hm
    exact ManySpend.CampaignBound.bounded_horizon RP0 env mode () C d (q + p * Pw) k n p hB j r x hm
  have pf : ∀ (m j : Nat) (d : Draw Unit Bytes State (MultiTable.Seed rows)),
      ((ManySpend.ProgBad.footprint (MultiProg.front rows fallback entry side0 st0 st0 cost charges
        serialize exposed env C (cutoff m) j d).final).length : ℚ) + 1 ≤
        ManySpend.CampOwn.footprintT 1111 Pw p (ManySpend.CampOwn.budget Pw q k n p) := by
    intro m j d
    have h := multi_front_footprint rows fallback entry side0 st0 st0 cost charges serialize exposed
      env C 1111 Pw hV hO (q + p * Pw) k n p hB (cutoff m) j d
    have h1 := Nat.succ_le_succ h
    unfold ManySpend.CampOwn.footprintT
    exact_mod_cast h1
  exact MultiCut.privacy_unrounded rows fallback entry side0 st0 st0 cost charges serialize exposed
    env n rest C (ManySpend.CampOwn.phase q k n p) (ManySpend.CampOwn.phase q k n p)
    distinct app (ManySpend.CampOwn.budget Pw q k n p) (Nat.le_refl n) budgets.1 logH
    (ManySpend.CampOwn.footprintT 1111 Pw p (ManySpend.CampOwn.budget Pw q k n p)) pf test

theorem multiOwn_bounded_store
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side0 : Multi.ScheduleSide rows fallback entry mu nu 0)
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20) (hstore : st0.nonces.length ≤ 2^80)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let RP0 := MultiTable.provider rows fallback entry side0 st0 st0 cost charges serialize exposed
    let env := environment rows fallback serialize ownWallet D
    let L0 := MultiCut.campaignLaw rows fallback entry side0 st0 st0 cost charges serialize exposed
      env n rest C (PublicCampaign.walletLaw mu nu side0.keys)
    distributionDistance
      (L0.mass (fun d => test (pobservation (pexecution RP0 env .real () C d))))
      (L0.mass (fun d => test (pobservation (pexecution RP0 env .simulated () C d)))) ≤
      (ManySpend.CampOwn.work q k n p : ℚ) / 2^100 :=
  (multiOwn_unrounded rows fallback entry st0 ownWallet cost charges serialize exposed D q k n p
    rest C side0 distinct hclass test).trans
    (ManySpend.CampOwn.arithmetic q k n p st0.nonces.length hn1 hn hstore)

theorem multiOwn_unbounded_store
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side0 : Multi.ScheduleSide rows fallback entry mu nu 0)
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let RP0 := MultiTable.provider rows fallback entry side0 st0 st0 cost charges serialize exposed
    let env := environment rows fallback serialize ownWallet D
    let L0 := MultiCut.campaignLaw rows fallback entry side0 st0 st0 cost charges serialize exposed
      env n rest C (PublicCampaign.walletLaw mu nu side0.keys)
    distributionDistance
      (L0.mass (fun d => test (pobservation (pexecution RP0 env .real () C d))))
      (L0.mass (fun d => test (pobservation (pexecution RP0 env .simulated () C d)))) ≤
      (ManySpend.CampOwn.work q k n p : ℚ) / 2^100 +
        96 * (n : ℚ) * (st0.nonces.length : ℚ) / 2^190 :=
  (multiOwn_unrounded rows fallback entry st0 ownWallet cost charges serialize exposed D q k n p
    rest C side0 distinct hclass test).trans
    (ManySpend.CampOwn.arithmetic_unbounded q k n p st0.nonces.length hn1 hn)

end MultiOwnCore

end ManySpend.Main
end
