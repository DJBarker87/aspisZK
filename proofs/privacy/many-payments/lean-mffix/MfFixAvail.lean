import MsFinalAvail
import Own3Proto

/-! AUDIT 16 statement fixes (core layer):
1. `phasesWithAG` / `providerWithAG`: public simulator parameterized by explicit
   public availability `A` AND explicit public guards `(eg, tg, g4)` and constant
   wire variant `2 : Fin 256` (never reading `row.ready`, `P.earlyGuard`,
   `P.traceGuard`, `P.guard4`, `row.witness`, `row.aw`, `row.ae`, `row.wallet`).
2. `phasesWithAG_eq_phases` / `providerWithAG_eq_provider`: equality to the
   existing simulator/provider under shared availability and shared guard hypotheses.
3. Table/witness-independence theorems (`phasesWithAG_ignores_private`,
   `phasesWithAG_code_ignores_private_and_row_guards`,
   `phasesWithAG_compiled_eq_of_same_pub`, `phasesWithAG_compiled_code_eq_of_same_pub`):
   two tables with the same public data and shared parameters give the exact same
   simulator, independent of witnesses, wallets, allocators, availability, and
   (for `code`) even per-row guards.
4. Pairwise-distinct universe lemmas (`dedupBy_eq_self`, `anyTable_eq_self`,
   `anyTable_length_eq`): when `U` has pairwise distinct public inputs, no payment
   is dropped and `(anyTable U).length = U.length`. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
open Classical

namespace ManySpend.MfFix

open PTOP.R2L PTOP.Satisfier
open ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.MsFinal
open ManySpend.Own2 ManySpend.Own3
open AnyPayList V1Close
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.AdaptivePublic ManySpend.PublicProvider ManySpend.PrefixCandidates

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

/-! ### 1. Constant wire variant and public-guard simulator -/

/-- `sourceVariant` is definitionally the constant protocol wire format `2 : Fin 256`,
independent of `P`, `aw`, `ae`, and `reference`. -/
theorem sourceVariant_eq_two {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} (P : PublicProtocol pivot F E)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool) (s : Start F) :
    sourceVariant P aw ae s = (2 : Fin 256) := rfl

/-- Simulator phases with explicit public availability `A`, explicit public guards
`eg`, `tg`, `g4`, and constant wire variant `2 : Fin 256`.
Reads from `rows` ONLY:
- `(rows i).publicInput` inside `Multi.lookup rows fallback x` to obtain index `j`,
- `(rows j).protocol.{g, base, words, tower, ext, queryPoint, foldPoint}` (fixed constants
  for compiled payments),
- `protocolLayout (rows j).protocol` (fixed constant for compiled payments),
- `(rows j).protocol.terminal` (uniquely determined by public `x` for compiled payments).
Never reads `row.ready`, `P.earlyGuard`, `P.traceGuard`, `P.guard4`, `P.domain`,
`row.aw`, `row.ae`, `row.witness`, or `row.wallet`. -/
def phasesWithAG (W : OutputAdapter) {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m)
    (A : Nat → Fin 16 → Bool)
    (eg : List Q4 → Bool) (tg : PublicChallenges7 → Bool) (g4 : PublicChallenges7 → Bool)
    (serialize : PVSim.Causal.Serializer8) :
    ProgPhases AspisRR.Public ManySpend.Request W.Wire Bytes State Unit WalletStore
      (WireMulti.Seed rows) (WireMulti.SimSample rows) where
  sampler := fun _ _ _ _ st seed => .done ((seed.simCoins, seed.tapes), st)
  code := fun _ _ _ x sample st _ =>
    let j := Multi.lookup rows fallback x
    let P := (rows j).protocol
    .ask x.pubBytes (fun dig => .done
      (adapterResult W pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
        P.queryPoint P.foldPoint eg tg g4
        (fun _ => (2 : Fin 256))
        (fun _ _ => A) serialize x st sample.1 (sample.2 j) dig))

theorem phasesWithAG_eq_phases (W : OutputAdapter) {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m)
    (A : Nat → Fin 16 → Bool)
    (eg : List Q4 → Bool) (tg : PublicChallenges7 → Bool) (g4 : PublicChallenges7 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (hready : ∀ i : Fin m, (rows i).ready = fun _ t => A t)
    (heg : ∀ i : Fin m, (rows i).protocol.earlyGuard = eg)
    (htg : ∀ i : Fin m, (rows i).protocol.traceGuard = tg)
    (hg4 : ∀ i : Fin m, (rows i).protocol.guard4 = g4) :
    phasesWithAG W rows fallback A eg tg g4 serialize = WireMulti.phases W rows fallback serialize := by
  unfold phasesWithAG WireMulti.phases
  congr 1
  funext i c r x sample st dig
  dsimp only
  congr 1
  funext dig'
  congr 1
  let j := Multi.lookup rows fallback x
  have h1 : eg = (rows j).protocol.earlyGuard := (heg j).symm
  have h2 : tg = (rows j).protocol.traceGuard := (htg j).symm
  have h3 : g4 = (rows j).protocol.guard4 := (hg4 j).symm
  have h4 : (fun _ : AspisRR.Public => (2 : Fin 256)) =
      (fun _ => sourceVariant (rows j).protocol (rows j).aw (rows j).ae
        ⟨(rows j).witness, (rows j).publicInput, (rows j).wallet⟩) := rfl
  have h5 : (fun (_ : AspisRR.Public) (_ : WalletStore) => A) =
      (fun x' _ => (rows j).ready x') := by
    funext x' _
    exact (congrFun (hready j) x').symm
  rw [h1, h2, h3, h4, h5]

/-- Provider whose simulator uses explicit public availability `A` and explicit
public guards `(eg, tg, g4)` via `phasesWithAG`. -/
def providerWithAG (W : OutputAdapter) {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (rel : RelSpec rows entry)
    (initial simInitial : WalletStore)
    (A : Nat → Fin 16 → Bool)
    (eg : List Q4 → Bool) (tg : PublicChallenges7 → Bool) (g4 : PublicChallenges7 → Bool)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : W.Wire → List Bytes) :
    ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request W.Wire Bytes State Unit
      WalletStore WalletStore (WireMulti.Seed rows) PC50 (WireMulti.SimSample rows) :=
  let baseRP := MsFinal.provider W rows fallback entry side rel initial simInitial cost charges serialize exposed
  { base := { baseRP.base with simulate := (phasesWithAG W rows fallback A eg tg g4 serialize).forget }
    simulateP := phasesWithAG W rows fallback A eg tg g4 serialize
    exposed := exposed }

theorem providerWithAG_eq_provider (W : OutputAdapter) {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (rel : RelSpec rows entry)
    (initial simInitial : WalletStore)
    (A : Nat → Fin 16 → Bool)
    (eg : List Q4 → Bool) (tg : PublicChallenges7 → Bool) (g4 : PublicChallenges7 → Bool)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : W.Wire → List Bytes)
    (hready : ∀ i : Fin m, (rows i).ready = fun _ t => A t)
    (heg : ∀ i : Fin m, (rows i).protocol.earlyGuard = eg)
    (htg : ∀ i : Fin m, (rows i).protocol.traceGuard = tg)
    (hg4 : ∀ i : Fin m, (rows i).protocol.guard4 = g4) :
    providerWithAG W rows fallback entry side rel initial simInitial A eg tg g4 cost charges serialize exposed =
      MsFinal.provider W rows fallback entry side rel initial simInitial cost charges serialize exposed := by
  unfold providerWithAG
  dsimp only
  have hp := phasesWithAG_eq_phases W rows fallback A eg tg g4 serialize hready heg htg hg4
  rw [hp]
  rfl

/-! ### 2. Lifting shared guard hypotheses across `anyTable U` -/

theorem anyEarlyGuard_const (U : List CompiledPayment) (eg : List Q4 → Bool)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = eg)
    (i : Fin (anyTable U).length) :
    (compiledRows (anyTable U) i).protocol.earlyGuard = eg :=
  heg _ (anyTable_mem U i)

theorem anyTraceGuard_const (U : List CompiledPayment) (tg : PublicChallenges7 → Bool)
    (htg : ∀ c ∈ U, c.effects.traceGuard = tg)
    (i : Fin (anyTable U).length) :
    (compiledRows (anyTable U) i).protocol.traceGuard = tg :=
  htg _ (anyTable_mem U i)

theorem anyGuard4_const (U : List CompiledPayment) (g4 : PublicChallenges7 → Bool)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = g4)
    (i : Fin (anyTable U).length) :
    (compiledRows (anyTable U) i).protocol.guard4 = g4 :=
  hg4 _ (anyTable_mem U i)

/-! ### 3. Simulator independence of witnesses, wallets, allocators, availability, and row guards -/

/-- `Multi.lookup` depends only on the vector of `publicInput`s and `fallback`. -/
theorem lookup_eq_of_publicInput_eq {F E : Type} [Field F] [Field E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows1 rows2 : Fin m → Multi.Row pivot F E) (fallback : Fin m)
    (hpub : ∀ i, (rows1 i).publicInput = (rows2 i).publicInput)
    (x : AspisRR.Public) :
    Multi.lookup rows1 fallback x = Multi.lookup rows2 fallback x := by
  unfold Multi.lookup
  have hex : (fun i => (rows1 i).publicInput = x) = (fun i => (rows2 i).publicInput = x) := by
    funext i; rw [hpub i]
  rw [hex]

/-- Replace all private/effect fields of every row (`aw`, `ae`, `witness`, `wallet`, `ready`),
keeping `publicInput` and `protocol` unchanged. -/
def replacePrivate {F E : Type} [Field F] [Field E] {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E)
    (aw' : Fin m → OpeningMaterial21 → E5 → Bool)
    (ae' : Fin m → Vector5 256 → Bool)
    (w' : Fin m → ManySpend.Witness F)
    (wal' : Fin m → WalletStore)
    (rdy' : Fin m → AspisRR.Public → Nat → Fin 16 → Bool) :
    Fin m → Multi.Row pivot F E :=
  fun i => { rows i with aw := aw' i, ae := ae' i, witness := w' i, wallet := wal' i, ready := rdy' i }

/-- Literal equality of `phasesWithAG` when all private/effect fields (`aw`, `ae`,
`witness`, `wallet`, `ready`) are arbitrarily replaced (`audit12_sim_ignores_witness` style). -/
theorem phasesWithAG_ignores_private (W : OutputAdapter)
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m)
    (aw' : Fin m → OpeningMaterial21 → E5 → Bool)
    (ae' : Fin m → Vector5 256 → Bool)
    (w' : Fin m → ManySpend.Witness F)
    (wal' : Fin m → WalletStore)
    (rdy' : Fin m → AspisRR.Public → Nat → Fin 16 → Bool)
    (A : Nat → Fin 16 → Bool)
    (eg : List Q4 → Bool) (tg : PublicChallenges7 → Bool) (g4 : PublicChallenges7 → Bool)
    (serialize : PVSim.Causal.Serializer8) :
    phasesWithAG W (replacePrivate rows aw' ae' w' wal' rdy') fallback A eg tg g4 serialize =
      phasesWithAG W rows fallback A eg tg g4 serialize :=
  rfl

private theorem adapterResult_congr (W : OutputAdapter)
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool}
    {g1 g2 : PTOP.SpecAttempt.Public F E (PTOP.ComposeArithmetic22P.SemanticChallenges22 F) 10 64 22}
    {b1 b2 : Subfield F}
    {w1 : PTOP.ComposeArithmetic18P.CanonicalWords18 b1}
    {w2 : PTOP.ComposeArithmetic18P.CanonicalWords18 b2}
    {l1 : PTOP.ComposeArithmetic23P.TraceLayoutObligation23 pivot g1 (PTOP.TraceModelP.elig pivot g1) (PTOP.TraceModelP.depR pivot g1)}
    {l2 : PTOP.ComposeArithmetic23P.TraceLayoutObligation23 pivot g2 (PTOP.TraceModelP.elig pivot g2) (PTOP.TraceModelP.depR pivot g2)}
    {tw1 : PTOP.LinkModel.TowerBasis b1}
    {tw2 : PTOP.LinkModel.TowerBasis b2}
    {e1 e2 : _root_.Equiv E5 E}
    {tm1 tm2 : (Fin 3 → Fin 17 → F) → List F → PTOP.ComposeArithmetic22P.SemanticChallenges22 F → F}
    {qp1 qp2 : Nat → F × F} {fp1 fp2 : Nat → E × E}
    (eg : List Q4 → Bool) (tg : PublicChallenges7 → Bool) (g4 : PublicChallenges7 → Bool)
    (A : Nat → Fin 16 → Bool) (serialize : PVSim.Causal.Serializer8)
    (x : AspisRR.Public) (st : WalletStore) (c1 c2 : PC50)
    (t1 : ManySpend.PublicSampler.Tape pivot g1 b1 w1 l1 tw1 e1 tm1 qp1 fp1)
    (t2 : ManySpend.PublicSampler.Tape pivot g2 b2 w2 l2 tw2 e2 tm2 qp2 fp2)
    (dig : State)
    (hg : g1 = g2) (hb : b1 = b2) (hw : HEq w1 w2) (hl : HEq l1 l2)
    (htw : HEq tw1 tw2) (he : e1 = e2) (htm : tm1 = tm2) (hqp : qp1 = qp2) (hfp : fp1 = fp2)
    (hc : c1 = c2) (ht : HEq t1 t2) :
    adapterResult W pivot g1 b1 w1 l1 tw1 e1 tm1 qp1 fp1 eg tg g4
      (fun _ => (2 : Fin 256)) (fun _ _ => A) serialize x st c1 t1 dig =
    adapterResult W pivot g2 b2 w2 l2 tw2 e2 tm2 qp2 fp2 eg tg g4
      (fun _ => (2 : Fin 256)) (fun _ _ => A) serialize x st c2 t2 dig := by
  subst hg hb he htm hqp hfp hc
  cases hw; cases hl; cases htw; cases ht
  rfl

/-- Even when `rows1` and `rows2` ALSO differ in `earlyGuard`, `traceGuard`, `guard4`,
and `domain` (in addition to `witness`, `wallet`, `aw`, `ae`, `ready`), as long as they
agree on `publicInput` and the public protocol fields `(g, base, words, protocolLayout,
tower, ext, terminal, queryPoint, foldPoint)`, `phasesWithAG.code` produces the exact
same oracle program on any matching sample. -/
theorem phasesWithAG_code_ignores_private_and_row_guards (W : OutputAdapter)
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows1 rows2 : Fin m → Multi.Row pivot F E) (fallback : Fin m)
    (A : Nat → Fin 16 → Bool)
    (eg : List Q4 → Bool) (tg : PublicChallenges7 → Bool) (g4 : PublicChallenges7 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (hpub : ∀ i, (rows1 i).publicInput = (rows2 i).publicInput)
    (hg : ∀ i, (rows1 i).protocol.g = (rows2 i).protocol.g)
    (hbase : ∀ i, (rows1 i).protocol.base = (rows2 i).protocol.base)
    (hwords : ∀ i, HEq (rows1 i).protocol.words (rows2 i).protocol.words)
    (hlayout : ∀ i, HEq (protocolLayout (rows1 i).protocol) (protocolLayout (rows2 i).protocol))
    (htower : ∀ i, HEq (rows1 i).protocol.tower (rows2 i).protocol.tower)
    (hext : ∀ i, (rows1 i).protocol.ext = (rows2 i).protocol.ext)
    (hterm : ∀ i, (rows1 i).protocol.terminal = (rows2 i).protocol.terminal)
    (hqp : ∀ i, (rows1 i).protocol.queryPoint = (rows2 i).protocol.queryPoint)
    (hfp : ∀ i, (rows1 i).protocol.foldPoint = (rows2 i).protocol.foldPoint)
    (idx : Nat) (ctx : Unit) (req : ManySpend.Request) (x : AspisRR.Public)
    (sample1 : WireMulti.SimSample rows1) (sample2 : WireMulti.SimSample rows2)
    (hcoins : sample1.1 = sample2.1)
    (htape : HEq (sample1.2 (Multi.lookup rows1 fallback x))
                 (sample2.2 (Multi.lookup rows2 fallback x)))
    (st : WalletStore)
    (seed1 : WireMulti.Seed rows1) (seed2 : WireMulti.Seed rows2) :
    (phasesWithAG W rows1 fallback A eg tg g4 serialize).code idx ctx req x sample1 st seed1 =
    (phasesWithAG W rows2 fallback A eg tg g4 serialize).code idx ctx req x sample2 st seed2 := by
  dsimp only [phasesWithAG]
  have hlk := lookup_eq_of_publicInput_eq rows1 rows2 fallback hpub x
  let j := Multi.lookup rows2 fallback x
  have htape' : HEq (sample1.2 j) (sample2.2 j) := by
    change HEq (sample1.2 (Multi.lookup rows2 fallback x)) (sample2.2 (Multi.lookup rows2 fallback x))
    rwa [hlk] at htape
  change HonestCall.Program.ask x.pubBytes _ = HonestCall.Program.ask x.pubBytes _
  congr 1
  funext dig
  congr 1
  rw [hlk]
  exact adapterResult_congr W eg tg g4 A serialize x st sample1.1 sample2.1
    (sample1.2 j) (sample2.2 j) dig
    (hg j) (hbase j) (hwords j) (hlayout j) (htower j) (hext j) (hterm j) (hqp j) (hfp j)
    hcoins htape'

private theorem publicProtocol_ext_ivt {F E : Type} [Field F] [Field E] {pivot : Fin 10 → Bool}
    (P : PublicProtocol pivot F E) (idx : Nat) (var : R0P.Variant)
    (term : (Fin 3 → Fin 17 → F) → List F → PTOP.ComposeArithmetic22P.SemanticChallenges22 F → F)
    (hi : P.index = idx) (hv : P.variant = var) (ht : P.terminal = term) :
    P = { P with index := idx, variant := var, terminal := term } := by
  cases P
  dsimp only at hi hv ht
  subst hi hv ht
  rfl

/-- For every `CompiledPayment`, `(compiledRow c).protocol` is determined entirely by
`c.effects.{earlyGuard, traceGuard, guard4}` and the public statement `I3.publicOf32 c.payment c.compiled`. -/
theorem compiledRow_protocol_eq_protocolOfPublic (c : CompiledPayment) :
    (compiledRow c).protocol = Own2.protocolOfPublic c.effects (I3.publicOf32 c.payment c.compiled) := by
  have ⟨hterm, hidx, hvar⟩ := Own2.protocolOfPublic_compiled_fields c.effects c.payment c.compiled
  exact publicProtocol_ext_ivt (compiledRow c).protocol _ _ _ hidx.symm hvar.symm hterm.symm

/-- Two compiled payments with the same public input (`anyPub c1 = anyPub c2`) and the
same shared guards have identical `PublicProtocol`s (independent of witness, wallet,
availability, allocators, or payment compilation details). -/
theorem compiledRow_protocol_eq_of_same_pub (c1 c2 : CompiledPayment)
    (hpub : anyPub c1 = anyPub c2)
    (heg : c1.effects.earlyGuard = c2.effects.earlyGuard)
    (htg : c1.effects.traceGuard = c2.effects.traceGuard)
    (hg4 : c1.effects.guard4 = c2.effects.guard4) :
    (compiledRow c1).protocol = (compiledRow c2).protocol := by
  rw [compiledRow_protocol_eq_protocolOfPublic c1, compiledRow_protocol_eq_protocolOfPublic c2]
  have h1 : Own2.protocolOfPublic c1.effects (I3.publicOf32 c1.payment c1.compiled) =
      Own2.protocolOfPublic c1.effects (I3.publicOf32 c2.payment c2.compiled) :=
    Own3.protocolOfPublic_eq_of_sourcePublic_eq c1.effects _ _ hpub
  rw [h1]
  unfold Own2.protocolOfPublic
  rw [heg, htg, hg4]

private theorem lookup_fin_cast {F E : Type} [Field F] [Field E]
    {pivot : Fin 10 → Bool} {m1 m2 : Nat} (hm : m1 = m2)
    (rows2 : Fin m2 → Multi.Row pivot F E) (fallback1 : Fin m1) (x : AspisRR.Public) :
    (Multi.lookup (fun i : Fin m1 => rows2 (i.cast hm)) fallback1 x).cast hm =
      Multi.lookup rows2 (fallback1.cast hm) x := by
  subst hm
  rfl

private theorem phasesWithAG_fin_cast (W : OutputAdapter)
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m1 m2 : Nat} (hm : m1 = m2)
    (rows2 : Fin m2 → Multi.Row pivot F E) (fallback1 : Fin m1)
    (A : Nat → Fin 16 → Bool)
    (eg : List Q4 → Bool) (tg : PublicChallenges7 → Bool) (g4 : PublicChallenges7 → Bool)
    (serialize : PVSim.Causal.Serializer8) :
    HEq (phasesWithAG W (fun i : Fin m1 => rows2 (i.cast hm)) fallback1 A eg tg g4 serialize)
        (phasesWithAG W rows2 (fallback1.cast hm) A eg tg g4 serialize) := by
  subst hm
  exact HEq.rfl

private theorem phasesWithAG_code_fin_cast (W : OutputAdapter)
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m1 m2 : Nat} (hm : m1 = m2)
    (rows2 : Fin m2 → Multi.Row pivot F E) (fallback1 : Fin m1)
    (A : Nat → Fin 16 → Bool)
    (eg : List Q4 → Bool) (tg : PublicChallenges7 → Bool) (g4 : PublicChallenges7 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (idx : Nat) (ctx : Unit) (req : ManySpend.Request) (x : AspisRR.Public)
    (sample2 : WireMulti.SimSample rows2)
    (st : WalletStore) (seed2 : WireMulti.Seed rows2) :
    (phasesWithAG W (fun i : Fin m1 => rows2 (i.cast hm)) fallback1 A eg tg g4 serialize).code
      idx ctx req x (sample2.1, fun i => sample2.2 (i.cast hm)) st
      ⟨seed2.realCoins, seed2.simCoins, fun i => seed2.tapes (i.cast hm)⟩ =
    (phasesWithAG W rows2 (fallback1.cast hm) A eg tg g4 serialize).code
      idx ctx req x sample2 st seed2 := by
  subst hm
  rfl

/-- Two compiled payment tables of the same length with the same public inputs and shared
public guards give equal `phasesWithAG` simulators (as `HEq` across the equal `Seed` types,
and literal `Eq` on `code`), independent of witnesses, wallets, allocators, and availability. -/
theorem phasesWithAG_compiled_eq_of_same_pub (W : OutputAdapter)
    (U1 U2 : List CompiledPayment) (hlen : U1.length = U2.length)
    (fallback1 : Fin U1.length)
    (A : Nat → Fin 16 → Bool)
    (eg : List Q4 → Bool) (tg : PublicChallenges7 → Bool) (g4 : PublicChallenges7 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (hpub : ∀ i : Fin U1.length, anyPub U1[i] = anyPub U2[i.cast hlen])
    (heg1 : ∀ c ∈ U1, c.effects.earlyGuard = eg)
    (htg1 : ∀ c ∈ U1, c.effects.traceGuard = tg)
    (hg41 : ∀ c ∈ U1, c.effects.guard4 = g4)
    (heg2 : ∀ c ∈ U2, c.effects.earlyGuard = eg)
    (htg2 : ∀ c ∈ U2, c.effects.traceGuard = tg)
    (hg42 : ∀ c ∈ U2, c.effects.guard4 = g4) :
    HEq (phasesWithAG W (compiledRows U1) fallback1 A eg tg g4 serialize)
        (phasesWithAG W (compiledRows U2) (fallback1.cast hlen) A eg tg g4 serialize) := by
  let rows1 := compiledRows U1
  let rows2 : Fin U1.length → Multi.Row Compile.maskPivot F E :=
    fun i => compiledRows U2 (i.cast hlen)
  have hproto : ∀ i : Fin U1.length, (rows1 i).protocol = (rows2 i).protocol := fun i =>
    compiledRow_protocol_eq_of_same_pub U1[i] U2[i.cast hlen] (hpub i)
      ((heg1 _ (List.getElem_mem i.isLt)).trans (heg2 _ (List.getElem_mem (i.cast hlen).isLt)).symm)
      ((htg1 _ (List.getElem_mem i.isLt)).trans (htg2 _ (List.getElem_mem (i.cast hlen).isLt)).symm)
      ((hg41 _ (List.getElem_mem i.isLt)).trans (hg42 _ (List.getElem_mem (i.cast hlen).isLt)).symm)
  have hpub' : ∀ i : Fin U1.length, (rows1 i).publicInput = (rows2 i).publicInput := hpub
  have hstep1 : HEq (phasesWithAG W rows1 fallback1 A eg tg g4 serialize)
                    (phasesWithAG W rows2 fallback1 A eg tg g4 serialize) := by
    have hrepl : rows2 = replacePrivate rows1
        (fun i => (rows2 i).aw) (fun i => (rows2 i).ae)
        (fun i => (rows2 i).witness) (fun i => (rows2 i).wallet)
        (fun i => (rows2 i).ready) := by
      funext i
      dsimp only [replacePrivate]
      have hp := hproto i
      have hx := hpub' i
      cases hr1 : rows1 i
      cases hr2 : rows2 i
      rw [hr1, hr2] at hp hx
      dsimp only at hp hx
      rw [hp, hx]
    rw [hrepl]
    exact HEq.symm (heq_of_eq (phasesWithAG_ignores_private W rows1 fallback1 _ _ _ _ _ A eg tg g4 serialize))
  exact hstep1.trans (phasesWithAG_fin_cast W hlen (compiledRows U2) fallback1 A eg tg g4 serialize)

/-- Even WITHOUT assuming `U1` and `U2` share guards, two compiled payment tables with
the same public inputs produce the exact same `phasesWithAG.code` program. -/
theorem phasesWithAG_compiled_code_eq_of_same_pub (W : OutputAdapter)
    (U1 U2 : List CompiledPayment) (hlen : U1.length = U2.length)
    (fallback1 : Fin U1.length)
    (A : Nat → Fin 16 → Bool)
    (eg : List Q4 → Bool) (tg : PublicChallenges7 → Bool) (g4 : PublicChallenges7 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (hpub : ∀ i : Fin U1.length, anyPub U1[i] = anyPub U2[i.cast hlen])
    (idx : Nat) (ctx : Unit) (req : ManySpend.Request) (x : AspisRR.Public)
    (sample1 : WireMulti.SimSample (compiledRows U1))
    (sample2 : WireMulti.SimSample (compiledRows U2))
    (hcoins : sample1.1 = sample2.1)
    (htape : HEq (sample1.2 (Multi.lookup (compiledRows U1) fallback1 x))
                 (sample2.2 (Multi.lookup (compiledRows U2) (fallback1.cast hlen) x)))
    (st : WalletStore)
    (seed1 : WireMulti.Seed (compiledRows U1))
    (seed2 : WireMulti.Seed (compiledRows U2)) :
    (phasesWithAG W (compiledRows U1) fallback1 A eg tg g4 serialize).code idx ctx req x sample1 st seed1 =
    (phasesWithAG W (compiledRows U2) (fallback1.cast hlen) A eg tg g4 serialize).code idx ctx req x sample2 st seed2 := by
  let rows2 : Fin U1.length → Multi.Row Compile.maskPivot F E :=
    fun i => compiledRows U2 (i.cast hlen)
  have hterm : ∀ i : Fin U1.length,
      (compiledRows U1 i).protocol.terminal = (rows2 i).protocol.terminal := fun i => by
    have h1 := (Own2.protocolOfPublic_compiled_fields U1[i].effects U1[i].payment U1[i].compiled).1
    have h2 := (Own2.protocolOfPublic_compiled_fields U2[i.cast hlen].effects U2[i.cast hlen].payment U2[i.cast hlen].compiled).1
    have h3 := congrArg PublicProtocol.terminal
      (Own3.protocolOfPublic_eq_of_sourcePublic_eq U1[i].effects _ _ (hpub i))
    exact h1.symm.trans (h3.trans h2)
  have hlk2 : (Multi.lookup rows2 fallback1 x).cast hlen =
      Multi.lookup (compiledRows U2) (fallback1.cast hlen) x :=
    lookup_fin_cast hlen (compiledRows U2) fallback1 x
  have htape2 : HEq (sample1.2 (Multi.lookup (compiledRows U1) fallback1 x))
      (sample2.2 ((Multi.lookup rows2 fallback1 x).cast hlen)) := by
    rw [hlk2]; exact htape
  have hmain := phasesWithAG_code_ignores_private_and_row_guards W (compiledRows U1) rows2
    fallback1 A eg tg g4 serialize hpub
    (fun _ => rfl) (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)
    (fun _ => HEq.rfl) (fun _ => rfl) hterm (fun _ => rfl) (fun _ => rfl)
    idx ctx req x sample1 (sample2.1, fun i => sample2.2 (i.cast hlen))
    hcoins htape2 st seed1 ⟨seed2.realCoins, seed2.simCoins, fun i => seed2.tapes (i.cast hlen)⟩
  exact hmain.trans (phasesWithAG_code_fin_cast W hlen (compiledRows U2) fallback1 A eg tg g4 serialize
    idx ctx req x sample2 st seed2)

/-! ### 4. Pairwise-distinct universe: no payment dropped, length `|U|` -/

/-- When `l` already has pairwise distinct keys under `k`, `dedupBy k l = l` (nothing dropped). -/
theorem dedupBy_eq_self {α β : Type} (k : α → β) :
    ∀ (l : List α), l.Pairwise (fun a b => k a ≠ k b) → dedupBy k l = l
  | [], _ => rfl
  | a :: l, h => by
    rcases List.pairwise_cons.mp h with ⟨ha, hl⟩
    have ih := dedupBy_eq_self k l hl
    unfold dedupBy
    rw [ih]
    have hno : ¬ ∃ b ∈ l, k b = k a := by
      rintro ⟨b, hb, hkb⟩
      exact ha b hb hkb.symm
    simp only [hno, ↓reduceIte]

/-- When `U` has pairwise distinct public inputs, `anyTable U = U` (no payment dropped). -/
theorem anyTable_eq_self (U : List CompiledPayment)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b)) :
    anyTable U = U :=
  dedupBy_eq_self anyPub U hdistinct

/-- When `U` has pairwise distinct public inputs, `(anyTable U).length = U.length`. -/
theorem anyTable_length_eq (U : List CompiledPayment)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b)) :
    (anyTable U).length = U.length :=
  congrArg List.length (anyTable_eq_self U hdistinct)

end ManySpend.MfFix
end
