import F2MorningObserveHOut
import F2MorningChronologicalWitnessBound

/-! Dependent-`SimSample` lift of `common_packet_bound` and
`chronological_witness_bound`, and abstract-row composition with
`fixedOutside_common_hLaw` and `observe_common_hOut_core` at a
fixed-outside common tape. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false

noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall HonestCall.Rev2 AspisWX
open AspisE2E.F2Law AspisE2E.F2Count AspisE2E.F2Reduction AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisE2E.F2Keyed AspisE2E.WitnessHardnessN1 F2Fac
open AspisE2E.UtxoConservation (epsP2Coll)
open AspisE2E.F2Morning.Driver
open AspisRR.RealStatement AspisRR.RealWitnessGame AspisRR.RealCoupling AspisRR.RealAssemble AspisRR.RealComposition
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealSwap
open AspisRR.TableEnv (modelEnvT)
open AspisRRIdxGame
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.FiniteLaw
open ManySpend.PublicSampler ManySpend.PublicCampaign ManySpend.AdaptivePublic ManySpend.RrFix
open PTOP.Satisfier PTOP.R2L PTOP.AspisPrivacyCertificate50P
open PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1 AspisWideTower CompPoly AspisRRFastDec
open AspisRefine.Stage2 (EntryContext)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

private abbrev DepPacket (Req Pub Store SimStore : Type) :=
  (Journal AspisRR.Public Req Pub Bytes State Unit Store SimStore × List AspisRR.Public) ×
    List (Key × Option Key)

/-- Dependent-`Sample`/`SimSample` version of `common_packet_bound`, matching
`MultiRpl.provider (rows i)` whose `SimSample` depends on the row schedule `i`. -/
theorem common_packet_bound_dep {I Secrets Witness Req Pub Store SimStore Common : Type}
    {Seed Sample SimSample Old : I → Type}
    (R : ∀ i, Provider Secrets AspisRR.Public Witness Req Pub Bytes State Unit Store SimStore
      (Seed i) (Sample i) (SimSample i))
    (toIn : Pub → AspisR1.OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (Phi : Law I) (old : ∀ i, Law (Old i)) (common : Law Common)
    (original : ∀ i, Old i → DepPacket Req Pub Store SimStore)
    (replay : I → Common → DepPacket Req Pub Store SimStore)
    (hLaw : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (test : DepPacket Req Pub Store SimStore → Prop),
      (old i).mass (fun d => test (original i d)) = common.mass (fun c => test (replay i c)))
    (NU N : Nat) (key : I → Fin NU → Key)
    (Aux : Fin NU → Type) (aux : ∀ u, I → Aux u) (A : ∀ u, QAlg (Aux u × Common))
    (hHon : ∀ z ∈ (Law.sigmaD Phi (fun _ => common)).weights.map Prod.fst,
      ∀ u ∈ ((replay z.1 z.2).1.2).filterMap AspisRREnv.realSourceParser.parse,
        ∃ i, ∃ salt : Key, u.nullifier = R0P.nullifierHash (key z.1 i) salt)
    (hOut : ∀ u, ∀ z ∈ (Law.sigmaD Phi (fun _ => common)).weights.map Prod.fst,
      ((A u).toAlg.output (key z.1 u) (aux u z.1, z.2)).1 =
        resultKey (packetProbe (fun _ : Unit => R z.1) toIn D interp hok coins () (replay z.1 z.2)))
    (hOuter : ∀ u, KeyUniformIndep Phi (fun i => key i u) (aux u))
    (hCount : ∀ u, (A u).QCountLe N)
    (hROM : ∀ u, KDFRandomOracle (Law.sigmaD Phi (fun _ => common))
      (fun z => key z.1 u) (fun z => (aux u z.1, z.2)) (A u))
    (hCR : (Law.sigmaD Phi (fun _ => common)).mass (fun z =>
      packetCollision (fun _ : Unit => R z.1) toIn D interp hok coins
        ((List.finRange NU).map (key z.1)) () (replay z.1 z.2)) ≤ epsP2Coll N) :
    (Law.sigmaD Phi old).mass (fun z =>
      packetWin (fun _ : Unit => R z.1) toIn D interp hok coins () (original z.1 z.2)) ≤
      epsB4 NU N + epsP2Coll N := by
  let law := Law.sigmaD Phi (fun _ => common)
  let tested := fun z : Σ _ : I, Common =>
    packetWin (fun _ : Unit => R z.1) toIn D interp hok coins () (replay z.1 z.2)
  have hmass : (Law.sigmaD Phi old).mass
      (fun z => packetWin (fun _ : Unit => R z.1) toIn D interp hok coins () (original z.1 z.2)) =
      law.mass tested := by
    rw [sigmaD_mass Phi old (fun i d =>
      packetWin (fun _ : Unit => R i) toIn D interp hok coins () (original i d))]
    unfold law tested
    rw [sigmaD_mass Phi (fun _ => common) (fun i c =>
      packetWin (fun _ : Unit => R i) toIn D interp hok coins () (replay i c))]
    unfold ManySpend.RrFinalM2.tableLawExp
    congr 1
    apply List.map_congr_left
    intro z hz
    exact congrArg (fun t => z.2 * t)
      (hLaw z.1 (List.mem_map_of_mem hz) (packetWin (fun _ : Unit => R z.1) toIn D interp hok coins ()))
  rw [hmass]
  let found := fun z : Σ _ : I, Common =>
    packetCollision (fun _ : Unit => R z.1) toIn D interp hok coins
      ((List.finRange NU).map (key z.1)) () (replay z.1 z.2)
  apply witness_mass_le_ideal_or_collision law NU (fun z => key z.1)
    (fun z => (replay z.1 z.2).1.2)
    (fun z => packetCandidates (fun _ : Unit => R z.1) toIn D interp hok coins () (replay z.1 z.2)) hHon
    (fun u => Aux u × Common) (fun u z => (aux u z.1, z.2)) A N found
  · intro u z hz h
    obtain ⟨x, w, hw, hsk⟩ := h
    have hc := contactScan_covers_candidate (R z.1) AspisRREnv.realSourceParser toIn D interp hok coins
      _ _ x w hw
    rw [hOut u z hz]
    rcases hc with hg | hlearned
    · exact Or.inl (hg.trans hsk)
    · exact Or.inr (Or.inr hlearned)
  · intro u
    exact (sigmaD_commonProjection_unif_iff Phi (fun _ => common) common (fun _ => id)
      (fun _ _ => rfl) (fun i => key i u) (aux u)).2 (hOuter u)
  · exact hCount
  · exact hROM
  · intro z _ h
    exact Or.inl h
  · exact ⟨AspisRR.RealComposition.mass_mono law,
      fun z => packetCollision_global (fun _ : Unit => R z.1) toIn D interp hok coins _ () _, hCR⟩

attribute [local irreducible] originalWitnessTest witnessPacket packetWin campaignEscapes Law.sigmaD
attribute [local irreducible] cappedPreparedProbeQAlg packetProbe packetCollision postChallengeProbe
attribute [local irreducible] MultiRpl.provider restoreView

/-- Dependent-`Sample`/`SimSample` version of `chronological_witness_bound`. -/
theorem chronological_witness_bound_dep {I Witness Req Pub Store SimStore Common : Type}
    {Seed Sample SimSample : I → Type}
    (RP : ∀ i, ProgProvider Unit AspisRR.Public Witness Req Pub Bytes State Unit Store SimStore
      (Seed i) (Sample i) (SimSample i))
    (env : ∀ i, Environment AspisRR.Public Witness Pub Bytes State Unit (Seed i))
    (p : I → Explicit AspisRR.Public Witness Req Pub Bytes State Unit)
    (x0 : AspisRR.Public) (toIn : Pub → AspisR1.OraclePortStoredExperimentC4.Input)
    (D : LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (Phi : Law I) (L : ∀ i, Law (Draw Unit Bytes State (Seed i))) (common : Law Common)
    (dom : Finset Bytes) (replace : ∀ i, Draw Unit Bytes State (Seed i) → Bytes → State)
    (hReplace : ∀ i d q, q ∈ dom → replace i d q = d.oracle q)
    (replay : I → Common → DepPacket Req Pub Store SimStore)
    (hLaw : ∀ i ∈ Phi.weights.map Prod.fst, ∀ test : DepPacket Req Pub Store SimStore → Prop,
      (L i).mass (fun d => test (witnessPacket (RP i) (env i) x0 (p i)
        (wview { d with oracle := replace i d }) ())) = common.mass (fun c => test (replay i c)))
    (NU N : Nat) (key : I → Fin NU → Key)
    (Aux : Fin NU → Type) (aux : ∀ u, I → Aux u)
    (plan : ∀ u, Aux u × Common → PreparedWalletPlan)
    (probe : ∀ u, Aux u × Common → List Key → KQ (Option (Key × List Answer)))
    (hHon : ∀ z ∈ (Law.sigmaD Phi (fun _ => common)).weights.map Prod.fst,
      ∀ u ∈ ((replay z.1 z.2).1.2).filterMap AspisRREnv.realSourceParser.parse,
        ∃ i, ∃ salt : Key, u.nullifier = R0P.nullifierHash (key z.1 i) salt)
    (hOut : ∀ u, ∀ z ∈ (Law.sigmaD Phi (fun _ => common)).weights.map Prod.fst,
      ((cappedPreparedProbeQAlg (plan u) (probe u) N).toAlg.output (key z.1 u) (aux u z.1, z.2)).1 =
        resultKey (packetProbe (fun _ : Unit => (RP z.1).base) toIn D interp hok coins () (replay z.1 z.2)))
    (hOuter : ∀ u, KeyUniformIndep Phi (fun i => key i u) (aux u))
    (hROM : ∀ u, KDFRandomOracle (Law.sigmaD Phi (fun _ => common))
      (fun z => key z.1 u) (fun z => (aux u z.1, z.2)) (cappedPreparedProbeQAlg (plan u) (probe u) N))
    (hCR : (Law.sigmaD Phi (fun _ => common)).mass (fun z =>
      packetCollision (fun _ : Unit => (RP z.1).base) toIn D interp hok coins
        ((List.finRange NU).map (key z.1)) () (replay z.1 z.2)) ≤ epsP2Coll N) :
    (Law.sigmaD Phi L).mass (fun z =>
      originalWitnessTest (RP z.1) (env z.1) toIn D interp hok coins () x0 (p z.1) z.2) ≤
      (epsB4 NU N + epsP2Coll N) + (Law.sigmaD Phi L).mass (fun z =>
        campaignEscapes (RP z.1) (env z.1) () (forget realKDF (p z.1)) dom
          { z.2 with oracle := replace z.1 z.2 }) := by
  let J := Law.sigmaD Phi L
  let W := fun z : Σ i, Draw Unit Bytes State (Seed i) =>
    originalWitnessTest (RP z.1) (env z.1) toIn D interp hok coins () x0 (p z.1) z.2
  let packet := fun i (d : Draw Unit Bytes State (Seed i)) =>
    witnessPacket (RP i) (env i) x0 (p i) (wview { d with oracle := replace i d }) ()
  let W' := fun z : Σ i, Draw Unit Bytes State (Seed i) =>
    packetWin (fun _ : Unit => (RP z.1).base) toIn D interp hok coins () (packet z.1 z.2)
  let escape := fun z : Σ i, Draw Unit Bytes State (Seed i) =>
    campaignEscapes (RP z.1) (env z.1) () (forget realKDF (p z.1)) dom
      { z.2 with oracle := replace z.1 z.2 }
  have hPointwise (z : Σ i, Draw Unit Bytes State (Seed i)) (h : W z) : W' z ∨ escape z := by
    have hf : z.2.family = () := Subsingleton.elim _ _
    have hr := originalWitnessTest_sha_or_packetWin (RP z.1) (env z.1) x0 (p z.1)
      toIn D interp hok coins z.2 dom (replace z.1 z.2) (hReplace z.1 z.2) h
    simpa only [W', escape, packet, hf] using hr
  have hSHA : J.mass W ≤ J.mass W' + J.mass escape :=
    (AspisRR.RealComposition.mass_mono J W (fun z => W' z ∨ escape z) hPointwise).trans
      (AspisRR.RealComposition.mass_or_le J W' escape)
  have hBound : J.mass W' ≤ epsB4 NU N + epsP2Coll N :=
    common_packet_bound_dep (fun i => (RP i).base) toIn D interp hok coins Phi L common
      packet replay hLaw NU N key Aux aux (fun u => cappedPreparedProbeQAlg (plan u) (probe u) N)
      hHon hOut hOuter (fun u => cappedPreparedProbeQAlg_count (plan u) (probe u) N) hROM hCR
  change J.mass W ≤ (epsB4 NU N + epsP2Coll N) + J.mass escape
  calc
    J.mass W ≤ J.mass W' + J.mass escape := hSHA
    _ ≤ (epsB4 NU N + epsP2Coll N) + J.mass escape := add_le_add hBound (le_refl (J.mass escape))

/-- Abstract-row chronological witness bound at a fixed-outside common tape. -/
theorem abstract_chronological_witness_bound {I W UA Aux : Type} {D n : Nat}
    [Nonempty (Fin D)] (hn : 0 < n)
    (Phi : Law I)
    (m : I → Nat) (hm : ∀ i, 0 < m i)
    (rows : ∀ i, Fin (m i) → Row Compile.maskPivot F E)
    (fb : ∀ i, Fin (m i))
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : ∀ i, Multi.ScheduleSide (rows i) (fb i) (fixedEntry (m i) (hm i)) mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : Request → CallCost) (charges : Request → CallCharges)
    (serialize : Serializer8) (exposed : ManySpend2.AspisPublication.Publication → List Bytes)
    (dec : LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (dom : Finset Bytes) (outside : Bytes → State)
    (rest : ∀ i, MultiCampaign.Rest (MultiTable.protocols (rows i)))
    (wallet : Law PC50)
    (avail : Nat → Fin 16 → Bool)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA) (u0 : UA)
    (eg : List Q4 → Bool) (tg g4 : PublicChallenges7 → Bool)
    (drv : List TypedPublic → Aux → OwnDriver W EntryContext Unit)
    (ownDrv : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      Driver.Script Bytes State (Reply WireI))
    (tagFn : State → Nat) (pubOfFn : EntryContext → ManySpend2.AspisPublication.Publication)
    (admFn : EntryContext → Bool)
    (p : ∀ i, Explicit AspisRR.Public (ManySpend.Witness F) ManySpend.Request
      ManySpend2.AspisPublication.Publication Bytes State Unit)
    (NU QA : Nat) (key : I → Fin NU → Key) (aux : I → Aux)
    (plan : Fin NU → I → PreparedWalletPlan)
    (xs : I → List TypedPublic)
    (cover : ∀ i, ∀ j, (rowDraw (MultiTable.protocols (rows i) j)).Covered D)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst, Function.Injective (fun j => (rows i j).publicInput))
    (hAvail : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j x k, k < 8 → (rows i j).ready x k = avail k)
    (hCalls : ∀ i ∈ Phi.weights.map Prod.fst, CallsBelow n (forget realKDF (p i)))
    (hx : ∀ u, ∀ i ∈ Phi.weights.map Prod.fst,
      restoreRows (plan u i) ((plan u i).salts.map (R0P.nullifierHash (key i u))) = xs i)
    (hTag : ∀ u, ∀ i ∈ Phi.weights.map Prod.fst,
      restoreProtocols eg tg g4 (plan u i) ((plan u i).salts.map (R0P.nullifierHash (key i u))) =
        (⟨m i, MultiTable.protocols (rows i)⟩ : ProtSig))
    (hAdmit : ∀ u, ∀ i ∈ Phi.weights.map Prod.fst, ∀ r,
      preparedAdmit (plan u i) ((plan u i).salts.map (R0P.nullifierHash (key i u))) r = true ↔
        Allowed (schedulePolicy (rows i) (fixedEntry (m i) (hm i))) r)
    (hDriver : ∀ u, ∀ i ∈ Phi.weights.map Prod.fst,
      OwnDriver.compile (MW := ManySpend.Witness F) tagFn (fun _ _ => ()) (ownDrv (xs i) (aux i)) pubOfFn admFn
        (OwnDriver.pageWrapPublic rngCap aC ioOk ioNext
          (preparedPageRoute (plan u i) ((plan u i).salts.map (R0P.nullifierHash (key i u))))
          (drv (xs i) (aux i)) 0 u0) () 0 = p i)
    (hWithin : ∀ i ∈ Phi.weights.map Prod.fst, OwnDriver.Within (ownDrv (xs i) (aux i)) (drv (xs i) (aux i)) QA)
    (hHon : ∀ i ∈ Phi.weights.map Prod.fst, ∀ c : (↥dom → State) × ROMCoins D n,
      let RP := MultiRpl.provider (rows i) (fb i) (fixedEntry (m i) (hm i)) (side i)
        initial simInitial cost charges serialize exposed
      let Env := modelEnvT (F := F) (MultiTable.Seed (rows i)) dec parse
      let v := restoreView (MultiTable.protocols (rows i)) dom n { rest i with outside := outside }
        c.1 (projectROMCoins (⟨m i, MultiTable.protocols (rows i)⟩ : ProtSig) (cover i) c.2)
      ∀ w ∈ ((witnessPacket RP Env x0 (p i) v ()).1.2).filterMap AspisRREnv.realSourceParser.parse,
        ∃ j : Fin NU, ∃ salt : Key, w.nullifier = R0P.nullifierHash (key i j) salt)
    (hOuter : ∀ u, KeyUniformIndep Phi (fun i => key i u) (fun i => (plan u i, aux i)))
    (hROM : ∀ u,
      let common := bind (uniformLaw (↥dom → State)) (fun H =>
        push (tapeLaw (commonOrdinalLaw D wallet) n) (Prod.mk H))
      let A := cappedPreparedProbeQAlg
        (fun a : (PreparedWalletPlan × Aux) × ((↥dom → State) × ROMCoins D n) => a.1.1)
        (fun a nfs => postChallengeProbe hn a.1.1 nfs a.2.2 eg tg g4
          (fun q => if h : q ∈ dom then a.2.1 ⟨q, h⟩ else outside q)
          avail serialize x0 initial simInitial rngCap aC ioOk ioNext u0
          (fun xs => drv xs a.1.2) (fun xs => ownDrv xs a.1.2)
          tagFn pubOfFn admFn dec parse interp hok coins)
        (QA + 100)
      KDFRandomOracle (Law.sigmaD Phi (fun _ => common))
        (fun z => key z.1 u) (fun z => ((plan u z.1, aux z.1), z.2)) A)
    (hCR :
      let common := bind (uniformLaw (↥dom → State)) (fun H =>
        push (tapeLaw (commonOrdinalLaw D wallet) n) (Prod.mk H))
      (Law.sigmaD Phi (fun _ => common)).mass (fun z =>
        let RP := MultiRpl.provider (rows z.1) (fb z.1) (fixedEntry (m z.1) (hm z.1)) (side z.1)
          initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed (rows z.1)) dec parse
        let v := restoreView (MultiTable.protocols (rows z.1)) dom n { rest z.1 with outside := outside }
          z.2.1 (projectROMCoins (⟨m z.1, MultiTable.protocols (rows z.1)⟩ : ProtSig) (cover z.1) z.2.2)
        packetCollision (fun _ : Unit => RP.base) (ManySpend.RplPrem.toInput parse)
          dec interp hok coins ((List.finRange NU).map (key z.1)) ()
          (witnessPacket RP Env x0 (p z.1) v ())) ≤ epsP2Coll (QA + 100)) :
    let L := fun i => MultiRpl.lawInd (MultiTable.protocols (rows i)) dom n (rest i) wallet
    let RP := fun i => MultiRpl.provider (rows i) (fb i) (fixedEntry (m i) (hm i)) (side i)
      initial simInitial cost charges serialize exposed
    let Env := fun i => modelEnvT (F := F) (MultiTable.Seed (rows i)) dec parse
    (Law.sigmaD Phi L).mass (fun z =>
      originalWitnessTest (RP z.1) (Env z.1) (ManySpend.RplPrem.toInput parse)
        dec interp hok coins () x0 (p z.1) z.2) ≤
      (epsB4 NU (QA + 100) + epsP2Coll (QA + 100)) +
      (Law.sigmaD Phi L).mass (fun z =>
        campaignEscapes (RP z.1) (Env z.1) () (forget realKDF (p z.1)) dom
          { z.2 with oracle := fixedOutside dom outside z.2.oracle }) := by
  intro L RP Env
  let common := bind (uniformLaw (↥dom → State)) (fun H =>
    push (tapeLaw (commonOrdinalLaw D wallet) n) (Prod.mk H))
  let replay := fun i (c : (↥dom → State) × ROMCoins D n) =>
    let v := restoreView (MultiTable.protocols (rows i)) dom n { rest i with outside := outside }
      c.1 (projectROMCoins (⟨m i, MultiTable.protocols (rows i)⟩ : ProtSig) (cover i) c.2)
    witnessPacket (RP i) (Env i) x0 (p i) v ()
  let planU : ∀ _ : Fin NU, (PreparedWalletPlan × Aux) × ((↥dom → State) × ROMCoins D n) → PreparedWalletPlan :=
    fun _ a => a.1.1
  let probeU : ∀ _ : Fin NU, (PreparedWalletPlan × Aux) × ((↥dom → State) × ROMCoins D n) →
      List Key → KQ (Option (Key × List Answer)) :=
    fun _ a nfs => postChallengeProbe hn a.1.1 nfs a.2.2 eg tg g4
      (fun q => if h : q ∈ dom then a.2.1 ⟨q, h⟩ else outside q)
      avail serialize x0 initial simInitial rngCap aC ioOk ioNext u0
      (fun xs => drv xs a.1.2) (fun xs => ownDrv xs a.1.2)
      tagFn pubOfFn admFn dec parse interp hok coins
  exact chronological_witness_bound_dep RP Env p x0 (ManySpend.RplPrem.toInput parse)
    dec interp hok coins Phi L common dom
    (fun _ d => fixedOutside dom outside d.oracle)
    (fun _ d => fixedOutside_agree dom outside d.oracle)
    replay
    (fun i hi test => fixedOutside_common_hLaw (rows i) (fb i) (fixedEntry (m i) (hm i)) serialize
      (cover i) (side i) initial simInitial cost charges exposed (hdistinct i hi) dec parse x0
      (p i) dom n (hCalls i hi) (rest i) outside wallet test)
    NU (QA + 100) key (fun _ => PreparedWalletPlan × Aux) (fun u i => (plan u i, aux i))
    planU probeU
    (fun z hz => hHon z.1 (joint_support Phi (fun _ => common) z hz).1 z.2)
    (fun u z hz =>
      have hi := (joint_support Phi (fun _ => common) z hz).1
      observe_common_hOut_core hn (hm z.1) (rows z.1) (fb z.1) (plan u z.1) (aux z.1) (key z.1 u)
        dom outside z.2 (xs z.1) (hx u z.1 hi) eg tg g4 (hTag u z.1 hi) (cover z.1) (hAdmit u z.1 hi)
        (hdistinct z.1 hi) (rest z.1) avail serialize (hAvail z.1 hi) (side z.1) x0 initial simInitial
        cost charges exposed rngCap aC ioOk ioNext u0 drv ownDrv tagFn pubOfFn admFn (p z.1)
        (hDriver u z.1 hi) (hCalls z.1 hi) dec parse interp hok coins QA (hWithin z.1 hi))
    hOuter hROM hCR

#print axioms common_packet_bound_dep
#print axioms chronological_witness_bound_dep
#print axioms abstract_chronological_witness_bound
end AspisE2E.F2Morning.Probe
