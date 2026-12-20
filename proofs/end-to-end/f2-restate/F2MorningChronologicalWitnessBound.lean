import F2MorningWitnessPacket
import F2MorningPreparedProbeCap

/-! Dependent campaign witness bound with the actual chronological
packet, one public SHA escape charge, and the counted KDF probe. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall HonestCall.Rev2 AspisWX
open AspisRR.RealWitnessGame AspisRR.RealCoupling AspisRR.RealDeliveredB AspisRR.RealSimSplit
open AspisE2E.F2Count AspisE2E.F2Reduction AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisE2E.F2Keyed AspisE2E.WitnessHardnessN1 F2Fac
open AspisE2E.UtxoConservation (epsP2Coll)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1 AspisWideTower CompPoly AspisRRFastDec
open AspisR1.OraclePortStoredExperimentC4 (Input)

attribute [local irreducible] originalWitnessTest witnessPacket packetWin campaignEscapes Law.sigmaD
attribute [local irreducible] cappedPreparedProbeQAlg packetProbe packetCollision

variable {I Witness Req Pub Store SimStore Sample SimSample : Type} {Seed : I → Type}
variable (RP : ∀ i, ProgProvider Unit AspisRR.Public Witness Req Pub Bytes State Unit Store SimStore (Seed i) Sample SimSample)
variable (env : ∀ i, Environment AspisRR.Public Witness Pub Bytes State Unit (Seed i))
variable (p : I → Explicit AspisRR.Public Witness Req Pub Bytes State Unit)
variable (x0 : AspisRR.Public) (toIn : Pub → Input) (D : LiteralByteProtocol.Decoder)
variable (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
variable (hok : InterpOK interp) (coins : Bank.Coins)

private abbrev Packet (Req Pub Store SimStore : Type) :=
  (Journal AspisRR.Public Req Pub Bytes State Unit Store SimStore × List AspisRR.Public) × List Point

/-- The exact original witness event is controlled by the common packet
law up to a single full-campaign raw SHA escape. The concrete algorithm
is charged by its enforced KDF cap on every counterfactual reply. -/
theorem chronological_witness_bound {Common : Type}
    (Phi : Law I) (L : ∀ i, Law (Draw Unit Bytes State (Seed i))) (common : Law Common)
    (dom : Finset Bytes) (replace : ∀ i, Draw Unit Bytes State (Seed i) → Bytes → State)
    (hReplace : ∀ i d q, q ∈ dom → replace i d q = d.oracle q)
    (replay : I → Common → Packet Req Pub Store SimStore)
    (hLaw : ∀ i ∈ Phi.weights.map Prod.fst, ∀ test : Packet Req Pub Store SimStore → Prop,
      (L i).mass (fun d => test (witnessPacket (RP i) (env i) x0 (p i)
        (wview {d with oracle := replace i d}) ())) = common.mass (fun c => test (replay i c)))
    (NU N : Nat) (key : I → Fin NU → Key)
    (Aux : Fin NU → Type) (aux : ∀ u, I → Aux u)
    (plan : ∀ u, Aux u × Common → PreparedWalletPlan)
    (probe : ∀ u, Aux u × Common → List Key → KQ (Option (Key × List Answer)))
    (hHon : ∀ z ∈ (Law.sigmaD Phi (fun _ => common)).weights.map Prod.fst,
      ∀ u ∈ ((replay z.1 z.2).1.2).filterMap AspisRREnv.realSourceParser.parse,
        ∃ i, ∃ salt : Key, u.nullifier = R0P.nullifierHash (key z.1 i) salt)
    (hOut : ∀ u, ∀ z ∈ (Law.sigmaD Phi (fun _ => common)).weights.map Prod.fst,
      ((cappedPreparedProbeQAlg (plan u) (probe u) N).toAlg.output (key z.1 u) (aux u z.1,z.2)).1 =
        resultKey (packetProbe (fun i => (RP i).base) toIn D interp hok coins z.1 (replay z.1 z.2)))
    (hOuter : ∀ u, KeyUniformIndep Phi (fun i => key i u) (aux u))
    (hROM : ∀ u, KDFRandomOracle (Law.sigmaD Phi (fun _ => common))
      (fun z => key z.1 u) (fun z => (aux u z.1,z.2)) (cappedPreparedProbeQAlg (plan u) (probe u) N))
    (hCR : (Law.sigmaD Phi (fun _ => common)).mass (fun z =>
      packetCollision (fun i => (RP i).base) toIn D interp hok coins
        ((List.finRange NU).map (key z.1)) z.1 (replay z.1 z.2)) ≤ epsP2Coll N) :
    (Law.sigmaD Phi L).mass (fun z =>
      originalWitnessTest (RP z.1) (env z.1) toIn D interp hok coins () x0 (p z.1) z.2) ≤
        (epsB4 NU N + epsP2Coll N) + (Law.sigmaD Phi L).mass (fun z =>
          campaignEscapes (RP z.1) (env z.1) () (forget realKDF (p z.1)) dom
            {z.2 with oracle := replace z.1 z.2}) := by
  let J := Law.sigmaD Phi L
  let W := fun z : Σ i, Draw Unit Bytes State (Seed i) =>
    originalWitnessTest (RP z.1) (env z.1) toIn D interp hok coins () x0 (p z.1) z.2
  let packet := fun i (d : Draw Unit Bytes State (Seed i)) =>
    witnessPacket (RP i) (env i) x0 (p i) (wview {d with oracle := replace i d}) ()
  let W' := fun z : Σ i, Draw Unit Bytes State (Seed i) =>
    packetWin (fun i => (RP i).base) toIn D interp hok coins z.1 (packet z.1 z.2)
  let escape := fun z : Σ i, Draw Unit Bytes State (Seed i) =>
    campaignEscapes (RP z.1) (env z.1) () (forget realKDF (p z.1)) dom
      {z.2 with oracle := replace z.1 z.2}
  have hPointwise (z : Σ i, Draw Unit Bytes State (Seed i)) (h : W z) : W' z ∨ escape z := by
    have hf : z.2.family = () := Subsingleton.elim _ _
    have hr := originalWitnessTest_sha_or_packetWin (RP z.1) (env z.1) x0 (p z.1)
      toIn D interp hok coins z.2 dom (replace z.1 z.2) (hReplace z.1 z.2) h
    simpa only [W', escape, packet, packetWin, packetCandidates, hf] using hr
  have hSHA : J.mass W ≤ J.mass W' + J.mass escape :=
    (AspisRR.RealComposition.mass_mono J W (fun z => W' z ∨ escape z) hPointwise).trans
      (AspisRR.RealComposition.mass_or_le J W' escape)
  have hBound : J.mass W' ≤ epsB4 NU N + epsP2Coll N := common_packet_bound (fun i => (RP i).base) toIn D interp hok coins Phi L common
    packet replay hLaw NU N key Aux aux (fun u => cappedPreparedProbeQAlg (plan u) (probe u) N)
    hHon hOut hOuter (fun u => cappedPreparedProbeQAlg_count (plan u) (probe u) N) hROM hCR
  change J.mass W ≤ (epsB4 NU N + epsP2Coll N) + J.mass escape
  calc
    J.mass W ≤ J.mass W' + J.mass escape := hSHA
    _ ≤ (epsB4 NU N + epsP2Coll N) + J.mass escape := add_le_add hBound (le_refl (J.mass escape))

#print axioms chronological_witness_bound
end AspisE2E.F2Morning.Probe
