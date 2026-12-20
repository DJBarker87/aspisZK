import F2MorningPreparedCommonTape
import F2MorningKdfProbeReduction
import F2LawConcrete

/-! Use the same first-contact journal for key recovery and the combined
CR4 event after replacing the simulator tape by independent ROM coins. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall HonestCall.Rev2 AspisWX
open AspisRR.RealStatement AspisRR.RealCoupling AspisRR.RealAssemble AspisRR.RealComposition
open AspisRR.RealDeliveredB (WitnessWinAnyX)
open AspisE2E.F2Count AspisE2E.F2Keyed AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisE2E.WitnessHardnessN1
open AspisE2E.UtxoConservation (epsP2Coll)
open AspisR1.SpendRelation (Wspend)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1 AspisWideTower CompPoly AspisRRFastDec
open AspisR1.OraclePortStoredExperimentC4 (Input)

variable {I Secrets Witness Req Pub Store SimStore Sample SimSample : Type}
variable {Seed : I → Type}
variable (R : ∀ i, Provider Secrets AspisRR.Public Witness Req Pub Bytes State Unit Store SimStore (Seed i) Sample SimSample)
variable (toIn : Pub → Input) (D : LiteralByteProtocol.Decoder)
variable (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
variable (hok : InterpOK interp) (coins : Bank.Coins)

private abbrev Packet (Req Pub Store SimStore : Type) :=
  (Journal AspisRR.Public Req Pub Bytes State Unit Store SimStore × List AspisRR.Public) ×
    List (Key × Option Key)

def packetCandidates (i : I) (p : Packet Req Pub Store SimStore) : List (AspisRR.Public × Wspend) :=
  candidatesFirst (R i) AspisRREnv.realSourceParser (extFast toIn D interp hok coins)
    (entries p.1.1.journal) (cTbl p.1.1.journal)

def packetProbe (i : I) (p : Packet Req Pub Store SimStore) : Option (Key × List Answer) :=
  run realKDF (contactScan (R i) AspisRREnv.realSourceParser toIn D interp hok coins
    (entries p.1.1.journal) (cTbl p.1.1.journal))

def packetWin (i : I) (p : Packet Req Pub Store SimStore) : Prop :=
  WitnessWinAnyX AspisRREnv.realSourceParser AspisRR.RealKSBridge.RelS
    p.1.2 (packetCandidates R toIn D interp hok coins i p)

/-- One run-local event includes both collision possibilities. Its
probability bound remains the adopted CR4 premise on this event. -/
def packetCollision (keys : List Key) (i : I) (p : Packet Req Pub Store SimStore) : Prop :=
  RunNullifierCollision keys (packetCandidates R toIn D interp hok coins i p) ∨
    resultLearned (packetProbe R toIn D interp hok coins i p)

theorem packetCollision_global (keys : List Key) (i : I) (p : Packet Req Pub Store SimStore)
    (h : packetCollision R toIn D interp hok coins keys i p) :
    GlobalPoseidon2Collision4 := by
  rcases h with h | h
  · exact runNullifierCollision_global _ _ h
  · exact Or.inr (contactScan_hasCollision (R i) AspisRREnv.realSourceParser toIn D interp hok coins _ _ h)

variable {Old : I → Type} {Common : Type}

/-- Transport the actual first-contact witness event by its conditional
packet law, and use the same counted probe output to pay the existing
key-or-combined-collision bound on the new experiment. -/
theorem common_packet_bound (Phi : Law I) (old : ∀ i, Law (Old i)) (common : Law Common)
    (original : ∀ i, Old i → Packet Req Pub Store SimStore)
    (replay : I → Common → Packet Req Pub Store SimStore)
    (hLaw : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (test : Packet Req Pub Store SimStore → Prop),
      (old i).mass (fun d => test (original i d)) = common.mass (fun c => test (replay i c)))
    (NU N : Nat) (key : I → Fin NU → Key)
    (Aux : Fin NU → Type) (aux : ∀ u, I → Aux u) (A : ∀ u, QAlg (Aux u × Common))
    (hHon : ∀ z ∈ (Law.sigmaD Phi (fun _ => common)).weights.map Prod.fst,
      ∀ u ∈ ((replay z.1 z.2).1.2).filterMap AspisRREnv.realSourceParser.parse,
        ∃ i, ∃ salt : Key, u.nullifier = R0P.nullifierHash (key z.1 i) salt)
    (hOut : ∀ u, ∀ z ∈ (Law.sigmaD Phi (fun _ => common)).weights.map Prod.fst,
      ((A u).toAlg.output (key z.1 u) (aux u z.1,z.2)).1 =
        resultKey (packetProbe R toIn D interp hok coins z.1 (replay z.1 z.2)))
    (hOuter : ∀ u, KeyUniformIndep Phi (fun i => key i u) (aux u))
    (hCount : ∀ u, (A u).QCountLe N)
    (hROM : ∀ u, KDFRandomOracle (Law.sigmaD Phi (fun _ => common))
      (fun z => key z.1 u) (fun z => (aux u z.1,z.2)) (A u))
    (hCR : (Law.sigmaD Phi (fun _ => common)).mass (fun z =>
      packetCollision R toIn D interp hok coins ((List.finRange NU).map (key z.1)) z.1 (replay z.1 z.2)) ≤ epsP2Coll N) :
    (Law.sigmaD Phi old).mass (fun z => packetWin R toIn D interp hok coins z.1 (original z.1 z.2)) ≤
      epsB4 NU N + epsP2Coll N := by
  let law := Law.sigmaD Phi (fun _ => common)
  let tested := fun z : Σ _ : I, Common => packetWin R toIn D interp hok coins z.1 (replay z.1 z.2)
  have hmass : (Law.sigmaD Phi old).mass
      (fun z => packetWin R toIn D interp hok coins z.1 (original z.1 z.2)) = law.mass tested := by
    rw [sigmaD_mass Phi old (fun i d => packetWin R toIn D interp hok coins i (original i d))]
    unfold law tested
    rw [sigmaD_mass Phi (fun _ => common) (fun i c => packetWin R toIn D interp hok coins i (replay i c))]
    unfold ManySpend.RrFinalM2.tableLawExp
    congr 1
    apply List.map_congr_left
    intro z hz
    exact congrArg (fun t => z.2 * t) (hLaw z.1 (List.mem_map_of_mem hz) (packetWin R toIn D interp hok coins z.1))
  rw [hmass]
  let found := fun z : Σ _ : I, Common =>
    packetCollision R toIn D interp hok coins ((List.finRange NU).map (key z.1)) z.1 (replay z.1 z.2)
  apply witness_mass_le_ideal_or_collision law NU (fun z => key z.1)
    (fun z => (replay z.1 z.2).1.2)
    (fun z => packetCandidates R toIn D interp hok coins z.1 (replay z.1 z.2)) hHon
    (fun u => Aux u × Common) (fun u z => (aux u z.1,z.2)) A N found
  · intro u z hz h
    obtain ⟨x,w,hw,hsk⟩ := h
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
  · exact ⟨AspisRR.RealComposition.mass_mono law, fun z => packetCollision_global R toIn D interp hok coins _ _ _, hCR⟩

#print axioms common_packet_bound
end AspisE2E.F2Morning.Probe
