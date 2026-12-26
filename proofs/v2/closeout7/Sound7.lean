import Bounds7
noncomputable section
namespace V2.Closeout7
open Sound.RO Sound.RO.Exchange Compose Redirect2 Campaign SimSound ZK
open Funds.BoundedCollision Funds.MerkleForest24 Funds.UtxoConservation24
open Funds2.RuntimeRows24 Funds2.VaultCustody24 Funds5 Funds5P Funds10 Funds11 Funds12
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

variable {I V : Type} [Nonempty I] {h m n r L k : ℕ} (G : Game I V h m n r L k)

/- With no information about the order of calls each entry can be
charged as an arbitrary read. -/
omit [Nonempty I] in
theorem all_reads (u : User) : ScheduleFits u L L k := by
  refine ⟨Nat.le_add_right _ _, fun y => ?_⟩
  have cap (b : Sound.RO.Key Exchange.Bytes) : price b ≤ Sound.readLimit := by
    cases b with
    | ask i _ _ _ _ => exact Sound.read_bound i
    | _ => unfold price Sound.readLimit Sound.unit133; positivity
  refine (Finset.sum_le_sum (fun i _ => cap (parse (request u i (past i y))))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) submission_nonneg)

theorem missed_le {Q : ℕ} (fits : ∀ s x, ScheduleFits (G.queries s x) L Q k) :
    mass G.experiment.law G.experiment.missed ≤ (error Q k L : ℝ) := by
  have pos := (Rat.cast_nonneg (K := ℝ)).mpr (error_nonneg Q k L)
  unfold V2.Campaign.mass Experiment.law
  rw [PMF.map_bind]
  refine yes_bind_le _ _ _ pos fun s _ => ?_
  rw [PMF.map_bind]
  refine yes_bind_le _ _ _ pos fun x _ => ?_
  rw [PMF.map_comp]
  change mass (uniformOfFintype (Words L)) (fun y =>
    ¬ Pin3.covered (G.queries s x) L (byteRun (G.queries s x) L [] y)) ≤ _
  unfold V2.Campaign.mass
  rw [yes_map_bool_eq_chance, ← prob_eq_chance]
  exact Rat.cast_le.mpr (missing (fits s x))

variable {spec : VaultCustodySpec G.pool.pid}
    {lmeter : LedgerMeter} {masterKey : PK}
    {events : Compose.Sample (Seeds n) h L → List LedgerEvent24}
    {offers : Compose.Sample (Seeds n) h L → Nat → Option (Fin k)}
    {external reserveWork : ℕ}
    (rt : GenesisExecutedTraceRuntime G.ledger spec)
    (ctx : GenesisOrderedNoteContext lmeter G.experiment spec masterKey events offers external reserveWork)

include rt ctx in
theorem by_stage {Q : ℕ} (fits : ∀ s x, ScheduleFits (G.queries s x) L Q k) :
    mass G.experiment.law G.experiment.starkFailure ≤ (error Q k L : ℝ) ∧
    mass G.experiment.law (chronoFailure G.experiment spec events offers) ≤
      (error Q k L : ℝ) + epsP2Coll24Real (external + reserveWork) := by
  have hm := missed_le G fits
  constructor
  · refine le_trans (V2.SimSound.yes_pure_decide_le G.experiment.law G.experiment.starkFailure G.experiment.missed ?_) hm
    rintro s ⟨q, mem, fail⟩ clean
    obtain ⟨i, auth⟩ := rt.authorised_of_spend s q mem
    obtain ⟨w, ext⟩ := rt.extract_of_authorised verifier_checked auth (fun bad => bad clean)
    exact fail ⟨i, w, auth, ext⟩
  have hBase := genesis_derives_experiment_base G.experiment rt.sdk rt.genesis
  have ctxFull := GenesisOrderedNoteContext.toOrderedNoteContext (E := G.experiment) rt.sdk rt.genesis ctx
  have sub : ∀ s, chronoFailure G.experiment spec events offers s →
      G.experiment.missed s ∨
      SeqPoseidon2Break24 V2Model.modelPoseidon24Ops (events s) (derivedExtW G.experiment s (offers s)) := by
    intro s hFail
    by_contra hNeither
    push Not at hNeither
    obtain ⟨hNotMiss, hNoBreak⟩ := hNeither
    obtain ⟨lanes, cks, hAuthHist⟩ := ctxFull.authHistory s
    have hCons := ordered_utxo_and_vault_conservation_of_authenticated rt.sdk hBase.1 (hBase.2.2 s)
      hAuthHist (fun _ _ _ hAuth => rt.extract_of_authorised verifier_checked hAuth hNotMiss) hNoBreak
    apply hFail
    unfold chronoLedgerSafe
    change spec.invariant (G.experiment.run s).final ∧ _ ∧ _ ∧ _ ∧
      cash G.experiment.pool.vault (G.experiment.run s).initial +
        (List.map reserve (G.experiment.run s).events).sum ≤
      cash G.experiment.pool.vault (G.experiment.run s).final
    rw [hBase.2.1]
    exact hCons
  have hUnion := splitMass G.experiment.law (chronoFailure G.experiment spec events offers)
    G.experiment.missed
    (fun s => SeqPoseidon2Break24 V2Model.modelPoseidon24Ops (events s) (derivedExtW G.experiment s (offers s)))
    sub
  have hP2 := seqPoseidon2Break24_mass_le_game ctxFull.chargeLe ctxFull.poseidon2 ctxFull.paid
  exact hUnion.trans (add_le_add hm hP2)

#print axioms all_reads
#print axioms by_stage
end V2.Closeout7
