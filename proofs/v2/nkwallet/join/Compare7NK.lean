import nkwallet.join.CoupledNK
import nkwallet.join.Seeds7NK
import nkwallet.join.Helper3NK
import nkwallet.join.Normal12NK
import nkwallet.mask.HeaderTransportNK

/-!
# V2-PIN-8 Campaign Privacy and Seed-Coupled Comparison (`Compare7NK`)

Ports `closeout7/Compare7.lean` onto the V2-PIN-8 split-key stack (`CoupledNK`, `ReorderNK`,
`ReplayJoinNK`, `RealArithInstanceNK`, `HeaderTransportNK`, `Seeds7NK`), discharging:

1. `permSeed_pin8Oracle` and `reference_eq_executeWithNK_pin8`: exact zero-loss transport
   between `pin8Oracle H` (domain tag `"v2-f5h-a2t-gaff-b21-q21-nk1"`) and `ReorderNK.executeWithNK`.
2. `balancedNK`: `Close (Adaptive.balanced ...) (Adaptive.simulation ...) (D_NK n r)` for
   arbitrary `n, r` directly from `ReorderNK.reorderDistanceNK` (`keysCostNK n r`),
   `CoupledNK.observableFrontierNK_real` (`samplingNK n + publicationNK n r + treeCostNK n r`),
   and `PrivacyNK.splitCostsNK`.
3. `walletTableNK` and `comparisonNK`: concrete `HeaderClosed`, `complete`, `Covers` query
   table and seed-coupled comparison theorem with distance `D_NK n r + (R3.cost 0 (8 * n) + mismatch)`.
-/

noncomputable section
namespace V2.Coupling.NK.Seven

open PMF Finset
open scoped Classical V2.Sound.Concrete
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment.NKCopy
open V2.Sound.IOP.Payment (baseNK)
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK5.Concrete
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest
open V2.ZK3.Hybrid.Lazy.Forest.Derivation V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign V2.ZK3.Campaign.Deferred
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint V2.ZK3.Campaign.Seeded.Online.Wire.Attempted
open V2.MultiRho3 V2.Coupling.R3 V2.Coupling.R3.FieldOrder
open V2.Coupling.NK V2.Coupling.NK.Fourteen V2.Coupling.NK.Fourteen.Adaptive V2.Coupling.NK.Fifteen
open V2Model.NK V2Model.NK.Rank V2Model.NK.Privacy
open V2.NKWallet.Mask.GuardSZ V2.NKWallet.Mask.RealArithNK V2.NKWallet.Mask.HeaderTransport
open V2.NKWallet.Join.Normal12NK V2.NKWallet.Join.Helper3NK
open V2.NKWallet.Join.OnlineNK V2.NKWallet.Join.ReorderNK V2.NKWallet.Join.ReplayJoinNK
open V2.NKWallet.Join.RealArithInstanceNK V2.NKWallet.Join.RenderInjectNK
open V2.NKWallet.Join.CoupledInvNK V2.NKWallet.Join.CoupledNK
open AspisV2Prover.f5w24_prover
open scoped Classical V2.Sound.Concrete

local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

/-! ## 1. Distance bounds -/

def distanceNK (n r : ℕ) : ℝ := D_NK n r + R3.cost 0 (8 * n)

theorem distanceNK_le_seed {n r : ℕ} (hn : n ≤ 2 ^ 20) :
    distanceNK n r ≤ D_NK n r + seedCollisionLossNK := by
  unfold distanceNK
  linarith [cost_le_seedCollisionLossNK hn]

theorem distanceNK_single {r : ℕ} (hr : r ≤ 1369) :
    distanceNK 1 r ≤ privacyLimitWithSeedNK := by
  have h1 := distanceNK_le_seed (n := 1) (r := r) (by decide)
  exact h1.trans (privacy_single_nk hr)

/-! ## 2. Exact `pin8Oracle` invariance of seed derivation (`permSeed`) -/

private theorem octets_len_32 (d : Digest) : (octets d).length = 32 := by
  unfold octets; simp

private theorem le32_len_4 (n : ℕ) : (le32 n).length = 4 := rfl

private theorem context_len_eq (u : Forest.Inputs) (i : Fin 8) :
    (Forest.context u i).length = 81 := by
  unfold Forest.context
  simp only [List.length_append, List.length_cons, List.length_nil, octets_len_32, List.length_ofFn]

private theorem attemptSeed_pin8 (H : MultiRho3.Hash) (s : Digest) (i : Fin 8) :
    MultiRho3.attemptSeed (pin8Oracle H) s i = MultiRho3.attemptSeed H s i := by
  unfold MultiRho3.attemptSeed
  split_ifs with hi
  · rfl
  · unfold pin8Oracle
    rw [swapHeader8_of_len_ne]
    simp only [List.length_append, List.length_cons, List.length_nil, octets_len_32]
    decide

private theorem fixture_len (p : Public) (dom : Bytes) (a : Digest) :
    (fixture p dom a).length = dom.length + 2070 := by
  unfold fixture
  simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil, octets_len_32]

private theorem row_pin8 (H : MultiRho3.Hash) (p : Public) (d s : Digest) (i : Fin 8) (j : Fin 10) :
    MultiRho3.row (pin8Oracle H) p d s i j = MultiRho3.row H p d s i j := by
  unfold MultiRho3.row
  have ha := attemptSeed_pin8 H s i
  have hfix : ∀ (dom : Bytes) (a : Digest), dom.length ≠ 73 →
      pin8Oracle H (fixture p dom a) = H (fixture p dom a) := fun dom a hne => by
    unfold pin8Oracle
    rw [swapHeader8_of_len_ne]
    rw [fixture_len]; omega
  have hn : pin8Oracle H (fixture p nonce (MultiRho3.attemptSeed H s i)) =
      H (fixture p nonce (MultiRho3.attemptSeed H s i)) :=
    hfix nonce _ (by decide)
  have hz : pin8Oracle H (fixture p secret (MultiRho3.attemptSeed H s i)) =
      H (fixture p secret (MultiRho3.attemptSeed H s i)) :=
    hfix secret _ (by decide)
  have he : pin8Oracle H (fixture p entropy (MultiRho3.attemptSeed H s i)) =
      H (fixture p entropy (MultiRho3.attemptSeed H s i)) :=
    hfix entropy _ (by decide)
  have hpre : ∀ u, pin8Oracle H (pre ++ List.ofFn p.bytes ++ [2] ++ Forest.context u i) =
      H (pre ++ List.ofFn p.bytes ++ [2] ++ Forest.context u i) := fun u => by
    unfold pin8Oracle; rw [swapHeader8_of_len_ne]
    have hplen : pre.length = 33 := by decide
    simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil,
      hplen, context_len_eq]
    decide
  have hbd : ∀ x u, pin8Oracle H (bindDomain ++ octets x ++ (Forest.context u i ++ descriptor)) =
      H (bindDomain ++ octets x ++ (Forest.context u i ++ descriptor)) := fun x u => by
    unfold pin8Oracle; rw [swapHeader8_of_len_ne]
    have hblen : bindDomain.length < 200 := by decide
    have hdlen : descriptor.length < 500 := by decide
    simp only [List.length_append, octets_len_32, context_len_eq]
    omega
  have hmas : ∀ v, pin8Oracle H (Forest.master v i) = H (Forest.master v i) := fun v => by
    unfold pin8Oracle Forest.master; rw [swapHeader8_of_len_ne]
    simp only [List.length_append, octets_len_32]
    decide
  have hseed : ∀ v m t, pin8Oracle H (Forest.seed v m t) = H (Forest.seed v m t) := fun v m t => by
    unfold pin8Oracle Forest.seed; rw [swapHeader8_of_len_ne]
    simp only [List.length_append, List.length_cons, List.length_nil, octets_len_32, context_len_eq]
    decide
  simp only [ha, hn, hz, he, hpre, hbd, hmas, hseed]

private theorem oldTape_pin8 (H : MultiRho3.Hash) (p : Public) (d s : Digest) :
    MultiRho3.oldTape (pin8Oracle H) p d s = MultiRho3.oldTape H p d s := by
  funext k; exact row_pin8 H p d s _ _

private theorem tagWord_pin8 (H : MultiRho3.Hash) (p : Public) (d s : Digest) (u : Extra) :
    MultiRho3.tagWord (pin8Oracle H) p d s u = MultiRho3.tagWord H p d s u := by
  unfold MultiRho3.tagWord
  rw [oldTape_pin8]
  unfold pin8Oracle
  rw [swapHeader8_of_len_ne]
  rw [Extended.extraLength]
  decide

private theorem expandSeed_pin8 (H : MultiRho3.Hash) (p : Public) (d s : Digest) (u : Seeds) :
    MultiRho3.expandSeed (pin8Oracle H) p d s u = MultiRho3.expandSeed H p d s u := by
  unfold MultiRho3.expandSeed
  rw [oldTape_pin8, tagWord_pin8]
  have hr : MultiRho3.row (pin8Oracle H) p d s u.1 = MultiRho3.row H p d s u.1 :=
    funext fun j => row_pin8 H p d s u.1 j
  rw [hr]
  dsimp only
  unfold pin8Oracle
  have hsd_lt : (seedDomain u.2).length < 100 := by
    have hmem : ∀ k : Fin 5, (seedDomain k).length < 100 := by decide
    exact hmem u.2
  split_ifs
  · rw [swapHeader8_of_len_ne]
    simp only [List.length_append, octets_len_32, context_len_eq]; omega
  · rw [swapHeader8_of_len_ne]
    simp only [List.length_append, octets_len_32, context_len_eq]; omega

private theorem le64_len_8 (k : ℕ) : (le64 k).length = 8 := by
  simp [le64, le32_len_4]

private theorem expansionWord_pin8 (H : MultiRho3.Hash) (p : Public) (d s : Digest) (u : BlocksAt) :
    MultiRho3.expansionWord (pin8Oracle H) p d s u = MultiRho3.expansionWord H p d s u := by
  unfold MultiRho3.expansionWord
  have h1 := expandSeed_pin8 H p d s (u.1, 0)
  have h2 := tagWord_pin8 H p d s (u.1, 0)
  have h3 : ∀ j : Fin 5, MultiRho3.expandSeed (pin8Oracle H) p d s (u.1, j) =
      MultiRho3.expandSeed H p d s (u.1, j) := fun j => expandSeed_pin8 H p d s (u.1, j)
  simp only [h1, h2, h3]
  unfold pin8Oracle
  rw [swapHeader8_of_len_ne]
  have hbp : (blockPrefix u.2).length < 100 := by
    rcases u.2 with _ | _ | j <;> simp only [blockPrefix] <;> decide
  have hsuf : (suffix u.2).length < 100 := by
    rcases u.2 with _ | _ | j
    · simp only [suffix, le64_len_8]; omega
    · simp only [suffix, le64_len_8]; omega
    · simp only [suffix, List.length_append, le32_len_4]
      split_ifs <;> simp
  simp only [List.length_append, octets_len_32]; omega

private theorem saltWord_pin8 (H : MultiRho3.Hash) (p : Public) (d s : Digest) (t : Forest.Tree) (j : Leaf) :
    MultiRho3.saltWord (pin8Oracle H) p d s t j = MultiRho3.saltWord H p d s t j := by
  unfold MultiRho3.saltWord
  rw [oldTape_pin8]
  unfold pin8Oracle
  rw [swapHeader8_of_len_ne]
  simp only [List.length_append, octets_len_32, le32_len_4]
  decide

theorem permSeed_pin8Oracle (π : Equiv.Perm Observer.Expansion) (e : Fin orderF ≃ Sound.F)
    (p : Public) (H : MultiRho3.Hash) (s : Digest) :
    MultiRho3.permSeed π e p (H (List.ofFn p.bytes)) H s =
    MultiRho3.permSeed π e p ((pin8Oracle H) (List.ofFn p.bytes)) (pin8Oracle H) s := by
  have hd : (pin8Oracle H) (List.ofFn p.bytes) = H (List.ofFn p.bytes) := by
    unfold pin8Oracle
    rw [swapHeader8_of_len_ne]
    simp only [List.length_ofFn]
    decide
  rw [hd]
  have heq : MultiRho3.permSeed π e p (H (List.ofFn p.bytes)) (pin8Oracle H) s =
      MultiRho3.permSeed π e p (H (List.ofFn p.bytes)) H s := by
    have hr : ∀ i, MultiRho3.row (pin8Oracle H) p (H (List.ofFn p.bytes)) s i =
        MultiRho3.row H p (H (List.ofFn p.bytes)) s i := fun i =>
      funext fun j => row_pin8 H p _ s i j
    have he : ∀ i, (fun j => MultiRho3.expansionWord (pin8Oracle H) p (H (List.ofFn p.bytes)) s (i, j)) =
        (fun j => MultiRho3.expansionWord H p (H (List.ofFn p.bytes)) s (i, j)) := fun i =>
      funext fun j => expansionWord_pin8 H p _ s (i, j)
    have hs : MultiRho3.saltWord (pin8Oracle H) p (H (List.ofFn p.bytes)) s =
        MultiRho3.saltWord H p (H (List.ofFn p.bytes)) s :=
      funext fun t => funext fun j => saltWord_pin8 H p _ s t j
    unfold MultiRho3.permSeed
    simp only [hr, he, hs]
  exact heq.symm

theorem reference_eq_executeWithNK_pin8 {I V : Type} {n r : ℕ}
    (e : Fin orderF ≃ Sound.F) (π : Equiv.Perm Observer.Expansion) (H : MultiRho3.Hash)
    (request : I → Request) (t : Wire.Client I V n r) (s : Fin n → Digest) :
    Adaptive.reference e π H request t s =
    executeWithNK π e (pin8Oracle H) (instantiateNK request (swapClient8 t)) s := by
  induction t with
  | done v => rfl
  | ask key k ih =>
    simp only [Adaptive.reference, swapClient8, instantiateNK, executeWithNK, pin8Oracle,
      swapHeader8_involutive]
    exact ih (H key) s
  | pay j k ih =>
    simp only [Adaptive.reference, swapClient8, instantiateNK, executeWithNK]
    rw [visitEqNK]
    have hm : Adaptive.model e π H request j (s 0) =
        Wire.serialise (resultOfNK e (pin8Oracle H) (request j)
          (MultiRho3.permSeed π e (request j).publicInput
            ((pin8Oracle H) (List.ofFn (request j).publicInput.bytes)) (pin8Oracle H) (s 0))) := by
      unfold Adaptive.model Adaptive.tape Adaptive.digestAt R3.Stop12.log12 resultOfNK
      rw [← permSeed_pin8Oracle π e (request j).publicInput H (s 0)]
    rw [hm]
    exact ih _ (Fin.tail s)

/-! ## 3. Consistency of `interact12NK` with `Adaptive.ideal` -/

private theorem simulatorSizeNK (e : Fin orderF ≃ Sound.F) (a : Online.Input) (z : Outcome)
    (hz : z ∈ (Adaptive.simulate e a).support) : Wire.Fits (Wire.serialise z) := by
  rw [Adaptive.simulate, V2.NKWallet.Mask.AttemptedNK.simulatorNK, PMF.mem_support_bind_iff] at hz
  obtain ⟨u, _, hu⟩ := hz
  unfold V2.NKWallet.Mask.AttemptedNK.simulate12NK at hu
  generalize 8 = k at hu
  generalize ([] : List Reason) = rs at hu
  induction k generalizing rs with
  | zero =>
    simp only [ZK3.retry, V2.NKWallet.Mask.AttemptedNK.simulatedNK, PMF.mem_support_pure_iff] at hu
    subst z
    simp [Online.failed, Wire.serialise, Wire.Fits]
  | succ k ih =>
    rw [ZK3.retry, PMF.mem_support_bind_iff] at hu
    obtain ⟨i, _, hi⟩ := hu
    split at hi
    · exact ih _ hi
    next t _ =>
      cases t with
      | none =>
        simp only [V2.NKWallet.Mask.AttemptedNK.simulatedNK, PMF.mem_support_pure_iff] at hi
        subst z
        simp [Online.failed, Wire.serialise, Wire.Fits]
      | some t =>
        simp only [V2.NKWallet.Mask.AttemptedNK.simulatedNK, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff] at hi
        obtain ⟨x, _, u', _, m, _, rfl⟩ := hi
        exact hasSizeNK e a u rs t _ _

set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 4096 in
/-- Whenever `Wire.footprint t ⊆ U`, `interact12NK U` equals `Adaptive.ideal` (unrestricted store). -/
theorem interact12NK_eq_ideal_of_footprint {I V : Type} {n r : ℕ}
    (U : Finset Bytes) (e : Fin orderF ≃ Sound.F)
    (family : I → PublicPayment)
    (t : Wire.Client I V n r) (h : Store)
    (hfoot : Wire.footprint t ⊆ U) :
    interact12NK U e (Wire.statement ∘ family) t h =
    Adaptive.ideal e family t h := by
  induction t generalizing h with
  | done v => rfl
  | ask b k ih =>
    rw [Wire.footprint, Finset.insert_subset_iff] at hfoot
    simp only [interact12NK, Adaptive.ideal]
    apply Wire.bindSame
    intro z _
    have hresp : Deferred.response U h b z = (h b).getD z := by
      unfold Deferred.response; rw [ite_eq_left hfoot.1]
    have hsave : Deferred.save U h b z = Function.update h b (some ((h b).getD z)) := by
      unfold Deferred.save; rw [hresp]
    rw [hresp, hsave]
    apply ih
    intro j hj
    apply hfoot.2
    refine @Wire.belongs _ _ _ ((h b).getD z) j ?_
    exact hj
  | pay i k ih =>
    simp only [interact12NK, Adaptive.ideal, Adaptive.simulate]
    apply Wire.bindSame
    intro z hz
    apply ih
    intro j hj
    obtain ⟨a, ha⟩ := Wire.code _ (simulatorSizeNK e (Wire.statement (family i)) z hz)
    rw [Wire.footprint] at hfoot
    apply hfoot
    refine @Wire.belongs _ _ _ a j ?_
    rw [ha]; exact hj

/-! ## 4. Balanced campaign privacy (`balancedNK`) and comparison (`comparisonNK`) -/

section CampaignNK
variable {K I V : Type} {n r : ℕ} (e : Fin orderF ≃ Sound.F)
  (π : Equiv.Perm Observer.Expansion)
  [Fintype K] (μK : PMF K) (D : Geometry M F G)
  (pay : K → I → PublicPayment)
  (valid : ∀ x j, ValidTrace (baseNK (Wire.statement (pay x j)).statement D))

def rowsNK (x : K) (j : I) : R3.Witness.Rows :=
  fun c r => (valid x j).1 c (IOP.Payment.number.symm r)

def logicalNK (x : K) (j : I) : IOP.Witness M :=
  R3.Witness.logical (cleanNK (rowsNK D pay valid x j))

def traceNK (x : K) (j : I) : IOP.Witness M :=
  Wire.Attempted.coeffWitness (logicalNK D pay valid x j)

def validLogicalNK (x : K) (j : I) :
    V2.ZK5.Honest.ValidTrace (baseNK (Wire.statement (pay x j)).statement D) :=
  ⟨logicalNK D pay valid x j,
    (validityNK D (rowsNK D pay valid x j) (Wire.statement (pay x j)).statement).mpr (by
      have hdec : R3.Witness.logical (rowsNK D pay valid x j) = (valid x j).1 := by
        funext c r; simp only [R3.Witness.logical, rowsNK, Equiv.symm_apply_apply]
      rw [hdec]; exact (valid x j).2)⟩

def actOfNK (x : K) (j : I) : ActiveFnNK :=
  rustActOfNK (Wire.statement (pay x j)).statement (traceNK D pay valid x j)

def arithNK (x : K) (j : I) : Online.Arithmetic :=
  realArithNK e (Wire.statement (pay x j)) (traceNK D pay valid x j) (actOfNK D pay valid x j)

def reqNK (x : K) (j : I) : Request :=
  ⟨(Wire.statement (pay x j)).bytes, arithNK e D pay valid x j⟩

omit [Fintype K] in
theorem realWitnessesNK_of_valid (x : K) :
    RealWitnessesNK e (pay x) (fun _ => D) (validLogicalNK D pay valid x)
      (actOfNK D pay valid x) (arithNK e D pay valid x) where
  masked := fun j =>
    realArithNK_isRealMaskedNK e (Wire.statement (pay x j)) D
      (traceNK D pay valid x j) (actOfNK D pay valid x j)
      (validPaymentNK_of_valid_nk (Wire.statement (pay x j)).statement D
        (validLogicalNK D pay valid x j) (normalisedNK (rowsNK D pay valid x j)))
  rowsValid := fun j =>
    validPaymentRowsNK_of_valid_nk (Wire.statement (pay x j)).statement D
      (validLogicalNK D pay valid x j)

variable (client : K → Wire.Client I V n r) (U : K → Finset Bytes)
local notation "R" => reqNK e D pay valid
local notation "C" => (fun x => coins (U x) n)

omit [Fintype K] in
theorem balancedNK
    (hclosed : ∀ x, HeaderClosed (U x))
    (hcomp : ∀ x, TrialHash.complete (U x))
    (hscope : ∀ x, Wire.scope (compileWithNK π e (instantiateNK (R x) (swapClient8 (client x)))) ⊆ U x)
    (hfoot : ∀ x, Wire.footprint (swapClient8 (client x)) ⊆ U x) :
    V2.ZK3.Close (Adaptive.balanced e π μK U C R client)
      (Adaptive.simulation e μK pay client)
      (D_NK n r) := by
  have hrew : Adaptive.balanced e π μK U C R client =
      μK.bind fun x =>
        (uniformOfFintype (Deferred.Table (U x))).bind fun u =>
          (uniformOfFintype (Fin n → Digest)).bind fun z =>
            (executeWithNK π e (Deferred.oracle (U x) start u)
              (instantiateNK (R x) (swapClient8 (client x))) z).map fun v => (x, v) := by
    unfold Adaptive.balanced
    apply congrArg (PMF.bind _)
    funext x
    unfold coins Adaptive.oracle
    simp only [PMF.bind_bind, PMF.pure_bind]
    have hsw := uniform_bind_perm (swapTable8 (hclosed x))
      (fun u => (uniformOfFintype (Fin n → Digest)).bind fun z =>
        (executeWithNK π e (Deferred.oracle (U x) start u)
          (instantiateNK (R x) (swapClient8 (client x))) z).map fun v => (x, v))
    rw [← hsw]
    apply congrArg (PMF.bind _)
    funext u
    apply congrArg (PMF.bind _)
    funext z
    congr 1
    rw [reference_eq_executeWithNK_pin8 e π _ (R x) (client x) z]
    have hor : pin8Oracle (Deferred.oracle (U x) start u) =
        Deferred.oracle (U x) start (swapTable8 (hclosed x) u) := by
      have h0 := oracle_swapTable8 (hclosed x) start u
      have hs0 : swapStore8 start = start := rfl
      rw [hs0] at h0
      funext k
      exact (h0 k).symm
    rw [hor]
  -- Step 1: reorder distance (`keysCostNK n r`)
  have h1 : V2.ZK3.Close (Adaptive.balanced e π μK U C R client)
      (μK.bind fun x =>
        (integratedNK (U x) e (instantiateNK (R x) (swapClient8 (client x))) start).map fun v => (x, v))
      (keysCostNK n r) := by
    rw [hrew]
    refine V2.SimSound3.Close.bind_right μK _ _ (keysCostNK n r) (keysCostNK_nonneg n r) fun x _ => ?_
    have hr := reorderDistanceNK π e (PMF.pure ()) (fun _ => instantiateNK (R x) (swapClient8 (client x)))
      (fun _ => U x) (fun _ => hscope x) r 0 0 (by simp)
    simp only [PMF.pure_bind] at hr
    have hr' := V2.SimSound3.Close.map hr (fun v => (x, v))
    have hreads : V2.ZK3.Pin3.reads drawsNK = internal := by decide
    have hlim : V2.ZK3.Pin3.Strict.limit n r 0 0 = Seeded.Strict.limit n r 0 0 := rfl
    have hcost : (n : ℝ) * Secret.cost internal 200 (Seeded.Strict.limit n r 0 0) radix = keysCostNK n r := by
      unfold keysCostNK; rw [hreads, hlim]
    rw [hcost] at hr'
    simp only [PMF.map_bind, integratedNK] at hr' ⊢
    exact hr'
  -- Step 2: frontier coupling (`samplingNK n + (publicationNK n r + treeCostNK n r)`)
  have h2 : V2.ZK3.Close
      (μK.bind fun x =>
        (integratedNK (U x) e (instantiateNK (R x) (swapClient8 (client x))) start).map fun v => (x, v))
      (Adaptive.simulation e μK pay client)
      (samplingNK n + (publicationNK n r + treeCostNK n r)) := by
    unfold Adaptive.simulation
    refine V2.SimSound3.Close.bind_right μK _ _ _ (by
      have := samplingNK_nonneg n
      have := publicationNK_nonneg n r
      have := treeCostNK_nonneg n r
      linarith) fun x _ => ?_
    have hf := observableFrontierNK_real (U x) e (pay x) (fun _ => D)
      (validLogicalNK D pay valid x) (arithNK e D pay valid x)
      (actOfNK D pay valid x) (swapClient8 (client x))
      (hcomp x) (realWitnessesNK_of_valid e D pay valid x) (fun _ => rfl)
    rw [interact12NK_eq_ideal_of_footprint (U x) e (pay x) (swapClient8 (client x)) start (hfoot x)] at hf
    exact V2.SimSound3.Close.map hf (fun v => (x, v))
  have hsplit := splitCostsNK n r
  exact (h1.trans h2).mono (by linarith)

local notation "T" => (fun x => mark (client x) True)

def walletTableNK (extra : K → Finset Bytes) (x : K) : Finset Bytes :=
  closeHeader8 (
    (R3.available (
      Wire.scope (compileWithNK π e (instantiateNK (R x) (swapClient8 (T x)))) ∪
      Wire.footprint (swapClient8 (T x)) ∪
      TrialHash.universeExists.choose ∪
      extra x)).choose)

omit [Fintype K] in
theorem walletTableNK_closed (extra : K → Finset Bytes) (x : K) :
    HeaderClosed (walletTableNK e π D pay valid client extra x) :=
  closeHeader8_closed _

omit [Fintype K] in
theorem walletTableNK_covers (extra : K → Finset Bytes) (x : K) :
    R3.Covers (walletTableNK e π D pay valid client extra x) := by
  have hcov := (R3.available (
      Wire.scope (compileWithNK π e (instantiateNK (R x) (swapClient8 (T x)))) ∪
      Wire.footprint (swapClient8 (T x)) ∪
      TrialHash.universeExists.choose ∪
      extra x)).choose_spec.2
  exact fun b hb => closeHeader8_subset _ (hcov b hb)

omit [Fintype K] in
theorem walletTableNK_complete (extra : K → Finset Bytes) (x : K) :
    TrialHash.complete (walletTableNK e π D pay valid client extra x) := fun b hb =>
  closeHeader8_subset _ ((R3.available _).choose_spec.1
    (Finset.mem_union_left _ (Finset.mem_union_right _ (TrialHash.universeExists.choose_spec b hb))))

omit [Fintype K] in
theorem walletTableNK_scope (extra : K → Finset Bytes) (x : K) :
    Wire.scope (compileWithNK π e (instantiateNK (R x) (swapClient8 (T x)))) ⊆
      walletTableNK e π D pay valid client extra x :=
  (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)).trans
    ((R3.available _).choose_spec.1.trans (closeHeader8_subset _))

omit [Fintype K] in
theorem walletTableNK_footprint (extra : K → Finset Bytes) (x : K) :
    Wire.footprint (swapClient8 (T x)) ⊆
      walletTableNK e π D pay valid client extra x :=
  (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)).trans
    ((R3.available _).choose_spec.1.trans (closeHeader8_subset _))

omit [Fintype K] in
theorem walletTableNK_extra (extra : K → Finset Bytes) (x : K) :
    extra x ⊆ walletTableNK e π D pay valid client extra x :=
  Finset.subset_union_right.trans ((R3.available _).choose_spec.1.trans (closeHeader8_subset _))

variable (extra : K → Finset Bytes) (rust : K → I → InputPair) (lo hi : SharedLoPoints)
  (other : Retry5.NK.Output → Wire.Result)
local notation "S" => walletTableNK e π D pay valid client extra

theorem comparisonNK
    (pool : ∀ x z, Pool (Adaptive.oracle S x (n := n) z) (rust x) lo hi)
    (large : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hi)) :
    V2.ZK3.Close (threaded lo hi other μK S R rust client pool)
      (Adaptive.simulation e μK pay client)
      (D_NK n r + (R3.cost 0 (8 * n) + Adaptive.mismatch μK e π lo hi S R rust client)) := by
  refine compared μK e π lo hi other large small S R rust client pool
    (walletTableNK_covers e π D pay valid client extra) (D_NK n r) _
    (transfer e π μK S R pay client (D_NK n r) ?_)
  exact balancedNK e π μK D pay valid T S
    (walletTableNK_closed e π D pay valid client extra)
    (walletTableNK_complete e π D pay valid client extra)
    (walletTableNK_scope e π D pay valid client extra)
    (walletTableNK_footprint e π D pay valid client extra)

end CampaignNK

#print axioms distanceNK_le_seed
#print axioms distanceNK_single
#print axioms permSeed_pin8Oracle
#print axioms reference_eq_executeWithNK_pin8
#print axioms balancedNK
#print axioms comparisonNK

end V2.Coupling.NK.Seven
