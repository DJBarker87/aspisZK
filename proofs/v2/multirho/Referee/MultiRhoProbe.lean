import CampaignView

noncomputable section
namespace V2.MultiRho.Referee
open PMF ZK Sound Sound.IOP Sound.RO Sound.RO.Exchange ZK.Hybrid ZK.Hybrid.Lazy
open ZK.Campaign ZK.Campaign.Deferred ZK.Campaign.Seeded ZK.Campaign.Seeded.Online
open Forest.Derivation.Extended.Schedule
open Wire Joint Attempted ProverRefine2 ProverRefine3 ZK.P15
open Aeneas Aeneas.Std AspisV2Prover
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.aspis_statement.pool_v1.f5w24_copy
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 512
set_option maxHeartbeats 650000

/-! ### Check 1: 32-byte seeds, per-seed/cross-payment cost, non-trivial running counter, adaptive shared oracle -/

theorem referee_seed_is_32_bytes :
    radix = 2 ^ 256 ∧
    (∀ s : Digest, (octets s).length = 32) ∧
    (∀ (s : Digest) (i : Fin 8), i ≠ 0 →
      (Forest.Derivation.retry ++ octets s ++ [i.val.toUInt8]).length = 56) := by
  refine ⟨rfl, fun s => by simp [octets], fun s i _ => ?_⟩
  simp only [List.length_append, List.length_singleton, octets, List.length_ofFn]
  have hr : Forest.Derivation.retry.length = 23 := by decide
  omega

theorem referee_seedCost_closed_form (n Q : ℕ) :
    seedCost n Q 0 0 =
      ((n : ℝ) * ((151520064 : ℝ) ^ 2 + 200 * (1 + (Q : ℝ) + (2 : ℝ) ^ 28 * (n : ℝ)))) /
        (2 : ℝ) ^ 256 := by
  unfold seedCost Secret.cost internal Seeded.Strict.limit radix
  push_cast
  ring

theorem referee_running_counter_nontrivial :
    rolling 2 ≠ Equiv.refl (Fin 2 → PrivateDraws.Pair) := by
  intro h
  let d0 : Digest := 0
  let d1 : Digest := 1
  have hhit : (first8Digest d0).isSome = true := by decide
  let x : Fin 2 → PrivateDraws.Pair := fun i j =>
    if i = 0 ∧ j = 0 then d0 else if i = 1 ∧ j = 1 then d1 else d0
  have heq : rolling 2 x 0 1 = x 0 1 := by rw [h]; rfl
  have hflat0 : flattenPairs 2 x ⟨0, by decide⟩ = d0 := by
    change x (finProdFinEquiv.symm (⟨0, by decide⟩ : Fin (2 * 2))).1
      (finProdFinEquiv.symm (⟨0, by decide⟩ : Fin (2 * 2))).2 = d0
    have hidx : finProdFinEquiv.symm (⟨0, by decide⟩ : Fin (2 * 2)) = (0, 0) := by decide
    rw [hidx]
    simp [x]
  have hflat3 : flattenPairs 2 x ⟨3, by decide⟩ = d1 := by
    change x (finProdFinEquiv.symm (⟨3, by decide⟩ : Fin (2 * 2))).1
      (finProdFinEquiv.symm (⟨3, by decide⟩ : Fin (2 * 2))).2 = d1
    have hidx : finProdFinEquiv.symm (⟨3, by decide⟩ : Fin (2 * 2)) = (1, 1) := by decide
    rw [hidx]
    simp [x]
  have hpack : rolling 2 x 0 1 = d1 := by
    change pack 2 (2 * 2) (by omega) (flattenPairs 2 x) 0 1 = d1
    rw [pack.eq_def]
    simp only [Fin.cons_zero, show (1 : Fin 2) ≠ 0 by decide, ite_false, hflat0, hhit, ite_true]
    exact hflat3
  have hx01 : x 0 1 = d0 := by simp [x]
  rw [hpack, hx01] at heq
  exact (by decide : d1 ≠ d0) heq

theorem referee_followUp_depends_on_result (d : Digest) :
    followUp d .failedSeed ≠ followUp d .failedScan ∧
    followUp d .exhausted ≠ followUp d .failedSeed ∧
    followUp d (.proof 0 []) ≠ followUp d (.proof 1 []) := by
  refine ⟨by simp [followUp], by simp [followUp], ?_⟩
  intro h
  have hlen := congrArg (fun l => l[32]?) h
  have ho : (octets d).length = 32 := by simp [octets]
  simp only [followUp, List.take_nil, List.append_nil] at hlen
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), ho] at hlen
  simp at hlen

/-- Independent adaptive n = 2, r = 3 observer that queries `[]`, requests payment 1,
adapts its next query to both the first answer and payment 1's result, re-queries `[]`
to test shared-oracle consistency, and requests payment 2. -/
abbrev AdaptiveObs := Digest × Wire.Result × Digest × Digest × Wire.Result

def refereeAdaptiveObserver : Client Unit AdaptiveObs 2 3 :=
  .ask [] fun d0 =>
    .pay () fun r1 =>
      .ask (followUp d0 r1) fun d1 =>
        .ask [] fun d0' =>
          .pay () fun r2 =>
            .done (PMF.pure (d0, r1, d1, d0', r2))

local notation "E" => fieldEncoding
local notation "W" => wRustWitness fieldEncoding

def refereeInputs := universeFor traceOrder E wFamily W refereeAdaptiveObserver
def refereeAdaptiveTwo :=
  runWith traceOrder E wFamily W refereeAdaptiveObserver (productLaw refereeInputs 2)

attribute [local irreducible] realArith wTraceLog wRustWitness visit Wire.serialise
  Wire.domain gather in
theorem referee_shared_oracle_consistent :
    ∀ o ∈ refereeAdaptiveTwo.support, o.1 = o.2.2.2.1 := by
  intro o ho
  obtain ⟨⟨u, x⟩, _, hrun⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
  simp only [calls, refereeAdaptiveObserver, client, instantiate, executeWith,
    PMF.mem_support_pure_iff] at hrun
  subst o
  rfl

attribute [local irreducible] realArith wTraceLog wRustWitness visit Wire.serialise
  Wire.domain gather in
theorem referee_adaptive_allFirstAnswers (d : Digest) :
    ∃ o ∈ refereeAdaptiveTwo.support, o.1 = d := by
  have inside : ([] : Bytes) ∈ refereeInputs := by
    unfold refereeInputs universeFor keys Wire.domain
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    apply Finset.mem_union_left
    rw [refereeAdaptiveObserver, footprint]
    exact Finset.mem_insert_self ..
  let u : Table refereeInputs := fun _ => d
  let x : Fin 2 → Digest := fun _ => 0
  let H := Deferred.oracle refereeInputs start u
  have first : H [] = d := by
    simp only [H, Deferred.oracle, start, Option.getD_none, dite_eq_left inside, u]
  suffices ∃ y ∈ (executeWith traceOrder E H (calls wFamily W refereeAdaptiveObserver) x).support,
      y.1 = d by
    obtain ⟨y, hy, he⟩ := this
    refine ⟨y, (PMF.mem_support_bind_iff _ _ _).mpr ⟨(u, x), ?_, hy⟩, he⟩
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨u, mem_support_uniformOfFintype _,
      (PMF.mem_support_bind_iff _ _ _).mpr ⟨x, mem_support_uniformOfFintype _,
        (PMF.mem_support_pure_iff _ _).mpr rfl⟩⟩
  simp only [calls, refereeAdaptiveObserver, client, instantiate, executeWith,
    PMF.mem_support_pure_iff, first]
  exact ⟨_, rfl, rfl⟩

theorem referee_adaptive_nonconstant :
    ∃ x ∈ refereeAdaptiveTwo.support, ∃ y ∈ refereeAdaptiveTwo.support, x ≠ y := by
  obtain ⟨x, hx, h0⟩ := referee_adaptive_allFirstAnswers 0
  obtain ⟨y, hy, h1⟩ := referee_adaptive_allFirstAnswers 1
  exact ⟨x, hx, y, hy, fun eq => (by decide : (0 : Digest) ≠ 1)
    (h0.symm.trans ((congrArg Prod.fst eq).trans h1))⟩

attribute [local irreducible] realArith wTraceLog in
theorem referee_adaptive_privacy :
    ZK.Close refereeAdaptiveTwo (freshOn E wFamily W refereeAdaptiveObserver refereeInputs)
      (seedCost 2 3 0 0) ∧
    ZK.Close refereeAdaptiveTwo (interact E wFamily refereeAdaptiveObserver start)
      (campaignBound 2 3 0 0) :=
  ⟨reorderDistance traceOrder E wFamily W refereeAdaptiveObserver
      (productLaw refereeInputs 2) rfl 3 0 0 (by decide),
    runningPrivacy E wFamily W refereeAdaptiveObserver
      (productLaw refereeInputs 2) rfl 3 0 0 (by decide)
      (fun i => (wRustRealWitnesses E i).1)⟩

/-! ### Check 2: Constructive `HelperInputs`, real `translatedPrivacy` composition, and divergent continuation -/

private def m31OfM (m : M) : M31 :=
  UScalar.ofNatCore m.val (by
    have hm : m.val < p := ZMod.val_lt m
    have hp : p < 2 ^ 32 := by decide
    have hnb : UScalarTy.U32.numBits = 32 := rfl
    rw [hnb]
    omega)

private theorem m31OfM_canon (m : M) : CanonM31 (m31OfM m) := by
  unfold CanonM31 m31OfM
  exact ZMod.val_lt m

private theorem m31OfM_abs (m : M) : absM31 (m31OfM m) = m := by
  unfold absM31 m31OfM
  change ((m.val : ℕ) : M) = m
  exact ZMod.natCast_zmod_val m

private theorem quintic_ne_zero : V2.Sound.quintic ≠ 0 := by
  intro h
  have h1 : V2.Sound.quintic.eval 0 = 0 := by rw [h]; simp
  have h2 : V2.Sound.quintic.eval 0 = (-6 : M) := by
    unfold V2.Sound.quintic
    simp
  rw [h2] at h1
  exact (by decide : (-6 : M) ≠ 0) h1

private theorem quintic_natDegree : V2.Sound.quintic.natDegree = 5 := by
  unfold V2.Sound.quintic
  have h1 : (Polynomial.X ^ 5 : Polynomial M).natDegree = 5 := Polynomial.natDegree_X_pow 5
  have h2 : (Polynomial.X + Polynomial.C (6 : M) : Polynomial M).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) ?_
    simp [Polynomial.natDegree_X, Polynomial.natDegree_C]
  have hsub : Polynomial.X ^ 5 - Polynomial.X - Polynomial.C (6 : M) =
      Polynomial.X ^ 5 - (Polynomial.X + Polynomial.C (6 : M)) := by ring
  rw [hsub, Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [h1]; omega), h1]

private def encodeF (z : F) : Quintic :=
  let pb := AdjoinRoot.powerBasis quintic_ne_zero
  let c : Fin 5 → M := fun i =>
    pb.basis.repr z ⟨i.val, by rw [AdjoinRoot.powerBasis_dim, quintic_natDegree]; exact i.isLt⟩
  five (m31OfM (c 0)) (m31OfM (c 1)) (m31OfM (c 2)) (m31OfM (c 3)) (m31OfM (c 4))

private theorem encodeF_canon (z : F) : CanonF (encodeF z) := by
  unfold CanonF encodeF five ProverRefine2.limb
  simp only [Array.make_val, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  exact ⟨m31OfM_canon _, m31OfM_canon _, m31OfM_canon _, m31OfM_canon _, m31OfM_canon _⟩

private theorem encodeF_abs (z : F) : absF (encodeF z) = z := by
  let pb := AdjoinRoot.powerBasis quintic_ne_zero
  have hdim : pb.dim = 5 := by rw [AdjoinRoot.powerBasis_dim, quintic_natDegree]
  have hgen : pb.gen = AdjoinRoot.root V2.Sound.quintic := AdjoinRoot.powerBasis_gen quintic_ne_zero
  have hsum : ∑ i : Fin pb.dim, (pb.basis.repr z) i • pb.basis i = z := pb.basis.sum_repr z
  have hfin : ∑ i : Fin pb.dim, (pb.basis.repr z) i • pb.basis i =
      ∑ i : Fin 5, (pb.basis.repr z) ⟨i.val, by rw [AdjoinRoot.powerBasis_dim, quintic_natDegree]; exact i.isLt⟩ •
        (AdjoinRoot.root V2.Sound.quintic) ^ i.val := by
    refine Finset.sum_bij (fun i _ => ⟨i.val, by rw [← hdim]; exact i.isLt⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ => ⟨⟨b.val, by rw [hdim]; exact b.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ => ?_)
    have hbi : pb.basis i = (AdjoinRoot.root V2.Sound.quintic) ^ i.val := by
      rw [pb.basis_eq_pow, hgen]
    rw [hbi]
  refine Eq.trans ?_ hsum
  rw [hfin]
  unfold absF eval5 encodeF five ProverRefine2.limb
  simp only [Array.make_val, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    m31OfM_abs, Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
    pow_zero, pow_one, Algebra.smul_def, mul_one]
  ring

private def buildCol (t : IOP.Witness M) (x : ZK.V M 8250) (col : Fin 24) : alloc.vec.Vec M31 :=
  alloc.vec.Vec.from
    (List.ofFn fun row : Fin 1024 =>
      m31OfM ((ZK.Concrete.freeMap x + t) ⟨col.val, Nat.lt_trans col.isLt (by decide)⟩
        (Payment.perm (Payment.number.symm row))))
    (by
      rw [List.length_ofFn]
      cases System.Platform.numBits_eq <;> simp_all [Usize.max, Usize.numBits])

private def buildTrace24 (t : IOP.Witness M) (x : ZK.V M 8250) : Array (alloc.vec.Vec M31) 24#usize :=
  Array.make 24#usize (List.ofFn (buildCol t x)) (by rw [List.length_ofFn]; rfl)

private theorem buildTrace24_refines (t : IOP.Witness M) (x : ZK.V M 8250) :
    TraceStateRefines (buildTrace24 t x) (Payment.base (realTrace t x 0)) := by
  intro col hc
  have hcol : (buildTrace24 t x).val[col]'(by rw [(buildTrace24 t x).property]; exact hc) =
      buildCol t x ⟨col, hc⟩ := by
    simp only [buildTrace24, Array.make_val, List.getElem_ofFn]
  have hv : ((buildTrace24 t x).val[col]'(by rw [(buildTrace24 t x).property]; exact hc)).val =
      List.ofFn fun row : Fin 1024 =>
        m31OfM ((ZK.Concrete.freeMap x + t) ⟨col, Nat.lt_trans hc (by decide)⟩
          (Payment.perm (Payment.number.symm row))) := by
    rw [hcol, buildCol, alloc.vec.Vec.from_val]
  have hlen : ((buildTrace24 t x).val[col]'(by rw [(buildTrace24 t x).property]; exact hc)).val.length = 1024 := by
    rw [hv, List.length_ofFn]
  refine ⟨hlen, fun row hr => ?_⟩
  have hrow : ((buildTrace24 t x).val[col]'(by rw [(buildTrace24 t x).property]; exact hc)).val[row]'(by
      omega) =
      m31OfM ((ZK.Concrete.freeMap x + t) ⟨col, Nat.lt_trans hc (by decide)⟩
        (Payment.perm (Payment.number.symm ⟨row, hr⟩))) := by
    simp only [hv, List.getElem_ofFn]
  rw [hrow]
  refine ⟨m31OfM_canon _, ?_⟩
  rw [m31OfM_abs]
  unfold Payment.cell Payment.base realTrace
  have hr' : row % 1024 = row := Nat.mod_eq_of_lt hr
  have hc' : col % 27 = col := Nat.mod_eq_of_lt (by omega)
  have hbc : (baseCol ⟨col % 27, by omega⟩).val = col := by
    change col % 27 = col
    exact hc'
  have hlt27 : (baseCol ⟨col % 27, by omega⟩).val < 27 := by omega
  rw [dite_eq_left hlt27]
  exact congrArg (algebraMap M F)
    (congr (congrArg (ZK.Concrete.freeMap x + t) (Fin.ext hbc.symm))
      (congrArg (fun k => Payment.perm (Payment.number.symm k)) (Fin.ext hr'.symm)))

/-- Constructive inhabitation of `HelperInputs` for the P15 concrete withdrawal witness. -/
def referee_helperInputs_wPublic (i : Unit) :
    HelperInputs (statement (wFamily i)).statement (coeffWitness (W i).2.1.1) where
  trace x := buildTrace24 (coeffWitness (W i).2.1.1) x
  matchesTrace x := buildTrace24_refines _ x
  index := UScalar.ofNatCore (statement (wFamily i)).statement.appendIndex (by
    cases i
    change (statement wPublic).statement.appendIndex < 2 ^ UScalarTy.U64.numBits
    rw [wPublic_stmt_eq]
    have hnb : UScalarTy.U64.numBits = 64 := rfl
    rw [hnb]
    decide)
  matchesIndex := rfl
  encode := encodeF
  canonical := encodeF_canon
  decodes := encodeF_abs

attribute [local irreducible] realArith wTraceLog in
theorem referee_translatedPrivacy_nonvacuous
    (iter : ArrayIntoIterSpec CopyLink24 133#usize) :
    ZK.Close twoPayments (interact E wFamily observer start) (campaignBound 2 2 0 0) := by
  apply translatedPrivacy E wFamily W observer (productLaw inputs 2) rfl 2 0 0 (by decide)
    iter referee_helperInputs_wPublic
  intro i
  rw [translatedEq iter (referee_helperInputs_wPublic i)]
  exact (wRustRealWitnesses E i).1

/-- On `.failedSeed` (`checkedRun z = PMF.pure none`), `RefinesUntilFailure` genuinely permits
an arbitrary divergent continuation (here returning a constant `failedScan` observation). -/
def divergentObs : Observation := (0, .failedScan, 0, .failedScan)

def divergentActual (z : SourceCoins E wFamily observer W) : PMF Observation :=
  if checkedRun E wFamily observer W z = PMF.pure none then
    PMF.pure divergentObs
  else
    executeWith traceOrder E (Deferred.oracle _ start z.1) (calls wFamily W observer) z.2

theorem referee_refinesUntilFailure_divergent_continuation :
    RefinesUntilFailure E wFamily observer W divergentActual ∧
    ZK.Close ((productLaw _ 2).bind divergentActual)
      (interact E wFamily observer start) (campaignBound 2 2 0 0) := by
  have href : RefinesUntilFailure E wFamily observer W divergentActual := by
    intro z
    by_cases hnone : checkedRun E wFamily observer W z = PMF.pure none
    · exact .inr hnone
    · left
      have hm := monitoredRuns E wFamily observer W (Deferred.oracle _ start z.1) z.2 False
      have hsome := hm.resolve_right hnone
      unfold divergentActual
      rw [ite_eq_right hnone]
      exact hsome
  exact ⟨href, sourcePrivacy E wFamily observer W (productLaw _ 2) rfl divergentActual href
    2 0 0 (by decide) (fun i => (wRustRealWitnesses E i).1)⟩

/-! ### Check 3: Exact rational recomputation of both bounds in Lean -/

theorem referee_owner_seedCost_exact :
    seedCost (2 ^ 20) (2 ^ 96) 0 0 =
      (1980704062856618346504240845337 : ℝ) /
        13803492693581127574869511724554050904902217944340773110325048447598592 ∧
    seedCost (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) =
      (1980704062856625383414546125337 : ℝ) /
        13803492693581127574869511724554050904902217944340773110325048447598592 ∧
    (1434929 / 10 ^ 46 : ℝ) < seedCost (2 ^ 20) (2 ^ 96) 0 0 ∧
    seedCost (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) < (1434930 / 10 ^ 46 : ℝ) := by
  norm_num [seedCost, Secret.cost, internal, Seeded.Strict.limit, radix]

theorem referee_owner_campaignBound_k0_enclosure :
    (620900 / 10 ^ 45 : ℝ) < campaignBound (2 ^ 20) (2 ^ 96) 0 0 ∧
    campaignBound (2 ^ 20) (2 ^ 96) 0 0 < (620901 / 10 ^ 45 : ℝ) := by
  have hlo := campaignBound_ge_of_geom (geom_sum_ge_const.trans geom_cost_lower) (2 ^ 20) (2 ^ 96) 0 0
  have hhi := campaignBound_le_of_geom (geom_cost_upper.trans geom_sum_le_const) (2 ^ 20) (2 ^ 96) 0 0
  constructor
  · refine lt_of_lt_of_le ?_ hlo
    unfold campaignBoundAt
    rw [Seeded.Strict.floorValue]
    norm_num [Secret.cost, internal, Seeded.Strict.limit, radix, N]
  · refine lt_of_le_of_lt hhi ?_
    unfold campaignBoundAt
    rw [Seeded.Strict.floorValue]
    norm_num [Secret.cost, internal, Seeded.Strict.limit, radix, N]

/-! ### Check 4: Non-vacuity of `ownerSourcePrivacy` at `n = 2^20` with a non-constant client -/

def repeatAfterAsk (d : Digest) : (m : ℕ) → Wire.Result → Client Unit (Digest × Wire.Result) m 0
  | 0, acc => .done (PMF.pure (d, acc))
  | m + 1, _ => .pay () fun res => repeatAfterAsk d m res

def askRepeat (m : ℕ) : Client Unit (Digest × Wire.Result) m 1 :=
  .ask [] fun d => repeatAfterAsk d m .exhausted

private theorem repeatAfterAsk_exec (H : Hash) (d : Digest) (m : ℕ) (acc : Wire.Result)
    (x : Fin m → Digest) :
    ∃ r, executeWith traceOrder E H
      (calls wFamily W (repeatAfterAsk d m acc)) x = PMF.pure (d, r) := by
  induction m generalizing acc with
  | zero =>
    exact ⟨acc, rfl⟩
  | succ m ih =>
    change ∃ r, executeWith traceOrder E H
      (calls wFamily W (repeatAfterAsk d m _)) (Fin.tail x) = PMF.pure (d, r)
    exact ih _ (Fin.tail x)

attribute [local irreducible] realArith wTraceLog wRustWitness visit Wire.serialise
  Wire.domain gather in
private theorem askRepeat_witness (m : ℕ) :
    ∃ (μ : PMF (SourceCoins E wFamily (askRepeat m) W))
      (actual : SourceCoins E wFamily (askRepeat m) W → PMF (Digest × Wire.Result)),
      CSPRNGUniform μ ∧
      RefinesUntilFailure E wFamily (askRepeat m) W actual ∧
      (∃ x ∈ (μ.bind actual).support, ∃ y ∈ (μ.bind actual).support, x ≠ y) := by
  let μ : PMF (SourceCoins E wFamily (askRepeat m) W) := productLaw _ _
  let actual := fun z : SourceCoins E wFamily (askRepeat m) W =>
    executeWith traceOrder E (Deferred.oracle _ start z.1) (calls wFamily W (askRepeat m)) z.2
  have href : RefinesUntilFailure E wFamily (askRepeat m) W actual :=
    fun z => monitoredRuns E wFamily (askRepeat m) W _ z.2 False
  have hsup : ∀ d : Digest, ∃ o ∈ (μ.bind actual).support, o.1 = d := by
    intro d
    let U := universeFor traceOrder E wFamily W (monitor (askRepeat m) False)
    have inside : ([] : Bytes) ∈ U := by
      unfold U universeFor keys Wire.domain
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      apply Finset.mem_union_left
      change ([] : Bytes) ∈ footprint (monitor (.ask [] fun d => repeatAfterAsk d m .exhausted) False)
      rw [monitor, footprint]
      exact Finset.mem_insert_self ..
    let tbl : Table U := fun _ => d
    let x : Fin m → Digest := fun _ => 0
    let H := Deferred.oracle U start tbl
    have first : H [] = d := by
      simp only [H, Deferred.oracle, start, Option.getD_none, dite_eq_left inside, tbl]
    obtain ⟨r, hr⟩ := repeatAfterAsk_exec H d m .exhausted x
    refine ⟨(d, r), (PMF.mem_support_bind_iff _ _ _).mpr ⟨(tbl, x), ?_, ?_⟩, rfl⟩
    · exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨tbl, mem_support_uniformOfFintype _,
        (PMF.mem_support_bind_iff _ _ _).mpr ⟨x, mem_support_uniformOfFintype _,
          (PMF.mem_support_pure_iff _ _).mpr rfl⟩⟩
    · change (d, r) ∈ (executeWith traceOrder E H
        (calls wFamily W (repeatAfterAsk (H []) m .exhausted)) x).support
      rw [first, hr]
      exact (PMF.mem_support_pure_iff _ _).mpr rfl
  obtain ⟨x, hx, h0⟩ := hsup 0
  obtain ⟨y, hy, h1⟩ := hsup 1
  exact ⟨μ, actual, rfl, href, ⟨x, hx, y, hy, fun eq => (by decide : (0 : Digest) ≠ 1)
    (h0.symm.trans ((congrArg Prod.fst eq).trans h1))⟩⟩

theorem referee_ownerSourcePrivacy_nonvacuous
    (iter : ArrayIntoIterSpec CopyLink24 133#usize) :
    ∃ (μ : PMF (SourceCoins E wFamily (askRepeat (2 ^ 20)) W))
      (actual : SourceCoins E wFamily (askRepeat (2 ^ 20)) W → PMF (Digest × Wire.Result)),
      CSPRNGUniform μ ∧
      RefinesUntilFailure E wFamily (askRepeat (2 ^ 20)) W actual ∧
      (∃ x ∈ (μ.bind actual).support, ∃ y ∈ (μ.bind actual).support, x ≠ y) ∧
      ZK.Close (μ.bind actual) (interact E wFamily (askRepeat (2 ^ 20)) start) (620901 / 10 ^ 45) ∧
      (620901 / 10 ^ 45 : ℝ) < dy 130 := by
  obtain ⟨μ, actual, hent, href, hnc⟩ := askRepeat_witness (2 ^ 20)
  have hbud : 1 ≤ 2 ^ 96 + 1369 * 2 ^ 20 + 2 ^ 28 * 2 ^ 20 :=
    Nat.le_trans (Nat.one_le_pow 96 2 (by decide)) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hpriv := ownerSourcePrivacy E wFamily W (askRepeat (2 ^ 20)) μ hent actual href
    hbud iter referee_helperInputs_wPublic (fun i => by
      rw [translatedEq iter (referee_helperInputs_wPublic i)]
      exact (wRustRealWitnesses E i).1)
  exact ⟨μ, actual, hent, href, hnc, hpriv.1, hpriv.2⟩

#print axioms referee_seed_is_32_bytes
#print axioms referee_seedCost_closed_form
#print axioms referee_running_counter_nontrivial
#print axioms referee_followUp_depends_on_result
#print axioms referee_shared_oracle_consistent
#print axioms referee_adaptive_nonconstant
#print axioms referee_adaptive_privacy
#print axioms referee_helperInputs_wPublic
#print axioms referee_translatedPrivacy_nonvacuous
#print axioms referee_refinesUntilFailure_divergent_continuation
#print axioms referee_owner_seedCost_exact
#print axioms referee_owner_campaignBound_k0_enclosure
#print axioms referee_ownerSourcePrivacy_nonvacuous
end V2.MultiRho.Referee
