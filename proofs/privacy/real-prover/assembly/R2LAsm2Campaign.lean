import R2LAsm2CampaignStep
import R2LAsm2MsFinal
import MfFixAvail

/-! # R2LAsm2Campaign — Real Campaign Observation Equality for `ManySpend.MfFix.providerWithAG`

Does NOT import `MfFixFinal` or `QuickManySpend` (memory).

Post-Lead-Update (3 Dec 05:15 & 05:50 UTC):
1. Specializes directly to `rows := compiledRows (anyTable U)` with the payment's own data:
   `pubOf j := I3.publicOf32 c.payment c.compiled` and `compiledOf j := c.compiled`
   for `c = (anyTable U)[j]`.
2. `hatt` is quantified **per row only** (`j : Fin (anyTable U).length`) at `rowCanonicalInput`
   (the row's own witness, public input, and wallet history). `havail` is discharged from `hA`;
   `hpre` is discharged unconditionally from `sourcePublicCheck` and `variant = 2`.
3. **No decoding (`decode` / `hdec` removed)**: the emitted reply sends `vecToBytes rp.proof`
   directly on the wire, and `emitted_campaign_obs_eq_real` equates the emitted campaign
   observation to `pobservation (pexecution RP env .real () C d)` instantiated with
   `serialize := payloadSerializer proofBytes` (where `proofBytes : Publication → Vec U8`
   is the attempt target's `publish_compact` byte encoder, independent of `j` and `k`).
4. Includes compiled contradiction lemmas:
   - `old_hatt_contradictory_of_two_publics`: old `∀ w x h` shape of `hatt` is contradictory.
   - `old_hdec_contradictory`: old `hdec` (`∀ k p, k < 8 → decode (payload k p) = some p`) is
     contradictory (`PVSim.Causal.Publication` is infinite; `Asm.AttemptValue` is finite).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Asm2

open Aeneas Aeneas.Std ProverAspis Classical
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open HonestCall HonestCall.Rev2 V1Close
open PTOP.R2L PTOP.Satisfier
open ManySpend ManySpend.Multi ManySpend.WireMulti ManySpend.MsFinal ManySpend.MfFix
open PTOP.R2L.Asm

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

private abbrev Wire := ManySpend.AttSampler.Wire

/-- Concrete emitted public statement for row `j` of `anyTable U`. -/
def compiledPubOf (U : List CompiledPayment) (j : Fin (anyTable U).length) :
    aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public :=
  let c := (anyTable U)[j]
  I3.publicOf32 c.payment c.compiled

/-- Concrete emitted compiled table for row `j` of `anyTable U`. -/
def compiledOfTable (U : List CompiledPayment) (j : Fin (anyTable U).length) :
    aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1 :=
  (anyTable U)[j].compiled

/-- Top-level campaign observation when the emitted Rust prover answers every honest call
for the compiled payment table `anyTable U`, sending its own `rp.proof` bytes on the wire
(no decoding), starting from initial persistent nonce store `st0.nonces`. -/
def emittedCampaignObs
    (U : List CompiledPayment) (fallback : Fin (anyTable U).length)
    (entry : Nat → Fin (anyTable U).length)
    (rel : RelSpec (compiledRows (anyTable U)) entry)
    (st0 : WalletStore)
    (stStore : StateOnlyMaskNonceStore Store)
    (A : Nat → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit
      (WireMulti.Seed (compiledRows (anyTable U))))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (d : Draw Unit Bytes State (WireMulti.Seed (compiledRows (anyTable U)))) :
    Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) :=
  let rows := compiledRows (anyTable U)
  campaignLoopGen
    (fun (_ : Unit) (_ : Unit) (r : ManySpend.Request) => r.publicInput)
    (fun (_ : Unit) (r : ManySpend.Request) => Allowed (Multi.schedulePolicy rows entry) r)
    rel.relation
    (fun _ _ _ x H sc store =>
      emittedCallReplyAndStore stStore (compiledPubOf U) (compiledOfTable U)
        (fun k : Fin 8 => A k.val) failure
        (Multi.lookup rows fallback x) x H sc.realCoins store)
    env d C () st0.nonces 0 0 0

/-- Main real-world campaign observation equality against `ManySpend.MfFix.providerWithAG`,
`pexecution`, and `pobservation` (no `MfFixFinal` or `QuickManySpend` import).
No `decode` / `hdec`: the emitted prover sends its own `rp.proof` bytes, and the model
campaign is instantiated with `serialize := payloadSerializer proofBytes` (where `proofBytes`
depends only on the model `Publication`, independent of row `j` and attempt `k`).
`hatt` is per-row ONLY at `rowCanonicalInput (compiledRows (anyTable U)) j`, using
`compiledPubOf U j` and `compiledOfTable U j`. `havail` is discharged from `hA`;
`hpre` is discharged unconditionally. -/
theorem emitted_campaign_obs_eq_real
    (U : List CompiledPayment) (fallback : Fin (anyTable U).length)
    (entry : Nat → Fin (anyTable U).length)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide (compiledRows (anyTable U)) fallback entry mu nu epsChk)
    (rel : RelSpec (compiledRows (anyTable U)) entry)
    (st0 simInitial : WalletStore)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (eg : List Q4 → Bool) (tg : PublicChallenges7 → Bool) (g4 : PublicChallenges7 → Bool)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : Wire → List Bytes)
    (stStore : StateOnlyMaskNonceStore Store)
    (platform : I1.PlatformWord64)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (proofBytes : PVSim.Causal.Publication → alloc.vec.Vec U8)
    (audit : Fin (anyTable U).length → Nat → PVSim.Causal.Publication → prover.MaskedFixtureAudit)
    (fatal : Terminal21 → verifier.Error)
    (hatt : ∀ j : Fin (anyTable U).length,
      sourcePublicCheck (compiledRows (anyTable U) j).publicInput = true →
      let s := rowCanonicalInput (compiledRows (anyTable U)) j
      AttemptOutcomeTarget s stStore
        prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck s.publicCheck
        (compiledPubOf U j) (compiledOfTable U j) (fun k : Fin 8 => A k.val)
        (Asm.tapeSecret wrap32 (fun k : Fin 8 => A k.val) failure)
        (fun k p => (proofBytes p, audit j k p)) fatal)
    (hfatalNotRejected : ∀ why, fatal why ≠ .Rejected)
    (hfatalOS : fatal .entropyOS = .Entropy)
    (hfatalZero : fatal .entropyZero = .Entropy)
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit
      (WireMulti.Seed (compiledRows (anyTable U))))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (d : Draw Unit Bytes State (WireMulti.Seed (compiledRows (anyTable U)))) :
    let rows := compiledRows (anyTable U)
    let RP := providerWithAG attAdapter rows fallback entry side rel st0 simInitial
      A eg tg g4 cost charges (payloadSerializer proofBytes) exposed
    emittedCampaignObs U fallback entry rel st0 stStore A failure env C d =
    pobservation (pexecution RP env .real () C d) :=
  let rows := compiledRows (anyTable U)
  real_provider_obs_eq_with_call rows fallback entry (anyTable_distinct U) side rel st0 simInitial
    cost charges (payloadSerializer proofBytes) exposed
    (providerWithAG attAdapter rows fallback entry side rel st0 simInitial
      A eg tg g4 cost charges (payloadSerializer proofBytes) exposed)
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) rfl (fun _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl)
    (emittedCallReplyAndStore stStore (compiledPubOf U) (compiledOfTable U)
      (fun k : Fin 8 => A k.val) failure)
    (fun idx H pc store hwf =>
      emittedCallReplyAndStore_eq_model (rowCanonicalInput rows idx) stStore
        (compiledPubOf U) (compiledOfTable U) platform (fun k : Fin 8 => A k.val) failure
        wrap32 wrap64 row32 row64 proofBytes audit fatal
        idx (rows idx).publicInput H pc store
        (hatt idx hwf)
        (fun k => hA _ (anyTable_mem U idx) k.val)
        (fun pc' => rowCanonicalInput_publicPrecheck21 rows idx hwf pc')
        hfatalNotRejected hfatalOS hfatalZero)
    env C d

/-! ## Contradiction of the Old Universally-Quantified `hatt` Shape -/

private theorem materialCode_store (H : Hash) (enc : Encoder480) (w : PVSim.Prelude.Witness)
    (c : Context) (s : Secrets) (store : Store) :
    (eval H (materialCode enc w c s store)).2.store = store := by
  unfold materialCode
  simp only [askAll_eval, eval_bind]
  cases (eval H (streamCode false (answerAt (List.map H [(maskFrame c s.root).address]) 0) 21345 initial)).2.value with
  | none => rfl
  | some ms =>
    dsimp only
    simp only [askAll_eval, eval_bind]
    cases (eval H (streamCode true _ 4096 initial)).2.value with
    | none => rfl
    | some ds =>
      dsimp only
      simp only [eval_bind, eval]

private theorem preludeCode_empty_store (H : Hash) (st : Statement) (w : PVSim.Prelude.Witness)
    (coins : Coins) (enc : Encoder480) (available : Fin 16 → Bool) (sec : Secrets)
    (hsec : getSecrets coins available = .ok sec) :
    (eval H (preludeCode st w coins enc available [])).2.store =
      [(H st.pub.pubBytes, sec.nonce)] := by
  unfold preludeCode
  rw [hsec]
  simp only [askAll_eval, answerAt, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, Option.getD_some, ExtraFrame.address, reserve,
    List.not_mem_nil, false_and, exists_false, ↓reduceIte, List.nil_append, eval_bind, eval]
  exact materialCode_store H enc w _ sec [(H st.pub.pubBytes, sec.nonce)]

/-- Compiled proof that the OLD `hatt` shape (quantifying `∀ w x h` against a fixed
`pubOf j`, `compiledOf j`) is **contradictory** for any table with two public statements
having distinct `pubBytes`. Never use the old shape again. -/
theorem old_hatt_contradictory_of_two_publics
    {F' E' : Type} [Field F'] [Field E'] [Fintype F'] [Fintype E']
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F' E')
    (stStore : StateOnlyMaskNonceStore Store)
    (pubOf : Fin m → aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiledOf : Fin m → aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (available : Fin 8 → Fin 16 → Bool)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets)
    (payload : Fin m → Nat → PVSim.Causal.Publication → Asm.AttemptValue)
    (fatal : Terminal21 → verifier.Error)
    (j : Fin m) (w : ManySpend.Witness F') (h : AspisRR.History)
    (x₁ x₂ : AspisRR.Public)
    (hwf₁ : sourcePublicCheck x₁ = true)
    (hwf₂ : sourcePublicCheck x₂ = true)
    (hne : x₁.pubBytes ≠ x₂.pubBytes)
    (pc : PC50) (sec : Secrets)
    (hsec : getSecrets (coinsOf50 pc 0) (available 0) = .ok sec)
    (havail : (w.data 0).available = available 0)
    (hatt_old : ∀ (j : Fin m) (w : ManySpend.Witness F') (x : AspisRR.Public) (h : AspisRR.History),
      sourcePublicCheck x = true →
      let s := rowCallInput rows j w x h
      AttemptOutcomeTarget s stStore
        prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck s.publicCheck
        (pubOf j) (compiledOf j) available secret (payload j) fatal) :
    False := by
  let s₁ : State := fun _ => 0
  let s₂ : State := fun _ => 1
  let H : Hash := fun b => if b = x₁.pubBytes then s₁ else s₂
  have h1 := hatt_old j w x₁ h hwf₁ pc H [] 0 sec hsec
  have h2 := hatt_old j w x₂ h hwf₂ pc H [] 0 sec hsec
  have heq : attemptEncoding (payload j) fatal 0
      (eval H (attemptCode21 (withCoins50 (rowCallInput rows j w x₁ h) pc) 0 [])).2 =
      attemptEncoding (payload j) fatal 0
      (eval H (attemptCode21 (withCoins50 (rowCallInput rows j w x₂ h) pc) 0 [])).2 :=
    h1.symm.trans h2
  have hstore :
      (eval H (attemptCode21 (withCoins50 (rowCallInput rows j w x₁ h) pc) 0 [])).2.store =
      (eval H (attemptCode21 (withCoins50 (rowCallInput rows j w x₂ h) pc) 0 [])).2.store := by
    unfold attemptEncoding at heq
    have hok := Eq.mp Aeneas.Std.Result.ok.injEq heq
    exact congrArg (fun t => t.2.1) hok
  have hs1 := PTOP.ComposeWidths35P.attempt_store35 H
    (withCoins50 (rowCallInput rows j w x₁ h) pc) 0 []
  have hs2 := PTOP.ComposeWidths35P.attempt_store35 H
    (withCoins50 (rowCallInput rows j w x₂ h) pc) 0 []
  rw [hs1, hs2] at hstore
  set d1 := attemptData7 (backbone21 (withCoins50 (rowCallInput rows j w x₁ h) pc)).data 0 []
  set d2 := attemptData7 (backbone21 (withCoins50 (rowCallInput rows j w x₂ h) pc)).data 0 []
  change (eval H (preludeProgram14m d1 x₁)).2.store =
    (eval H (preludeProgram14m d2 x₂)).2.store at hstore
  have hp1 : (eval H (preludeProgram14m d1 x₁)).2.store = [(s₁, sec.nonce)] := by
    change (eval H (preludeCode ⟨x₁, d1.variant⟩ d1.witness d1.coins d1.encoder d1.available [])).2.store = _
    have h' := preludeCode_empty_store H ⟨x₁, d1.variant⟩ d1.witness d1.coins d1.encoder d1.available sec
      (havail ▸ hsec)
    simpa only [H, ↓reduceIte] using h'
  have hp2 : (eval H (preludeProgram14m d2 x₂)).2.store = [(s₂, sec.nonce)] := by
    change (eval H (preludeCode ⟨x₂, d2.variant⟩ d2.witness d2.coins d2.encoder d2.available [])).2.store = _
    have h' := preludeCode_empty_store H ⟨x₂, d2.variant⟩ d2.witness d2.coins d2.encoder d2.available sec
      (havail ▸ hsec)
    have hne' : x₂.pubBytes ≠ x₁.pubBytes := hne.symm
    simpa only [H, hne', ↓reduceIte] using h'
  rw [hp1, hp2] at hstore
  have hs : s₁ = s₂ := by
    have hcons := List.cons.inj hstore
    exact congrArg Prod.fst hcons.1
  have h0 : (0 : AspisV8R19.DuplexFrames.Byte) = 1 := congrFun hs 0
  exact absurd h0 (by decide)

/-! ## Contradiction of the Old `hdec` Hypothesis (Infinite `Publication` into Finite `AttemptValue`) -/

private def zeroState : State := fun _ => 0

private def pubOfNat (n : Nat) : PVSim.Causal.Publication :=
  ⟨(zeroState, zeroState, zeroState), [], [n], []⟩

private theorem pubOfNat_injective : Function.Injective pubOfNat := by
  intro n1 n2 h
  have hq : [n1] = [n2] := congrArg PVSim.Causal.Publication.queries h
  exact (List.cons.inj hq).1

private abbrev FiniteAttemptCode :=
  (Σ n : Fin (Usize.max + 1), Fin n.val → Fin (2 ^ 8)) ×
    (Fin (2 ^ UScalarTy.Usize.numBits) × Fin (2 ^ UScalarTy.Usize.numBits) ×
      Bool × Bool × Bool × Bool)

private def encodeAttemptValue (v : Asm.AttemptValue) : FiniteAttemptCode :=
  (⟨⟨v.1.val.length, Nat.lt_succ_of_le v.1.property⟩,
    fun i => ⟨(v.1.val[i.val]).val, (v.1.val[i.val]).bv.isLt⟩⟩,
   (v.2.c1_columns_inactive_balanced.bv.toFin,
    v.2.mask_only_columns_inactive_balanced.bv.toFin,
    v.2.d_inactive_balanced,
    v.2.g_inactive_balanced,
    v.2.h1_padding_inactive_balanced,
    v.2.h1_total_balanced))

private theorem sigma_fin_eq_get {M : Nat}
    (n1 n2 : Fin (M + 1)) (f1 : Fin n1.val → Fin (2 ^ 8)) (f2 : Fin n2.val → Fin (2 ^ 8))
    (h : (⟨n1, f1⟩ : Σ n : Fin (M + 1), Fin n.val → Fin (2 ^ 8)) = ⟨n2, f2⟩)
    (k : Nat) (hk1 : k < n1.val) (hk2 : k < n2.val) :
    f1 ⟨k, hk1⟩ = f2 ⟨k, hk2⟩ := by
  cases h
  rfl

private theorem encodeAttemptValue_injective : Function.Injective encodeAttemptValue := by
  rintro ⟨va, ⟨a1, a2, a3, a4, a5, a6⟩⟩ ⟨vb, ⟨b1, b2, b3, b4, b5, b6⟩⟩ h
  have hfst := congrArg Prod.fst h
  have hsnd := congrArg Prod.snd h
  have hlen : va.val.length = vb.val.length := congrArg (fun s => s.1.val) hfst
  have hlist : va.val = vb.val := by
    apply List.ext_getElem hlen
    intro i hi1 hi2
    have hval := congrArg Fin.val (sigma_fin_eq_get _ _ _ _ hfst i hi1 hi2)
    exact UScalar.eq_of_val_eq hval
  have hv : va = vb := alloc.vec.Vec.ext va vb hlist
  simp only [encodeAttemptValue, Prod.mk.injEq] at hsnd
  rcases hsnd with ⟨hc1, hc2, hd, hg, hh1p, hh1t⟩
  have h1 : a1 = b1 := UScalar.eq_of_val_eq (congrArg Fin.val hc1)
  have h2 : a2 = b2 := UScalar.eq_of_val_eq (congrArg Fin.val hc2)
  subst hv h1 h2 hd hg hh1p hh1t
  rfl

/-- Compiled proof that the OLD `hdec` hypothesis (`∀ k p, k < 8 → decode (payload k p) = some p`)
is **contradictory**: `PVSim.Causal.Publication` is infinite (`queries : List Nat` is unbounded),
while `Asm.AttemptValue = Vec U8 × MaskedFixtureAudit` is finite (`Vec U8` has length `≤ Usize.max`,
`U8` and `Usize` are finite bitvectors, and `Bool` is finite). No such `payload` and `decode` exist. -/
theorem old_hdec_contradictory
    (payload : Nat → PVSim.Causal.Publication → Asm.AttemptValue)
    (decode : Asm.AttemptValue → Option PVSim.Causal.Publication)
    (hdec : ∀ k p, k < 8 → decode (payload k p) = some p) :
    False := by
  let f : Nat → FiniteAttemptCode := fun n => encodeAttemptValue (payload 0 (pubOfNat n))
  have hf : Function.Injective f := by
    intro n1 n2 h
    have hp : payload 0 (pubOfNat n1) = payload 0 (pubOfNat n2) := encodeAttemptValue_injective h
    have hd : some (pubOfNat n1) = some (pubOfNat n2) := by
      rw [← hdec 0 (pubOfNat n1) (by omega), ← hdec 0 (pubOfNat n2) (by omega), hp]
    exact pubOfNat_injective (Option.some.inj hd)
  have : Infinite FiniteAttemptCode := Infinite.of_injective f hf
  exact not_finite FiniteAttemptCode

#print axioms emitted_campaign_obs_eq_real
#print axioms old_hatt_contradictory_of_two_publics
#print axioms old_hdec_contradictory

end PTOP.R2L.Asm2
end
