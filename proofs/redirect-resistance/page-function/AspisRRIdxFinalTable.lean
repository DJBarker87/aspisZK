import AspisRRIdxGameTag
import AspisRRIdxLawCampaign
import AspisRRFastDecFinal

/-! Step (1) of job ix3: Final abstract-table redirect-resistance theorem with the
attempt index (`WireI`), functional model call `Fmodel`, uniform wallet nonces
(`walletMu`, `walletNu`), gate-free `OwnCampaign`, transaction contexts as submissions,
real Rust verifier (`rustVerdict`), and concrete fast randomised decoder `extFast`.

Also states the closed error bound (Step 5):
`1 / 2^126 + errIdx calls ≤ 1 / 2^126 + calls / 2^190` for `calls ≤ 2^20`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRIdxFinal

open Classical V1Close
open scoped BigOperators
open CompPoly CompPoly.GuruswamiSudan
open AspisWideTower
open PTOP.R2L PTOP.Satisfier
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.OracleResampling (mean)
open AspisV8R19.CausalFirstHitUnionBound (indicator)
open HonestCall HonestCall.Rev2
open ManySpend ManySpend.FiniteLaw ManySpend.PublicProvider ManySpend.PublicCampaign ManySpend.PublicSampler
open ManySpend.AdaptivePublic ManySpend.OnePayment ManySpend.OnePayment.AllPay
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl
open ManySpend.RrFinalM2 ManySpend.RrFix
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealCoupling
open AspisRR.RealKSBridge AspisRR.BlitzEvent AspisRR.BlitzBoundary
open AspisRR.TableEnv AspisRREnv
open AspisRR.RustGame AspisRRRustCtx AspisRR.RustJoin AspisRROwnFree AspisWX AspisRRRustMass
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)
open AspisBlitzRustConvW5 (rustVerdict)
open AspisRRAvgDom AspisRRFastDec
open AspisRRIdxGame AspisRRIdxLaw

attribute [local irreducible] Finset.univ Fintype.card

private abbrev RplWire := ManySpend2.AspisPublication.Publication

/-- Submission-to-wire projection for indexed games (attaching dummy index `0` to
submitted transaction contexts; `wireIStatement` reads only the first component). -/
def pubOfIdx (d0 : Input) (c : EntryContext) : WireI :=
  (pubOf d0 c, 0)

/-- Inert own-prover family for `untag (W' := Unit)`, which contains no `.prove` steps. -/
def ownTriv : Nat → Unit → AspisRR.Public → Unit → Program Bytes State (Reply RplWire) :=
  fun _ _ _ _ => .done none

/-- Replacing the uniform wallet law `(walletMu, walletNu)` by the `s`-tagged law
`(muTag s walletNu, nuTag s walletNu)` in `Multi.ScheduleSide`. -/
def sideTag
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    {rows : Fin m → Multi.Row pivot F E} {fallback : Fin m} {entry : Nat → Fin m}
    (side : Multi.ScheduleSide rows fallback entry walletMu walletNu 0)
    (s : Equiv.Perm State) :
    Multi.ScheduleSide rows fallback entry (muTag s walletNu) (nuTag s walletNu) 0 :=
  { side with keys := wallet_keysTag s }

section PermMeanLemmas

theorem permMean_mono {α : Type} [Fintype α] {f g : Equiv.Perm α → ℚ}
    (h : ∀ s, f s ≤ g s) :
    permMean f ≤ permMean g := by
  unfold permMean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun s _ => h s)) (Nat.cast_nonneg _)

theorem permMean_add {α : Type} [Fintype α] (f g : Equiv.Perm α → ℚ) :
    permMean (fun s => f s + g s) = permMean f + permMean g := by
  unfold permMean
  rw [Finset.sum_add_distrib, add_div]

theorem permMean_const {α : Type} [Fintype α] (c : ℚ) :
    permMean (fun _ : Equiv.Perm α => c) = c := by
  unfold permMean
  have hpos : (0 : ℚ) < (Fintype.card (Equiv.Perm α) : ℚ) := by
    haveI : Nonempty (Equiv.Perm α) := ⟨1⟩
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm α)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ c (ne_of_gt hpos)]

end PermMeanLemmas

section ClosedError

/-- Step (5): Closed error bound `1/2^126 + errIdx calls ≤ 1/2^126 + calls/2^190`
for `calls ≤ 2^20`. -/
theorem idx_closed_error_le (calls : Nat) (hcalls : calls ≤ 2 ^ 20) :
    1 / (2 : ℚ) ^ 126 + errIdx calls ≤ 1 / (2 : ℚ) ^ 126 + (calls : ℚ) / (2 : ℚ) ^ 190 :=
  add_le_add (le_refl _) (errIdx_le_calls_div_190 calls hcalls)

end ClosedError

section FnLogDependsOnRealCoins

/-- `fnGame` for a campaign in `OwnCampBounded own w s calls A` depends only on
`d.family`, `d.oracle`, and `realCoins (d.samplerCoins t)` for `i ≤ t < i + calls`. -/
theorem fnGame_eq_of_realCoins
    {Secrets Public W Request Publication Sub Q A Ctx Store Seed Coins : Type}
    (publicOf : Secrets → Ctx → Request → Public)
    (allowed : Ctx → Request → Prop)
    (allowedDec : ∀ c r, Decidable (allowed c r))
    (realCoins : Seed → Coins)
    (F : Request → (Q → A) → Coins → Store → Reply Publication × Store)
    (contextStep : Ctx → Ctx → Ctx)
    (pubOf : Sub → Publication)
    (verdict : (Q → A) → Sub → Bool)
    (own : Nat → Ctx → Public → W → Program Q A (Reply Publication))
    (d1 d2 : Draw Secrets Q A Seed)
    (hfam : d1.family = d2.family)
    (hor : d1.oracle = d2.oracle) :
    ∀ (C : OwnCampaign Public W Request Publication Sub Q A Ctx)
      (c : Ctx) (st : Store) (i j o w s calls : Nat),
      OwnCampBounded own w s calls C →
      (∀ t, i ≤ t → t < i + calls →
        realCoins (d1.samplerCoins t) = realCoins (d2.samplerCoins t)) →
      fnGame publicOf allowed allowedDec realCoins F contextStep pubOf verdict own d1 C c st i j o =
      fnGame publicOf allowed allowedDec realCoins F contextStep pubOf verdict own d2 C c st i j o
  | .stop b, _, _, _, _, _, _, _, _, _, _ => rfl
  | .ask q next, c, st, i, j, o, w, s, calls, hB, hrc => by
      cases w with
      | zero => cases hB
      | succ w' =>
        simp only [fnGame]
        congr 1; funext a
        exact fnGame_eq_of_realCoins publicOf allowed allowedDec realCoins F contextStep pubOf
          verdict own d1 d2 hfam hor (next a) c st i j o w' s calls (hB a) hrc
  | .call r deliver next, c, st, i, j, o, w, s, calls, hB, hrc => by
      cases calls with
      | zero => cases hB
      | succ calls' =>
        have hi : realCoins (d1.samplerCoins i) = realCoins (d2.samplerCoins i) :=
          hrc i (le_refl i) (by omega)
        have hrc' : ∀ t, i + 1 ≤ t → t < (i + 1) + calls' →
            realCoins (d1.samplerCoins t) = realCoins (d2.samplerCoins t) :=
          fun t h1 h2 => hrc t (by omega) (by omega)
        simp only [fnGame, hfam, hor, hi]
        cases @decide (allowed c r) (allowedDec c r)
        · simp only [Bool.false_eq_true, ite_false]
          congr 1; congr 1; congr 1
          exact fnGame_eq_of_realCoins publicOf allowed allowedDec realCoins F contextStep pubOf
            verdict own d1 d2 hfam hor (next _) c st (i + 1) j o w s calls' (hB _) hrc'
        · simp only [ite_true]
          congr 1; congr 1; congr 1
          exact fnGame_eq_of_realCoins publicOf allowed allowedDec realCoins F contextStep pubOf
            verdict own d1 d2 hfam hor (next _) c _ (i + 1) j o w s calls' (hB _) hrc'
  | .prove x wv next, c, st, i, j, o, w, s, calls, hB, hrc => by
      rcases hB with ⟨q1, q2, _, _, hnext⟩
      simp only [fnGame]
      congr 1; funext rep; congr 1
      exact fnGame_eq_of_realCoins publicOf allowed allowedDec realCoins F contextStep pubOf
        verdict own d1 d2 hfam hor (next rep) c st i j (o + 1) q2 s calls (hnext rep) hrc
  | .submit code next, c, st, i, j, o, w, s, calls, hB, hrc => by
      cases s with
      | zero => cases hB
      | succ s' =>
        rcases hB with ⟨q1, q2, _, _, hnext⟩
        simp only [fnGame, hor]
        congr 1; funext sub; congr 1
        exact fnGame_eq_of_realCoins publicOf allowed allowedDec realCoins F contextStep pubOf
          verdict own d1 d2 hfam hor (next _) c st i (j + 1) o q2 s' calls (hnext _) hrc
  | .advance proposed next, c, st, i, j, o, w, s, calls, hB, hrc => by
      simp only [fnGame]
      congr 1
      exact fnGame_eq_of_realCoins publicOf allowed allowedDec realCoins F contextStep pubOf
        verdict own d1 d2 hfam hor next (contextStep c proposed) st i j o w s calls hB hrc

/-- Event-invariance hypothesis `hEv` for `IdxRedirectContract` of `fnLog` of a campaign
`A` in `OwnInClass own b A`. -/
theorem fnLog_idxRedirectContract_iff_of_realCoins
    {W Sub Ctx Seed Statement Nullifier : Type}
    (publicOf : Unit → Ctx → ManySpend.Request → AspisRR.Public)
    (allowed : Ctx → ManySpend.Request → Prop)
    (allowedDec : ∀ c r, Decidable (allowed c r))
    (realCoins : Seed → PC50)
    (F : IdxHonestFn)
    (contextStep : Ctx → Ctx → Ctx)
    (pubOf : Sub → WireI)
    (verdict : (Bytes → State) → Sub → Bool)
    (own : Nat → Ctx → AspisRR.Public → W → Program Bytes State (Reply WireI))
    (V : PublicParser AspisRR.Public Statement Nullifier)
    (initial : NonceStore) (c : Ctx)
    (b : HonestCall.Budget)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI Sub Bytes State Ctx)
    (hA : OwnInClass own b A)
    (d1 d2 : Draw Unit Bytes State Seed)
    (hor : d1.oracle = d2.oracle)
    (hrc : ∀ i : Fin b.calls, realCoins (d1.samplerCoins i.val) = realCoins (d2.samplerCoins i.val)) :
    IdxRedirectContract V
      (fnLog publicOf allowed allowedDec realCoins F contextStep pubOf verdict own initial c A d1) ↔
    IdxRedirectContract V
      (fnLog publicOf allowed allowedDec realCoins F contextStep pubOf verdict own initial c A d2) := by
  have htr := fnGame_eq_of_realCoins publicOf allowed allowedDec realCoins F contextStep pubOf
    verdict own d1 d2 (Subsingleton.elim _ _) hor A c initial 0 0 0 b.work b.submissions b.calls hA
    (fun t _ ht => hrc ⟨t, by omega⟩)
  have hlog :
      fnLog publicOf allowed allowedDec realCoins F contextStep pubOf verdict own initial c A d1 =
      fnLog publicOf allowed allowedDec realCoins F contextStep pubOf verdict own initial c A d2 := by
    unfold fnLog fnExecution
    rw [htr, hor]
  rw [hlog]

end FnLogDependsOnRealCoins

section SupportTagged

private theorem listExpect_congr_support {T : Type} :
    ∀ (l : List (T × ℚ)) (f g : T → ℚ),
      (∀ a w, (a, w) ∈ l → w ≠ 0 → f a = g a) →
      listExpect l f = listExpect l g
  | [], _, _, _ => rfl
  | (a, w) :: tl, f, g, h => by
      simp only [listExpect, List.map_cons, List.sum_cons]
      have hhd : w * f a = w * g a := by
        by_cases hw : w = 0
        · simp [hw]
        · rw [h a w (List.mem_cons_self ..) hw]
      rw [hhd]
      exact congrArg (w * g a + ·)
        (listExpect_congr_support tl f g (fun a' w' hm hw => h a' w' (List.mem_cons_of_mem _ hm) hw))

private theorem expectation_congr_support {T : Type} (L : HonestCall.Law T) (f g : T → ℚ)
    (h : ∀ a w, (a, w) ∈ L.weights → w ≠ 0 → f a = g a) :
    expectation L f = expectation L g :=
  listExpect_congr_support L.weights f g h

theorem taggedCoins_of_walletLawTag (s : Equiv.Perm State)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (pc : PC50) (w : ℚ)
    (hmem : (pc, w) ∈ (PublicCampaign.walletLaw (muTag s nu) (nuTag s nu) (keysTag s keys)).weights)
    (hw : w ≠ 0) :
    TaggedCoins (fun b => (tag s b).val) pc := by
  intro k hk
  have htag := walletLawTag_support_tagged s keys pc w hmem hw ⟨k, hk⟩
  have hmod : (⟨k % 8, Nat.mod_lt k (by omega)⟩ : Fin 8) = ⟨k, hk⟩ := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt hk
  change (tag s (pc (⟨k % 8, Nat.mod_lt k (by omega)⟩, .nonce))).val = k
  rw [hmod, htag]

private theorem expectation_tapeLaw_tableSeedLaw_congr_tagged
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (P : Fin m → PublicProtocol pivot F E)
    (s : Equiv.Perm State)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu) :
    ∀ (n : Nat) (f g : (Fin n → Multi.TableSeed P) → ℚ),
      (∀ real, (∀ i : Fin n, TaggedCoins (fun b => (tag s b).val) (real i).realCoins) →
        f real = g real) →
      expectation (tapeLaw (Multi.tableSeedLaw P
        (PublicCampaign.walletLaw (muTag s nu) (nuTag s nu) (keysTag s keys))) n) f =
      expectation (tapeLaw (Multi.tableSeedLaw P
        (PublicCampaign.walletLaw (muTag s nu) (nuTag s nu) (keysTag s keys))) n) g
  | 0, f, g, h => by
      simp only [tapeLaw, expectation_point]
      exact h Fin.elim0 (fun i => Fin.elim0 i)
  | n + 1, f, g, h => by
      simp only [tapeLaw, Multi.tableSeedLaw, expectation_bind, expectation_push]
      refine expectation_congr_support _ _ _ (fun head w hmem hw => ?_)
      have hhead : TaggedCoins (fun b => (tag s b).val) head :=
        taggedCoins_of_walletLawTag s keys head w hmem hw
      refine congrArg (expectation _) (funext fun sim => ?_)
      refine congrArg (expectation _) (funext fun tapes => ?_)
      exact expectation_tapeLaw_tableSeedLaw_congr_tagged P s keys n _ _ (fun tail htail =>
        h (Fin.cons ⟨head, sim, tapes⟩ tail) (fun i => Fin.cases hhead htail i))

/-- Under the `s`-tagged wallet law, two events that agree on every draw whose first `n`
real coin vectors are `tag s`-tagged have identical mass. -/
theorem lawInd_mass_eq_of_tagged
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (P : Fin m → PublicProtocol pivot F E)
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P)
    (s : Equiv.Perm State)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (Ev1 Ev2 : HonestCall.Draw Unit Bytes State (MultiRpl.Seed P) → Prop)
    (hiff : ∀ d, (∀ i < n, TaggedCoins (fun b => (tag s b).val) (d.samplerCoins i).realCoins) →
      (Ev1 d ↔ Ev2 d)) :
    (MultiRpl.lawInd P D n rest
      (PublicCampaign.walletLaw (muTag s nu) (nuTag s nu) (keysTag s keys))).mass Ev1 =
    (MultiRpl.lawInd P D n rest
      (PublicCampaign.walletLaw (muTag s nu) (nuTag s nu) (keysTag s keys))).mass Ev2 := by
  rw [mass_expectation, mass_expectation, MultiRpl.lawInd_expectation, MultiRpl.lawInd_expectation]
  refine congrArg (expectation (FiniteLaw.uniformLaw (↥D → State))) (funext fun table => ?_)
  refine expectation_tapeLaw_tableSeedLaw_congr_tagged P s keys n _ _ (fun real hreal => ?_)
  refine congrArg (expectation _) (funext fun sim => ?_)
  have htag : ∀ i < n,
      TaggedCoins (fun b => (tag s b).val)
        ((MultiRpl.drawOfInd P D n rest table real sim).samplerCoins i).realCoins := by
    intro i hi
    have hsc : (MultiRpl.drawOfInd P D n rest table real sim).samplerCoins i = real ⟨i, hi⟩ := by
      simp [MultiRpl.drawOfInd, MultiCampaign.drawOf, MultiCampaign.seedAt, hi]
    rw [hsc]
    exact hreal ⟨i, hi⟩
  have heq : Ev1 (MultiRpl.drawOfInd P D n rest table real sim) ↔
      Ev2 (MultiRpl.drawOfInd P D n rest table real sim) :=
    hiff _ htag
  simp [indicator, heq]

end SupportTagged

section TableIdxFinal

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}

/-- Single oracle carrier containing the `rrTableCarrier` of `untag (tag s) A` for every
permutation `s : Equiv.Perm State`. -/
def idxTableCarrier
    {W : Type}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (side : Multi.ScheduleSide rows fallback entry walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (own : Nat → Unit → AspisRR.Public → W → Program Bytes State (Reply WireI))
    (b : HonestCall.Budget)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit) :
    Finset Bytes :=
  Finset.univ.biUnion (fun s : Equiv.Perm State =>
    rrTableCarrier rows fallback entry (sideTag side s) initial simInitial cost charges serialize exposed
      D rustParser pad rest b
      (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
        (inlineFree (fun _ _ => ()) ownTriv
          (untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A) () 0)))

/-- Step (1): Final abstract-table redirect-resistance theorem with the attempt index
(`WireI`), functional model call `Fmodel`, uniform wallet nonces (`walletMu`, `walletNu`),
real Rust verifier (`rustVerdict`), and concrete fast randomised decoder `extFast`,
at any single carrier `dom` containing `idxTableCarrier`. -/
theorem redirect_resistance_idx_final_table_of_dom
    {W : Type}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (side : Multi.ScheduleSide rows fallback entry walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (own : Nat → Unit → AspisRR.Public → W → Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (distinct : Function.Injective (fun j => (rows j).publicInput))
    (hrowsTag : ∀ j : Fin m, (rows j).publicInput.tag = 2)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100)
    (hc : b.calls ≤ 2^20) (hm : m ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hA : OwnInClass own b A)
    (hdom : idxTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D d0 pad rest own b A ⊆ dom) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let wallet := PublicCampaign.walletLaw walletMu walletNu wallet_product
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fmodel rows fallback entry serialize)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own initial.nonces () A d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 +
      1 / (2 : ℚ)^126 + errIdx b.calls +
      permMean (fun s : Equiv.Perm State =>
        let side_s := sideTag side s
        let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
        let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
        mean (fun c' : Bank.Coins =>
          witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
            (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
              (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')))) := by
  dsimp only
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let Ev : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows) → Prop :=
    fun d => IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fmodel rows fallback entry serialize)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own initial.nonces () A d)
  have hEv : ∀ d1 d2 : HonestCall.Draw Unit Bytes State (MultiRpl.Seed (MultiTable.protocols rows)),
      d1.oracle = d2.oracle →
      d1.ownCoins = d2.ownCoins →
      (∀ i : Fin b.calls, (d1.samplerCoins i.val).realCoins = (d2.samplerCoins i.val).realCoins) →
      (∀ i : Fin b.calls, (d1.codeCoins i.val).realCoins = (d2.codeCoins i.val).realCoins) →
      (Ev d1 ↔ Ev d2) :=
    fun d1 d2 hor _ hrc _ =>
      fnLog_idxRedirectContract_iff_of_realCoins RP.base.publicOf RP.base.allowed
        RP.base.allowedDecidable (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fmodel rows fallback entry serialize) (fun _ _ => ()) (pubOfIdx d0) rustVerdict own
        realSourceParser initial.nonces () b A hA d1 d2 hor hrc
  have hstep1 := lawInd_mass_wallet_le_permMean_tag (MultiTable.protocols rows) dom b.calls rest Ev hEv
  have hstep2 : ∀ s : Equiv.Perm State,
      (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest
        (PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (wallet_keysTag s))).mass Ev ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 + 1 / (2 : ℚ)^126 +
      mean (fun c' : Bank.Coins =>
        let side_s := sideTag side s
        let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
        let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
        witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
          (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
            (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c'))) := by
    intro s
    let side_s := sideTag side s
    let RP_s := MultiTable.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
    let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A
    have hmassEq :
        (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest
          (PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (wallet_keysTag s))).mass Ev =
        (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest
          (PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys)).mass
          (fun d => RedirectContract RP_s.base realSourceParser
            (ownRealLog RP_s.base (fun _ _ => ()) (pubOf d0) rustVerdict ownTriv () A_s d)) :=
      lawInd_mass_eq_of_tagged (MultiTable.protocols rows) dom b.calls rest s wallet_product Ev _
        (fun d htag =>
          fnGame_redirectContract_iff_ownRealLog_untag rows fallback entry side_s initial simInitial
            cost charges serialize exposed realSourceParser (fun x => (tag s x).val) (fun _ _ => ())
            (pubOfIdx d0) rustVerdict own ownTriv b A hA d htag)
    rw [hmassEq]
    have hdom_s :
        rrTableCarrier rows fallback entry side_s initial simInitial cost charges serialize exposed
          D rustParser pad rest b
          (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
            (inlineFree (fun _ _ => ()) ownTriv A_s () 0)) ⊆ dom := fun x hx =>
      hdom (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hx⟩)
    exact redirect_resistance_final_table_of_dom_fastDec rows fallback entry side_s
      initial simInitial cost charges serialize exposed D d0 pad x0 interp hok rest ownTriv b dom A_s
      ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
      distinct hrowsTag hpos hw hs hc hm hinit
      (untag_inClass (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own ownTriv b () A hA)
      hdom_s
  have hmean :
      permMean (fun s : Equiv.Perm State =>
        (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest
          (PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (wallet_keysTag s))).mass Ev) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 + 1 / (2 : ℚ)^126 +
      permMean (fun s : Equiv.Perm State =>
        let side_s := sideTag side s
        let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
        let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
        mean (fun c' : Bank.Coins =>
          witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
            (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
              (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')))) := by
    calc
      permMean (fun s : Equiv.Perm State =>
        (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest
          (PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (wallet_keysTag s))).mass Ev)
          ≤ permMean (fun s : Equiv.Perm State =>
              (((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 + 1 / (2 : ℚ)^126) +
              mean (fun c' : Bank.Coins =>
                let side_s := sideTag side s
                let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
                let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
                let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A
                let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
                let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
                let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
                let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
                witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
                  (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
                    (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')))) :=
        permMean_mono hstep2
      _ = ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 + 1 / (2 : ℚ)^126 +
          permMean (fun s : Equiv.Perm State =>
            let side_s := sideTag side s
            let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
            let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
            let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A
            let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
            let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
            let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
            let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
            mean (fun c' : Bank.Coins =>
              witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
                (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
                  (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')))) := by
        rw [permMean_add, permMean_const]
  linarith

/-- Step (1) at the canonical single union carrier `idxTableCarrier`. -/
theorem redirect_resistance_idx_final_table
    {W : Type}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (side : Multi.ScheduleSide rows fallback entry walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (own : Nat → Unit → AspisRR.Public → W → Program Bytes State (Reply WireI))
    (b : HonestCall.Budget)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (distinct : Function.Injective (fun j => (rows j).publicInput))
    (hrowsTag : ∀ j : Fin m, (rows j).publicInput.tag = 2)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100)
    (hc : b.calls ≤ 2^20) (hm : m ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hA : OwnInClass own b A) :
    let dom := idxTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D d0 pad rest own b A
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let wallet := PublicCampaign.walletLaw walletMu walletNu wallet_product
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fmodel rows fallback entry serialize)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own initial.nonces () A d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 +
      1 / (2 : ℚ)^126 + errIdx b.calls +
      permMean (fun s : Equiv.Perm State =>
        let side_s := sideTag side s
        let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
        let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
        mean (fun c' : Bank.Coins =>
          witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
            (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
              (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')))) :=
  redirect_resistance_idx_final_table_of_dom rows fallback entry side initial simInitial
    cost charges serialize exposed D d0 pad x0 interp hok rest own b
    (idxTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D d0 pad rest own b A)
    A ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    distinct hrowsTag hpos hw hs hc hm hinit hA (Finset.Subset.refl _)

end TableIdxFinal

#check @idx_closed_error_le
#check @fnLog_idxRedirectContract_iff_of_realCoins
#check @lawInd_mass_eq_of_tagged
#check @redirect_resistance_idx_final_table_of_dom
#check @redirect_resistance_idx_final_table
#print axioms idx_closed_error_le
#print axioms redirect_resistance_idx_final_table_of_dom
#print axioms redirect_resistance_idx_final_table

end AspisRRIdxFinal
