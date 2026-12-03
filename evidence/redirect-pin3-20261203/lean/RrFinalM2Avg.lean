import RrFinalM2Core

/-! Statement (3): No open premise: averaged model-level redirect resistance over random tables
(public data `pd i : PD` of the table rows random, strategy `camp : PD → Campaign ...` fixed
before `i` is drawn), in both `_of_dom` (every `dom ⊇ tableUnionCarrier ...`) and canonical
union-carrier forms.

Scope and honest limitations:
- Each drawn instance `i` fixes a finite table of `m (pd i) ≤ 2^20` rows with pairwise distinct
  public statements before the campaign starts; the adversary `camp (pd i)` depends only on the
  public table data `pd i` and chooses adaptively which rows are invoked, how often, and in what
  order (including withheld and bottom replies), not their content.
- No own proving (`modelEnvT.ownProve = .done none`); 40-row model verifier `verifyI D (toInput parse p)`
  (not the Rust verifier); `parse : FullProofParser` universally quantified; witness term kept
  explicit without a numeric bound, with a single secret-free adversary `A (pd i) c`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
namespace ManySpend.RrFinalM2

open Classical V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.PrivacyGame.Chain.Adaptive PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open ManySpend ManySpend.PublicProvider ManySpend.PublicCampaign ManySpend.PublicSampler
open ManySpend.AdaptivePublic ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling
open AspisRR.RealAssemble AspisRR.RealAssembleFinal AspisRR.RealSwap AspisRR.RealKSBridge
open AspisRR.BlitzBoundary AspisRR.BlitzEvent AspisRR.Indep AspisRR.TableEnv AspisRREnv
open AspisR1.OraclePortStoredExperimentC4 (Input)

private abbrev RplWire := ManySpend2.AspisPublication.Publication

/-- Finite expectation of `g` under a discrete `HonestCall.Law`. -/
def tableLawExp {T : Type} (law : HonestCall.Law T) (g : T → ℚ) : ℚ :=
  (law.weights.map (fun p => p.2 * g p.1)).sum

private theorem list_sum_map_le {α : Type} (l : List α) (u v : α → ℚ)
    (h : ∀ x ∈ l, u x ≤ v x) :
    (l.map u).sum ≤ (l.map v).sum := by
  induction l with
  | nil => simp
  | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h a (List.mem_cons_self ..))
        (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

private theorem list_sum_map_add {α : Type} (l : List α) (u v : α → ℚ) :
    (l.map (fun x => u x + v x)).sum = (l.map u).sum + (l.map v).sum := by
  induction l with
  | nil => simp
  | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

private theorem list_sum_map_mul_const {α : Type} (l : List α) (w : α → ℚ) (c : ℚ) :
    (l.map (fun x => w x * c)).sum = (l.map w).sum * c := by
  induction l with
  | nil => simp
  | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

theorem tableLawExp_le_const_add {T : Type} (law : HonestCall.Law T) (f g : T → ℚ) (c : ℚ)
    (h : ∀ x ∈ law.weights.map Prod.fst, f x ≤ c + g x) :
    tableLawExp law f ≤ c + tableLawExp law g := by
  unfold tableLawExp
  have h1 : (law.weights.map (fun p => p.2 * f p.1)).sum ≤
      (law.weights.map (fun p => p.2 * c + p.2 * g p.1)).sum := by
    apply list_sum_map_le
    intro p hp
    have hw : 0 ≤ p.2 := law.nonnegative p hp
    have hfx : f p.1 ≤ c + g p.1 := h p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
    calc p.2 * f p.1 ≤ p.2 * (c + g p.1) := mul_le_mul_of_nonneg_left hfx hw
      _ = p.2 * c + p.2 * g p.1 := by ring
  rw [list_sum_map_add, list_sum_map_mul_const, law.normalized, one_mul] at h1
  exact h1

/-- Finite union of carriers over a list of instances. -/
def tableUnionCarrier {T : Type} (l : List T) (cOf : T → Finset Bytes) : Finset Bytes :=
  l.foldr (fun x acc => cOf x ∪ acc) ∅

theorem subset_tableUnionCarrier {T : Type} (l : List T) (cOf : T → Finset Bytes) :
    ∀ x ∈ l, cOf x ⊆ tableUnionCarrier l cOf := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
      intro x hx
      simp only [tableUnionCarrier, List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact Finset.subset_union_left
      · exact Finset.Subset.trans (ih x hxs) Finset.subset_union_right

section AveragedOverTables

variable {F E I PD : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable (pivot : PD → Fin 10 → Bool) (m : PD → Nat)
variable (prot : ∀ p : PD, Fin (m p) → PublicProtocol (pivot p) F E)
    (pubIn : ∀ p : PD, Fin (m p) → AspisRR.Public)
    (ready : ∀ p : PD, Fin (m p) → AspisRR.Public → Nat → Fin 16 → Bool)
    (fallback : ∀ p : PD, Fin (m p)) (entry : ∀ p : PD, Nat → Fin (m p))
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : RplWire → List Bytes)

/-- Table rows at public data `p : PD` and secret witnesses/wallets `w`, `wl`. -/
def avgRowAt (p : PD)
    (w : Fin (m p) → ManySpend.Witness F)
    (wl : Fin (m p) → WalletStore)
    (j : Fin (m p)) : Multi.Row (pivot p) F E where
  protocol := prot p j
  aw := aw
  ae := ae
  witness := w j
  publicInput := pubIn p j
  wallet := wl j
  ready := ready p j

/-- Table rows at instance `i : I` with public data `pd i` and secret witnesses/wallets
`wit i`, `wal i`. Notice `MultiTable.protocols (avgRows ... i) = prot (pd i)` by `rfl`. -/
def avgRows (pd : I → PD)
    (wit : ∀ i : I, Fin (m (pd i)) → ManySpend.Witness F)
    (wal : ∀ i : I, Fin (m (pd i)) → WalletStore)
    (i : I) : Fin (m (pd i)) → Multi.Row (pivot (pd i)) F E :=
  avgRowAt pivot m prot pubIn ready aw ae (pd i) (wit i) (wal i)

/-- Two `MultiRpl.provider` instances at the same public data `p : PD` have `SamePublicFace`
(differing only in secret witnesses/wallets, which `sourceVariant_reference` erases). -/
theorem avgRpl_samePublicFace (p : PD)
    (wit₁ wit₂ : Fin (m p) → ManySpend.Witness F)
    (wal₁ wal₂ : Fin (m p) → WalletStore)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (s₁ : Multi.ScheduleSide (avgRowAt pivot m prot pubIn ready aw ae p wit₁ wal₁) (fallback p) (entry p) mu nu 0)
    (s₂ : Multi.ScheduleSide (avgRowAt pivot m prot pubIn ready aw ae p wit₂ wal₂) (fallback p) (entry p) mu nu 0) :
    SamePublicFace
      (MultiRpl.provider (avgRowAt pivot m prot pubIn ready aw ae p wit₁ wal₁)
        (fallback p) (entry p) s₁ initial simInitial cost charges serialize exposed)
      (MultiRpl.provider (avgRowAt pivot m prot pubIn ready aw ae p wit₂ wal₂)
        (fallback p) (entry p) s₂ initial simInitial cost charges serialize exposed) := by
  refine ⟨fun _ _ => Iff.rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Statement (3) at any unified finite carrier `dom ⊇ tableUnionCarrier ...`:
averaged model-level redirect resistance over a finite law `Phi : HonestCall.Law I`
of random tables whose public data `pd i : PD` varies with `pd i` and whose strategy `camp` is
fixed before `i` is drawn, with a single secret-free witness adversary `A (pd i) c`. -/
theorem redirect_resistance_table_averaged_of_dom
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (x0 : AspisRR.Public)
    (rest : ∀ p : PD, MultiCampaign.Rest (prot p))
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (Phi : HonestCall.Law I)
    (pd : I → PD)
    (wit : ∀ i : I, Fin (m (pd i)) → ManySpend.Witness F)
    (wal : ∀ i : I, Fin (m (pd i)) → WalletStore)
    (side : ∀ i : I, i ∈ Phi.weights.map Prod.fst →
      Multi.ScheduleSide (avgRows pivot m prot pubIn ready aw ae pd wit wal i)
        (fallback (pd i)) (entry (pd i)) mu nu 0)
    (camp : PD → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hm : ∀ i ∈ Phi.weights.map Prod.fst, m (pd i) ≤ 2^20)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst, Function.Injective (pubIn (pd i)))
    (hrowsTag : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (m (pd i)), (pubIn (pd i) j).tag = 2)
    (hC : ∀ i ∈ Phi.weights.map Prod.fst, InClass b (camp (pd i)))
    (hdom : tableUnionCarrier (Phi.weights.map Prod.fst) (fun i' =>
      if hi' : i' ∈ Phi.weights.map Prod.fst then
        rrTableCarrier (avgRows pivot m prot pubIn ready aw ae pd wit wal i')
          (fallback (pd i')) (entry (pd i')) (side i' hi')
          initial simInitial cost charges serialize exposed D parse pad (rest (pd i')) b (camp (pd i'))
      else ∅) ⊆ dom) :
    let A : ∀ (p : PD) (_c : AspisRR.RealKSBridge.Coins),
        WAdversary Unit ManySpend.Request AspisRR.Public _ Bytes State (Multi.TableSeed (prot p)) :=
      fun p c =>
        if h : ∃ j : I, j ∈ Phi.weights.map Prod.fst ∧ pd j = p then
          let j := h.choose
          let hj : j ∈ Phi.weights.map Prod.fst := h.choose_spec.1
          let hpd : pd j = p := h.choose_spec.2
          hpd ▸ witnessAdversaryC
            (MultiRpl.provider (avgRows pivot m prot pubIn ready aw ae pd wit wal j)
              (fallback (pd j)) (entry (pd j)) (side j hj) initial simInitial cost charges serialize exposed)
            (modelEnvT (F := F) (Multi.TableSeed (prot (pd j))) D parse)
            realSourceParser () x0 (camp (pd j)) (extPub (ManySpend.RplPrem.toInput parse) D c)
        else fun _ => .done []
    tableLawExp Phi (fun i =>
      if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := avgRows pivot m prot pubIn ready aw ae pd wit wal i
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
        let RP := MultiTable.provider rows (fallback (pd i)) (entry (pd i)) (side i hi)
          initial simInitial cost charges serialize exposed
        let wallet := PublicCampaign.walletLaw mu nu (side i hi).keys
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest (pd i)) wallet
        lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () (camp (pd i)) d))
      else 0) ≤
    ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 +
    tableLawExp Phi (fun i =>
      if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := avgRows pivot m prot pubIn ready aw ae pd wit wal i
        let RPL := MultiRpl.provider rows (fallback (pd i)) (entry (pd i)) (side i hi)
          initial simInitial cost charges serialize exposed
        let wallet := PublicCampaign.walletLaw mu nu (side i hi).keys
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest (pd i)) wallet
        AspisV8R19.OracleResampling.mean (fun c : AspisRR.RealKSBridge.Coins =>
          witnessAdvantageAnyX RPL.base realSourceParser RelS lawB (A (pd i) c))
      else 0) := by
  intro A
  apply tableLawExp_le_const_add
  intro i hi
  simp only [hi, ↓reduceDIte]
  have hsub : rrTableCarrier (avgRows pivot m prot pubIn ready aw ae pd wit wal i)
      (fallback (pd i)) (entry (pd i)) (side i hi)
      initial simInitial cost charges serialize exposed D parse pad (rest (pd i)) b (camp (pd i)) ⊆ dom := by
    have hmem := subset_tableUnionCarrier (Phi.weights.map Prod.fst)
      (fun i' => if hi' : i' ∈ Phi.weights.map Prod.fst then
        rrTableCarrier (avgRows pivot m prot pubIn ready aw ae pd wit wal i')
          (fallback (pd i')) (entry (pd i')) (side i' hi')
          initial simInitial cost charges serialize exposed D parse pad (rest (pd i')) b (camp (pd i'))
      else ∅) i hi
    simp only [hi, ↓reduceDIte] at hmem
    exact Finset.Subset.trans hmem hdom
  have hpt := redirect_resistance_table_of_dom
    (avgRows pivot m prot pubIn ready aw ae pd wit wal i)
    (fallback (pd i)) (entry (pd i)) (side i hi)
    initial simInitial cost charges serialize exposed D parse pad x0 (rest (pd i)) b dom (camp (pd i))
    (hdistinct i hi) (hrowsTag i hi) hpos hw hs hc (hm i hi) hinit (hC i hi) hsub
  have hAeq : ∀ c : AspisRR.RealKSBridge.Coins,
      witnessAdversaryC
        (MultiRpl.provider (avgRows pivot m prot pubIn ready aw ae pd wit wal i)
          (fallback (pd i)) (entry (pd i)) (side i hi) initial simInitial cost charges serialize exposed)
        (modelEnvT (F := F) (Multi.TableSeed (prot (pd i))) D parse)
        realSourceParser () x0 (camp (pd i)) (extPub (ManySpend.RplPrem.toInput parse) D c) =
      A (pd i) c := by
    intro c
    have hex : ∃ j : I, j ∈ Phi.weights.map Prod.fst ∧ pd j = pd i := ⟨i, hi, rfl⟩
    dsimp only [A]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hgen : ∀ (p₁ p₂ : PD) (hp : p₁ = p₂)
        (w₁ : Fin (m p₁) → ManySpend.Witness F) (w₂ : Fin (m p₂) → ManySpend.Witness F)
        (wl₁ : Fin (m p₁) → WalletStore) (wl₂ : Fin (m p₂) → WalletStore)
        (s₁ : Multi.ScheduleSide (avgRowAt pivot m prot pubIn ready aw ae p₁ w₁ wl₁)
          (fallback p₁) (entry p₁) mu nu 0)
        (s₂ : Multi.ScheduleSide (avgRowAt pivot m prot pubIn ready aw ae p₂ w₂ wl₂)
          (fallback p₂) (entry p₂) mu nu 0),
        witnessAdversaryC
          (MultiRpl.provider (avgRowAt pivot m prot pubIn ready aw ae p₂ w₂ wl₂)
            (fallback p₂) (entry p₂) s₂ initial simInitial cost charges serialize exposed)
          (modelEnvT (F := F) (Multi.TableSeed (prot p₂)) D parse)
          realSourceParser () x0 (camp p₂) (extPub (ManySpend.RplPrem.toInput parse) D c) =
        Eq.ndrec (motive := fun q => WAdversary Unit ManySpend.Request AspisRR.Public _ Bytes State (Multi.TableSeed (prot q)))
          (witnessAdversaryC
            (MultiRpl.provider (avgRowAt pivot m prot pubIn ready aw ae p₁ w₁ wl₁)
              (fallback p₁) (entry p₁) s₁ initial simInitial cost charges serialize exposed)
            (modelEnvT (F := F) (Multi.TableSeed (prot p₁)) D parse)
            realSourceParser () x0 (camp p₁) (extPub (ManySpend.RplPrem.toInput parse) D c))
          hp := by
      intro p₁ p₂ hp
      subst hp
      intro w₁ w₂ wl₁ wl₂ s₁ s₂
      exact table_witnessAdversaryC_eq_of_samePublicFace
        (Multi.TableSeed (prot p₁)) _ _ realSourceParser D parse x0 (camp p₁)
        (extPub (ManySpend.RplPrem.toInput parse) D c)
        (avgRpl_samePublicFace pivot m prot pubIn ready fallback entry aw ae serialize
          initial simInitial cost charges exposed p₁ w₂ w₁ wl₂ wl₁ s₂ s₁)
    exact hgen (pd hex.choose) (pd i) hex.choose_spec.2
      (wit hex.choose) (wit i) (wal hex.choose) (wal i)
      (side hex.choose hex.choose_spec.1) (side i hi)
  dsimp only at hpt
  have hmean :
      AspisV8R19.OracleResampling.mean (fun c : AspisRR.RealKSBridge.Coins =>
        witnessAdvantageAnyX
          (MultiRpl.provider (avgRows pivot m prot pubIn ready aw ae pd wit wal i)
            (fallback (pd i)) (entry (pd i)) (side i hi) initial simInitial cost charges serialize exposed).base
          realSourceParser RelS
          (MultiRpl.lawInd (MultiTable.protocols (avgRows pivot m prot pubIn ready aw ae pd wit wal i))
            dom b.calls (rest (pd i)) (PublicCampaign.walletLaw mu nu (side i hi).keys))
          (witnessAdversaryC
            (MultiRpl.provider (avgRows pivot m prot pubIn ready aw ae pd wit wal i)
              (fallback (pd i)) (entry (pd i)) (side i hi) initial simInitial cost charges serialize exposed)
            (modelEnvT (F := F) (MultiTable.Seed (avgRows pivot m prot pubIn ready aw ae pd wit wal i)) D parse)
            realSourceParser () x0 (camp (pd i)) (extPub (ManySpend.RplPrem.toInput parse) D c))) =
      AspisV8R19.OracleResampling.mean (fun c : AspisRR.RealKSBridge.Coins =>
        witnessAdvantageAnyX
          (MultiRpl.provider (avgRows pivot m prot pubIn ready aw ae pd wit wal i)
            (fallback (pd i)) (entry (pd i)) (side i hi) initial simInitial cost charges serialize exposed).base
          realSourceParser RelS
          (MultiRpl.lawInd (MultiTable.protocols (avgRows pivot m prot pubIn ready aw ae pd wit wal i))
            dom b.calls (rest (pd i)) (PublicCampaign.walletLaw mu nu (side i hi).keys))
          (A (pd i) c)) := by
    congr 1; funext c; exact congrArg _ (hAeq c)
  rw [hmean] at hpt
  exact hpt

/-- Statement (3) instantiated at the canonical union carrier `dom := tableUnionCarrier ...`. -/
theorem redirect_resistance_table_averaged
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (x0 : AspisRR.Public)
    (rest : ∀ p : PD, MultiCampaign.Rest (prot p))
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (b : HonestCall.Budget)
    (Phi : HonestCall.Law I)
    (pd : I → PD)
    (wit : ∀ i : I, Fin (m (pd i)) → ManySpend.Witness F)
    (wal : ∀ i : I, Fin (m (pd i)) → WalletStore)
    (side : ∀ i : I, i ∈ Phi.weights.map Prod.fst →
      Multi.ScheduleSide (avgRows pivot m prot pubIn ready aw ae pd wit wal i)
        (fallback (pd i)) (entry (pd i)) mu nu 0)
    (camp : PD → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hm : ∀ i ∈ Phi.weights.map Prod.fst, m (pd i) ≤ 2^20)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst, Function.Injective (pubIn (pd i)))
    (hrowsTag : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (m (pd i)), (pubIn (pd i) j).tag = 2)
    (hC : ∀ i ∈ Phi.weights.map Prod.fst, InClass b (camp (pd i))) :
    let dom := tableUnionCarrier (Phi.weights.map Prod.fst) (fun i' =>
      if hi' : i' ∈ Phi.weights.map Prod.fst then
        rrTableCarrier (avgRows pivot m prot pubIn ready aw ae pd wit wal i')
          (fallback (pd i')) (entry (pd i')) (side i' hi')
          initial simInitial cost charges serialize exposed D parse pad (rest (pd i')) b (camp (pd i'))
      else ∅)
    let A : ∀ (p : PD) (_c : AspisRR.RealKSBridge.Coins),
        WAdversary Unit ManySpend.Request AspisRR.Public _ Bytes State (Multi.TableSeed (prot p)) :=
      fun p c =>
        if h : ∃ j : I, j ∈ Phi.weights.map Prod.fst ∧ pd j = p then
          let j := h.choose
          let hj : j ∈ Phi.weights.map Prod.fst := h.choose_spec.1
          let hpd : pd j = p := h.choose_spec.2
          hpd ▸ witnessAdversaryC
            (MultiRpl.provider (avgRows pivot m prot pubIn ready aw ae pd wit wal j)
              (fallback (pd j)) (entry (pd j)) (side j hj) initial simInitial cost charges serialize exposed)
            (modelEnvT (F := F) (Multi.TableSeed (prot (pd j))) D parse)
            realSourceParser () x0 (camp (pd j)) (extPub (ManySpend.RplPrem.toInput parse) D c)
        else fun _ => .done []
    tableLawExp Phi (fun i =>
      if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := avgRows pivot m prot pubIn ready aw ae pd wit wal i
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
        let RP := MultiTable.provider rows (fallback (pd i)) (entry (pd i)) (side i hi)
          initial simInitial cost charges serialize exposed
        let wallet := PublicCampaign.walletLaw mu nu (side i hi).keys
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest (pd i)) wallet
        lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () (camp (pd i)) d))
      else 0) ≤
    ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 +
    tableLawExp Phi (fun i =>
      if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := avgRows pivot m prot pubIn ready aw ae pd wit wal i
        let RPL := MultiRpl.provider rows (fallback (pd i)) (entry (pd i)) (side i hi)
          initial simInitial cost charges serialize exposed
        let wallet := PublicCampaign.walletLaw mu nu (side i hi).keys
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest (pd i)) wallet
        AspisV8R19.OracleResampling.mean (fun c : AspisRR.RealKSBridge.Coins =>
          witnessAdvantageAnyX RPL.base realSourceParser RelS lawB (A (pd i) c))
      else 0) :=
  redirect_resistance_table_averaged_of_dom pivot m prot pubIn ready fallback entry aw ae
    serialize initial simInitial cost charges exposed D parse pad x0 rest mu nu b _
    Phi pd wit wal side camp hpos hw hs hc hinit hm hdistinct hrowsTag hC Finset.Subset.rfl

end AveragedOverTables

end ManySpend.RrFinalM2
end

#print axioms ManySpend.RrFinalM2.avgRpl_samePublicFace
#print axioms ManySpend.RrFinalM2.redirect_resistance_table_averaged_of_dom
#print axioms ManySpend.RrFinalM2.redirect_resistance_table_averaged
