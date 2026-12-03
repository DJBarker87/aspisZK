import RrFinalM2Avg
import RrFinalM2AllPay
import RrFixPublicFactor

/-! Helper bridge for `RrFixAvgCompiled`: `castRest`, `castWAdv`, and
`compiledRpl_samePublicFace_of_publicSchedule_eq` showing that two compiled schedules
with the same typed public schedule `publicSchedule s₁ = publicSchedule s₂` and fixed
guards/readiness produce `SamePublicFace` simulated providers and hence identical
`witnessAdversaryC` (up to `ProtSig` equality transport). -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
open Classical
namespace ManySpend.RrFix

open PTOP.R2L PTOP.Satisfier
open V1Close ManySpend.AdaptivePublic ManySpend.OnePayment ManySpend.OnePayment.AllPay
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl
open ManySpend.RrFinalM2
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling
open AspisRR.RealAssemble AspisRR.RealKSBridge AspisRR.BlitzEvent AspisRR.BlitzBoundary
open AspisRR.Indep AspisRR.TableEnv AspisRREnv
open AspisR1.OraclePortStoredExperimentC4 (Input)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  Compile.compiledSourceModel AllPay.protocol protOfPublic protOfSchedule

private abbrev RplWire := ManySpend2.AspisPublication.Publication

/-- Transport `MultiCampaign.Rest` along a propositional equality of protocol signatures
(`Prop`-valued, carrying zero witness data). -/
def castRest {s : List CompiledPayment} {xs : List TypedPublic}
    {earlyGuard : List Q4 → Bool} {traceGuard guard4 : PublicChallenges7 → Bool}
    (h : protSigOfCompiled s = protSigOfPublic earlyGuard traceGuard guard4 xs)
    (r : MultiCampaign.Rest (protOfSchedule earlyGuard traceGuard guard4 xs)) :
    MultiCampaign.Rest (MultiTable.protocols (compiledRows s)) :=
  Eq.ndrec (motive := fun sig : ProtSig => MultiCampaign.Rest sig.2) r h.symm

/-- Transport a `WAdversary` along a propositional equality of protocol signatures
(`Prop`-valued, carrying zero witness data). -/
def castWAdv {Witness : Type} {s : List CompiledPayment} {xs : List TypedPublic}
    {earlyGuard : List Q4 → Bool} {traceGuard guard4 : PublicChallenges7 → Bool}
    (h : protSigOfCompiled s = protSigOfPublic earlyGuard traceGuard guard4 xs)
    (a : WAdversary Unit ManySpend.Request AspisRR.Public Witness Bytes State
      (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4 xs))) :
    WAdversary Unit ManySpend.Request AspisRR.Public Witness Bytes State
      (MultiTable.Seed (compiledRows s)) :=
  Eq.ndrec (motive := fun sig : ProtSig =>
    WAdversary Unit ManySpend.Request AspisRR.Public Witness Bytes State (Multi.TableSeed sig.2)) a h.symm

theorem ndrec_ndrec_trans {α : Type*} {P : α → Sort*} {a b c : α}
    (x : P a) (h₁ : a = b) (h₂ : b = c) :
    Eq.ndrec (motive := P) (Eq.ndrec (motive := P) x h₁) h₂ =
      Eq.ndrec (motive := P) x (h₁.trans h₂) := by
  cases h₁
  cases h₂
  rfl

private structure PublicFace where
  m : Nat
  hpos : 0 < m
  prot : Fin m → PublicProtocol Compile.maskPivot F E
  pubIn : Fin m → AspisRR.Public
  readyFn : Nat → Fin 16 → Bool

private def faceOfCompiled (readyFn : Nat → Fin 16 → Bool)
    (s : List CompiledPayment) (hpos : 0 < s.length) : PublicFace where
  m := s.length
  hpos := hpos
  prot := fun j => (compiledRows s j).protocol
  pubIn := fun j => (compiledRows s j).publicInput
  readyFn := readyFn

private theorem compiledRows_eq_avgRowAt_face
    (readyFn : Nat → Fin 16 → Bool)
    (s : List CompiledPayment) (hpos : 0 < s.length)
    (wt : ∀ (j : Fin s.length) material key, s[j].effects.allocateWeights material key = true)
    (et : ∀ (j : Fin s.length) query, s[j].effects.allocateEvaluation query = true)
    (hready : ∀ (j : Fin s.length) (t : Nat), (s[j].effects.data t).available = readyFn t) :
    compiledRows s =
      avgRowAt (fun _ => Compile.maskPivot) (·.m) (·.prot) (·.pubIn) (fun f _ _ => f.readyFn)
        (fun _ _ => true) (fun _ => true)
        (faceOfCompiled readyFn s hpos)
        (fun j => (compiledRows s j).witness)
        (fun j => (compiledRows s j).wallet) := by
  funext j
  dsimp only [compiledRows, compiledRow, avgRowAt, faceOfCompiled]
  have haw : s[j].effects.allocateWeights = fun _ _ => true :=
    funext fun material => funext fun key => wt j material key
  have hae : s[j].effects.allocateEvaluation = fun _ => true :=
    funext fun query => et j query
  have hrd : AllPay.ready s[j].effects = fun _ => readyFn :=
    compiledRow_ready_eq s[j] readyFn (hready j)
  rw [haw, hae, hrd]

private theorem faceOfCompiled_eq
    (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (readyFn : Nat → Fin 16 → Bool)
    (s₁ s₂ : List CompiledPayment)
    (hpos₁ : 0 < s₁.length) (hpos₂ : 0 < s₂.length)
    (hpd : publicSchedule s₁ = publicSchedule s₂)
    (hg₁ : ∀ j : Fin s₁.length,
      s₁[j].effects.earlyGuard = earlyGuard ∧
      s₁[j].effects.traceGuard = traceGuard ∧
      s₁[j].effects.guard4 = guard4)
    (hg₂ : ∀ j : Fin s₂.length,
      s₂[j].effects.earlyGuard = earlyGuard ∧
      s₂[j].effects.traceGuard = traceGuard ∧
      s₂[j].effects.guard4 = guard4) :
    faceOfCompiled readyFn s₁ hpos₁ = faceOfCompiled readyFn s₂ hpos₂ := by
  have hlen : s₁.length = s₂.length := by
    have h := congrArg List.length hpd
    simpa [publicSchedule_length] using h
  have hitem : ∀ j : Fin s₂.length,
      I3.publicOf32 (s₁[j.val]'(hlen.symm ▸ j.isLt)).payment (s₁[j.val]'(hlen.symm ▸ j.isLt)).compiled =
      I3.publicOf32 s₂[j].payment s₂[j].compiled := by
    intro j
    have hj1 : j.val < (publicSchedule s₁).length := by rw [publicSchedule_length, hlen]; exact j.isLt
    have hj2 : j.val < (publicSchedule s₂).length := by rw [publicSchedule_length]; exact j.isLt
    have hget : (publicSchedule s₁)[j.val]'hj1 = (publicSchedule s₂)[j.val]'hj2 := by
      simp only [hpd]
    dsimp only [publicSchedule] at hget
    rw [List.getElem_map, List.getElem_map] at hget
    exact hget
  have hprot :
      ∀ (n₁ n₂ : Nat) (hn : n₁ = n₂)
        (hp₁ : 0 < n₁) (hp₂ : 0 < n₂)
        (p₁ : Fin n₁ → PublicProtocol Compile.maskPivot F E)
        (p₂ : Fin n₂ → PublicProtocol Compile.maskPivot F E)
        (q₁ : Fin n₁ → AspisRR.Public) (q₂ : Fin n₂ → AspisRR.Public),
        (∀ j : Fin n₂, p₁ ⟨j.val, hn.symm ▸ j.isLt⟩ = p₂ j) →
        (∀ j : Fin n₂, q₁ ⟨j.val, hn.symm ▸ j.isLt⟩ = q₂ j) →
        PublicFace.mk n₁ hp₁ p₁ q₁ readyFn = PublicFace.mk n₂ hp₂ p₂ q₂ readyFn := by
    intro n₁ n₂ hn
    subst hn
    intro hp₁ hp₂ p₁ p₂ q₁ q₂ hp hq
    have hp' : p₁ = p₂ := funext hp
    have hq' : q₁ = q₂ := funext hq
    subst hp'; subst hq'
    rfl
  apply hprot s₁.length s₂.length hlen hpos₁ hpos₂
  · intro j
    let j₁ : Fin s₁.length := ⟨j.val, hlen.symm ▸ j.isLt⟩
    have h1 := compiledRow_protocol_eq_protOfPublic earlyGuard traceGuard guard4
      s₁[j₁] (hg₁ j₁).1 (hg₁ j₁).2.1 (hg₁ j₁).2.2
    have h2 := compiledRow_protocol_eq_protOfPublic earlyGuard traceGuard guard4
      s₂[j] (hg₂ j).1 (hg₂ j).2.1 (hg₂ j).2.2
    change (compiledRow s₁[j₁]).protocol = (compiledRow s₂[j]).protocol
    rw [h1, h2]
    exact congrArg (protOfPublic earlyGuard traceGuard guard4) (hitem j)
  · intro j
    let j₁ : Fin s₁.length := ⟨j.val, hlen.symm ▸ j.isLt⟩
    change (compiledRow s₁[j₁]).publicInput = (compiledRow s₂[j]).publicInput
    rw [compiledRow_publicInput_eq_sourcePublic, compiledRow_publicInput_eq_sourcePublic]
    exact congrArg Compile.sourcePublic (hitem j)

theorem compiledRpl_samePublicFace_of_publicSchedule_eq
    (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (readyFn : Nat → Fin 16 → Bool)
    (s₁ s₂ : List CompiledPayment)
    (hpos₁ : 0 < s₁.length) (hpos₂ : 0 < s₂.length)
    (hpd : publicSchedule s₁ = publicSchedule s₂)
    (hg₁ : ∀ j : Fin s₁.length,
      s₁[j].effects.earlyGuard = earlyGuard ∧
      s₁[j].effects.traceGuard = traceGuard ∧
      s₁[j].effects.guard4 = guard4)
    (hg₂ : ∀ j : Fin s₂.length,
      s₂[j].effects.earlyGuard = earlyGuard ∧
      s₂[j].effects.traceGuard = traceGuard ∧
      s₂[j].effects.guard4 = guard4)
    (hr₁ : ∀ (j : Fin s₁.length) (t : Nat), (s₁[j].effects.data t).available = readyFn t)
    (hr₂ : ∀ (j : Fin s₂.length) (t : Nat), (s₂[j].effects.data t).available = readyFn t)
    (wt₁ : ∀ (j : Fin s₁.length) material key, s₁[j].effects.allocateWeights material key = true)
    (et₁ : ∀ (j : Fin s₁.length) query, s₁[j].effects.allocateEvaluation query = true)
    (wt₂ : ∀ (j : Fin s₂.length) material key, s₂[j].effects.allocateWeights material key = true)
    (et₂ : ∀ (j : Fin s₂.length) query, s₂[j].effects.allocateEvaluation query = true)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side₁ : Multi.ScheduleSide (compiledRows s₁)
      (fixedFallback s₁.length hpos₁) (fixedEntry s₁.length hpos₁) mu nu 0)
    (side₂ : Multi.ScheduleSide (compiledRows s₂)
      (fixedFallback s₂.length hpos₂) (fixedEntry s₂.length hpos₂) mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (x0 : AspisRR.Public)
    (camp : List TypedPublic →
      Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (c : AspisRR.RealKSBridge.Coins)
    (hprot : protSigOfCompiled s₁ = protSigOfCompiled s₂) :
    witnessAdversaryC
      (MultiRpl.provider (compiledRows s₂)
        (fixedFallback s₂.length hpos₂) (fixedEntry s₂.length hpos₂) side₂
        initial simInitial cost charges serialize exposed)
      (modelEnvT (F := F) (MultiTable.Seed (compiledRows s₂)) D parse)
      realSourceParser () x0 (camp (publicSchedule s₂)) (extPub (ManySpend.RplPrem.toInput parse) D c) =
    Eq.ndrec (motive := fun sig : ProtSig =>
        WAdversary Unit ManySpend.Request AspisRR.Public _ Bytes State (Multi.TableSeed sig.2))
      (witnessAdversaryC
        (MultiRpl.provider (compiledRows s₁)
          (fixedFallback s₁.length hpos₁) (fixedEntry s₁.length hpos₁) side₁
          initial simInitial cost charges serialize exposed)
        (modelEnvT (F := F) (MultiTable.Seed (compiledRows s₁)) D parse)
        realSourceParser () x0 (camp (publicSchedule s₁)) (extPub (ManySpend.RplPrem.toInput parse) D c))
      hprot := by
  have heq₁ := compiledRows_eq_avgRowAt_face readyFn s₁ hpos₁ wt₁ et₁ hr₁
  have heq₂ := compiledRows_eq_avgRowAt_face readyFn s₂ hpos₂ wt₂ et₂ hr₂
  have hface := faceOfCompiled_eq earlyGuard traceGuard guard4 readyFn s₁ s₂ hpos₁ hpos₂ hpd hg₁ hg₂
  let C := camp (publicSchedule s₁)
  rw [← hpd]
  have hgen :
      ∀ (fa₁ fa₂ : PublicFace) (hf : fa₁ = fa₂)
        (r₁ : Fin fa₁.m → Multi.Row Compile.maskPivot F E)
        (r₂ : Fin fa₂.m → Multi.Row Compile.maskPivot F E)
        (w₁ : Fin fa₁.m → ManySpend.Witness F) (w₂ : Fin fa₂.m → ManySpend.Witness F)
        (wl₁ : Fin fa₁.m → WalletStore) (wl₂ : Fin fa₂.m → WalletStore)
        (er₁ : r₁ = avgRowAt (fun _ => Compile.maskPivot) (·.m) (·.prot) (·.pubIn)
          (fun f _ _ => f.readyFn) (fun _ _ => true) (fun _ => true) fa₁ w₁ wl₁)
        (er₂ : r₂ = avgRowAt (fun _ => Compile.maskPivot) (·.m) (·.prot) (·.pubIn)
          (fun f _ _ => f.readyFn) (fun _ _ => true) (fun _ => true) fa₂ w₂ wl₂)
        (sd₁ : Multi.ScheduleSide r₁ (fixedFallback fa₁.m fa₁.hpos) (fixedEntry fa₁.m fa₁.hpos) mu nu 0)
        (sd₂ : Multi.ScheduleSide r₂ (fixedFallback fa₂.m fa₂.hpos) (fixedEntry fa₂.m fa₂.hpos) mu nu 0)
        (hpr : (⟨fa₁.m, MultiTable.protocols r₁⟩ : ProtSig) = ⟨fa₂.m, MultiTable.protocols r₂⟩),
        witnessAdversaryC
          (MultiRpl.provider r₂ (fixedFallback fa₂.m fa₂.hpos) (fixedEntry fa₂.m fa₂.hpos) sd₂
            initial simInitial cost charges serialize exposed)
          (modelEnvT (F := F) (MultiTable.Seed r₂) D parse)
          realSourceParser () x0 C (extPub (ManySpend.RplPrem.toInput parse) D c) =
        Eq.ndrec (motive := fun sig : ProtSig =>
            WAdversary Unit ManySpend.Request AspisRR.Public _ Bytes State (Multi.TableSeed sig.2))
          (witnessAdversaryC
            (MultiRpl.provider r₁ (fixedFallback fa₁.m fa₁.hpos) (fixedEntry fa₁.m fa₁.hpos) sd₁
              initial simInitial cost charges serialize exposed)
            (modelEnvT (F := F) (MultiTable.Seed r₁) D parse)
            realSourceParser () x0 C (extPub (ManySpend.RplPrem.toInput parse) D c))
          hpr := by
    intro fa₁ fa₂ hf
    subst hf
    intro r₁ r₂ w₁ w₂ wl₁ wl₂ er₁ er₂ sd₁ sd₂ hpr
    subst er₁
    subst er₂
    have hpr_rfl : hpr = rfl := Subsingleton.elim _ _
    subst hpr_rfl
    exact table_witnessAdversaryC_eq_of_samePublicFace
      (Multi.TableSeed fa₁.prot) _ _ realSourceParser D parse x0 C
      (extPub (ManySpend.RplPrem.toInput parse) D c)
      (avgRpl_samePublicFace (fun _ => Compile.maskPivot) (·.m) (·.prot) (·.pubIn)
        (fun f _ _ => f.readyFn)
        (fun f => fixedFallback f.m f.hpos) (fun f => fixedEntry f.m f.hpos)
        (fun _ _ => true) (fun _ => true) serialize
        initial simInitial cost charges exposed fa₁ w₂ w₁ wl₂ wl₁ sd₂ sd₁)
  exact hgen (faceOfCompiled readyFn s₁ hpos₁) (faceOfCompiled readyFn s₂ hpos₂) hface
    (compiledRows s₁) (compiledRows s₂)
    (fun j => (compiledRows s₁ j).witness) (fun j => (compiledRows s₂ j).witness)
    (fun j => (compiledRows s₁ j).wallet) (fun j => (compiledRows s₂ j).wallet)
    heq₁ heq₂ side₁ side₂ hprot

end ManySpend.RrFix
end

#print axioms ManySpend.RrFix.compiledRpl_samePublicFace_of_publicSchedule_eq
