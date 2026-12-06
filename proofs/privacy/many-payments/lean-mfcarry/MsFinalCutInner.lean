import MsFinalCutInnerKernel
import MultiComparisonAverage

noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
attribute [-instance] Subtype.instDecidableEq
namespace ManySpend.MsFinal.Cut
open ManySpend.MsFinal
open ManySpend.WireMulti
open V1Close ManySpend.PublicSampler ManySpend.AdaptivePublic ManySpend.FiniteLaw
open ManySpend.LocalReservation ManySpend.CampaignSplice ManySpend.FiniteTree ManySpend.PrefixCandidates
open HonestCall HonestCall.Rev2 ManySpend.TraceFold
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.PrivacyGame.Chain.Adaptive
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PTOP.AspisPrivacyCertificate55fP
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
set_option hygiene false in
local notation "Wire" => W.Wire
variable (W : ManySpend.WireMulti.OutputAdapter)
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}
variable {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (rel : MsFinal.RelSpec rows entry)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : Serializer8)
    (exposed : Wire → List Bytes)
set_option hygiene false in
local notation "RP" => MsFinal.provider W rows fallback entry side rel initial simInitial cost charges serialize exposed
set_option hygiene false in
local notation "Seed" => WireMulti.Seed rows
variable (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit Seed)
    (n : Nat) (rest : MultiCampaign.Rest (WireMulti.protocols rows))
    (other : Fin n → Seed) (kF : Fin n)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
set_option hygiene false in
local notation "d0" => MultiCampaign.drawOracle (WireMulti.protocols rows) n rest other rest.outside
set_option hygiene false in
local notation "p" => prefixProgram RP env kF.val d0 C ()
set_option hygiene false in
local notation "start" => startRA RP env kF.val d0 C () (Multi.scheduleFamily rows entry) (MsFinal.Candidates.fallbackStart rows fallback)
set_option hygiene false in
local notation "a" => fun i : Candidate p => MsFinal.Candidates.dataAt rows fallback (start i)
set_option hygiene false in
local notation "Ps" => fun i : Candidate p => MsFinal.Candidates.protocolAt rows fallback (start i)
set_option hygiene false in
local notation "aws" => fun i : Candidate p => (rows (Multi.lookup rows fallback (start i).publicInput)).aw
set_option hygiene false in
local notation "aes" => fun i : Candidate p => (rows (Multi.lookup rows fallback (start i).publicInput)).ae
variable (outside : Bytes → State) (Q1 Q2 : Nat)
    (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool)
set_option hygiene false in
local notation "replyOf" => fun r : ManySpend.Request => WireMulti.FullPub.reply W Ps a serialize r.publicInput
set_option hygiene false in
local notation "ob" => CutObserver.observerRA RP env (addressUnion a) outside Q1 Q2 kF.val d0 C () replyOf test

theorem cut_inner (wallet : HonestCall.Law PC50) (nu : CoinCoord50 → State → ℚ) (epsChk : ℚ)
    (hyp : ∀ h : AU a → State, StatementHypotheses (a (stmtOf (select p) ob h)) epsChk)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 (fun c => wallet.mass (· = c)) 190 nu)
    (capacity : ∀ h : AU a → State, readsFrom (entries (evalProgram (extendTable (addressUnion a) outside h) p).journal) (fun _ => true) ≤ Q1)
    (afterNative : ∀ (h : AU a → State) obs, queries (extendTable (addressUnion a) outside h)
      (CutObserver.after RP env d0 replyOf test obs (evalProgram (extendTable (addressUnion a) outside h) p)) ≤ Q2)
    (coverSim : ∀ (h : AU a → State) (r : ManySpend.Request) (deliver : Bool)
      (next : Option (Reply Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
      (st ss : WalletStore) (j o : Nat),
      (evalProgram (extendTable (addressUnion a) outside h) p).result = .selected () r deliver next st ss kF.val j o →
      ∀ (σ : PC50) tape e, e ∈ outputReads62 (MultiFullPublication.draw Ps a (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ
        ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (MultiFullPublication.encode Ps a) tape) → e.1 ∈ addressUnion a)
    (afterSim : ∀ (h : AU a → State) (r : ManySpend.Request) (deliver : Bool)
      (next : Option (Reply Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
      (st ss : WalletStore) (j o : Nat),
      (evalProgram (extendTable (addressUnion a) outside h) p).result = .selected () r deliver next st ss kF.val j o →
      ∀ (σ : PC50) tape,
        queries (fun q => (det62 (fun q => q = r.publicInput.pubBytes) (MultiFullPublication.draw Ps a (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (MultiFullPublication.encode Ps a) tape) q).getD ((extendTable (addressUnion a) outside h) q))
          (CutObserver.after RP env d0 replyOf test (MultiFullPublication.draw Ps a (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (MultiFullPublication.encode Ps a) tape) (evalProgram (extendTable (addressUnion a) outside h) p)) ≤ Q2) :
    |average (fun h : AU a → State => ManySpend.FiniteLaw.E3 wallet (Multi.tableTapeLaw (WireMulti.protocols rows)) (cutR W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside test h)) -
      average (fun h : AU a → State => ManySpend.FiniteLaw.E3 wallet (Multi.tableTapeLaw (WireMulti.protocols rows)) (cutS W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside test h))| ≤
      (((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsChk) + 56/(2 : ℚ)^190) + average (fun h : AU a → State => ManySpend.FiniteLaw.E3 wallet (Multi.tableTapeLaw (WireMulti.protocols rows))
          (fun r σ t => if cutBR W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside h r σ t then 1 else 0)) +
        2 * average (fun h : AU a → State => ManySpend.FiniteLaw.E3 wallet (Multi.tableTapeLaw (WireMulti.protocols rows))
          (fun r σ t => if cutBS W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside h r σ t then 1 else 0)) := by
  have ind01 : ∀ P' : Prop, 0 ≤ PTOP.T1AssemblyPivot.indicator P' ∧ PTOP.T1AssemblyPivot.indicator P' ≤ 1 := by
    intro P'; unfold PTOP.T1AssemblyPivot.indicator; split <;> norm_num
  apply ManySpend.FiniteLaw.abstract_cut wallet (Multi.tableTapeLaw (WireMulti.protocols rows)) (cutR W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside test) (cutS W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside test) (cutN W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside Q1 Q2 test)
    (cutK W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside Q1 Q2 test) (cutJ W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside test) (cutRA W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside) (cutBR W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside) (cutBS W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside) (cutSame W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside) (((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsChk) + 56/(2 : ℚ)^190)
  · intro h r σ t; unfold cutR; exact ind01 _
  · intro h r σ t; unfold cutS; exact ind01 _
  · intro h r; unfold cutN; exact ind01 _
  · intro h σ; unfold cutK; exact FullPublication.kernel_bounds (Ps (stmtOf (select p) ob h)) _ _ _ _ _
  · intro h σ t
    unfold cutJ
    split
    · exact ind01 _
    · norm_num
  · exact cut_nonra_branch W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside Q1 Q2 test capacity
  · exact cut_real_branch W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside Q1 Q2 test capacity afterNative
  · exact cut_sim_branch W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside test
  · exact cut_kernel_branch W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside Q1 Q2 test capacity coverSim afterSim
  · exact cut_same_bad_branch W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside
  · unfold cutN cutK
    simp only [expectation_points]
    exact MultiComparison.comparison_average Ps aws aes (fun i => (start i).witness) (fun i => (start i).publicInput)
      (fun i => (start i).wallet) (MultiFullPublication.encode Ps a) (select p) ob epsChk hyp wallet nu walletKeys

end ManySpend.MsFinal.Cut
end
