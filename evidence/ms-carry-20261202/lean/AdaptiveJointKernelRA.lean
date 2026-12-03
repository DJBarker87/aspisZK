import ProgrammedJointG4RA
import AdaptiveAdapterStoreLaw

/-! Masked-observer version of kernel_joint_after: the observer is built from
a reference draw d0, the reached receipt, table and continuation come from the
actual draw d. Equality of laws at a reached-and-allowed cut. -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
attribute [-instance] Subtype.instDecidableEq
namespace ManySpend.FullPublication
local notation "Wire" => ManySpend2.AspisPublication.Publication
open V1Close ManySpend.PublicSampler ManySpend.AdaptivePublic ManySpend.FiniteLaw
open ManySpend.LocalReservation ManySpend.CampaignSplice ManySpend.FiniteTree
open HonestCall HonestCall.Rev2 ManySpend.TraceFold
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {I : Type} [Fintype I] [Nonempty I]
variable {Secrets Ctx Seed Sample SimSample : Type}
variable (P : PublicProtocol pivot F E) (a : I → AspisData pivot F E)
variable (RP : ProgProvider Secrets AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Ctx
    ManySpend.WalletStore ManySpend.WalletStore Seed Sample SimSample)
variable (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Ctx Seed)
attribute [local irreducible] Finset.univ Fintype.card callDraw publicKernel CutObserver.after

/-- Every byte of the wire reply and patches stays correlated. Coverage and
query bounds are required only on public draws, not on arbitrary raw values. -/
theorem kernel_joint_afterRA (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → ManySpend.WalletStore → Nat → Fin 16 → Bool)
    (serialize : Serializer8) (i : I) (pc : PC50) (pv : State)
    (outside : Bytes → State) (Q1 Q2 k : Nat)
    (d0 d : Draw Secrets Bytes State Seed)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Ctx) (c c' : Ctx)
    (r : ManySpend.Request) (deliver : Bool)
    (next : Option (Reply Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Ctx)
    (st ss : ManySpend.WalletStore) (j o : Nat)
    (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := Wire) (Q := Bytes) (A := State) (Ctx := Ctx) → Bool)
    (front : CutObserver.Receipt (Public := AspisRR.Public) (Witness := ManySpend.Witness F)
      (Request := ManySpend.Request) (Publication := Wire) (Q := Bytes) (A := State) (Ctx := Ctx)
      (Store := ManySpend.WalletStore) (SimStore := ManySpend.WalletStore))
    (hfront : evalProgram d.oracle (prefixProgram RP env k d0 C c) = front)
    (reached : front.result = .selected c' r deliver next st ss k j o)
    (ra : CutObserver.RA RP front = true)
    (hsc : ∀ i, k < i → d0.simSamplerCoins i = d.simSamplerCoins i)
    (hcc : ∀ i, k < i → d0.simCodeCoins i = d.simCodeCoins i)
    (hown : ∀ o, d0.ownCoins o = d.ownCoins o) (hfam : d0.family = d.family)
    (publicEq : r.publicInput = (a i).s.publicInput)
    (view : pubView (a i).s (a i).store = adapterView variant available (a i).s.publicInput st)
    (hav : available (a i).s.publicInput st = available (a i).s.publicInput ss)
    (same : SameAt (SelectedKeys pc) st.nonces ss.nonces)
    (agree : ∀ q, q ∉ addressUnion a → outside q = d.oracle q)
    (beforeWithin : queries d.oracle (prefixProgram RP env k d0 C c) ≤ Q1)
    (cover : ∀ tape e, e ∈ outputReads62 (draw P a i pc pv (encode P a) tape) → e.1 ∈ addressUnion a)
    (afterWithin : ∀ tape,
      let obs := draw P a i pc pv (encode P a) tape
      queries (fun q => (det62 (fun q => q = (a i).s.publicInput.pubBytes) obs q).getD (d.oracle q))
        (CutObserver.after RP env d0 (fun r => reply P a serialize r.publicInput) test obs front) ≤ Q2) :
    let ob := CutObserver.observerRA RP env (addressUnion a) outside Q1 Q2 k d0 C c
      (fun r => reply P a serialize r.publicInput) test
    publicKernel P (encode P a) (pubView (a i).s (a i).store) pc pv
      (fun obs => G4 (rawDet a i) ob ((fun q => d.oracle q.val),obs) = true) =
    (adapterLaw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 variant available serialize
      (a i).s.publicInput ss pc pv).mass (fun z =>
        CutObserver.jointAfter RP env d test front
          (fun q => q = (a i).s.publicInput.pubBytes) d.oracle z.1 = true) := by
  dsimp only
  let observe := fun z : Reply Wire × Patch Bytes State =>
    CutObserver.jointAfter RP env d test front (fun q => q = (a i).s.publicInput.pubBytes) d.oracle z = true
  rw [← kernel_adapter_store_mass P a variant available serialize i st ss pc pv view hav same observe]
  unfold publicKernel
  rw [← callDraw_law,← callDraw_law]
  apply congrArg (tapeExpect _ _)
  funext tape
  have core := CutObserver.g4_jointRA RP env (addressUnion a) outside Q1 Q2 k d0 d C c
    (fun r => reply P a serialize r.publicInput) test (draw P a i pc pv (encode P a) tape)
    (a i).s.publicInput.pubBytes front c' r deliver next st ss j o hfront reached ra hsc hcc hown hfam
    agree (cover tape) beforeWithin (afterWithin tape)
  change indicator (_ = true) = indicator (observe _)
  change indicator (_ = true) = indicator (_ = true)
  apply congrArg (fun b => indicator (b = true))
  simp only [publicEq,draw] at core
  convert core using 1 <;> rfl

end ManySpend.FullPublication
end
#print axioms ManySpend.FullPublication.kernel_joint_afterRA
