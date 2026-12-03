import ProgrammedJointG4RA
import WireMultiReply

/-! Masked-observer version of kernel_joint_after, generic in `W : OutputAdapter`. -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
attribute [-instance] Subtype.instDecidableEq
namespace ManySpend.WireMulti.FullPub
open V1Close ManySpend.PublicSampler ManySpend.AdaptivePublic ManySpend.FiniteLaw
open ManySpend.LocalReservation ManySpend.CampaignSplice ManySpend.FiniteTree
open ManySpend.WireMulti
open ManySpend.MultiFullPublication (Carrier encode draw)
open HonestCall HonestCall.Rev2 ManySpend.TraceFold
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames

variable (W : OutputAdapter)
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {I : Type} [Fintype I] [Nonempty I]
variable {Secrets Ctx Seed Sample SimSample : Type}
variable (P : I → PublicProtocol pivot F E) (a : I → AspisData pivot F E)
variable (RP : ProgProvider Secrets AspisRR.Public (ManySpend.Witness F) ManySpend.Request W.Wire Bytes State Ctx
    ManySpend.WalletStore ManySpend.WalletStore Seed Sample SimSample)
variable (env : Environment AspisRR.Public (ManySpend.Witness F) W.Wire Bytes State Ctx Seed)
attribute [local irreducible] Finset.univ Fintype.card callDraw publicKernel CutObserver.after

/-- Generic pushforward law of `adapterResult W` under `publicTapeLaw`. -/
def adapterLaw (i : I)
    (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (serialize : Serializer8) (x : AspisRR.Public) (st : WalletStore)
    (pc : PC50) (pv : State) :
    HonestCall.Law ((Reply W.Wire × Patch Bytes State) × WalletStore) :=
  FiniteLaw.push
    (publicTapeLaw pivot (P i).g (P i).base (P i).words (protocolLayout (P i))
      (P i).tower (P i).ext (P i).terminal (P i).queryPoint (P i).foldPoint)
    (fun tape => adapterResult W pivot (P i).g (P i).base (P i).words (protocolLayout (P i))
      (P i).tower (P i).ext (P i).terminal (P i).queryPoint (P i).foldPoint
      (P i).earlyGuard (P i).traceGuard (P i).guard4 variant available serialize x st pc tape pv)

theorem adapterLaw_mass (i : I)
    (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (serialize : Serializer8) (x : AspisRR.Public) (st : WalletStore)
    (pc : PC50) (pv : State)
    (observe : Reply W.Wire × Patch Bytes State → Prop) :
    (adapterLaw W P i variant available serialize x st pc pv).mass (fun z => observe z.1) =
    simLaw pivot (P i).g (P i).base (P i).words (protocolLayout (P i))
      (P i).tower (P i).ext (P i).terminal (P i).queryPoint (P i).foldPoint
      (P i).earlyGuard (P i).traceGuard (P i).guard4
      (adapterView variant available x st) pc pv id
      (fun obs => observe (W.simReply serialize x pc obs, outputReads62 obs)) := by
  rw [adapterLaw, mass_expectation, expectation_push, publicTapeLaw, expectation_tapeLaw]
  have he : expectation (publicSeedLaw pivot (P i).g (P i).base (P i).words (protocolLayout (P i))
      (P i).tower (P i).ext (P i).terminal (P i).queryPoint (P i).foldPoint) =
      seedExpect pivot (P i).g (P i).base (P i).words (protocolLayout (P i))
      (P i).tower (P i).ext (P i).terminal (P i).queryPoint (P i).foldPoint := by
    funext t
    exact expectation_publicSeedLaw pivot (P i).g (P i).base (P i).words (protocolLayout (P i))
      (P i).tower (P i).ext (P i).terminal (P i).queryPoint (P i).foldPoint t
  rw [he]
  exact adapter_reply_patch_law W pivot (P i).g (P i).base (P i).words (protocolLayout (P i))
    (P i).tower (P i).ext (P i).terminal (P i).queryPoint (P i).foldPoint
    (P i).earlyGuard (P i).traceGuard (P i).guard4 variant available serialize x st pc pv observe

theorem kernel_adapter_mass (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (serialize : Serializer8) (i : I) (st : WalletStore) (pc : PC50) (pv : State)
    (view : pubView (a i).s (a i).store = adapterView variant available (a i).s.publicInput st)
    (test : HonestCall.Reply W.Wire × HonestCall.Rev2.Patch Bytes State → Prop) :
    publicKernel (P i) (encode P a) (pubView (a i).s (a i).store) pc pv
      (fun o => test (reply W P a serialize (a i).s.publicInput o, outputReads62 o)) =
    (adapterLaw W P i variant available serialize (a i).s.publicInput st pc pv).mass
      (fun z => test z.1) := by
  rw [kernel_reply_patches, adapterLaw_mass]
  unfold publicKernel
  rw [view]

theorem kernel_adapter_store_mass (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (serialize : Serializer8) (i : I) (st ss : WalletStore) (pc : PC50) (pv : State)
    (view : pubView (a i).s (a i).store = adapterView variant available (a i).s.publicInput st)
    (hav : available (a i).s.publicInput st = available (a i).s.publicInput ss)
    (same : SameAt (SelectedKeys pc) st.nonces ss.nonces)
    (test : HonestCall.Reply W.Wire × HonestCall.Rev2.Patch Bytes State → Prop) :
    publicKernel (P i) (encode P a) (pubView (a i).s (a i).store) pc pv
      (fun o => test (reply W P a serialize (a i).s.publicInput o, outputReads62 o)) =
    (adapterLaw W P i variant available serialize (a i).s.publicInput ss pc pv).mass
      (fun z => test z.1) := by
  rw [kernel_adapter_mass W P a variant available serialize i st pc pv view test]
  simp only [adapterLaw, mass_expectation, expectation_push]
  apply congrArg (expectation _)
  funext tape
  rw [adapter_visible_same_at W pivot (P i).g (P i).base (P i).words (protocolLayout (P i))
    (P i).tower (P i).ext (P i).terminal (P i).queryPoint (P i).foldPoint
    (P i).earlyGuard (P i).traceGuard (P i).guard4 variant available serialize
    (a i).s.publicInput st ss pc tape pv hav same]

theorem kernel_joint_afterRA (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → ManySpend.WalletStore → Nat → Fin 16 → Bool)
    (serialize : Serializer8) (i : I) (pc : PC50) (pv : State)
    (outside : Bytes → State) (Q1 Q2 k : Nat)
    (d0 d : Draw Secrets Bytes State Seed)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request W.Wire Bytes State Ctx) (c c' : Ctx)
    (r : ManySpend.Request) (deliver : Bool)
    (next : Option (Reply W.Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request W.Wire Bytes State Ctx)
    (st ss : ManySpend.WalletStore) (j o : Nat)
    (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := W.Wire) (Q := Bytes) (A := State) (Ctx := Ctx) → Bool)
    (front : CutObserver.Receipt (Public := AspisRR.Public) (Witness := ManySpend.Witness F)
      (Request := ManySpend.Request) (Publication := W.Wire) (Q := Bytes) (A := State) (Ctx := Ctx)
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
        (CutObserver.after RP env d0 (fun r => reply W P a serialize r.publicInput) test obs front) ≤ Q2) :
    let ob := CutObserver.observerRA RP env (addressUnion a) outside Q1 Q2 k d0 C c
      (fun r => reply W P a serialize r.publicInput) test
    publicKernel (P i) (encode P a) (pubView (a i).s (a i).store) pc pv
      (fun obs => G4 (rawDet a i) ob ((fun q => d.oracle q.val), obs) = true) =
    (adapterLaw W P i variant available serialize (a i).s.publicInput ss pc pv).mass (fun z =>
        CutObserver.jointAfter RP env d test front
          (fun q => q = (a i).s.publicInput.pubBytes) d.oracle z.1 = true) := by
  dsimp only
  let observe := fun z : Reply W.Wire × Patch Bytes State =>
    CutObserver.jointAfter RP env d test front (fun q => q = (a i).s.publicInput.pubBytes) d.oracle z = true
  rw [← kernel_adapter_store_mass W P a variant available serialize i st ss pc pv view hav same observe]
  unfold publicKernel
  rw [← callDraw_law, ← callDraw_law]
  apply congrArg (tapeExpect _ _)
  funext tape
  have core := CutObserver.g4_jointRA RP env (addressUnion a) outside Q1 Q2 k d0 d C c
    (fun r => reply W P a serialize r.publicInput) test (draw P a i pc pv (encode P a) tape)
    (a i).s.publicInput.pubBytes front c' r deliver next st ss j o hfront reached ra hsc hcc hown hfam
    agree (cover tape) beforeWithin (afterWithin tape)
  change indicator (_ = true) = indicator (observe _)
  change indicator (_ = true) = indicator (_ = true)
  apply congrArg (fun b => indicator (b = true))
  simp only [publicEq, draw] at core
  convert core using 1 <;> rfl

end ManySpend.WireMulti.FullPub
end
