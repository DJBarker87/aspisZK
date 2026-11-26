import AspisPrivacyCertificate63_64d
import AspisPrivacyCertificate63_64l
import AspisPrivacyCertificate63t6e

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sim62 guarded33 emit62

/-- The literal native observation determines its published-attempt nonce.
ADDED emitted_added names the output branch only. -/
theorem nativeEmit_nonce_observed64 {C D Pi : Type} (s : CallInputs21 C D)
    (publish0 : Publication → Pi) (H : Hash) (r : Trace62 × CallResult21)
    (k : Fin 8) (out : Pi × List (Bytes × State))
    (emitted_added : nativeEmitX62 s publish0 H r = .inr (some (k,out))) :
    replayNonce64 out.2 = some (s.data k.val).coins.1 := by
  cases branch : r.2.outcome with
  | published n p =>
    by_cases hn : n < CallLawPivot.K
    · simp only [nativeEmitX62,branch,dif_pos hn,Sum.inr.injEq,Option.some.injEq,Prod.mk.injEq] at emitted_added
      have index_eq := congrArg Prod.fst emitted_added
      have out_eq := congrArg Prod.snd emitted_added
      dsimp only at index_eq out_eq
      have ni : n = k.val := congrArg Fin.val index_eq
      rw [← out_eq, replayNonce_replay64, ni]
    · simp only [nativeEmitX62,branch,dif_neg hn] at emitted_added
      cases emitted_added
  | terminal tag => simp only [nativeEmitX62,branch] at emitted_added; cases emitted_added
  | exhausted => simp only [nativeEmitX62,branch] at emitted_added; cases emitted_added
  | invalidPublic => simp only [nativeEmitX62,branch] at emitted_added; cases emitted_added
  | invalidVariant => simp only [nativeEmitX62,branch] at emitted_added; cases emitted_added

/-- The actual simulator's published replay exposes exactly its coin-coordinate
nonce. The native-emission theorem supplies this also on collision tapes.
ADDED observed_added names the observed publishing branch. -/
theorem sim_nonce_observed64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (k : Fin 8) (out : Pi × List (Bytes × State))
    (observed_added : (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 =
      some (.inr (some (k,out)))) :
    replayNonce64 out.2 = some (u (.inr (k,.nonce))) := by
  obtain ⟨r, run_added, same⟩ := raw_position63 s0 store publish0 x u
  rw [same] at observed_added
  have emission := pos_emission_native64 (S57 s0 store) (enc57 s0 store)
    (sharedContext (S57 s0 store) x) s0 store publish0 (jointCoins62 u) 28427056
    (fun i => u (.inl i)) r run_added
  have emitted : nativeEmitX62 (withCoins50 s0 (jointCoins62 u)) publish0
      (hashOf38 (S57 s0 store) (enc57 s0 store) (sharedContext (S57 s0 store) x) r)
      (r.evs.map (fun e => (e.ra,e.val)),r.out) = .inr (some (k,out)) := by
    rw [← emission]
    exact Option.some.inj observed_added
  have nonce := nativeEmit_nonce_observed64 (withCoins50 s0 (jointCoins62 u)) publish0 _ _ k out emitted
  rw [withCoins_coins50] at nonce
  exact nonce

#print axioms nativeEmit_nonce_observed64
#print axioms sim_nonce_observed64
end PTOP.AspisPrivacyCertificate62
