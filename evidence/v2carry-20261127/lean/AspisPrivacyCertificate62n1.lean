import AspisPrivacyCertificate62m0
import AspisPrivacyCertificate62n0

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeFactor38P PTOP.ComposeMemo29P PTOP.ComposeWidths35P
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate56bP
open PVSim PVSim.Causal PVSim.Prelude
open PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- The extended call performs only the original guarded call's asks. -/
def extendedCode62 {C D Pi : Type} (s : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : Code33 (Observation31 (Pi × List (Bytes × State))) :=
  outputProgram62 (guarded33 s store) (emit62 s publish0)

def gameTree62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (c : PC50) :=
  observationTree29 (enc57 s0 store) id (.inr none) 28423216
    (erase33 (extendedCode62 (withCoins50 s0 c) store publish0))

def detGame62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (o : Observation31 (Pi × List (Bytes × State))) (a : ↥(AD57 s0 store)) : Option State :=
  det62 (fun b => b = s0.publicInput.pubBytes) o a.val

def markGame62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (o : Observation31 (Pi × List (Bytes × State))) (a : ↥(AD57 s0 store)) : Prop :=
  ∃ b, detGame62 s0 store o a = some b

/-- The extended game has exactly the original position run's cache and
selects its public output from that run's internal trace. -/
theorem fresh_extended62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (c : PC50) (sigma : ↥(S57 s0 store) → State)
    (u : Fin 28423216 → State) :
    ∃ r, posRun38 (S57 s0 store) (enc57 s0 store) sigma 28423216
      (guarded33 (withCoins50 s0 c) store) (fun _ => none) u = some r ∧
      (fresh (S57 s0 store) (gameTree62 s0 store publish0 c) (fun _ => none) u sigma).cache = r.cache ∧
      (fresh (S57 s0 store) (gameTree62 s0 store publish0 c) (fun _ => none) u sigma).output =
        emit62 (withCoins50 s0 c) publish0 (r.evs.map (fun e => (e.ra,e.val)),r.out) := by
  obtain ⟨r,hr⟩ := pos_guarded_total62 (S57 s0 store) (enc57 s0 store) sigma (withCoins50 s0 c) store u
  have extended := pos_outputProgram62 (S57 s0 store) (enc57 s0 store) sigma 28423216 _ _ u r
    (emit62 (withCoins50 s0 c) publish0) hr
  have result := tape_run38 (S57 s0 store) (enc57 s0 store) sigma id (.inr none) 28423216
    (extendedCode62 (withCoins50 s0 c) store publish0) (fun _ => none) u _ extended
  refine ⟨r,hr,?_⟩
  simpa only [gameTree62,toTree_fresh29,id_eq] using result

attribute [-instance] Subtype.instDecidableEq

/-- B1 forward coverage for the concrete extended-output game. The lane
hypothesis is discharged; the result even holds at arbitrary tapes. -/
theorem b1_extended62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (c : PC50)
    (cf : (↥(S57 s0 store) → State) → (Fin 28423216 → State) → Prop) :
    ∀ (sigma : ↥(S57 s0 store) → State) (u : Fin 28423216 → State), cf sigma u →
    ∀ (a : ↥(AD57 s0 store)) (b : State),
    detGame62 s0 store (fresh (S57 s0 store) (gameTree62 s0 store publish0 c) (fun _ => none) u sigma).output a = some b →
    markGame62 s0 store (fresh (S57 s0 store) (gameTree62 s0 store publish0 c) (fun _ => none) u sigma).output a ∧
      (fresh (S57 s0 store) (gameTree62 s0 store publish0 c) (fun _ => none) u sigma).cache a = some b := by
  intro sigma u _ a b hd
  refine ⟨⟨b,hd⟩,?_⟩
  obtain ⟨r,hr,hcache,hout⟩ := fresh_extended62 s0 store publish0 c sigma u
  rw [hcache]
  rw [hout] at hd
  change det62 (fun b => b = s0.publicInput.pubBytes)
    (emit62 (withCoins50 s0 c) publish0 (r.evs.map (fun e => (e.ra,e.val)),r.out)) a.val = some b at hd
  have cached : ∀ e ∈ r.evs.map (fun e => (e.ra,e.val)), r.cache (enc57 s0 store e.1.2) = some e.2 := by
    intro e he
    obtain ⟨ev,hev,rfl⟩ := List.mem_map.mp he
    exact pos_cache_events62 (S57 s0 store) (enc57 s0 store) sigma 28423216 (guarded33 (withCoins50 s0 c) store) u r hr ev hev
  have contained := @emit_reads_sub62 C D Pi (withCoins50 s0 c) publish0
    (r.evs.map (fun e => (e.ra,e.val)),r.out)
  have encode : ∀ a : ↥(AD57 s0 store), enc57 s0 store a.val = a := by
    intro a
    apply Subtype.ext
    convert enc57_val s0 store a.val a.property
  change detOfLog39 (fun b => b = s0.publicInput.pubBytes)
    (outputReads62 (emit62 (withCoins50 s0 c) publish0 (r.evs.map (fun e => (e.ra,e.val)),r.out))) a.val = some b at hd
  have decodedPair := (detOfLog_some39 hd).2
  have member := contained (a.val,b) decodedPair
  obtain ⟨ev,hev,heq⟩ := List.mem_map.mp member
  have ha : ev.1.2 = a.val := congrArg Prod.fst heq
  have hv : ev.2 = b := congrArg Prod.snd heq
  have hc := cached ev hev
  rw [ha,hv,encode] at hc
  exact hc

/-- The concrete B1cf56 instance; no lane hypothesis is retained. -/
theorem b1cf_extended62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (c : PC50)
    (cf : (↥(S57 s0 store) → State) → (Fin 28423216 → State) → Prop) :
    B1cf56 (S57 s0 store) (gameTree62 s0 store publish0 c) (markGame62 s0 store) (detGame62 s0 store) cf :=
  b1_extended62 s0 store publish0 c cf

#print axioms fresh_extended62
#print axioms b1_extended62
#print axioms b1cf_extended62
end PTOP.AspisPrivacyCertificate62
