import rev.RevFinal
import rev.RevMerkle
import Stages
import Operational

namespace V2.Refine.Rev
open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom
open V2.Refine V2.Refine.OnlineProof
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

local notation "bF" => V2.Refine.OnlineProof.basisF
local notation "pack₀" => V2.Refine.OnlineProof.v2Packing v2Geometry

/-- In addition to scan-ordered batching, require scan-ordered wire slots and
the exact retry and query loop stopping counts. -/
def WireAcceptance {Q : ℕ} {t : Exchange.Trace} {l : List (Fin Q)}
    (log : Run.Recorded t bF l)
    (success : ∀ i, (Online.readCoins bF v2Geometry pack₀ t log i).isSome)
    (leaves : Leaves Bytes) (pay : Payment.Public) (env : Envelope)
    (x claims : Bytes) (stops : Stops) : Prop :=
  let r := Online.attempt bF v2Geometry pack₀ t log success leaves
  let ord := OnlineV2.ordOf t log (r.w .queries)
  OnlineV2.accepted t log success leaves pay env x claims stops ∧
  StopsMinimal bF t (script log) stops ∧
  ∃ a c v, NodesOrd v2Geometry t r ord x a c v

variable {H : Bytes → Block} {pub : PairForestTerminalStatement24}
  {o : Option CanonicalPublicSlices} {pay : Payment.Public} {env : Envelope}
  {b : Slice U8} {s : SolanaDigest} {leaves : Leaves Bytes} {claims : Bytes} {stops : Stops}

/-- The verifier returns Ok for every consistent ordered trace satisfying the
wire model. The trace may include requests made by other users of the oracle. -/
theorem verifier_ok_of_wire {Q : ℕ} {t : Exchange.Trace} {l : List (Fin Q)}
    {log : Run.Recorded t bF l}
    {success : ∀ i, (Online.readCoins bF v2Geometry pack₀ t log i).isSome}
    (h : SHA H) (ht : TraceSound (pin3H H) t)
    (inputs : InputBytesMatch pub o (publicBytes pay env))
    (valid : StatementValid pub) (stmt : StatementMatch pub pay.toStatement)
    (alloc : VerifierAllocations)
    (drop : DropScratchRawOk) (chunks : SliceAsChunks)
    (slices : SliceContents) (widen : ArrayMapWiden) (factor : ArrayMapFactor)
    (ord : OrderedStates t Q) (unique : Uncontested bF t Q)
    (accept : WireAcceptance log success leaves pay env (Pin3Wire.swapMagic (bytes b.val)) claims stops) :
    verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ()) := by
  obtain ⟨⟨parsed,_,first,second,checks⟩,minimal,a,c,v,nodes⟩ := accept
  obtain ⟨z,ok⟩ := Option.ne_none_iff_exists'.mp parsed
  have wire := parseProof_implies_wireChecks ok
  have len := wire.1.1
  rw [bytes_length] at len
  obtain ⟨p,g,ep,prep⟩ := from_proof_with_slices_rev (D := v2Geometry) (layout := v2Layout)
    (success := success) (leaves := leaves) rfl H h ht inputs valid stmt alloc.semantic
    drop chunks ord unique ok minimal s checks.semantic checks.distinct
  obtain ⟨msg,claim,rhs,geo,cert,w,root,rel⟩ := relations_rev_v2 H ok prep nodes checks.check
  have fin := final_sumcheck_checks_f5_rev_v2 H h ht ord unique ok alloc.equality alloc.weights
    slices widen factor prep rel first second checks.final s
  have trees := merged_merkle_rev h ht (by omega) prep rel.root_bytes nodes s
  exact stages_suffice pub o b s
    ⟨wire,p,g,msg,claim,rhs,geo,cert,w,root,ep,rel.rel,fin,trees⟩

/-- Specialisation to the same ordered history as the forward theorem.
Requests are in call order. The model stores its history newest first. -/
theorem emitted_ok_v2
    (h : SHA H) (inputs : InputBytesMatch pub o (publicBytes pay env))
    (valid : StatementValid pub) (stmt : StatementMatch pub pay.toStatement)
    (alloc : VerifierAllocations)
    (drop : DropScratchRawOk) (chunks : SliceAsChunks)
    (slices : SliceContents) (widen : ArrayMapWiden) (factor : ArrayMapFactor)
    (trace : TraceConditions (Refine.history (pin3H H) (pin3Ks (Requests pub o b s H)))
      (pin3Ks (Requests pub o b s H)).reverse.length)
    {l : List (Fin (pin3Ks (Requests pub o b s H)).reverse.length)}
    {log : Run.Recorded (Refine.history (pin3H H) (pin3Ks (Requests pub o b s H))) bF l}
    {success : ∀ i, (Online.readCoins bF v2Geometry pack₀
      (Refine.history (pin3H H) (pin3Ks (Requests pub o b s H))) log i).isSome}
    (accept : WireAcceptance log success leaves pay env (Pin3Wire.swapMagic (bytes b.val)) claims stops) :
    verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ()) ∧
    ∃ ps, Executes (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
      pub o b s) ps (.ok (.Ok ())) ∧ ps.map keyBytes = Requests pub o b s H := by
  have ok := verifier_ok_of_wire (s := s) h (history_traceSound (pin3H H) _) inputs valid stmt alloc
    drop chunks slices widen factor (ordered_history trace) trace.unique accept
  exact ⟨ok,(verifier_execution H h pub o b s _ _).mpr ⟨ok,by simp,rfl⟩⟩

#print axioms verifier_ok_of_wire
#print axioms emitted_ok_v2
#print axioms v2_online_byteOracle_scanOrder
#print axioms v2_online_byteOracle_scanOrder_at_2_96
#print axioms v2_online_byteOracle_scanOrder_at_2_127
end
end V2.Refine.Rev
