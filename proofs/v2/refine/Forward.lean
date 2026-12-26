import OrderedReader
import LineEndpoint

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
set_option maxRecDepth 4096

open V2.Sound.IOP
variable {D : Geometry M F G} {layout : Layout M F G Bytes}
    {pay : Payment.Public} {att : Attempt D Q}
    {H : Bytes → Block} {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
local notation "m" => Record.excluded

structure Arithmetic (D : Geometry M F G) (layout : Layout M F G Bytes)
    (pay : Payment.Public) (H : Bytes → Block) (b : Slice U8) (s : SolanaDigest)
    (ks : List Bytes) (r : Values) (a : Packet D) : Prop where
  payment : IOP.Sequential.running (fun j : Fin 10 => sem (a.body .masked j.val))
    (a.w .masked) (messages D layout a).total 10 =
    terminal D (Payment.completeAir pay.toStatement D) m a.w (messages D layout a).answers
  outside : let pts := points D m a.w
            pts.1 ≠ pts.2.1 ∧ pts.1 ≠ pts.2.2 ∧ pts.2.1 ≠ pts.2.2
  fold : FoldInputs D a r
  line : LineInputs D layout a b r
  final : ∀ pre mid, ks = pre ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H →
    FinalEvidence H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid →
    ∀ v, LastRun H r s mid v → FinalInputs D layout pay a v

def RefinementSteps (D : Geometry M F G) (layout : Layout M F G Bytes)
    (packing : Packing (v2 basisF) (Game D m)) (pay : Payment.Public) (env : Envelope)
    (H : Bytes → Block) (pub : PairForestTerminalStatement24) (o : Option CanonicalPublicSlices)
    (b : Slice U8) (s : SolanaDigest) :=
  VerifierReservations → ∀ ks r, ks = Requests pub o b s H → Source H pub o b s ks r →
  ∀ l log stops z, Reader H ks (bytes b.val) (publicBytes pay env) r l log stops z →
  ∀ success : ∀ i, (Online.readCoins basisF D packing (Refine.history H ks) log i).isSome,
    WireRoots b r ∧ hints (bytes b.val) r.lines ∧
    ∃ leaves, LeavesAt (bytes b.val) r.lines leaves ∧
      Arithmetic D layout pay H b s ks r (packet D (Refine.history H ks)
        (Online.attempt basisF D packing (Refine.history H ks) log success leaves))

theorem emitted_accepts (h : SHA H) (layout : Layout M F G Bytes)
    (packing : Packing (v2 basisF) (Game D m)) (query : QueryPacking D packing)
    (pay : Payment.Public) (env : Envelope)
    (inputs : PublicMatch pub o (publicBytes pay env))
    (alloc : ∀ n : Usize, n.val ∈ [120,64,60] → Reservation n)
    (trace : TraceConditions (Refine.history H (Requests pub o b s H))
      (Requests pub o b s H).reverse.length)
    (steps : RefinementSteps D layout packing pay env H pub o b s)
    (ok : verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ())) :
    ∃ ps r, let ks := ps.map keyBytes
      let t := Refine.history H ks
      Executes (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
        pub o b s) ps (.ok (.Ok ())) ∧
      ks = Requests pub o b s H ∧ Source H pub o b s ks r ∧
      ∃ l log stops z, Reader H ks (bytes b.val) (publicBytes pay env) r l log stops z ∧
      ∃ (success : ∀ i, (Online.readCoins basisF D packing t log i).isSome) (leaves : Leaves Bytes),
        let a := Online.attempt basisF D packing t log success leaves
        Read basisF D (inRounds basisF D packing) t (Sequential.claim D layout t a) ∧
        ordered t (script log) ∧
        Online.accepted basisF D packing layout t log success leaves pay env
          (bytes b.val) r.claims stops := by
  obtain ⟨ps,v,ev,eq,src,l,log,stops,z,reader,success⟩ := emitted_reads h packing inputs trace ok
  rw [← eq] at trace
  obtain ⟨roots,geo,leaves,consistent,arith⟩ := steps (exact_reservations.mpr alloc)
    _ _ eq src l log stops z reader success
  let t := Refine.history H (ps.map keyBytes)
  let a := Online.attempt basisF D packing t log success leaves
  have parse := reader.parsed
  obtain ⟨read,ord⟩ := Online.checked basisF D packing layout t log success leaves _ _ _ _ _ parse
  have nodes := source_nodes h src roots geo (ordered_history trace) trace.unique parse reader.scan
    packing query success leaves consistent
  obtain ⟨pre,mid,order,_,final,_⟩ := src.phases
  have prod := product_endpoint (att := a) src parse final (arith.final pre mid order final)
  obtain ⟨line,second⟩ := line_endpoint src arith.line
  exact ⟨ps,v,ev,eq,src,l,log,stops,z,reader,success,leaves,read,ord,
    accept_online D layout pay four_ne packing log success leaves env _ _ _ _ parse nodes
      ⟨arith.payment,arith.outside,line,prod⟩
      (second_claim (att := a) src parse arith.fold layout) second⟩

#print axioms emitted_accepts
end
end V2.Refine.OnlineProof
