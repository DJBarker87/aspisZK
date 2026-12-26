import PacketBytes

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

structure LastValues where
  qs : DrawArray
  coin : Quintic
  current : Decic
  f : Decic
  a : Decic
  q : Quintic

def LastRun (H : Bytes → Block) (r : Values) (s : SolanaDigest) (mid : List Bytes)
    (v : LastValues) :=
  ∃ data, let st : State := {state := r.p.state, hash := s}
    let key := absorbKey st ROW_CLAIMS (Array.to_slice data)
    let d := H key
    let state := {st with state := H (suffix d 2)}
    let start := absG r.claim + absG r.rhs * algebraMap F G (absF v.coin)
    let run := readFinal H (bytes r.cert.val) 6 0 state start
    claims_bytes_g r.claim r.rhs = Result.ok data ∧
    absF v.coin = ordinaryCoin H d ∧ CanonF v.coin ∧
    mid = key :: suffix d 1 :: suffix d 2 :: run.calls ∧
    v.qs.val.map absF = run.coins ∧
    ProductCheck r.p r.msg r.geo r.w v.qs v.coin v.current v.f v.a v.q ∧
    absG v.current = runningG (bytes r.cert.val) (atCoin v.qs) start 6

structure FinalInputs (D : Geometry M F G) (layout : Layout M F G Bytes)
    (pay : Payment.Public) (a : Packet D) (v : LastValues) : Prop where
  canonical : CanonG v.f ∧ CanonG v.a ∧ CanonF v.q
  batch : D.e (a.w .finalBatch) = algebraMap F G (absF v.coin)
  rounds : lastPoint D m a.w = fun j => algebraMap F G (atCoin v.qs j)
  message : (Payment.Pin3.completeAir pay.toStatement D).finalEval (messages D layout a).final (lastPoint D m a.w) = absG v.f
  weight : (Payment.Pin3.completeAir pay.toStatement D).finalEval (lastWeight D (Payment.Pin3.completeAir pay.toStatement D) m a.w) (lastPoint D m a.w) =
    absG v.a + algebraMap F G (absF v.q * absF v.coin)

theorem product_endpoint {stops : Stops} {data : Bytes} {z : Digest} {mid : List Bytes}
    (src : Source H pub o b s ks r)
    (ok : parseProof t att.script (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data = some z)
    (final : FinalEvidence H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid)
    (evals : ∀ v, LastRun H r s mid v → FinalInputs D layout pay (packet D t att) v) :
    let a := packet D t att
    IOP.Sequential.running (fun j : Fin 6 => quad (a.body .finalRounds j.val))
      (lastPoint D m a.w) (startLast D a) 6 =
      (Payment.Pin3.completeAir pay.toStatement D).finalEval (messages D layout a).final (lastPoint D m a.w) *
      (Payment.Pin3.completeAir pay.toStatement D).finalEval (lastWeight D (Payment.Pin3.completeAir pay.toStatement D) m a.w) (lastPoint D m a.w) := by
  intro a
  obtain ⟨buf,coin,current,qs,f,u,q,enc,draw,cc,log,_,_,arr,test,eq,_⟩ := final
  have ev := evals ⟨qs,coin,current,f,u,q⟩ ⟨buf,enc,draw,cc,log,arr,test,eq⟩
  have prod := last_comparison test ev.canonical.1 ev.canonical.2.1 ev.canonical.2.2 cc
  have len := src.wire.1.1
  rw [bytes_length] at len
  have ce : bytes r.cert.val = slice (bytes b.val) 64472 480 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ec,_⟩ := src.rel
    obtain ⟨d,ed,vd⟩ := leaf_slice b 64472#usize 64952#usize (by decide) (by simp [len])
    unfold sectionAt at ec
    rw [ec,Result.ok.injEq] at ed
    subst d
    exact vd
  have polys : (fun j : Fin 6 => quad (a.body .finalRounds j.val)) =
      finalPolys (bytes r.cert.val) := by
    funext i
    rw [finalPolys,ce]
    have hcert : certPart (Pin3Wire.swapMagic (bytes b.val)) i.val = certPart (bytes b.val) i.val := by
      unfold certPart
      rw [Pin3Wire.swapMagic_slice_ge7 _ _ _ (by decide)]
    exact congrArg quad ((final_body ok i).trans hcert)
  have start : startLast D a = absG r.claim + absG r.rhs * algebraMap F G (absF coin) := by
    have same : a.body .finalBatch 0 = r.claims := claimBytes _ _ _ _ _ _ _ ok
    rw [startLast,same,src.claims₀,src.claims₁,ev.batch,mul_comm (absG r.rhs)]
  rw [ev.message,ev.weight,polys,start,ev.rounds]
  exact eq.symm.trans prod

#print axioms product_endpoint
end
end V2.Refine.OnlineProof
