import FinalSplit
import SixLog
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange.Strict.Sequential

set_option maxRecDepth 4096

def FinalEvidence (H : Bytes → Block) (p : PreparedF5W24) (msg : Slice U8) (claim rhs : Decic)
    (geo : QueryGeometryF5) (cert : Slice U8) (s : SolanaDigest) (w : Weights) (ks : List Bytes) :=
  ∃ data coin current qs f a q,
    let st : State := {state := p.state, hash := s}
    let key := absorbKey st ROW_CLAIMS (Array.to_slice data)
    let d := H key
    let t := {st with state := H (suffix d 2)}
    let start := absG claim + absG rhs * algebraMap F G (absF coin)
    let m := readFinal H (bytes cert.val) 6 0 t start
    claims_bytes_g claim rhs = Result.ok data ∧
    absF coin = ordinaryCoin H d ∧ CanonF coin ∧
    ks = key :: suffix d 1 :: suffix d 2 :: m.calls ∧ ks.length = 21 ∧
    (∀ j < 6, WellFormed (slice (bytes cert.val) (80*j) 80)) ∧
    qs.val.map absF = m.coins ∧
    ProductCheck p msg geo w qs coin current f a q ∧
    absG current = runningG (bytes cert.val) (atCoin qs) start 6 ∧
    (CanonG f → CanonG a → CanonF q →
      runningG (bytes cert.val) (atCoin qs) start 6 =
        absG f * (absG a + algebraMap F G (absF q * absF coin)))

theorem final_evidence (H : Bytes → Block) (h : SHA H)
    (p : PreparedF5W24) (msg : Slice U8) (claim rhs : Decic)
    (geo : QueryGeometryF5) (cert : Slice U8) (s : SolanaDigest) (w : Weights) (ks : List Bytes)
    (run : Returns H (Observed.final_sumcheck_checks_f5 p msg claim rhs geo cert s w) (.Ok ()) ks)
    (cc : CanonG claim) (cr : CanonG rhs) (len : cert.val.length = 480) :
    FinalEvidence H p msg claim rhs geo cert s w ks := by
  obtain ⟨data,coin,t,d,b,current,qs,last,f,a,q,ed,draw,em,eb,rounds,eq,test⟩ :=
    final_split H h p msg claim rhs geo cert s w ks run
  let st : State := {state := p.state, hash := s}
  obtain ⟨l,⟨el,log⟩,cl,vl⟩ := scalar_log H h st ROW_CLAIMS (Array.to_slice data) (by simp)
  rw [draw,Result.ok.injEq,Prod.mk.injEq] at el
  obtain ⟨rfl,rfl⟩ := el
  obtain ⟨x,ex,cx,vx⟩ := scale_g _ _ cr cl
  rw [em,Result.ok.injEq] at ex
  subst x
  obtain ⟨y,ey,cy,vy⟩ := g_add _ _ cc cx
  rw [eb,Result.ok.injEq] at ey
  subst y
  rw [vx] at vy
  rw [log,certificate_log H h cert len _ b cy] at eq
  rw [Observed.back_final_rounds_g] at rounds
  obtain ⟨_,value⟩ := emitted_running H h option_laws cert len _ b current cy qs last rounds
  obtain ⟨out,e,post⟩ := final_rounds H h option_laws cert len _ b cy
  rw [rounds,Result.ok.injEq,Prod.mk.injEq] at e
  rw [← e.1] at post
  obtain ⟨_,res,coins,_,count⟩ := post
  have good := (final_count H (bytes cert.val) 6 0 _ (absG b)).2.2.mp (by rw [res]; rfl)
  rw [vy] at eq coins count value
  refine ⟨data,_,current,qs,f,a,q,ed,vl,cl,eq,?_,?_,coins,test,value,?_⟩
  · rw [eq,List.length_append,count]; rfl
  · simpa only [Nat.zero_add] using good
  · intro cf ca cq
    rw [← value]
    exact last_comparison test cf ca cq cl

#print axioms final_evidence
end
end V2.Refine
