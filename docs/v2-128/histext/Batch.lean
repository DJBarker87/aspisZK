import joint.Limits
import model.Bridge.Batch

noncomputable section
namespace V2Model.B3.Hist
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2.Security
open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.GeomDec
open V2.Cost V2.Cost.CostM V2.Cost2 V2.Cost3 V2.Refine.Fwd8
open V2.Campaign.Pin3
local notation "D" => v2Geometry
local notation "L" => v2ScaledLayout
local notation "E" => v2EquivF_comp

/-- Only the first 31 rows and the copy predicate are read by extraction. -/
def equations (s : Payment.Statement) (other : IOP.Air F G) : IOP.Air F G :=
  { other with
    rows := fun z t i j => if h : j.val < 31 then
      Payment.lanesB3 s (Payment.base t) (Payment.perm.symm i) ⟨j.val,h⟩
      else other.rows z t i j
    link := Payment.differenceB3 s }

attribute [local irreducible] Payment.lanesB3 Payment.perm

theorem layout (s : Payment.Statement) (other : IOP.Air F G) :
    RowLayout D (equations s other) Payment.perm (Payment.baseB3 s D) := by
  constructor
  · intro z t a h i j
    have eq : Payment.base t = liftTrace D a := funext fun k => funext (h k)
    simp only [Payment.baseB3,Payment.order,equations,Fin.val_castLE,dite_eq_left j.isLt,eq,
      Equiv.symm_apply_apply]
  · intro a
    simp only [Payment.baseB3,Payment.order,equations]

/-- Input to the off-chain solver after the random-oracle reduction.
The same byte log and lift apply at every fresh index. -/
def decoded {u : User} {q : ℕ} {z : Exchange.Trace} {l : Log Exchange.Bytes (Raw (v2 E))}
    (v : Lift E u q z l) (a : Offer) :=
  ∃ (positions : List (Fin q)) (rec : Recorded z E positions)
    (ok : ∀ i, (Online.readCoins E D v2Packing_comp z rec i).isSome)
    (leaves : Leaves Exchange.Bytes),
    parseProof z (Run.script rec) a.proof a.claims a.counters (publicBytes a.pay a.env) ≠ none ∧
    let att := Online.attempt E D v2Packing_comp z rec ok leaves
    let sub := Strict.submission D (scaledClaim D L z att) v a.pay.toStatement
    RO.Paths D Record.excluded att.w v2ScaledLayout.pathsLayout sub.roots att.leaves l ∧
    ∃ other vv, Solution D (equations a.pay.toStatement other) Record.excluded
      (scaledCompleted D L sub) att.w vv

-- Specialise the two local byte-decoder lemmas of model/Bridge/Batch.lean.
private theorem matchesInput_scaled_byte
    (T : Messages M F G) (w : Coins v2Geometry Record.excluded)
    (lv : Leaves Exchange.Bytes) (dl : DecodedLeaves) (rc : ExtractedTranscript)
    (hb : ∀ c j, dl.baseWord c j = (v2ScaledLayout.c1 c.1 (lv.first c.1) c.2).1 j)
    (hm : ∀ c, (dl.maskWord c).toF = (v2ScaledLayout.c1 c.1 (lv.first c.1) c.2).2)
    (hh : ∀ c j, (dl.helperWord c j).toF = v2ScaledLayout.c2 c.1 (lv.second c.1) c.2 j)
    (hv : ∀ u, (dl.Vword u).toG = v2ScaledLayout.fold u.1 (lv.folded u.1) u.2)
    (hf : ∀ t, (rc.finalCoeff t).toG = T.final t)
    (hg : ∀ j, (rc.gCoeff j).toG = (w .affineBatch : Coeff G) j)
    (ha0 : rc.alpha0.toG = (w .fold₀ : G))
    (ha1 : rc.alpha1.toG = (w .fold₁ : G)) :
    MatchesInput v2Geometry (scaledFill v2ScaledLayout T lv) w
      ⟨dl.baseWord, dl.maskWord, dl.helperWord, dl.Vword,
       rc.finalCoeff, rc.gCoeff, rc.alpha0, rc.alpha1⟩ :=
  ⟨hb, hm, hh, hv, hf, hg, ha0, ha1⟩

private theorem readD1M_eq_dense_of
    (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (hG : RealizesGeometry2 v2Geometry tableA tableB)
    (idx : ByteTraceIndex) (p : Payment.Public) (env : Exchange.Strict.Run.Envelope)
    (x claims : Exchange.Bytes) (stops : Exchange.Strict.Sequential.Stops) (scan : Scan)
    (T : Messages M F G) (w : Coins v2Geometry Record.excluded)
    (rc : ExtractedTranscript)
    (hrc : (replayByteTranscriptM idx.fwd (Exchange.Strict.Run.publicBytes p env) x claims stops).val = some rc)
    (lv : Leaves Exchange.Bytes) (hlv : (recoverLeavesV2M idx.merkle rc.roots).val = lv)
    (dl : DecodedLeaves) (hdl : (decodeLeavesV3M tableA tableB lv).val = dl)
    (hI : MatchesInput v2Geometry T w
      ⟨dl.baseWord, dl.maskWord, dl.helperWord, dl.Vword,
       rc.finalCoeff, rc.gCoeff, rc.alpha0, rc.alpha1⟩) :
    (readD1M tableA tableB idx p env x claims stops scan).val =
      (V2.Dense.readSolved (V2.Dense.Metered.data v2Geometry T w Payment.perm
        (Payment.relation p.toStatement v2Geometry)) scan).1 := by
  unfold readD1M
  rw [bind_val, hrc]
  dsimp only
  rw [bind_val, bind_val, hlv, hdl]
  exact recoverD1M_eq_dense_run hG hI p.toStatement scan


set_option maxHeartbeats 800000 in
theorem solve {u : User} {q k : ℕ} {z : Exchange.Trace} {l : Log Exchange.Bytes (Raw (v2 E))}
    {faults : Fault Exchange.Bytes (Raw (v2 E))} (v : Lift E u q z l) (clean : Clean faults l)
    (b : Fin k → Offer) (i : Fin k) (ready : decoded v (b i)) :
    ∃ w, (Pin3.runBatch z b).val i = some w ∧ B3.Air D (b i).pay.toStatement w := by
  obtain ⟨_,rec,ok,leaves,parsed,paths,other,vv,hv⟩ := ready
  let att := Online.attempt E D v2Packing_comp z rec ok leaves
  let sub := Strict.submission D (scaledClaim D L z att) v (b i).pay.toStatement
  obtain ⟨d,hd⟩ := Option.ne_none_iff_exists'.mp parsed
  obtain ⟨rc,replay,roots,fin,coeff,a0,a1,hp1,hp2,hp3,hl1,hl2,hl3⟩ :=
    replayByteTranscriptM_matches_online z rec ok leaves (b i).pay (b i).env
      (b i).proof (b i).claims (b i).counters d hd v
  let lv := RO.complete v2ScaledLayout.pathsLayout sub.roots
  have lookup : (recoverLeavesV2M (indexByteTraceM z).val.merkle rc.roots).val = lv := by
    rw [roots]
    exact indexByteTraceM_recoverLeaves_eq_complete v clean (Run.script rec)
      hp1 hp2 hp3 hl1 hl2 hl3 sub.w sub.leaves paths
  obtain ⟨h1,h2,h3,h4⟩ := decodeLeavesV3M_eq_v2ScaledLayout lv
  let dl := (decodeLeavesV3M v2TableA v2TableB lv).val
  let T := scaledFill L sub.messages lv
  have matchInput := matchesInput_scaled_byte sub.messages sub.w lv dl rc h1 h2 h3 h4 fin coeff a0 a1
  let s := (b i).pay.toStatement
  have eq : (Pin3.runBatch z b).val i = (V2.Dense.readSolved
      (V2.Dense.Metered.data D T sub.w Payment.perm (Payment.relation s D)) v2Scan).1 := by
    rw [Pin3.runBatch,bind_val,tabM_val]
    exact readD1M_eq_dense_of v2TableA v2TableB v2Geometry_realizes
      (indexByteTraceM z).val (b i).pay (b i).env (b i).proof (b i).claims (b i).counters v2Scan
      T sub.w rc replay lv lookup dl rfl matchInput
  obtain ⟨w,found,valid,_⟩ := V2.Dense.extract_d1 (equations s other)
    (V2.Dense.Metered.agreement D T sub.w Payment.perm (Payment.relation s D))
    v2Codes (layout s other) v2Scan hv
  exact ⟨w,eq.trans found,(exactAir _ _ _).mpr valid⟩

variable {I V : Type} {h n r k : ℕ} (g : Redirect3.Game d1 I V h n r k)

/-- The transcript may contain simulator calls absent from the external log. -/
structure ReplayLog (I V : Type) (n r k : ℕ) where
  observe : Live.Plan I V n r k → Live.Tape n r → View I
  trace : Live.Plan I V n r k → Live.Tape n r → Exchange.Trace

variable (P : ReplayLog I V n r k)
def ready (x : Keys h) (t : Live.Tape n r) :=
  let b := plan g x
  let w := P.observe b t
  let z := P.trace b t
  ∃ (u : User) (l : Log Exchange.Bytes (Raw (v2 E))) (v : Lift E u z.length z l)
    (faults : Fault Exchange.Bytes (Raw (v2 E))), Clean faults l ∧
    ∀ i, g.accept w.1 (b.submit w i) → Live.fresh b.family w (b.submit w i) →
      decoded v (b.submit w i)

def batch (validate : ∀ tr a, g.accept tr a → Payment.validPublic a.pay) : Batch g D where
  observe := P.observe
  extract b t := (Pin3.runBatch (P.trace b t) (b.submit (P.observe b t))).val
  ok := ready g P
  validate _ _ _ _ acc := validate _ _ acc
  fresh x t ok := by
    obtain ⟨_,_,v,_,clean,all⟩ := ok
    intro b w i acc fr
    exact solve v clean (b.submit w) i (all i acc fr)

def work (q k : ℕ) := 5912*q + 99014419355*k

theorem cost (b : Live.Plan I V n r k) (t : Live.Tape n r) {Q : ℕ}
    (len : (P.trace b t).length ≤ Q + 1124*n) :
    (Pin3.runBatch (P.trace b t) (b.submit (P.observe b t))).cost.total ≤ work (Q+1124*n) k :=
  (Pin3.runCost _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ len) _)

theorem work96 : work (2^96+1124*2^20) (2^40) = 468396896893198269258311244185600 := by decide

#print axioms layout
#print axioms solve
#print axioms batch
#print axioms cost
#print axioms work96
end V2Model.B3.Hist
