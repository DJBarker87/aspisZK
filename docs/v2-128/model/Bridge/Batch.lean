import Transfer3
import Batch
import model.Bridge.Extract

/- The dense solver reads the same base columns in both profiles. Its
final PIN-2 check succeeds by projection from the stronger relation. -/
open Polynomial Finset
namespace V2.Dense
open Sound Sound.IOP Eliminate
variable {B E K : Type} [Field B] [Field E] [Field K]
  (D : Geometry B E K) (A : Air E K) (m : Finset E) [Nonempty (Outside m)]
  [Fintype E] [Fintype K] (T : Messages B E K) (w : Coins D m)
  (perm : Sound.IOP.Row ≃ Sound.IOP.Row) (R : Relation B E) (d : Data B K)
  [DecidableEq K]

attribute [local irreducible] Sound.IOP.support
set_option maxRecDepth 4096
variable {D m T w perm R d}
theorem extract_stronger {R' : Relation B E} (subrel : ∀ a, Valid R' a → Valid R a) (h : Agreement D m T w perm R d) (C : Codes D)
    (air : RowLayout D A perm R') (scan : Scan) {v} (s : Solution D A m T w v) :
    ∃ a, (run d scan).1 = some a ∧ Valid R' a ∧
      ∀ j i, D.b (a j i) = trace D v j (perm i) := by
  let l := (scan.order.filter d.good).take 256
  have eq : l.toFinset = saved D m T w scan := by
    ext i
    have g : d.good = fun i => decide (i ∈ support D m T w) := by
      funext i
      apply Bool.eq_iff_iff.mpr
      simp [h.good]
    simp only [l,g,saved,takeGood]
  obtain ⟨sub,size⟩ := select scan.order scan.distinct scan.all (support D m T w)
    ((by decide : 256 ≤ 25488).trans s.folds.size)
  change saved D m T w scan ⊆ _ at sub
  change (saved D m T w scan).card = _ at size
  rw [← eq] at sub size
  have len := (List.toFinset_card_of_nodup
    (show l.Nodup from (scan.distinct.filter _).take)).symm.trans size
  let idx := indices l len
  have reg := regular (S := l.toFinset) h C idx (fun i hi => (range l len i).mpr (List.mem_toFinset.mp hi)) size
  have mem : ∀ r, idx r ∈ support D m T w :=
    fun r => sub (List.mem_toFinset.mpr ((range l len _).mp ⟨r,rfl⟩))
  obtain ⟨N,hn,he⟩ := result _ reg _ (equations A h C s idx mem)
  obtain ⟨a,_,valid,ha⟩ := Sound.IOP.extract_solution D A m T w scan perm R' C air s
  have recovered : read d N = a := by
    funext j i
    simp only [read,h.move,he,Prod.mk.eta,← ha,h.down]
  refine ⟨a,?_,valid,ha⟩
  unfold run
  dsimp only
  rw [dite_eq_left len]
  dsimp only
  rw [hn,Option.bind_some,recovered,ite_eq_left ((h.check _).mpr (subrel _ valid))]

end V2.Dense

noncomputable section
namespace V2.Campaign.Pin3
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Cost V2.Cost.CostM V2.Cost2 V2.Cost3 V2.Refine.Fwd8
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

-- These two helper lemmas are private in Cost3.ByteExtractor at df723a1a58d.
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

private theorem extractFromByteIndexV3M_eq_dense_of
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
    (extractFromByteIndexV3M tableA tableB idx p env x claims stops scan).val =
      (Dense.run (Dense.Metered.data v2Geometry T w Payment.perm
        (Payment.relation p.toStatement v2Geometry)) scan).1 := by
  unfold extractFromByteIndexV3M
  rw [bind_val, hrc]
  dsimp only
  rw [bind_val, bind_val, hlv, hdl]
  exact extractCoreM2_eq_dense_run hG hI p.toStatement scan

def accepts (Q : ℕ) (z : Exchange.Trace) (a : Offer) :=
  acceptedAt v2EquivF_comp v2Geometry v2Packing_comp v2ScaledLayout
    a.pay a.env a.proof a.claims a.order a.counters Q z ∧
  V2Model.NonEmptySentinel a.pay.change ∧
  (a.pay.transfer = true → V2Model.NonEmptySentinel a.pay.recipient)

local notation "E" => v2EquivF_comp
local notation "D" => v2Geometry
local notation "L" => v2ScaledLayout
local notation "X" => Raw (v2 E)
local notation "S" => Game D Record.excluded

abbrev pack := inRounds E D v2Packing_comp
abbrev reader := scaledReadPrefix D L (grouped (v2 E) S pack) Exchange.Payload.decode
  (fromHeader E D v2Packing_comp L v2Codes)
abbrev markedBad := fault S (grouped (v2 E) S pack) (Exchange.book D v2Codes reader)
def covered (u : User) (Q : ℕ) (z : Exchange.Trace) :=
  ∃ l, Nonempty (Lift E u Q z l) ∧ Clean markedBad l

theorem missing_le (u : User) (Q : ℕ) :
    prob (event fun y => ¬ covered u Q (byteRun u Q [] y)) ≤ Q * (factor * readLimit) + J Q := by
  exact Exchange.reduction E u D pack (Exchange.book D v2Codes reader) v2_proximity Q

def recovered {j : ℕ} (Q : ℕ) (z : Exchange.Trace) (b : Fin j → Offer) :=
  (∀ i, accepts Q z (b i) ∧
    ∃ w, (runBatch z b).val i = some w ∧ V2Model.Pin3AirRelation (b i).pay.toStatement D w ∧
      SpendHolds (b i).pay w) ∧
  (runBatch z b).cost.total ≤ 5912 * Q + 99014419355 * j

set_option maxHeartbeats 800000 in
theorem recoverBatch {j Q : ℕ} {u : User} {z : Exchange.Trace}
    (clean : covered u Q z) (b : Fin j → Offer) (ha : ∀ i, accepts Q z (b i)) :
    recovered Q z b := by
  obtain ⟨g, ⟨v⟩, hg⟩ := clean
  have wholeBatch := ha
  have ha := fun i => (wholeBatch i).1
  simp only [acceptedAt, forall_and] at ha
  obtain ⟨valid, hall⟩ := ha
  choose l rec ok leaves ac using hall
  let a := fun i => Online.attempt E D v2Packing_comp z (rec i) (ok i) (leaves i)
  let sub := fun i => Strict.submission D (scaledClaim D L z (a i)) v (b i).pay.toStatement
  have solved : ∀ i, RO.Paths D Record.excluded (a i).w v2ScaledLayout.pathsLayout
      (sub i).roots (a i).leaves g ∧
      ∃ vv, Solution D (Payment.Pin3.completeAir (b i).pay.toStatement D) Record.excluded
        (scaledCompleted D L (sub i)) (a i).w vv := by
    intro i
    obtain ⟨parsed, scan, nodes, _, _, air⟩ := ac i
    exact (runExtract D (packing := v2Packing_comp) (scan := v2Scan) («L» := L)
      v2ScaledLayout_paths v2Codes (fun _ => rfl) v hg ((Payment.validated _ _).mp (valid i)).1
      (a i) _ _ _ _ parsed (Online.execution E D v2Packing_comp z (rec i) (ok i) (leaves i))
      scan nodes air).2
  refine ⟨fun i => ⟨wholeBatch i, ?_⟩, by rw [← lift_length v]; exact runCost z b⟩
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp (ac i).1
  obtain ⟨rc, replay, roots, fin, coeff, a0, a1, hp1, hp2, hp3, hl1, hl2, hl3⟩ :=
    replayByteTranscriptM_matches_online z (rec i) (ok i) (leaves i) (b i).pay (b i).env
      (b i).proof (b i).claims (b i).counters d hd v
  have lookup : (recoverLeavesV2M (indexByteTraceM z).val.merkle rc.roots).val =
      RO.complete v2ScaledLayout.pathsLayout (sub i).roots := by
    rw [roots]
    exact indexByteTraceM_recoverLeaves_eq_complete v hg (Run.script (rec i))
      hp1 hp2 hp3 hl1 hl2 hl3 (sub i).w (sub i).leaves (solved i).1
  let lv := RO.complete v2ScaledLayout.pathsLayout (sub i).roots
  obtain ⟨h1,h2,h3,h4⟩ := decodeLeavesV3M_eq_v2ScaledLayout lv
  have hI := matchesInput_scaled_byte (sub i).messages (sub i).w lv
    (decodeLeavesV3M v2TableA v2TableB lv).val rc h1 h2 h3 h4 fin coeff a0 a1
  have heq : (runBatch z b).val i = scaledRecover D L v2Scan (sub i) := by
    rw [runBatch, bind_val, tabM_val]
    exact extractFromByteIndexV3M_eq_dense_of v2TableA v2TableB v2Geometry_realizes
      (indexByteTraceM z).val (b i).pay (b i).env (b i).proof (b i).claims (b i).counters v2Scan
      (scaledFill L (sub i).messages lv) (sub i).w rc replay lv lookup
      (decodeLeavesV3M v2TableA v2TableB lv).val rfl hI
  obtain ⟨vv, hv⟩ := (solved i).2
  obtain ⟨w, eq, hw, _⟩ := Dense.extract_stronger (Payment.Pin3.completeAir (b i).pay.toStatement D)
    (fun _ => Payment.Pin3.prior)
    (Dense.Metered.agreement D _ (a i).w Payment.perm (Payment.relation (b i).pay.toStatement D))
    v2Codes (Payment.Pin3.layout (b i).pay.toStatement D (Payment.Pin3.completeAir (b i).pay.toStatement D)) v2Scan hv
  exact ⟨w, heq.trans eq, Payment.Pin3.extractTrace hw,
    Payment.spend D w (b i).pay (valid i) (Payment.Pin3.prior hw)⟩

#print axioms recoverBatch
#print axioms missing_le
end V2.Campaign.Pin3
