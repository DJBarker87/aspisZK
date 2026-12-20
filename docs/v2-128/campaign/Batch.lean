import Transfer
import Cost3.ByteExtractor

noncomputable section
namespace V2.Campaign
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

structure Offer where
  pay : Payment.Public
  env : Envelope
  proof : Bytes
  claims : Bytes
  order : Fin 21 → Line₁
  counters : Stops

def accepts (Q : ℕ) (z : Exchange.Trace) (a : Offer) :=
  acceptedAt v2EquivF_comp v2Geometry v2Packing_comp v2ScaledLayout
    a.pay a.env a.proof a.claims a.order a.counters Q z

theorem accepts_dec (Q : ℕ) (z : Exchange.Trace) (a : Offer) :
    accepts Q z a = acceptedAt v2EquivFDec v2Geometry v2PackingDec v2ScaledLayout
      a.pay a.env a.proof a.claims a.order a.counters Q z := by
  let K := fun e : Fin orderF ≃ F => Packing (v2 e) (Game v2Geometry Record.excluded)
  have he : v2EquivF_comp = v2EquivFDec := Equiv.ext Referee.v2EquivF_comp_eq_v2EquivFDec
  have hp : HEq v2Packing_comp v2PackingDec := by
    have aux : ∀ (e f : Fin orderF ≃ F) (p : K e) (q : K f), e = f →
        (∀ i, HEq (p i) (q i)) → HEq p q := by
      rintro e _ p q rfl h
      exact heq_of_eq (funext fun i => eq_of_heq (h i))
    refine aux _ _ _ _ he ?_
    intro i
    have hh := Referee.v2Packing_comp_eq_v2PackingDec i
    cases i <;> apply heq_of_eq <;> apply Equiv.ext <;> exact congrFun hh
  have eq : (⟨v2EquivF_comp, v2Packing_comp⟩ : Sigma K) = ⟨v2EquivFDec, v2PackingDec⟩ :=
    Sigma.ext he hp
  exact congrArg (fun ef : Sigma K => acceptedAt ef.1 v2Geometry ef.2 v2ScaledLayout
    a.pay a.env a.proof a.claims a.order a.counters Q z) eq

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

/-- Reuse the same byte index for every submitted payment. -/
def runBatch {j : ℕ} (z : Exchange.Trace) (b : Fin j → Offer) :
    CostM (Fin j → Option (Witness M)) := do
  let idx ← indexByteTraceM z
  tabM fun i => extractFromByteIndexV3M v2TableA v2TableB idx (b i).pay (b i).env
    (b i).proof (b i).claims (b i).counters v2Scan

theorem runCost {j : ℕ} (z : Exchange.Trace) (b : Fin j → Offer) :
    (runBatch z b).cost.total ≤ 5912 * z.length + 99014419355 * j := by
  have h : (runBatch z b).cost ≤ z.length • byteTraceEntryCost + j • perAcceptanceCostByte := by
    rw [runBatch, bind_cost, tabM_cost]
    exact OpCost.add_le_add (indexByteTraceM_cost_le z)
      (sumFin_le_const fun i => extractFromByteIndexV3M_cost_le v2TableA v2TableB _
        (b i).pay (b i).env (b i).proof (b i).claims (b i).counters v2Scan)
  have ht := OpCost.total_le_of_le h
  rw [OpCost.total_add, OpCost.total_smul, OpCost.total_smul, byteTraceEntryCost_exact.2.2,
    perAcceptanceCostByte_exact.2.2, Nat.mul_comm z.length, Nat.mul_comm j] at ht
  exact ht

def recovered {j : ℕ} (Q : ℕ) (z : Exchange.Trace) (b : Fin j → Offer) :=
  (∀ i, accepts Q z (b i) ∧
    ∃ w, (runBatch z b).val i = some w ∧ Valid (Payment.relation (b i).pay.toStatement D) w ∧
      SpendHolds (b i).pay w) ∧
  (runBatch z b).cost.total ≤ 5912 * Q + 99014419355 * j

set_option maxHeartbeats 800000 in
theorem recoverBatch {j Q : ℕ} {u : User} {z : Exchange.Trace}
    (clean : covered u Q z) (b : Fin j → Offer) (ha : ∀ i, accepts Q z (b i)) :
    recovered Q z b := by
  obtain ⟨g, ⟨v⟩, hg⟩ := clean
  have wholeBatch := ha
  simp only [accepts, acceptedAt, forall_and] at ha
  obtain ⟨valid, hall⟩ := ha
  choose l rec ok leaves ac using hall
  let a := fun i => Online.attempt E D v2Packing_comp z (rec i) (ok i) (leaves i)
  let sub := fun i => Strict.submission D (scaledClaim D L z (a i)) v (b i).pay.toStatement
  have solved : ∀ i, RO.Paths D Record.excluded (a i).w v2ScaledLayout.pathsLayout
      (sub i).roots (a i).leaves g ∧
      ∃ vv, Solution D (Payment.completeAir (b i).pay.toStatement D) Record.excluded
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
  obtain ⟨w, eq, hw, _⟩ := Dense.extract_solution (Payment.completeAir (b i).pay.toStatement D)
    (Dense.Metered.agreement D _ (a i).w Payment.perm (Payment.relation (b i).pay.toStatement D))
    v2Codes (Payment.layout (b i).pay.toStatement D (Payment.completeAir (b i).pay.toStatement D)) v2Scan hv
  exact ⟨w, heq.trans eq, hw, Payment.spend D w (b i).pay (valid i) hw⟩

#print axioms runCost
#print axioms accepts_dec
#print axioms recoverBatch
#print axioms missing_le
end V2.Campaign
