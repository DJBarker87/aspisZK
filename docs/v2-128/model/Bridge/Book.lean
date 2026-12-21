import model.Bridge.Ordered
import Book

noncomputable section
namespace V2.Campaign.Pin3
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.GeomDec
open V2.Refine.Fwd8 V2.SimSound
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

theorem payment_normStmt (s : Payment.Statement) (r : ℕ) (z y x : Payment.State) (i : ℕ) :
    Payment.Pin3.payment (normStmt s) r z y x i = Payment.Pin3.payment s r z y x i := by
  unfold Payment.Pin3.payment
  rw [V2.SimSound.payment_normStmt]

attribute [local irreducible] Payment.poseidon Payment.Pin3.edge Payment.Pin3.pattern
  Payment.evaluatePoseidon24Quad Payment.cell Payment.pack Payment.Pin3.payment in
theorem lanes_normStmt (s : Payment.Statement) :
    Payment.Pin3.lanes (normStmt s) = Payment.Pin3.lanes s := by
  funext a i j
  unfold Payment.Pin3.lanes
  dsimp only
  by_cases h : j.val < 7
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]; congr 1; funext k; exact payment_normStmt s _ _ _ _ k

theorem enabled_normStmt (s : Payment.Statement) :
    Payment.Pin3.enabled (normStmt s) = Payment.Pin3.enabled s := rfl

attribute [local irreducible] Payment.Pin3.edge Payment.Pin3.pattern in
theorem links_normStmt (s : Payment.Statement) :
    Payment.Pin3.links (normStmt s) = Payment.Pin3.links s := by
  funext a
  unfold Payment.Pin3.links
  rfl

attribute [local irreducible] Payment.Pin3.edge Payment.Pin3.pattern in
theorem allZero_normStmt (s : Payment.Statement) :
    Payment.Pin3.allZero (normStmt s) = Payment.Pin3.allZero s := by
  rfl

attribute [local irreducible] Payment.Pin3.edge Payment.Pin3.pattern in
theorem slots_normStmt (s : Payment.Statement) :
    Payment.Pin3.slots (normStmt s) = Payment.Pin3.slots s := by
  funext a r side j z
  unfold Payment.Pin3.slots
  simp only [enabled_normStmt]
  rfl

attribute [local irreducible] Payment.Pin3.slots in
theorem copyLane_normStmt (s : Payment.Statement) :
    Payment.Pin3.copyLane (normStmt s) = Payment.Pin3.copyLane s := by
  funext a r z h
  unfold Payment.Pin3.copyLane
  rw [slots_normStmt]

attribute [local irreducible] Payment.Pin3.edge Payment.Pin3.pattern in
theorem atSlot_normStmt (s : Payment.Statement) :
    Payment.Pin3.atSlot (normStmt s) = Payment.Pin3.atSlot s := by
  funext x a side j z
  unfold Payment.Pin3.atSlot
  simp only [enabled_normStmt]
  rfl

attribute [local irreducible] Payment.Pin3.atSlot Payment.Pin3.activeAt in
theorem helperAt_normStmt (s : Payment.Statement) :
    Payment.Pin3.helperAt (normStmt s) = Payment.Pin3.helperAt s := by
  funext x a z h
  unfold Payment.Pin3.helperAt
  rw [atSlot_normStmt]

attribute [local irreducible] Payment.Pin3.lanes Payment.Pin3.copyLane Payment.Pin3.allZero Payment.perm in
theorem rows_normStmt (s : Payment.Statement) :
    Payment.Pin3.rows (normStmt s) = Payment.Pin3.rows s := by
  funext z t i j
  unfold Payment.Pin3.rows
  split_ifs with h1 h2 h3
  · exact congrFun (congrFun (congrFun (lanes_normStmt s) _) _) _
  · rfl
  · rw [copyLane_normStmt]
  · rw [copyLane_normStmt]

attribute [local irreducible] Payment.Pin3.helperAt Payment.evaluatePoseidon24Quad
  Payment.localSelector Payment.block Payment.selector Payment.pack Payment.Pin3.payment in
theorem atPoint_normStmt (s : Payment.Statement) :
    Payment.Pin3.atPoint (normStmt s) = Payment.Pin3.atPoint s := by
  funext z x a j
  unfold Payment.Pin3.atPoint
  dsimp only
  by_cases h1 : j.val < 7
  · rw [ite_eq_left h1, ite_eq_left h1]
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : j.val < 31
  · rw [ite_eq_left h2, ite_eq_left h2]
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    congr 1
    funext k
    exact payment_normStmt s r.val _ _ _ k
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : j.val = 31
  · rw [ite_eq_left h3, ite_eq_left h3, helperAt_normStmt]
  · rw [ite_eq_right h3, ite_eq_right h3, helperAt_normStmt]

attribute [local irreducible] Payment.Pin3.rows Payment.Pin3.atPoint Payment.Pin3.allZero in
theorem completeAir_normStmt (s : Payment.Statement) (D : Geometry M F G) :
    Payment.Pin3.completeAir (normStmt s) D = Payment.Pin3.completeAir s D := by
  unfold Payment.Pin3.completeAir
  congr 1
  · funext z theta y mu eta x a
    unfold Payment.Pin3.terminalAt
    rw [atPoint_normStmt]
  · exact rows_normStmt s
  · exact allZero_normStmt s
section Reader
variable {Q : ℕ} (u : User) (e : Fin orderF ≃ F) (D : Geometry M F G)
  (packing : Packing (v2 e) (Game D Record.excluded)) (layout : ScaledLayout M F G Bytes)
local notation "m" => Record.excluded
local notation "S" => Game D m
local notation "X" => Raw (v2 e)
local notation "sample" => grouped (v2 e) S (inRounds e D packing)

def fromHeader (C₀ : Codes D) : Auxiliary D X :=
  fun pre path key =>
    V2.Refine.Fwd8.Pin3.orderedScaledAux D e layout (statementAt pre path key) C₀ (inRounds e D packing) pre path key

local notation "adReader" => fun C₀ =>
  scaledReadPrefix D layout sample Payload.decode (fromHeader e D packing layout C₀)

theorem fromHeader_eq_fixed {t : Exchange.Trace} {l : Log Bytes X}
    {c : Claim D Q} (v : Lift e u Q t l) (C₀ : Codes D)
    {p : Payment.Public} {env : Envelope} {x claims : Bytes} {stops : Stops} {d : Digest}
    (hvalid : Payment.validPublic p)
    (hr : Read e D (inRounds e D packing) t c) (ho : ordered t c.script)
    (hparse : parseProof t c.script x claims stops (publicBytes p env) = some d)
    (i : Test) (k : ℕ) (hk : k < arity i) :
    let a := calls D c v
    fromHeader e D packing layout C₀ (a i k).pre (a i k).path ((a i k).key i k) =
      V2.Refine.Fwd8.Pin3.orderedScaledAux D e layout (normStmt p.toStatement) C₀ (inRounds e D packing)
        (a i k).pre (a i k).path ((a i k).key i k) := by
  dsimp only [fromHeader]
  have hst : statementAt (calls D c v i k).pre (calls D c v i k).path
      ((calls D c v i k).key i k) = normStmt p.toStatement := by
    unfold statementAt
    rw [located v hr ho hk .copy 0 (by decide) (upto_copy0 i k)]
    dsimp only [Absorption.key, calls, call]
    rw [parseProof_copy0_input hparse]
    exact statementOfKey_initial hvalid _ _
  rw [hst]

theorem combine_header {t : Exchange.Trace} {l : Log Bytes X}
    {c : Claim D Q} (v : Lift e u Q t l) (C₀ : Codes D)
    {p : Payment.Public} {env : Envelope} {x claims : Bytes} {stops : Stops} {d : Digest}
    (hvalid : Payment.validPublic p)
    (hr : Read e D (inRounds e D packing) t c) (ho : ordered t c.script)
    (hparse : parseProof t c.script x claims stops (publicBytes p env) = some d) :
    combine D (adReader C₀) (calls D c v) =
      combine D (scaledReadPrefix D layout sample Payload.decode
        (V2.Refine.Fwd8.Pin3.orderedScaledAux D e layout (normStmt p.toStatement) C₀ (inRounds e D packing)))
        (calls D c v) := by
  have hsnap (i : Test) (k : ℕ) (hk : k < arity i) :
      (snap D (adReader C₀) (calls D c v) i k).auxiliary =
      (snap D (scaledReadPrefix D layout sample Payload.decode
        (V2.Refine.Fwd8.Pin3.orderedScaledAux D e layout (normStmt p.toStatement) C₀ (inRounds e D packing)))
        (calls D c v) i k).auxiliary := by
    simp only [snap, scaledReadPrefix]
    exact fromHeader_eq_fixed u e D packing layout v C₀ hvalid hr ho hparse i k hk
  have ha : ∀ j : Test, 0 < arity j := by intro j; cases j <;> decide
  funext i
  by_cases hm : i = .masked
  · subst hm
    exact funext fun _ => congrArg₂ Rounds.mk
      (funext fun j => funext fun _ =>
        congrArg (fun a => (a .masked : Rounds F).sent j 0) (hsnap .masked j.val j.isLt))
      (funext fun j => funext fun w => funext fun _ =>
        congrArg (fun a => (a .masked : Rounds F).truth j w 0) (hsnap .masked j.val j.isLt))
  · by_cases hf : i = .finalRounds
    · subst hf
      exact funext fun _ => funext fun j => funext fun _ =>
        congrArg (fun a => (a .finalRounds : Sequence F G 6 1 2) j 0)
          (hsnap .finalRounds j.val j.isLt)
    · have hcomb (r : Reader D X) :
          combine D r (calls D c v) i = fun _ => (snap D r (calls D c v) i 0).auxiliary i := by
        cases i <;> first | exact (hm rfl).elim | exact (hf rfl).elim | rfl
      rw [hcomb, hcomb]
      exact funext fun _ => congrFun (hsnap i 0 (ha i)) i

end Reader

variable (D : Geometry M F G)
local notation "m" => Record.excluded
local notation "S" => Game D m

theorem runExtract {Q : ℕ} {e : Fin orderF ≃ F}
    {packing : Packing (v2 e) (Game D m)} {L : ScaledLayout M F G Bytes}
    {p : Payment.Public} {env : Run.Envelope} {scan : Scan} {u : Exchange.User}
    (hp : Run.Paths L.pathsLayout) (C₀ : Codes D)
    (hpack_q : ∀ f : Fin 1 → Sample, (packing .queries f : Sample) = f 0)
    {z : Exchange.Trace} {logL : Log Bytes (Raw (v2 e))}
    (v : Exchange.Lift e u Q z logL)
    (ok : Clean (fault S (grouped (v2 e) S (Run.inRounds e D packing))
      (Exchange.book D C₀ (scaledReadPrefix D L (grouped (v2 e) S (Run.inRounds e D packing))
        Exchange.Payload.decode (fromHeader e D packing L C₀)))) logL)
    (hv : Payment.validPublic p)
    (att : Attempt D Q) (x cl : Bytes) (st : Stops) (ord : Fin 21 → Line₁)
    (parsed : parseProof z att.script x cl st (Run.publicBytes p env) ≠ none)
    (exec : Run.Execution e D (Run.inRounds e D packing) z att)
    (hscan : traceScanTuple e z (att.script .queries 0).pos = some ord)
    (hnodes : ∃ perm c₁ c₂ wv, Run.Nodes D z att x perm c₁ c₂ wv)
    (acc : OrderedAccept D (Payment.Pin3.completeAir p.toStatement D) m
      (scaledFill L (scaledClaim D L z att).messages att.leaves) att.w ord) :
    (∃ y, extract D m (scaledFill L (scaledClaim D L z att).messages
      (allLeaves D L.pathsLayout z (scaledClaim D L z att))) att.w scan
      Payment.perm (Payment.Pin3.relation p.toStatement D) = some y ∧
      Valid (Payment.Pin3.relation p.toStatement D) y) ∧
    let c := scaledClaim D L z att
    let sub := Strict.submission D c v p.toStatement
    RO.Paths D m att.w L.pathsLayout sub.roots att.leaves logL ∧
    ∃ vv, Solution D (Payment.Pin3.completeAir p.toStatement D) m
      (scaledCompleted D L sub) att.w vv := by
  obtain ⟨perm, c₁, c₂, wv, nodes⟩ := hnodes
  let pack' := Run.inRounds e D packing
  let sample := grouped (v2 e) S pack'
  let reader := scaledReadPrefix D L sample Exchange.Payload.decode
    (fromHeader e D packing L C₀)
  let book := Exchange.book D C₀ reader
  let c := scaledClaim D L z att
  obtain ⟨zd, hzd⟩ := Option.ne_none_iff_exists'.mp parsed
  have hread := Run.read e D pack' L.pathsLayout z att (Run.orderSpec e D packing) exec x cl _ st zd hzd
  have hr : Read e D pack' z c := (read_scaledClaim_iff D e L pack' z att).mpr hread.1
  have ho : ordered z att.script := hread.2
  have hop := Run.openings D L.pathsLayout z att hp nodes
  have hpaths := Strict.paths D pack' L.pathsLayout p c v hr hop
  have hok_un := RO.unmarked ok
  have hwire := Strict.wiring D pack' c v p.toStatement hr
  have hdec := scaledDecodeWire D L sample Exchange.Payload.decode
    (fromHeader e D packing L C₀) logL (Strict.submission D c v p.toStatement)
    (Strict.calls D c v) hwire
  have hrest := Exchange.reconstruct D sample reader (Strict.calls D c v) logL
    (scaledCompleted D L (Strict.submission D c v p.toStatement)) att.w C₀ hok_un hdec
  have hreg := V2.Refine.Fwd8.Pin3.orderedScaledRegistration D L (normStmt p.toStatement) C₀ pack' c v hr ho
  dsimp only at hreg
  rw [completeAir_normStmt, links_normStmt] at hreg
  have heq := combine_header u e D packing L (c := c) v C₀ hv hr ho hzd
  rw [← heq] at hreg
  have hag : agrees e z (att.script .queries 0).pos .queries
      (v.calls (att.script .queries 0).pos).2 (v.noise (att.script .queries 0).pos) :=
    fun _ _ _ _ a => Exchange.noFallback v a
  have hord_eq : ord = scanTupleOf ((v.calls (att.script .queries 0).pos).2 .queries (0 : Fin 1)) :=
    traceScanTuple_eq_scanTupleOf hag hscan
  have hq_draw : chooseSet ((v.calls (att.script .queries 0).pos).2 .queries (0 : Fin 1)) =
      some (att.w .queries : Sample) := by
    have hq_read : readStream e z (att.script .queries 0).pos .queries
        ((pack' .queries).symm (att.w .queries)) :=
      exec.groups .queries (by decide) (by decide)
    have hcomp := Run.complete e z (att.script .queries 0).pos hag _ hq_read (0 : Fin 1)
    have hpack_eq : ((pack' .queries).symm (att.w .queries)) (0 : Fin 1) = (att.w .queries : Sample) := by
      have h1 : pack' .queries = packing .queries := rfl
      rw [h1]
      have h2 := hpack_q ((packing .queries).symm (att.w .queries))
      rw [Equiv.apply_symm_apply] at h2
      exact h2.symm
    rwa [hpack_eq] at hcomp
  obtain ⟨_, hinSet, hcover⟩ := scanTupleOf_spec hq_draw
  have hord_eq_c : ord = scanTupleOf ((v.calls (c.script .queries 0).pos).2 .queries (0 : Fin 1)) :=
    hord_eq
  rw [← hord_eq] at hinSet hcover
  rw [← hord_eq_c] at hreg
  have hacc_full : OrderedAccept D (Payment.Pin3.completeAir p.toStatement D) m
      (scaledCompleted D L (Strict.submission D c v p.toStatement)) att.w ord :=
    orderedScaledReplace D (Payment.Pin3.completeAir p.toStatement D) m att.w L c.messages
      (Strict.submission D c v p.toStatement).roots att.leaves ord hinSet hok_un hpaths acc
  have hout := RO.outside D m sample book logL att.w _ ok hrest
  have hT_eq : scaledCompleted D L (Strict.submission D c v p.toStatement) =
      scaledMessages D L (whole L.pathsLayout D c v) := rfl
  have hsol : ∃ vv, Solution D (Payment.Pin3.completeAir p.toStatement D) m
      (scaledCompleted D L (Strict.submission D c v p.toStatement)) att.w vv := by
    refine V2.Refine.Fwd8.Pin3.ordered_sound D (Payment.Pin3.completeAir p.toStatement D) m
      (scaledCompleted D L (Strict.submission D c v p.toStatement)) att.w
      (bits := Payment.booleanRows) (layout := Payment.Pin3.links p.toStatement)
      hcover C₀
      (Exchange.constant D (scaledCompleted D L (Strict.submission D c v p.toStatement)))
      (Exchange.playback D _ att.w).symm ?_ hacc_full hout
    rw [hT_eq]
    exact hreg
  obtain ⟨vv, hvv⟩ := hsol
  obtain ⟨a, ha, hva, _⟩ := extract_solution D (Payment.Pin3.completeAir p.toStatement D) m
    (scaledCompleted D L (Strict.submission D c v p.toStatement)) att.w scan Payment.perm
    (Payment.Pin3.relation p.toStatement D) C₀
    (Payment.Pin3.layout p.toStatement D (Payment.Pin3.completeAir p.toStatement D)) hvv
  rw [scaledCompleted, Strict.completeBytes D L.pathsLayout p c v hok_un hpaths] at ha
  exact ⟨⟨a, ha, hva⟩, hpaths, ⟨vv, hvv⟩⟩

#print axioms runExtract
end V2.Campaign.Pin3
