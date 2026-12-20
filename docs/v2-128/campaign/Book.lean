import fwd8.TraceFromClean
import Priv.P16.AdaptiveSound
import BCHLink.Proximity

/- The initial absorption determines the normalised payment for every
   later registration. Adapted from Priv.P16.AdaptiveSound and fwd8.OrderedScaled. -/
noncomputable section
namespace V2.Campaign
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.GeomDec
open V2.Refine.Fwd8 V2.SimSound
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

section Reader
variable {Q : ℕ} (u : User) (e : Fin orderF ≃ F) (D : Geometry M F G)
  (packing : Packing (v2 e) (Game D Record.excluded)) (layout : ScaledLayout M F G Bytes)
local notation "m" => Record.excluded
local notation "S" => Game D m
local notation "X" => Raw (v2 e)
local notation "sample" => grouped (v2 e) S (inRounds e D packing)

def fromHeader (C₀ : Codes D) : Auxiliary D X :=
  fun pre path key =>
    orderedScaledAux D e layout (statementAt pre path key) C₀ (inRounds e D packing) pre path key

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
      orderedScaledAux D e layout (normStmt p.toStatement) C₀ (inRounds e D packing)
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
        (orderedScaledAux D e layout (normStmt p.toStatement) C₀ (inRounds e D packing)))
        (calls D c v) := by
  have hsnap (i : Test) (k : ℕ) (hk : k < arity i) :
      (snap D (adReader C₀) (calls D c v) i k).auxiliary =
      (snap D (scaledReadPrefix D layout sample Payload.decode
        (orderedScaledAux D e layout (normStmt p.toStatement) C₀ (inRounds e D packing)))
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
    (acc : OrderedAccept D (Payment.completeAir p.toStatement D) m
      (scaledFill L (scaledClaim D L z att).messages att.leaves) att.w ord) :
    (∃ y, extract D m (scaledFill L (scaledClaim D L z att).messages
      (allLeaves D L.pathsLayout z (scaledClaim D L z att))) att.w scan
      Payment.perm (Payment.relation p.toStatement D) = some y ∧
      Valid (Payment.relation p.toStatement D) y) ∧
    let c := scaledClaim D L z att
    let sub := Strict.submission D c v p.toStatement
    RO.Paths D m att.w L.pathsLayout sub.roots att.leaves logL ∧
    ∃ vv, Solution D (Payment.completeAir p.toStatement D) m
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
  have hreg := orderedScaledRegistration D L (normStmt p.toStatement) C₀ pack' c v hr ho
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
  have hacc_full : OrderedAccept D (Payment.completeAir p.toStatement D) m
      (scaledCompleted D L (Strict.submission D c v p.toStatement)) att.w ord :=
    orderedScaledReplace D (Payment.completeAir p.toStatement D) m att.w L c.messages
      (Strict.submission D c v p.toStatement).roots att.leaves ord hinSet hok_un hpaths acc
  have hout := RO.outside D m sample book logL att.w _ ok hrest
  have hT_eq : scaledCompleted D L (Strict.submission D c v p.toStatement) =
      scaledMessages D L (whole L.pathsLayout D c v) := rfl
  have hsol : ∃ vv, Solution D (Payment.completeAir p.toStatement D) m
      (scaledCompleted D L (Strict.submission D c v p.toStatement)) att.w vv := by
    refine ordered_sound D (Payment.completeAir p.toStatement D) m
      (scaledCompleted D L (Strict.submission D c v p.toStatement)) att.w
      (bits := Payment.booleanRows) (layout := Payment.links p.toStatement)
      hcover C₀
      (Exchange.constant D (scaledCompleted D L (Strict.submission D c v p.toStatement)))
      (Exchange.playback D _ att.w).symm ?_ hacc_full hout
    rw [hT_eq]
    exact hreg
  obtain ⟨vv, hvv⟩ := hsol
  obtain ⟨a, ha, hva, _⟩ := extract_solution D (Payment.completeAir p.toStatement D) m
    (scaledCompleted D L (Strict.submission D c v p.toStatement)) att.w scan Payment.perm
    (Payment.relation p.toStatement D) C₀
    (Payment.layout p.toStatement D (Payment.completeAir p.toStatement D)) hvv
  rw [scaledCompleted, Strict.completeBytes D L.pathsLayout p c v hok_un hpaths] at ha
  exact ⟨⟨a, ha, hva⟩, hpaths, ⟨vv, hvv⟩⟩

/-- Core deterministic soundness theorem for `orderedScaledOnlineAccepted`: on ANY clean
`Exchange.Lift` log with respect to the ordered book, scan-ordered scaled acceptance implies
successful witness extraction. -/
theorem extractAll {Q : ℕ} {e : Fin orderF ≃ F}
    {packing : Packing (v2 e) (Game D m)} {L : ScaledLayout M F G Bytes}
    {p : Payment.Public} {env : Run.Envelope} {scan : Scan} {u : Exchange.User}
    (hp : Run.Paths L.pathsLayout) (C₀ : Codes D)
    (hpack_q : ∀ f : Fin 1 → Sample, (packing .queries f : Sample) = f 0)
    {z : Exchange.Trace} {logL : Log Bytes (Raw (v2 e))}
    (v : Exchange.Lift e u Q z logL)
    (ok : Clean (fault S (grouped (v2 e) S (Run.inRounds e D packing))
      (Exchange.book D C₀ (scaledReadPrefix D L (grouped (v2 e) S (Run.inRounds e D packing))
        Exchange.Payload.decode (fromHeader e D packing L C₀)))) logL) :
    ¬ orderedScaledOnlineWireFailure D e packing L p env scan Q z := by
  rintro ⟨hval, l, rec, succ, leaves, x, cl, st, ord, ⟨parsed, hscan, hnodes, _, _, acc⟩, miss⟩
  exact miss (runExtract D hp C₀ hpack_q v ok ((Payment.validated _ _).mp hval).1
    (Run.Online.attempt e D packing z rec succ leaves) x cl st ord
    parsed (Run.Online.execution e D packing z rec succ leaves) hscan hnodes acc).1

/-- Only distinct non-squeeze inputs can compete to be a state producer. -/
def separated (z : Exchange.Trace) : Prop :=
  ∀ {x y d}, (x,d) ∈ z → (y,d) ∈ z → EligibleKey x → EligibleKey y → x = y

theorem clean_separated {Q : ℕ} {e : Fin orderF ≃ F} {u : User} {t : Exchange.Trace}
    {l : Log Bytes (Raw (v2 e))} (v : Lift e u Q t l) (ok : Clean (fun _ _ _ => False) l) :
    separated t := by
  intro x y d hx hy ex ey
  obtain ⟨ax, _, ⟨nx, hax⟩, hdx⟩ := eligible_mem_log v hx ex
  obtain ⟨ay, _, ⟨ny, hay⟩, hdy⟩ := eligible_mem_log v hy ey
  apply Exchange.distinct
  refine RO.binding ok ?_ ?_ (hdx.trans hdy.symm)
  · conv => lhs; rw [hax]
    exact List.mem_append_right _ List.mem_cons_self
  · conv => lhs; rw [hay]
    exact List.mem_append_right _ List.mem_cons_self

def anyFault (e : Fin orderF ≃ F) (packing : Packing (v2 e) S)
    (L : ScaledLayout M F G Bytes) (scan : Scan) (Q : ℕ) (z : Exchange.Trace) : Prop :=
  ¬ separated z ∨ ∃ p env, orderedScaledOnlineWireFailure D e packing L p env scan Q z

theorem shared (u : User) (e : Fin orderF ≃ F) (packing : Packing (v2 e) S)
    (L : ScaledLayout M F G Bytes) (scan : Scan) (hp : Run.Paths L.pathsLayout)
    (C₀ : Codes D) (hq : ∀ f : Fin 1 → Sample, (packing .queries f : Sample) = f 0) (Q : ℕ) :
    prob (event fun y => anyFault D e packing L scan Q (byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q := by
  let pack := inRounds e D packing
  let rd := scaledReadPrefix D L (grouped (v2 e) S pack) Exchange.Payload.decode
    (fromHeader e D packing L C₀)
  refine le_trans (prob_mono ?_) (Exchange.reduction e u D pack (Exchange.book D C₀ rd)
    Geom.v2_proximity Q)
  intro y hy
  rw [occurs] at hy ⊢
  rintro ⟨logL, ⟨v⟩, ok⟩
  rcases hy with hn | ⟨pay, env, fail⟩
  · exact hn (clean_separated v (RO.unmarked ok))
  · exact extractAll D hp C₀ hq v ok fail

#print axioms shared
end V2.Campaign
