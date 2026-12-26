import P10.Sequential
import Priv.P16.Binding

noncomputable section
namespace V2.SimSound
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-! ### Adaptive-statement soundness in the byte random-oracle model

Upgrades `Run.Online.byteOracle` (`P10/Sequential.lean`) from a fixed `(p, env)`
to an existentially quantified `(p, env)` chosen adaptively by the adversary `u : User`
subject to an arbitrary predicate `Pred : Payment.Public → Envelope → Prop`, with the
exact same bound `Q * (factor * readLimit) + J Q` and zero union bound over statements.
-/

def defaultStatement : Payment.Statement where
  transfer := false
  asset := 0
  fee := 0
  amount := 0
  anchor := 0
  nullifier := 0
  recipient := 0
  change := 0
  nextRoot := 0
  appendIndex := 0
  frontier := fun _ => 0
  after := fun _ => 0

def statementOfKey (k : Key Bytes) : Payment.Statement :=
  let pub := slice (serial k) header.length 2037
  if h : ∃ p env, Payment.validPublic p ∧ publicBytes p env = pub then
    normStmt h.choose.toStatement
  else defaultStatement

def statementAt {X : Type} (pre : Log Bytes X) (path : List (Cell X)) (key : Key Bytes) :
    Payment.Statement :=
  match includeCurrent pre path key .copy 0 with
  | some (_, k₀) => statementOfKey k₀
  | none => defaultStatement

theorem slice_header_publicBytes (p : Payment.Public) (env : Envelope) (tail : Bytes) :
    slice (header ++ publicBytes p env ++ tail) header.length 2037 = publicBytes p env := by
  unfold slice
  rw [List.append_assoc, List.drop_left]
  rw [← (sizes p env).2]
  exact List.take_left

theorem parseProof_copy0_input {Q : ℕ} {t : Exchange.Trace} {b : Script Q}
    {x claims pubBytes : Bytes} {stops : Stops} {d : Digest}
    (ok : parseProof t b x claims stops pubBytes = some d) :
    input t (b .copy 0).pos = header ++ pubBytes ++ slice x 16 32 := by
  unfold parseProof at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, _, _, hguard, _, _, _⟩ := ok
  unfold guard at hguard
  split at hguard
  · rename_i h; exact h
  · cases hguard

theorem statementOfKey_initial {p : Payment.Public} {env : Envelope} {tail : Bytes}
    (hvalid : Payment.validPublic p) (d r : Digest) :
    statementOfKey (.ask .copy 0 (header ++ publicBytes p env ++ tail) d r) =
      normStmt p.toStatement := by
  unfold statementOfKey
  simp only [serial, slice_header_publicBytes]
  have hex : ∃ p' env', Payment.validPublic p' ∧ publicBytes p' env' = publicBytes p env :=
    ⟨p, env, hvalid, rfl⟩
  rw [dif_pos hex]
  exact normStmt_eq_of_publicBytes_eq hex.choose_spec.choose_spec.1 hvalid
    hex.choose_spec.choose_spec.2

section AdaptiveByteOracle
variable {Q : ℕ} (u : User) (e : Fin orderF ≃ F) (D : Geometry M F G)
  (packing : Packing (v2 e) (Game D Record.excluded)) (layout : Layout M F G Bytes)
  (scan : Scan)
local notation "m" => Record.excluded
local notation "S" => Game D m
local notation "X" => Raw (v2 e)
local notation "sample" => grouped (v2 e) S (inRounds e D packing)

def adaptiveAux (C₀ : Codes D) : Auxiliary D X :=
  fun pre path key =>
    guide D layout (statementAt pre path key) C₀ (inspect layout D sample pre path key)

local notation "adReader" => fun C₀ =>
  readPrefix D layout sample Payload.decode (adaptiveAux e D packing layout C₀)

theorem upto_copy0 (i : Test) (k : ℕ) : upto i k .copy 0 := by
  cases i with
  | copy => exact .inr ⟨rfl, Nat.zero_le k⟩
  | _ => exact .inl (by decide)

theorem adaptiveAux_eq_fixed {t : Exchange.Trace} {l : Log Bytes X}
    {c : Claim D Q} (v : Lift e u Q t l) (C₀ : Codes D)
    {p : Payment.Public} {env : Envelope} {x claims : Bytes} {stops : Stops} {d : Digest}
    (hvalid : Payment.validPublic p)
    (hr : Read e D (inRounds e D packing) t c) (ho : ordered t c.script)
    (hparse : parseProof t c.script x claims stops (publicBytes p env) = some d)
    (i : Test) (k : ℕ) (hk : k < arity i) :
    let a := calls D c v
    adaptiveAux e D packing layout C₀ (a i k).pre (a i k).path ((a i k).key i k) =
      Sequential.aux D layout (normStmt p.toStatement) C₀ (inRounds e D packing)
        (a i k).pre (a i k).path ((a i k).key i k) := by
  dsimp only [adaptiveAux, Sequential.aux]
  have hst : statementAt (calls D c v i k).pre (calls D c v i k).path
      ((calls D c v i k).key i k) = normStmt p.toStatement := by
    unfold statementAt
    rw [located v hr ho hk .copy 0 (by decide) (upto_copy0 i k)]
    dsimp only [Absorption.key, calls, call]
    rw [parseProof_copy0_input hparse]
    exact statementOfKey_initial hvalid _ _
  rw [hst]

theorem combine_adaptive_eq_fixed {t : Exchange.Trace} {l : Log Bytes X}
    {c : Claim D Q} (v : Lift e u Q t l) (C₀ : Codes D)
    {p : Payment.Public} {env : Envelope} {x claims : Bytes} {stops : Stops} {d : Digest}
    (hvalid : Payment.validPublic p)
    (hr : Read e D (inRounds e D packing) t c) (ho : ordered t c.script)
    (hparse : parseProof t c.script x claims stops (publicBytes p env) = some d) :
    combine D (adReader C₀) (calls D c v) =
      combine D (readPrefix D layout sample Payload.decode
        (Sequential.aux D layout (normStmt p.toStatement) C₀ (inRounds e D packing)))
        (calls D c v) := by
  have hsnap (i : Test) (k : ℕ) (hk : k < arity i) :
      (snap D (adReader C₀) (calls D c v) i k).auxiliary =
      (snap D (readPrefix D layout sample Payload.decode
        (Sequential.aux D layout (normStmt p.toStatement) C₀ (inRounds e D packing)))
        (calls D c v) i k).auxiliary := by
    simp only [snap, readPrefix]
    exact adaptiveAux_eq_fixed u e D packing layout v C₀ hvalid hr ho hparse i k hk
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

def adaptiveSubmissions (Pred : Payment.Public → Envelope → Prop) (Q : ℕ)
    (log : Log Bytes X) (f : Submission D Bytes X) : Prop :=
  ∃ (z : Exchange.Trace) (w : Lift e u Q z log) (p : Payment.Public) (env : Envelope)
    (a : Attempt D Q) (x claims : Bytes) (stops : Stops),
    Pred p env ∧
    Payment.validPublic p ∧
    parseProof z a.script x claims stops (publicBytes p env) ≠ none ∧
    readsProof e D layout (inRounds e D packing) z a ∧
    submission D (Sequential.claim D layout z a) w p.toStatement = f

theorem adaptiveRestore (Pred : Payment.Public → Envelope → Prop) (C₀ : Codes D) (Q : ℕ) :
    Restoration D layout (adaptiveSubmissions u e D packing layout Pred Q)
      sample (book D C₀ (adReader C₀)) C₀ := by
  constructor
  rintro log f ⟨z, w, p, env, a, x, claims, stops, _, hvalid, hparse, ⟨hr, ho⟩, rfl⟩ _ ok
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hparse
  let c := Sequential.claim D layout z a
  let T := completed D layout (submission D c w p.toStatement)
  let b := calls D c w
  have hdec := decodeWire D layout sample Payload.decode (adaptiveAux e D packing layout C₀)
    _ _ _ (wiring D (inRounds e D packing) c w p.toStatement hr)
  have hreg_norm := registration D layout (normStmt p.toStatement) C₀ (inRounds e D packing) c w hr ho
  rw [completeAir_normStmt, links_normStmt] at hreg_norm
  rw [← combine_adaptive_eq_fixed u e D packing layout w C₀ hvalid hr ho hd] at hreg_norm
  exact ⟨Payment.layout p.toStatement D (Payment.completeAir p.toStatement D),
    constant D T, combine D (adReader C₀) b,
    Payment.booleanRows, Payment.links p.toStatement, (playback D T a.w).symm,
    hreg_norm,
    reconstruct D sample (adReader C₀) b log T a.w C₀ ok hdec⟩

/-- Adaptive-statement failure event in the byte random-oracle model:
there exists some `(p, env)` satisfying `Pred p env` for which the trace `z`
contains an accepting V2 proof with no valid extracted witness. -/
def adaptiveWireFailure (Pred : Payment.Public → Envelope → Prop) (Q : ℕ)
    (z : Exchange.Trace) : Prop :=
  ∃ (p : Payment.Public) (env : Envelope),
    Pred p env ∧ Run.Online.wireFailure e D packing layout p env scan Q z

/-- Adaptive-statement soundness in the byte random-oracle model:
for any statement predicate `Pred`, any adaptive `User` making `Q` queries produces
an accepting proof for SOME `(p, env)` satisfying `Pred p env` with no valid extracted
witness with probability at most `Q * (factor * readLimit) + J Q`. -/
theorem adaptiveByteOracle (hp : Paths layout) (C₀ : Codes D) (bch : BCH25_Theorem_4_6 G)
    (Pred : Payment.Public → Envelope → Prop) (Q : ℕ) :
    prob (event fun y => adaptiveWireFailure e D packing layout scan Pred Q (byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧ factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R := by
  refine ⟨transportWin e u D (inRounds e D packing) (book D C₀ (adReader C₀)) layout scan _ C₀
    (adaptiveRestore u e D packing layout Pred C₀ Q) bch Q _ ?_, factor_small, factor_read⟩
  rintro z log w ok ⟨p, env, hpred, hval, l, rlog, succ, leaves, x, claims, stops,
    ⟨hparse, ⟨perm, c₁, c₂, v, hnodes⟩, _, _, hacc⟩, hmiss⟩
  have hvalid : Payment.validPublic p := (Payment.validated p p.toStatement).mp hval |>.1
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hparse
  let a := Run.Online.attempt e D packing z rlog succ leaves
  have hexec := Run.Online.execution e D packing z rlog succ leaves
  have hread := Run.read e D (inRounds e D packing) layout z a (orderSpec e D packing)
    hexec x claims (publicBytes p env) stops d hd
  have hop := Run.openings D layout z a hp hnodes
  let c := Sequential.claim D layout z a
  have hpaths := paths D (inRounds e D packing) layout p c w hread.1 hop
  refine ⟨submission D c w p.toStatement,
    ⟨z, w, p, env, a, x, claims, stops, hpred, hvalid, hparse, hread, rfl⟩,
    hpaths, hacc, ?_⟩
  rw [completeBytes D layout p c w ok hpaths]
  exact hmiss

end AdaptiveByteOracle

#print axioms statementOfKey_initial
#print axioms adaptiveAux_eq_fixed
#print axioms combine_adaptive_eq_fixed
#print axioms adaptiveRestore
#print axioms adaptiveByteOracle
end V2.SimSound
