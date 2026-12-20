import F2CountReduction
import AspisRRPageOut2Call

/-! Source-level driver computations can interleave shared SHA reads and
KDF calls before producing an own reply or a submission. The original
model is the real-KDF projection of this explicit syntax. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning.Driver

open HonestCall HonestCall.Rev2 AspisE2E.F2Count
open AspisE2E.WitnessHardnessN1 (Key)
open AspisRR.RealCoupling AspisRR.RustGame AspisRROwnFree AspisRRIdxGame
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)

private theorem within_mono {P W Req Pub Q A C : Type} (p : Explicit P W Req Pub Q A C)
    (n m : Nat) (hnm : n ≤ m) (h : F2Count.Within p n) : F2Count.Within p m := by
  induction p generalizing n m with
  | stop => trivial
  | ask _ k ih | call _ _ k ih | prove _ _ k ih | submit _ k ih =>
    exact fun a => ih a n m hnm (h a)
  | advance _ k ih => exact ih n m hnm h
  | kdf q k ih =>
    change 0 < n ∧ _ at h
    change 0 < m ∧ _
    exact ⟨by omega, fun y => ih y (n-1) (m-1) (by omega) (h.2 y)⟩

inductive Script (Q A R : Type) where
  | done : R → Script Q A R
  | ask : Q → (A → Script Q A R) → Script Q A R
  | derive : Point → (Key → Script Q A R) → Script Q A R

namespace Script

variable {Q A R P W Req S C : Type}

/-- Lift an existing SHA program. Its projection contains the same reads
in the same order, including any repeated queries. -/
def ofProgram : Program Q A R → Script Q A R
  | .done r => .done r
  | .ask q next => .ask q (fun a => ofProgram (next a))

def sha (F : Point → Key) : Script Q A R → Program Q A R
  | .done r => .done r
  | .ask q next => .ask q (fun a => sha F (next a))
  | .derive x next => sha F (next (F x))

@[simp] theorem sha_ofProgram (F : Point → Key) (p : Program Q A R) :
    (ofProgram p).sha F = p := by
  induction p with
  | done => rfl
  | ask q next ih => simp only [ofProgram, sha, ih]

def inline (p : Script Q A R) (next : R → Explicit P W Req S Q A C) : Explicit P W Req S Q A C :=
  match p with
  | .done r => next r
  | .ask q k => .ask q (fun a => inline (k a) next)
  | .derive x k => .kdf x (fun y => inline (k y) next)

theorem forget_inline (F : Point → Key) (p : Script Q A R)
    (next : R → Explicit P W Req S Q A C) :
    forget F (p.inline next) = askProg (p.sha F) (fun r => forget F (next r)) := by
  induction p with
  | done => rfl
  | ask q k ih => simp only [inline, forget, sha, askProg, ih]
  | derive q k ih => exact ih (F q)

/-- A branch-independent KDF budget for the explicit script. -/
def Within : Script Q A R → Nat → Prop
  | .done _, _ => True
  | .ask _ k, n => ∀ a, Within (k a) n
  | .derive _ k, n => 0 < n ∧ ∀ y, Within (k y) (n-1)

theorem inline_within (p : Script Q A R) (next : R → Explicit P W Req S Q A C)
    (n m : Nat) (hp : p.Within n) (hk : ∀ r, F2Count.Within (next r) m) :
    F2Count.Within (p.inline next) (n + m) := by
  induction p generalizing n with
  | done r =>
    exact within_mono (next r) m (n + m) (by omega) (hk r)
  | ask q k ih => exact fun a => ih a n (hp a)
  | derive x k ih =>
    change 0 < n ∧ _ at hp
    change 0 < n + m ∧ _
    refine ⟨by omega, fun y => ?_⟩
    have he : n + m - 1 = (n - 1) + m := by omega
    rw [he]
    exact ih y (n-1) (hp.2 y)

end Script

abbrev RplWire := ManySpend2.AspisPublication.Publication
abbrev Model (W C : Type) := Explicit AspisRR.Public W ManySpend.Request RplWire Bytes State C

/-- Driver continuations retain the original reply and admission interfaces.
Own-prover and submission scripts expose their KDF calls as nodes. -/
inductive OwnDriver (W Sub C : Type) where
  | stop : Bool → OwnDriver W Sub C
  | ask : Bytes → (State → OwnDriver W Sub C) → OwnDriver W Sub C
  | call : ManySpend.Request → Bool →
      (Option (Reply WireI) → OwnDriver W Sub C) → OwnDriver W Sub C
  | prove : AspisRR.Public → W → (Reply WireI → OwnDriver W Sub C) → OwnDriver W Sub C
  | submit : Script Bytes State Sub → (Bool → OwnDriver W Sub C) → OwnDriver W Sub C
  | advance : C → OwnDriver W Sub C → OwnDriver W Sub C
  | derive : Point → (Key → OwnDriver W Sub C) → OwnDriver W Sub C

namespace OwnDriver
variable {W Sub C MW : Type}

def project (F : Point → Key) : OwnDriver W Sub C →
    OwnCampaign AspisRR.Public W ManySpend.Request WireI Sub Bytes State C
  | .stop b => .stop b
  | .ask q k => .ask q (fun a => project F (k a))
  | .call r deliver k => .call r deliver (fun a => project F (k a))
  | .prove x w k => .prove x w (fun a => project F (k a))
  | .submit p k => .submit (p.sha F) (fun a => project F (k a))
  | .advance c k => .advance c (project F k)
  | .derive x k => project F (k (F x))

variable (tag : State → Nat) (step : C → C → C)
variable (own : Nat → C → AspisRR.Public → W → Script Bytes State (Reply WireI))
variable (pubOf : Sub → RplWire) (adm : Sub → Bool)

/-- Compile to the explicit witness campaign, retaining reply tagging,
requester reads from the own prover, and the original admission check. -/
def compile : OwnDriver W Sub C → C → Nat → Model MW C
  | .stop b, _, _ => .stop b
  | .ask q k, c, o => .ask q (fun a => compile (k a) c o)
  | .call r deliver k, c, o => .call r deliver (fun a =>
      compile (k (a.map (Option.map (fun w => (w, tag w.usedKey))))) c o)
  | .prove x w k, c, o => (own o c x w).inline (fun a => compile (k a) c (o+1))
  | .submit p k, c, o => p.inline (fun s =>
      .submit (.done (pubOf s)) (fun b => compile (k (b && adm s)) c o))
  | .advance c' k, c, o => .advance c' (compile k (step c c') o)
  | .derive x k, c, o => .kdf x (fun y => compile (k y) c o)

private theorem toModel_inline {R : Type} (p : Program Bytes State R)
    (k : R → CtxCampaign AspisRR.Public ManySpend.Request RplWire Sub Bytes State C) :
    toModel (Witness := MW) pubOf adm (inlineCtxProg p k) =
      askProg p (fun a => toModel pubOf adm (k a)) := by
  induction p with
  | done => rfl
  | ask q h ih => simp only [inlineCtxProg, toModel, askProg, ih]

theorem compile_projection (F : Point → Key) (d : OwnDriver W Sub C) (c : C) (o : Nat) :
    forget F (compile (MW := MW) tag step own pubOf adm d c o) =
      toModel pubOf adm (untagCtx tag (inlineFree step (fun i c x w => (own i c x w).sha F)
        (d.project F) c o)) := by
  induction d generalizing c o with
  | stop => rfl
  | ask q k ih | call _ _ k ih | advance _ k ih =>
    simp only [compile, project, forget, inlineFree, untagCtx, toModel, ih]
  | prove x w k ih =>
    simp only [compile, project, inlineFree, Script.forget_inline, untagCtx_inlineCtxProg,
      toModel_inline, ih]
  | submit p k ih =>
    simp only [compile, project, inlineFree, untagCtx, toModel, Script.forget_inline, forget, ih]
  | derive x k ih => exact ih (F x) c o

/-- An all-branch driver budget. Own-prover ordinal and context can vary
with earlier replies, so the own-prover sub-budget covers each one. -/
def Within (own : Nat → C → AspisRR.Public → W → Script Bytes State (Reply WireI)) :
    OwnDriver W Sub C → Nat → Prop
  | .stop _, _ => True
  | .ask _ k, n => ∀ a, Within own (k a) n
  | .call _ _ k, n => ∀ a, Within own (k a) n
  | .prove x w k, n => ∃ first rest : Nat, first + rest ≤ n ∧
      (∀ o c, (own o c x w).Within first) ∧ ∀ a, Within own (k a) rest
  | .submit p k, n => ∃ first rest : Nat, first + rest ≤ n ∧
      p.Within first ∧ ∀ a, Within own (k a) rest
  | .advance _ k, n => Within own k n
  | .derive _ k, n => 0 < n ∧ ∀ y, Within own (k y) (n-1)

theorem compile_within (p : OwnDriver W Sub C) (c : C) (o n : Nat) (h : Within own p n) :
    F2Count.Within (compile (MW := MW) tag step own pubOf adm p c o) n := by
  induction p generalizing c o n with
  | stop => trivial
  | ask q k ih => exact fun a => ih a c o n (h a)
  | call r d k ih => exact fun a => ih _ c o n (h _)
  | advance c' k ih => exact ih (step c c') o n h
  | prove x w k ih =>
    obtain ⟨first, rest, hsum, hown, htail⟩ := h
    apply within_mono _ _ _ hsum
    exact Script.inline_within _ _ first rest (hown o c) (fun a => ih a c (o+1) rest (htail a))
  | submit p k ih =>
    obtain ⟨first, rest, hsum, hprog, htail⟩ := h
    apply within_mono _ _ _ hsum
    exact Script.inline_within _ _ first rest hprog (fun s b => ih _ c o rest (htail (b && adm s)))
  | derive x k ih => exact ⟨h.1,fun y => ih y c o (n-1) (h.2 y)⟩

theorem compile_observe_projection (F : Point → Key) (d : OwnDriver W Sub C) (c : C)
    (triv : Nat → C → AspisRR.Public → Unit → Program Bytes State (Reply RplWire)) :
    forget F (compile (MW := MW) tag step own pubOf adm d c 0) =
      toModel pubOf adm (inlineFree step triv (untag (W' := Unit) tag step
        (fun i c x w => (own i c x w).sha F) c (d.project F)) c 0) := by
  rw [compile_projection, untag, AspisRRPage.inlineFree_ctxToOwn_local]

end OwnDriver

#print axioms Script.sha_ofProgram
#print axioms Script.forget_inline
#print axioms Script.inline_within
#print axioms OwnDriver.compile_projection
#print axioms OwnDriver.compile_within
#print axioms OwnDriver.compile_observe_projection
end AspisE2E.F2Morning.Driver
