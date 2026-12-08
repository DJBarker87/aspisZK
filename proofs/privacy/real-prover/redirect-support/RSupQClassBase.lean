import Fix32ObjCorePack

/-!
# RSupQClassBase — Predicate-Indexed & Counted Oracle-Query Framework

Family-free extension of `Fix32ObjCorePack` (imports ONLY `Fix32ObjCorePack` and below;
ZERO `FixQuick*`, `FixWrapTheorem`, `MsFinal*`, `R2LPAll*`, `PvFinal*`, `MultiStart*`,
`WireMulti*`).

Defines:
1. `progAllQueries H P prog`: every query input along `prog`'s run on oracle `H` satisfies `P`.
2. `progCountQueries H C prog`: exact count of queries along `prog`'s run on `H` satisfying `C`.
3. `OracleBoundedIn f B P`: `f : Hash → α` is computed by a single `HonestCall.Program Bytes State α`
   making at most `B` queries on every oracle `H`, with EVERY query input satisfying `P : Bytes → Prop`.
4. `OracleBoundedInCount f B P C c`: `OracleBoundedIn f B P` together with at most `c` queries
   satisfying sub-predicate `C : Bytes → Prop` on every oracle `H`.
5. `OracleBoundedInRes` / `OracleBoundedInCountRes` and full combinator suite (`bind`, union-`bind`,
   `ite`, `loop_step`, `map`, monotonicity in `B` and in `P`/`C`, congruence, and explicit-byte leaves
   `obiRes_digest`, `obiRes_digest_into`, `obicRes_digest`, `obicRes_digest_into`).
6. Forgetful theorems `obi_to_ob`, `obic_to_obi`, `obic_to_ob`, `obi_to_obic_zero`.
7. Aeneas byte/slice/array flattening lemmas connecting `Asm.digestAddress` to `Bytes` and `State`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace PTOP.R2L.Fix32Core

open Aeneas Aeneas.Std Result ProverAspis Classical
open HonestCall ManySpend.FiniteTree ManySpend.TraceFold
open PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PTOP.R2L PTOP.R2L.Asm

/-! ## 1. Program-Level Query Predicates & Counts -/

/-- Every oracle query asked along the execution of `prog` on oracle `H` satisfies `P`. -/
def progAllQueries {Q A α : Type} (H : Q → A) (P : Q → Prop) : Program Q A α → Prop
  | .done _ => True
  | .ask q next => P q ∧ progAllQueries H P (next (H q))

/-- Number of oracle queries asked along the execution of `prog` on `H` satisfying `C`. -/
noncomputable def progCountQueries {Q A α : Type} (H : Q → A) (C : Q → Prop) :
    Program Q A α → Nat
  | .done _ => 0
  | .ask q next => (if C q then 1 else 0) + progCountQueries H C (next (H q))

theorem progAllQueries_iff_mem_reads {Q A α : Type} (H : Q → A) (P : Q → Prop)
    (p : Program Q A α) :
    progAllQueries H P p ↔ ∀ q ∈ (progReadPairs H p).map Prod.fst, P q := by
  induction p with
  | done _ =>
    simp [progAllQueries, progReadPairs]
  | ask q next ih =>
    simp only [progAllQueries, progReadPairs, List.map_cons, List.mem_cons, forall_eq_or_imp,
      ih (H q)]

theorem progAllQueries_progBind {Q A α β : Type} (H : Q → A) (P : Q → Prop)
    (p : Program Q A α) (k : α → Program Q A β) :
    progAllQueries H P (progBind p k) ↔
      progAllQueries H P p ∧ progAllQueries H P (k (evalProgram H p)) := by
  induction p with
  | done a =>
    simp [progBind, progAllQueries, evalProgram]
  | ask q next ih =>
    simp only [progBind, progAllQueries, evalProgram, ih (H q), and_assoc]

theorem progAllQueries_mono {Q A α : Type} (H : Q → A) {P1 P2 : Q → Prop}
    (himp : ∀ q, P1 q → P2 q) (p : Program Q A α) (hp : progAllQueries H P1 p) :
    progAllQueries H P2 p := by
  induction p with
  | done _ => trivial
  | ask q next ih =>
    exact ⟨himp q hp.1, ih (H q) hp.2⟩

theorem progCountQueries_progBind {Q A α β : Type} (H : Q → A) (C : Q → Prop)
    (p : Program Q A α) (k : α → Program Q A β) :
    progCountQueries H C (progBind p k) =
      progCountQueries H C p + progCountQueries H C (k (evalProgram H p)) := by
  induction p with
  | done a =>
    simp [progBind, progCountQueries, evalProgram]
  | ask q next ih =>
    simp only [progBind, progCountQueries, evalProgram, ih (H q)]
    omega

theorem progCountQueries_mono {Q A α : Type} (H : Q → A) {C1 C2 : Q → Prop}
    (himp : ∀ q, C1 q → C2 q) (p : Program Q A α) :
    progCountQueries H C1 p ≤ progCountQueries H C2 p := by
  induction p with
  | done _ => exact Nat.le_refl 0
  | ask q next ih =>
    simp only [progCountQueries]
    have htail := ih (H q)
    by_cases h1 : C1 q
    · have h2 : C2 q := himp q h1
      simp only [if_pos h1, if_pos h2]; omega
    · simp only [if_neg h1]; split <;> omega

theorem progCountQueries_le_queries {Q A α : Type} (H : Q → A) (C : Q → Prop)
    (p : Program Q A α) :
    progCountQueries H C p ≤ queries H p := by
  induction p with
  | done _ => simp [progCountQueries, queries]
  | ask q next ih =>
    simp only [progCountQueries, queries]
    have htail := ih (H q)
    split <;> omega

theorem progCountQueries_eq_zero_of_disjoint {Q A α : Type} (H : Q → A)
    {P C : Q → Prop} (hdisj : ∀ q, P q → ¬ C q) (p : Program Q A α)
    (hp : progAllQueries H P p) :
    progCountQueries H C p = 0 := by
  induction p with
  | done _ => rfl
  | ask q next ih =>
    simp only [progCountQueries, if_neg (hdisj q hp.1), Nat.zero_add]
    exact ih (H q) hp.2

/-! ## 2. `OracleBoundedIn` & `OracleBoundedInCount` Predicates -/

/-- `OracleBoundedIn f B P`: `f : Hash → α` is computed by a single `HonestCall.Program Bytes State α`
making at most `B` oracle queries on every oracle `H`, such that on every oracle `H`, every query
input asked during the run satisfies `P : Bytes → Prop`. -/
def OracleBoundedIn {α : Type} (f : Hash → α) (B : Nat) (P : Bytes → Prop) : Prop :=
  ∃ prog : Program Bytes State α,
    (∀ H, evalProgram H prog = f H) ∧
    (∀ H, queries H prog ≤ B) ∧
    (∀ H, progAllQueries H P prog)

/-- `OracleBoundedInCount f B P C c`: `OracleBoundedIn f B P` together with the bound that on every
oracle `H`, at most `c` queries of the run satisfy sub-predicate `C : Bytes → Prop`. -/
def OracleBoundedInCount {α : Type} (f : Hash → α) (B : Nat)
    (P C : Bytes → Prop) (c : Nat) : Prop :=
  ∃ prog : Program Bytes State α,
    (∀ H, evalProgram H prog = f H) ∧
    (∀ H, queries H prog ≤ B) ∧
    (∀ H, progAllQueries H P prog) ∧
    (∀ H, progCountQueries H C prog ≤ c)

/-- Result-lifted predicate-indexed bound: `f H = resMap (fun a => liftVal a H) (g H)` for an
`OracleBoundedIn g B P` function `g`. -/
def OracleBoundedInRes {α β : Type} (liftVal : α → Hash → β)
    (f : Hash → Result β) (B : Nat) (P : Bytes → Prop) : Prop :=
  ∃ g : Hash → Result α,
    OracleBoundedIn g B P ∧
    ∀ H, f H = resMap (fun a => liftVal a H) (g H)

/-- Result-lifted predicate-indexed and class-counted bound. -/
def OracleBoundedInCountRes {α β : Type} (liftVal : α → Hash → β)
    (f : Hash → Result β) (B : Nat) (P C : Bytes → Prop) (c : Nat) : Prop :=
  ∃ g : Hash → Result α,
    OracleBoundedInCount g B P C c ∧
    ∀ H, f H = resMap (fun a => liftVal a H) (g H)

/-! ## 3. Forgetful / Conversion Theorems -/

theorem obi_to_ob {α : Type} {f : Hash → α} {B : Nat} {P : Bytes → Prop}
    (hf : OracleBoundedIn f B P) : OracleBounded f B := by
  rcases hf with ⟨prog, hev, hq, _⟩
  exact ⟨prog, hev, hq⟩

theorem obic_to_obi {α : Type} {f : Hash → α} {B : Nat} {P C : Bytes → Prop} {c : Nat}
    (hf : OracleBoundedInCount f B P C c) : OracleBoundedIn f B P := by
  rcases hf with ⟨prog, hev, hq, hall, _⟩
  exact ⟨prog, hev, hq, hall⟩

theorem obic_to_ob {α : Type} {f : Hash → α} {B : Nat} {P C : Bytes → Prop} {c : Nat}
    (hf : OracleBoundedInCount f B P C c) : OracleBounded f B :=
  obi_to_ob (obic_to_obi hf)

theorem obi_to_obic_zero {α : Type} {f : Hash → α} {B : Nat} {P C : Bytes → Prop}
    (hf : OracleBoundedIn f B P) (hdisj : ∀ q, P q → ¬ C q) :
    OracleBoundedInCount f B P C 0 := by
  rcases hf with ⟨prog, hev, hq, hall⟩
  refine ⟨prog, hev, hq, hall, fun H => ?_⟩
  rw [progCountQueries_eq_zero_of_disjoint H hdisj prog (hall H)]

theorem obi_to_obic_le {α : Type} {f : Hash → α} {B : Nat} {P C : Bytes → Prop}
    (hf : OracleBoundedIn f B P) :
    OracleBoundedInCount f B P C B := by
  rcases hf with ⟨prog, hev, hq, hall⟩
  exact ⟨prog, hev, hq, hall, fun H => (progCountQueries_le_queries H C prog).trans (hq H)⟩

theorem obiRes_iff_obi {α : Type} (f : Hash → Result α) (B : Nat) (P : Bytes → Prop) :
    OracleBoundedInRes (idLift α) f B P ↔ OracleBoundedIn f B P := by
  constructor
  · rintro ⟨g, hg, heq⟩
    have hfg : g = f := funext fun H => by rw [heq H, resMap_id]
    rwa [← hfg]
  · intro hf
    exact ⟨f, hf, fun H => (resMap_id (f H)).symm⟩

theorem obicRes_iff_obic {α : Type} (f : Hash → Result α) (B : Nat)
    (P C : Bytes → Prop) (c : Nat) :
    OracleBoundedInCountRes (idLift α) f B P C c ↔ OracleBoundedInCount f B P C c := by
  constructor
  · rintro ⟨g, hg, heq⟩
    have hfg : g = f := funext fun H => by rw [heq H, resMap_id]
    rwa [← hfg]
  · intro hf
    exact ⟨f, hf, fun H => (resMap_id (f H)).symm⟩

/-! ## 4. Combinators for `OracleBoundedIn` and `OracleBoundedInRes` -/

theorem obi_const {α : Type} (a : α) (P : Bytes → Prop) :
    OracleBoundedIn (fun _ => a) 0 P :=
  ⟨.done a, fun _ => rfl, fun _ => Nat.zero_le _, fun _ => trivial⟩

theorem obi_map {α β : Type} (h : α → β) {f : Hash → α} {B : Nat} {P : Bytes → Prop}
    (hf : OracleBoundedIn f B P) : OracleBoundedIn (fun H => h (f H)) B P := by
  rcases hf with ⟨p, hev, hq, hall⟩
  refine ⟨progBind p (fun a => .done (h a)), ?_, ?_, ?_⟩
  · intro H; rw [evalProgram_progBind, hev H]; rfl
  · intro H; rw [queries_progBind]; simp [queries, hq H]
  · intro H; rw [progAllQueries_progBind]; exact ⟨hall H, trivial⟩

theorem obi_mono {α : Type} {f : Hash → α} {B1 B2 : Nat} {P1 P2 : Bytes → Prop}
    (hf : OracleBoundedIn f B1 P1) (hle : B1 ≤ B2) (himp : ∀ q, P1 q → P2 q) :
    OracleBoundedIn f B2 P2 := by
  rcases hf with ⟨p, hev, hq, hall⟩
  exact ⟨p, hev, fun H => (hq H).trans hle, fun H => progAllQueries_mono H himp p (hall H)⟩

theorem obi_mono_B {α : Type} {f : Hash → α} {B1 B2 : Nat} {P : Bytes → Prop}
    (hf : OracleBoundedIn f B1 P) (hle : B1 ≤ B2) :
    OracleBoundedIn f B2 P :=
  obi_mono hf hle (fun _ h => h)

theorem obi_mono_P {α : Type} {f : Hash → α} {B : Nat} {P1 P2 : Bytes → Prop}
    (hf : OracleBoundedIn f B P1) (himp : ∀ q, P1 q → P2 q) :
    OracleBoundedIn f B P2 :=
  obi_mono hf (Nat.le_refl B) himp

theorem obi_congr {α : Type} {f g : Hash → α} {B : Nat} {P : Bytes → Prop}
    (heq : ∀ H, f H = g H) (hg : OracleBoundedIn g B P) : OracleBoundedIn f B P := by
  have hfg : f = g := funext heq
  rwa [hfg]

theorem obiRes_mono {α β : Type} {liftVal : α → Hash → β} {f : Hash → Result β}
    {B1 B2 : Nat} {P1 P2 : Bytes → Prop}
    (hf : OracleBoundedInRes liftVal f B1 P1) (hle : B1 ≤ B2) (himp : ∀ q, P1 q → P2 q) :
    OracleBoundedInRes liftVal f B2 P2 := by
  rcases hf with ⟨g, hg, heq⟩
  exact ⟨g, obi_mono hg hle himp, heq⟩

theorem obiRes_mono_B {α β : Type} {liftVal : α → Hash → β} {f : Hash → Result β}
    {B1 B2 : Nat} {P : Bytes → Prop}
    (hf : OracleBoundedInRes liftVal f B1 P) (hle : B1 ≤ B2) :
    OracleBoundedInRes liftVal f B2 P :=
  obiRes_mono hf hle (fun _ h => h)

theorem obiRes_mono_P {α β : Type} {liftVal : α → Hash → β} {f : Hash → Result β}
    {B : Nat} {P1 P2 : Bytes → Prop}
    (hf : OracleBoundedInRes liftVal f B P1) (himp : ∀ q, P1 q → P2 q) :
    OracleBoundedInRes liftVal f B P2 :=
  obiRes_mono hf (Nat.le_refl B) himp

theorem obiRes_const {α : Type} (r : Result α) (P : Bytes → Prop) :
    OracleBoundedInRes (idLift α) (fun _ => r) 0 P :=
  ⟨fun _ => r, obi_const r P, fun _ => (resMap_id r).symm⟩

theorem obiRes_const_lift {α β : Type} (liftVal : α → Hash → β) (r : Result α)
    (P : Bytes → Prop) :
    OracleBoundedInRes liftVal (fun H => resMap (fun a => liftVal a H) r) 0 P :=
  ⟨fun _ => r, obi_const r P, fun _ => rfl⟩

theorem obiRes_ok_lift {α β : Type} (liftVal : α → Hash → β) (a : α) (P : Bytes → Prop) :
    OracleBoundedInRes liftVal (fun H => ok (liftVal a H)) 0 P :=
  ⟨fun _ => ok a, obi_const (ok a) P, fun H => (resMap_ok (fun x => liftVal x H) a).symm⟩

/-- Leaf for `Asm.oracleDigest.digest`: 1 query on the exact flattened byte string
`parts.val.flatMap (fun part => part.val.map Asm.sourceByte)`. -/
theorem obiRes_digest (parts : Slice (Slice U8)) {P : Bytes → Prop}
    (hP : P (parts.val.flatMap (fun part => part.val.map Asm.sourceByte))) :
    OracleBoundedInRes (idLift (Array U8 32#usize))
      (fun H => Asm.oracleDigest.digest H parts) 1 P := by
  rw [obiRes_iff_obi]
  refine ⟨.ask (Asm.digestAddress parts) (fun st => .done (ok (Asm.sourceState st))), ?_, ?_, ?_⟩
  · intro H; rfl
  · intro H; simp [queries]
  · intro H; exact ⟨hP, trivial⟩

/-- Leaf for `Asm.oracleDigest.digest_into`: 1 query on the exact flattened byte string
`parts.val.flatMap (fun part => part.val.map Asm.sourceByte)`. -/
theorem obiRes_digest_into (parts : Slice (Slice U8)) (out : Array U8 32#usize)
    {P : Bytes → Prop}
    (hP : P (parts.val.flatMap (fun part => part.val.map Asm.sourceByte))) :
    OracleBoundedInRes (idLift (Array U8 32#usize))
      (fun H => Asm.oracleDigest.digest_into H parts out) 1 P := by
  rw [obiRes_iff_obi]
  refine ⟨.ask (Asm.digestAddress parts) (fun st => .done (ok (Asm.sourceState st))), ?_, ?_, ?_⟩
  · intro H; rfl
  · intro H; simp [queries]
  · intro H; exact ⟨hP, trivial⟩

/-- Sequential composition (`bind`) taking the union `fun q => P1 q ∨ P2 q` of the two predicates. -/
theorem obiRes_bind_union {α₁ β₁ α₂ β₂ : Type}
    {lift1 : α₁ → Hash → β₁} {lift2 : α₂ → Hash → β₂}
    {f : Hash → Result β₁} {k : β₁ → Hash → Result β₂} {B1 B2 : Nat}
    {P1 P2 : Bytes → Prop}
    (hf : OracleBoundedInRes lift1 f B1 P1)
    (hk : ∀ a, OracleBoundedInRes lift2 (fun H => k (lift1 a H) H) B2 P2) :
    OracleBoundedInRes lift2 (fun H => f H >>= fun x => k x H) (B1 + B2) (fun q => P1 q ∨ P2 q) := by
  rcases hf with ⟨gf, ⟨pf, hfev, hfq, hfall⟩, hfeq⟩
  choose gk hgk hkeq using hk
  choose pk hkev hkq hkall using hgk
  refine ⟨fun H => gf H >>= fun a => gk a H, ?_, ?_⟩
  · refine ⟨progBind pf (fun r => match r.match with
      | .ok a => pk a
      | .vis i _ => match i with | .fail e => .done (Result.fail e)
      | .div => .done Result.div), ?_, ?_, ?_⟩
    · intro H
      rw [evalProgram_progBind, hfev H]
      cases h : gf H with
      | ret a =>
        dsimp only; rw [h]; simp only [Result.match.ok, bind_tc_eq, bind_ok]
        exact hkev a H
      | vis i k' =>
        dsimp only; rw [h]; obtain ⟨e, he⟩ := result_vis_eq_fail i k'
        rw [he]; simp only [Result.match.fail, evalProgram, bind_tc_eq, bind_fail]
      | div =>
        dsimp only; rw [h]; simp only [Result.match.div, evalProgram, bind_tc_eq, bind_div]
    · intro H
      rw [queries_progBind, hfev H]
      have h1 := hfq H
      cases h : gf H with
      | ret a =>
        simp only [Result.match.ok]; have h2 := hkq a H; omega
      | vis i k' =>
        obtain ⟨e, he⟩ := result_vis_eq_fail i k'; rw [he]
        simp only [Result.match.fail, queries]; omega
      | div =>
        simp only [Result.match.div, queries]; omega
    · intro H
      rw [progAllQueries_progBind, hfev H]
      refine ⟨progAllQueries_mono H (fun _ h => Or.inl h) pf (hfall H), ?_⟩
      cases h : gf H with
      | ret a =>
        simp only [Result.match.ok]
        exact progAllQueries_mono H (fun _ h => Or.inr h) (pk a) (hkall a H)
      | vis i k' =>
        obtain ⟨e, he⟩ := result_vis_eq_fail i k'; rw [he]
        simp only [Result.match.fail, progAllQueries]
      | div =>
        simp only [Result.match.div, progAllQueries]
  · intro H
    dsimp only
    rw [hfeq H, resMap_bind]
    cases h : gf H with
    | ret a =>
      simp only [bind_tc_eq, bind_ok]; exact hkeq a H
    | vis i k' =>
      obtain ⟨e, he⟩ := result_vis_eq_fail i k'; rw [he]
      simp only [bind_tc_eq, bind_fail, resMap]
    | div =>
      simp only [bind_tc_eq, bind_div, resMap]

/-- Sequential composition (`bind`) with a common predicate `P`. -/
theorem obiRes_bind {α₁ β₁ α₂ β₂ : Type}
    {lift1 : α₁ → Hash → β₁} {lift2 : α₂ → Hash → β₂}
    {f : Hash → Result β₁} {k : β₁ → Hash → Result β₂} {B1 B2 : Nat} {P : Bytes → Prop}
    (hf : OracleBoundedInRes lift1 f B1 P)
    (hk : ∀ a, OracleBoundedInRes lift2 (fun H => k (lift1 a H) H) B2 P) :
    OracleBoundedInRes lift2 (fun H => f H >>= fun x => k x H) (B1 + B2) P :=
  obiRes_mono_P (obiRes_bind_union hf hk) (fun _ h => h.elim id id)

theorem obiRes_bind_sub {α₁ β₁ α₂ β₂ : Type}
    {lift1 : α₁ → Hash → β₁} {lift2 : α₂ → Hash → β₂}
    {f : Hash → Result β₁} {k : β₁ → Hash → Result β₂} {B1 B : Nat} {P : Bytes → Prop}
    (hf : OracleBoundedInRes lift1 f B1 P) (hle : B1 ≤ B)
    (hk : ∀ a, OracleBoundedInRes lift2 (fun H => k (lift1 a H) H) (B - B1) P) :
    OracleBoundedInRes lift2 (fun H => f H >>= fun x => k x H) B P :=
  obiRes_mono_B (obiRes_bind hf hk) (by omega)

theorem obiRes_bind_id_sub {α₁ α₂ β₂ : Type}
    {lift2 : α₂ → Hash → β₂}
    {f : Hash → Result α₁} {k : α₁ → Hash → Result β₂} {B1 B : Nat} {P : Bytes → Prop}
    (hf : OracleBoundedInRes (idLift α₁) f B1 P) (hle : B1 ≤ B)
    (hk : ∀ a, OracleBoundedInRes lift2 (fun H => k a H) (B - B1) P) :
    OracleBoundedInRes lift2 (fun H => f H >>= fun x => k x H) B P :=
  obiRes_mono_B (obiRes_bind (lift1 := idLift α₁) hf hk) (by omega)

/-- Sequential composition with a postcondition `Q` on `ok` outputs of `f`. -/
theorem obiRes_bind_id_sub_post {α₁ α₂ β₂ : Type}
    {lift2 : α₂ → Hash → β₂}
    {f : Hash → Result α₁} {k : α₁ → Hash → Result β₂} {B1 B : Nat} {P : Bytes → Prop}
    {Q : α₁ → Prop}
    (hf : OracleBoundedInRes (idLift α₁) f B1 P)
    (hpost : ∀ H a, f H = ok a → Q a)
    (hle : B1 ≤ B)
    (hk : ∀ a, Q a → OracleBoundedInRes lift2 (fun H => k a H) (B - B1) P) :
    OracleBoundedInRes lift2 (fun H => Aeneas.Std.bind (f H) (fun x => k x H)) B P := by
  rcases (obiRes_iff_obi f B1 P).mp hf with ⟨pf, hfev, hfq, hfall⟩
  have hkAll : ∀ a : α₁, ∃ g : Hash → Result α₂,
      OracleBoundedIn g (B - B1) P ∧
      (Q a → ∀ H, k a H = resMap (fun y => lift2 y H) (g H)) := by
    intro a
    by_cases ha : Q a
    · rcases hk a ha with ⟨g, hg, hgeq⟩
      exact ⟨g, hg, fun _ => hgeq⟩
    · exact ⟨fun _ => Result.div, obi_mono_B (obi_const Result.div P) (Nat.zero_le _),
        fun h => False.elim (ha h)⟩
  choose gk hgk hkeq using hkAll
  choose pk hkev hkq hkall using hgk
  refine ⟨fun H => Aeneas.Std.bind (f H) (fun a => gk a H), ?_, ?_⟩
  · refine ⟨progBind pf (fun r => match r.match with
      | .ok a => pk a
      | .vis i _ => match i with | .fail e => .done (Result.fail e)
      | .div => .done Result.div), ?_, ?_, ?_⟩
    · intro H
      rw [evalProgram_progBind, hfev H]
      cases h : f H with
      | ret a =>
        dsimp only; rw [h]; simp only [Result.match.ok, bind_ok]
        exact hkev a H
      | vis i k' =>
        dsimp only; rw [h]; obtain ⟨e, he⟩ := result_vis_eq_fail i k'
        rw [he]; simp only [Result.match.fail, evalProgram, bind_fail]
      | div =>
        dsimp only; rw [h]; simp only [Result.match.div, evalProgram, bind_div]
    · intro H
      rw [queries_progBind, hfev H]
      have h1 := hfq H
      cases h : f H with
      | ret a =>
        simp only [Result.match.ok]; have h2 := hkq a H; omega
      | vis i k' =>
        obtain ⟨e, he⟩ := result_vis_eq_fail i k'; rw [he]
        simp only [Result.match.fail, queries]; omega
      | div =>
        simp only [Result.match.div, queries]; omega
    · intro H
      rw [progAllQueries_progBind, hfev H]
      refine ⟨hfall H, ?_⟩
      cases h : f H with
      | ret a => simp only [Result.match.ok]; exact hkall a H
      | vis i k' =>
        obtain ⟨e, he⟩ := result_vis_eq_fail i k'; rw [he]
        simp only [Result.match.fail, progAllQueries]
      | div => simp only [Result.match.div, progAllQueries]
  · intro H
    dsimp only
    cases h : f H with
    | ret a =>
      have hqa : Q a := hpost H a h
      simp only [bind_ok]
      exact hkeq a hqa H
    | vis i k' =>
      obtain ⟨e, he⟩ := result_vis_eq_fail i k'
      rw [he]; simp [resMap]
    | div =>
      simp [resMap]

theorem obiRes_bind_const {α₁ α₂ β₂ : Type} {lift2 : α₂ → Hash → β₂}
    {r : Result α₁} {k : α₁ → Hash → Result β₂} {B : Nat} {P : Bytes → Prop}
    (hk : ∀ a, OracleBoundedInRes lift2 (fun H => k a H) B P) :
    OracleBoundedInRes lift2 (fun H => r >>= fun x => k x H) B P := by
  have h := obiRes_bind (lift1 := idLift α₁) (obiRes_const r P) hk
  simpa using h

/-- `bind` against an `H`-independent `r : Result α₁`, keeping `r = ok a` in scope. -/
theorem obiRes_bind_const_eq {α₁ α₂ β₂ : Type} {lift2 : α₂ → Hash → β₂}
    {r : Result α₁} {k : α₁ → Hash → Result β₂} {B : Nat} {P : Bytes → Prop}
    (hk : ∀ a, r = ok a → OracleBoundedInRes lift2 (fun H => k a H) B P) :
    OracleBoundedInRes lift2 (fun H => r >>= fun x => k x H) B P := by
  cases hr : r with
  | ret a =>
    have ha := hk a hr
    simpa [bind_tc_eq, bind_ok] using ha
  | vis i k' =>
    obtain ⟨e, he⟩ := result_vis_eq_fail i k'
    rw [he]
    refine ⟨fun _ => Result.fail e, obi_mono_B (obi_const (Result.fail e) P) (Nat.zero_le B), fun _ => ?_⟩
    simp [bind_tc_eq, bind_fail, resMap]
  | div =>
    refine ⟨fun _ => Result.div, obi_mono_B (obi_const Result.div P) (Nat.zero_le B), fun _ => ?_⟩
    simp [bind_tc_eq, bind_div, resMap]

theorem obiRes_ite {α β : Type} {liftVal : α → Hash → β}
    {c : Prop} [Decidable c] {f g : Hash → Result β} {B : Nat} {P : Bytes → Prop}
    (hf : c → OracleBoundedInRes liftVal f B P)
    (hg : ¬ c → OracleBoundedInRes liftVal g B P) :
    OracleBoundedInRes liftVal (fun H => if c then f H else g H) B P := by
  by_cases hc : c
  · simpa [hc] using hf hc
  · simpa [hc] using hg hc

theorem obiRes_congr {α β : Type} {liftVal : α → Hash → β}
    {f g : Hash → Result β} {B : Nat} {P : Bytes → Prop}
    (heq : ∀ H, f H = g H) (hg : OracleBoundedInRes liftVal g B P) :
    OracleBoundedInRes liftVal f B P := by
  rcases hg with ⟨gg, hgg, hgq⟩
  exact ⟨gg, hgg, fun H => (heq H).trans (hgq H)⟩

theorem obiRes_loop_step {α β γ : Type} {liftVal : α → Hash → β}
    {step : Hash → Result (ControlFlow γ β)}
    {cont : γ → Hash → Result β} {B1 B2 : Nat} {P : Bytes → Prop}
    (hstep : OracleBoundedInRes (idLift (ControlFlow γ β)) step B1 P)
    (hdone : ∀ b, OracleBoundedInRes liftVal (fun _ => ok b) B2 P)
    (hcont : ∀ s, OracleBoundedInRes liftVal (cont s) B2 P) :
    OracleBoundedInRes liftVal
      (fun H => step H >>= fun cf => match cf with | .done b => ok b | .cont s => cont s H)
      (B1 + B2) P := by
  refine obiRes_bind hstep fun cf => ?_
  cases cf with
  | done b => exact hdone b
  | cont s => exact hcont s

/-! ## 5. Combinators for Counted Bounds (`OracleBoundedInCount` / `OracleBoundedInCountRes`) -/

theorem obic_const {α : Type} (a : α) (P C : Bytes → Prop) :
    OracleBoundedInCount (fun _ => a) 0 P C 0 :=
  ⟨.done a, fun _ => rfl, fun _ => Nat.zero_le _, fun _ => trivial, fun _ => Nat.zero_le _⟩

theorem obic_map {α β : Type} (h : α → β) {f : Hash → α} {B c : Nat} {P C : Bytes → Prop}
    (hf : OracleBoundedInCount f B P C c) :
    OracleBoundedInCount (fun H => h (f H)) B P C c := by
  rcases hf with ⟨p, hev, hq, hall, hcnt⟩
  refine ⟨progBind p (fun a => .done (h a)), ?_, ?_, ?_, ?_⟩
  · intro H; rw [evalProgram_progBind, hev H]; rfl
  · intro H; rw [queries_progBind]; simp [queries, hq H]
  · intro H; rw [progAllQueries_progBind]; exact ⟨hall H, trivial⟩
  · intro H; rw [progCountQueries_progBind]; simp [progCountQueries, hcnt H]

theorem obic_mono {α : Type} {f : Hash → α} {B1 B2 c1 c2 : Nat}
    {P1 P2 C1 C2 : Bytes → Prop}
    (hf : OracleBoundedInCount f B1 P1 C1 c1)
    (hB : B1 ≤ B2) (hP : ∀ q, P1 q → P2 q)
    (hC : ∀ q, C2 q → C1 q) (hc : c1 ≤ c2) :
    OracleBoundedInCount f B2 P2 C2 c2 := by
  rcases hf with ⟨p, hev, hq, hall, hcnt⟩
  exact ⟨p, hev, fun H => (hq H).trans hB,
    fun H => progAllQueries_mono H hP p (hall H),
    fun H => (progCountQueries_mono H hC p).trans ((hcnt H).trans hc)⟩

theorem obicRes_const {α : Type} (r : Result α) (P C : Bytes → Prop) :
    OracleBoundedInCountRes (idLift α) (fun _ => r) 0 P C 0 :=
  ⟨fun _ => r, obic_const r P C, fun _ => (resMap_id r).symm⟩

theorem obicRes_mono {α β : Type} {liftVal : α → Hash → β} {f : Hash → Result β}
    {B1 B2 c1 c2 : Nat} {P1 P2 C1 C2 : Bytes → Prop}
    (hf : OracleBoundedInCountRes liftVal f B1 P1 C1 c1)
    (hB : B1 ≤ B2) (hP : ∀ q, P1 q → P2 q)
    (hC : ∀ q, C2 q → C1 q) (hc : c1 ≤ c2) :
    OracleBoundedInCountRes liftVal f B2 P2 C2 c2 := by
  rcases hf with ⟨g, hg, heq⟩
  exact ⟨g, obic_mono hg hB hP hC hc, heq⟩

theorem obicRes_digest (parts : Slice (Slice U8)) {P C : Bytes → Prop}
    (hP : P (parts.val.flatMap (fun part => part.val.map Asm.sourceByte)))
    {c : Nat}
    (hc : (if C (parts.val.flatMap (fun part => part.val.map Asm.sourceByte)) then 1 else 0) ≤ c) :
    OracleBoundedInCountRes (idLift (Array U8 32#usize))
      (fun H => Asm.oracleDigest.digest H parts) 1 P C c := by
  rw [obicRes_iff_obic]
  refine ⟨.ask (Asm.digestAddress parts) (fun st => .done (ok (Asm.sourceState st))), ?_, ?_, ?_, ?_⟩
  · intro H; rfl
  · intro H; simp [queries]
  · intro H; exact ⟨hP, trivial⟩
  · intro H
    by_cases hC : C (Asm.digestAddress parts)
    · simp only [progCountQueries, if_pos hC, Nat.add_zero]
      have hC' : C (parts.val.flatMap (fun part => part.val.map Asm.sourceByte)) := hC
      simpa [if_pos hC'] using hc
    · simp only [progCountQueries, if_neg hC, Nat.add_zero]
      exact Nat.zero_le c

theorem obicRes_digest_into (parts : Slice (Slice U8)) (out : Array U8 32#usize)
    {P C : Bytes → Prop}
    (hP : P (parts.val.flatMap (fun part => part.val.map Asm.sourceByte)))
    {c : Nat}
    (hc : (if C (parts.val.flatMap (fun part => part.val.map Asm.sourceByte)) then 1 else 0) ≤ c) :
    OracleBoundedInCountRes (idLift (Array U8 32#usize))
      (fun H => Asm.oracleDigest.digest_into H parts out) 1 P C c := by
  rw [obicRes_iff_obic]
  refine ⟨.ask (Asm.digestAddress parts) (fun st => .done (ok (Asm.sourceState st))), ?_, ?_, ?_, ?_⟩
  · intro H; rfl
  · intro H; simp [queries]
  · intro H; exact ⟨hP, trivial⟩
  · intro H
    by_cases hC : C (Asm.digestAddress parts)
    · simp only [progCountQueries, if_pos hC, Nat.add_zero]
      have hC' : C (parts.val.flatMap (fun part => part.val.map Asm.sourceByte)) := hC
      simpa [if_pos hC'] using hc
    · simp only [progCountQueries, if_neg hC, Nat.add_zero]
      exact Nat.zero_le c

theorem obicRes_bind {α₁ β₁ α₂ β₂ : Type}
    {lift1 : α₁ → Hash → β₁} {lift2 : α₂ → Hash → β₂}
    {f : Hash → Result β₁} {k : β₁ → Hash → Result β₂} {B1 B2 c1 c2 : Nat}
    {P C : Bytes → Prop}
    (hf : OracleBoundedInCountRes lift1 f B1 P C c1)
    (hk : ∀ a, OracleBoundedInCountRes lift2 (fun H => k (lift1 a H) H) B2 P C c2) :
    OracleBoundedInCountRes lift2 (fun H => f H >>= fun x => k x H) (B1 + B2) P C (c1 + c2) := by
  rcases hf with ⟨gf, ⟨pf, hfev, hfq, hfall, hfcnt⟩, hfeq⟩
  choose gk hgk hkeq using hk
  choose pk hkev hkq hkall hkcnt using hgk
  refine ⟨fun H => gf H >>= fun a => gk a H, ?_, ?_⟩
  · refine ⟨progBind pf (fun r => match r.match with
      | .ok a => pk a
      | .vis i _ => match i with | .fail e => .done (Result.fail e)
      | .div => .done Result.div), ?_, ?_, ?_, ?_⟩
    · intro H
      rw [evalProgram_progBind, hfev H]
      cases h : gf H with
      | ret a =>
        dsimp only; rw [h]; simp only [Result.match.ok, bind_tc_eq, bind_ok]
        exact hkev a H
      | vis i k' =>
        dsimp only; rw [h]; obtain ⟨e, he⟩ := result_vis_eq_fail i k'
        rw [he]; simp only [Result.match.fail, evalProgram, bind_tc_eq, bind_fail]
      | div =>
        dsimp only; rw [h]; simp only [Result.match.div, evalProgram, bind_tc_eq, bind_div]
    · intro H
      rw [queries_progBind, hfev H]
      have h1 := hfq H
      cases h : gf H with
      | ret a =>
        simp only [Result.match.ok]; have h2 := hkq a H; omega
      | vis i k' =>
        obtain ⟨e, he⟩ := result_vis_eq_fail i k'; rw [he]
        simp only [Result.match.fail, queries]; omega
      | div =>
        simp only [Result.match.div, queries]; omega
    · intro H
      rw [progAllQueries_progBind, hfev H]
      refine ⟨hfall H, ?_⟩
      cases h : gf H with
      | ret a => simp only [Result.match.ok]; exact hkall a H
      | vis i k' =>
        obtain ⟨e, he⟩ := result_vis_eq_fail i k'; rw [he]
        simp only [Result.match.fail, progAllQueries]
      | div => simp only [Result.match.div, progAllQueries]
    · intro H
      rw [progCountQueries_progBind, hfev H]
      have h1 := hfcnt H
      cases h : gf H with
      | ret a =>
        simp only [Result.match.ok]; have h2 := hkcnt a H; omega
      | vis i k' =>
        obtain ⟨e, he⟩ := result_vis_eq_fail i k'; rw [he]
        simp only [Result.match.fail, progCountQueries]; omega
      | div =>
        simp only [Result.match.div, progCountQueries]; omega
  · intro H
    dsimp only
    rw [hfeq H, resMap_bind]
    cases h : gf H with
    | ret a => simp only [bind_tc_eq, bind_ok]; exact hkeq a H
    | vis i k' =>
      obtain ⟨e, he⟩ := result_vis_eq_fail i k'; rw [he]
      simp only [bind_tc_eq, bind_fail, resMap]
    | div => simp only [bind_tc_eq, bind_div, resMap]

/-! ## 6. Aeneas Byte / Array / Slice Flattening Helpers -/

/-- Disambiguated alias for the duplex model byte type `Fin 256`. -/
abbrev QByte := AspisV8R19.DuplexFrames.Byte

/-- Convert a 32-byte Aeneas `Array U8 32#usize` into a model `State` (`Fin 32 → QByte`). -/
def toState (a : Array U8 32#usize) : State :=
  fun i => Asm.sourceByte (a.val[i.val]'(by rw [a.property]; exact i.isLt))

theorem array32_map_sourceByte_eq_bytes (a : Array U8 32#usize) :
    a.val.map Asm.sourceByte = bytes (toState a) := by
  apply List.ext_getElem
  · simp [bytes, a.property]
  · intro i h1 h2
    simp only [List.getElem_map, bytes, List.getElem_ofFn, toState]

/-- Convert a 32-byte Aeneas `Slice U8` into a model `State`. -/
def slice32ToState (s : Slice U8) (hs : s.val.length = 32) : State :=
  fun i => Asm.sourceByte (s.val[i.val]'(by rw [hs]; exact i.isLt))

theorem slice32_map_sourceByte_eq_bytes (s : Slice U8) (hs : s.val.length = 32) :
    s.val.map Asm.sourceByte = bytes (slice32ToState s hs) := by
  apply List.ext_getElem
  · simp [bytes, hs]
  · intro i h1 h2
    simp only [List.getElem_map, bytes, List.getElem_ofFn, slice32ToState]

theorem sourceByte_val (b : U8) : (Asm.sourceByte b).val = b.val := by
  simp only [Asm.sourceByte]
  exact Nat.mod_eq_of_lt b.hBounds

theorem sourceByte_ofNat (n : Nat) (hn : n < 256) :
    Asm.sourceByte (U8.ofNatCore n hn) = ⟨n, hn⟩ := by
  apply Fin.ext
  rw [sourceByte_val]
  rfl

/-- 4-byte little-endian encoding matching `AspisR1.RawTranscriptFrameBytes.lengthBytes` by `rfl`. -/
def qLengthBytes (n : Nat) : Bytes :=
  List.ofFn fun j : Fin 4 =>
    (⟨(n / 256 ^ j.val) % 256, Nat.mod_lt _ (by decide)⟩ : QByte)

theorem qLengthBytes_mod_u32 (n : Nat) :
    qLengthBytes (n % 2 ^ 32) = qLengthBytes n := by
  apply List.ext_getElem
  · simp [qLengthBytes]
  · intro i h1 h2
    simp only [qLengthBytes, List.getElem_ofFn]
    apply Fin.ext
    have hi : i < 4 := by simpa [qLengthBytes] using h1
    interval_cases i <;> dsimp only <;> omega

theorem u32_to_le_bytes_map_sourceByte (x : U32) :
    (core.num.U32.to_le_bytes x).val.map Asm.sourceByte = qLengthBytes x.val := by
  have hx : x.bv.toNat = x.val := rfl
  have hval : (core.num.U32.to_le_bytes x).val = x.bv.toLEBytes.map (UScalar.mk (ty := .U8)) := by
    simp [core.num.U32.to_le_bytes]
  rw [hval]
  have hle4 : x.bv.toLEBytes =
      [x.bv.setWidth 8,
       ((x.bv >>> 8).setWidth 24).setWidth 8,
       ((((x.bv >>> 8).setWidth 24) >>> 8).setWidth 16).setWidth 8,
       ((((((x.bv >>> 8).setWidth 24) >>> 8).setWidth 16) >>> 8).setWidth 8).setWidth 8] := by
    rw [BitVec.toLEBytes]; simp only [gt_iff_lt, Nat.reduceLT, ↓reduceIte, Nat.reduceSub]
    congr 1
    rw [BitVec.toLEBytes]; simp only [gt_iff_lt, Nat.reduceLT, ↓reduceIte, Nat.reduceSub]
    congr 1
    rw [BitVec.toLEBytes]; simp only [gt_iff_lt, Nat.reduceLT, ↓reduceIte, Nat.reduceSub]
    congr 1
    rw [BitVec.toLEBytes]; simp only [gt_iff_lt, Nat.reduceLT, ↓reduceIte, Nat.reduceSub]
    congr 1
    rw [BitVec.toLEBytes]; simp
  rw [hle4]
  simp only [List.map_cons, List.map_nil, qLengthBytes, List.ofFn_succ, List.ofFn_zero,
    Fin.val_zero, Fin.val_succ]
  congr 1
  · apply Fin.ext; rw [sourceByte_val]
    change (x.bv.setWidth 8).toNat = (x.val / 1) % 256
    simp [BitVec.toNat_setWidth, hx]
  · congr 1
    · apply Fin.ext; rw [sourceByte_val]
      change (((x.bv >>> 8).setWidth 24).setWidth 8).toNat = (x.val / 256) % 256
      simp [BitVec.toNat_setWidth, hx]; omega
    · congr 1
      · apply Fin.ext; rw [sourceByte_val]
        change ((((x.bv >>> 8).setWidth 24 >>> 8).setWidth 16).setWidth 8).toNat = (x.val / 65536) % 256
        simp [BitVec.toNat_setWidth, hx]; omega
      · congr 1
        · apply Fin.ext; rw [sourceByte_val]
          change (((((x.bv >>> 8).setWidth 24 >>> 8).setWidth 16 >>> 8).setWidth 8).setWidth 8).toNat =
            (x.val / 16777216) % 256
          simp [BitVec.toNat_setWidth, hx]; omega

theorem u32_cast_usize_val (x : Usize) :
    (UScalar.cast .U32 x).val = x.val % 2 ^ 32 := by
  change (BitVec.setWidth 32 x.bv).toNat = x.bv.toNat % 2 ^ 32
  exact BitVec.toNat_setWidth 32 x.bv

theorem u32_to_le_bytes_cast_slice_len (s : Slice U8) :
    (core.num.U32.to_le_bytes (UScalar.cast .U32 (Slice.len s))).val.map Asm.sourceByte =
      qLengthBytes (s.val.map Asm.sourceByte).length := by
  rw [u32_to_le_bytes_map_sourceByte, u32_cast_usize_val, qLengthBytes_mod_u32]
  simp [Slice.len]

/-- If `Slice.get (at..wrapping_add at 32)` returns `some sib`, then `sib.val.length = 32`. -/
theorem slice_get_range_add32_len (platform : I1.PlatformWord64)
    (slot : Slice U8) (at_ : Usize) (sib : Slice U8)
    (hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) slot
      { start := at_, «end» := Std.Usize.wrapping_add at_ 32#usize } = ok (some sib)) :
    sib.val.length = 32 := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get] at hget
  split at hget
  · rename_i hcond
    have hsib := Option.some.inj (res_ok_inj hget).symm
    subst hsib
    have hnb : 32 ≤ UScalarTy.Usize.numBits := pv_usize_numBits platform
    have hpow : 32 < 2 ^ UScalarTy.Usize.numBits := by
      have h32 : 32 < 2 ^ 32 := by decide
      exact lt_of_lt_of_le h32 (Nat.pow_le_pow_right (by decide) hnb)
    have hwrap : (Std.Usize.wrapping_add at_ 32#usize).val =
        (at_.val + 32) % 2 ^ UScalarTy.Usize.numBits := by
      have h32 : (32#usize).val = 32 := by simp
      have h1 : (Std.Usize.wrapping_add at_ 32#usize).val =
          (at_.val + (32#usize).val) % 2 ^ UScalarTy.Usize.numBits :=
        BitVec.toNat_add at_.bv (32#usize).bv
      rw [h1, h32]
    have hlt : at_.val < 2 ^ UScalarTy.Usize.numBits := at_.bv.isLt
    have hle : at_.val ≤ (Std.Usize.wrapping_add at_ 32#usize).val := hcond.1
    have hno_wrap : at_.val + 32 < 2 ^ UScalarTy.Usize.numBits := by
      by_contra hge
      have hge' : 2 ^ UScalarTy.Usize.numBits ≤ at_.val + 32 := Nat.le_of_not_lt hge
      have hmod : (at_.val + 32) % 2 ^ UScalarTy.Usize.numBits =
          at_.val + 32 - 2 ^ UScalarTy.Usize.numBits := by
        rw [Nat.mod_eq_sub_mod hge', Nat.mod_eq_of_lt (by omega)]
      rw [hwrap, hmod] at hle
      omega
    have hend : (Std.Usize.wrapping_add at_ 32#usize).val = at_.val + 32 := by
      rw [hwrap, Nat.mod_eq_of_lt hno_wrap]
    have hlen_le : at_.val + 32 ≤ slot.val.length := by
      have h2 : (Std.Usize.wrapping_add at_ 32#usize).val ≤ slot.length := hcond.2
      simpa [Slice.length, hend] using h2
    simp [List.slice, hend]
    omega
  · have hnone := res_ok_inj hget
    cases hnone

/-- If `Slice.index` with `Range` `{ start := a, end := b }` returns `ok s`, then `s.val.length = b.val - a.val`. -/
theorem slice_index_range_len (src s : Slice U8) (a b : Usize)
    (hidx : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      src { start := a, «end» := b } = ok s) :
    s.val.length = b.val - a.val := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at hidx
  split at hidx
  · rename_i hcond
    have hs := (res_ok_inj hidx).symm
    subst hs
    have h1 : a.val ≤ b.val := hcond.1
    have h2 : b.val ≤ src.val.length := hcond.2
    simp [List.slice]
    omega
  · simp at hidx

/-- If `Slice.index` with `RangeTo` `{ end := b }` returns `ok s`, then `s.val.length = b.val`. -/
theorem slice_index_rangeTo_len (src s : Slice U8) (b : Usize)
    (hidx : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      src { «end» := b } = ok s) :
    s.val.length = b.val := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index] at hidx
  split at hidx
  · rename_i hcond
    have hs := (res_ok_inj hidx).symm
    subst hs
    have h2 : b.val ≤ src.val.length := hcond
    simp [List.slice]
    omega
  · simp at hidx

/-- If `Vec.index` with `Range` `{ start := a, end := b }` returns `ok s`, then `s.val.length = b.val - a.val`. -/
theorem vec_index_range_len (v : alloc.vec.Vec U8) (s : Slice U8) (a b : Usize)
    (hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      v { start := a, «end» := b } = ok s) :
    s.val.length = b.val - a.val := by
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at hidx
  split at hidx
  · rename_i hcond
    have hs := (res_ok_inj hidx).symm
    subst hs
    have h1 : a.val ≤ b.val := hcond.1
    have h2 : b.val ≤ v.slice.length := hcond.2
    simp [List.slice] at h2 ⊢
    omega
  · simp at hidx

end PTOP.R2L.Fix32Core
end
