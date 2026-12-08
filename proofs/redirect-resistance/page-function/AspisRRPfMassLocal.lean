import AspisRRSeam3Generic

/-! # AspisRRPfMassLocal — Generic raw-execution localization for `ProgrammingFailure`

No `coalesce` / `eraseDups`: works directly on `simJournal` (`pexecution ... .simulated`).
1. `install_drop_cases_raw`: a dropped patch in raw `install owner pts s` implies either
   an address of `pts` was already in `s.reads` or `s.patches`, or `(pts.map Prod.fst).Nodup` fails.
2. `runFrom_reads_subset_raw_or_patches`: every read recorded in `(T.runFrom H s).final.reads`
   was either already in `s.reads`, a raw oracle read in `rawReadAddrs H T s`, or an address
   installed in `(T.runFrom H s).final.patches`.
3. `pf_localize_raw`: under `CallsBelow calls C`, `ProgrammingFailure (simJournal T Env ctx C d)`
   localizes to an ordinal `owner : Fin calls` reached and allowed by `callPrefixRun`, whose
   `preTrace` installation fails (`z.1 ∈ reads ∨ z.1 ∈ patches ∨ ¬ Nodup`).
4. `runFrom_plift_reads_eq`: tracks the exact reads added by `plift o prog`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRR.PfMass.Local

open Classical
open HonestCall HonestCall.Rev2
open AspisRR.RealSimSplit AspisRR.RealHidden AspisRR.RealSwap
open AspisRR.Seam.Generic AspisRR.Seam3.Generic

section Generic
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q]

/-! ### 1. Raw `install` drop cases -/

theorem findReader_mem_map_fst (rs : List (Q × Origin)) (q : Q) (o : Origin)
    (h : findReader rs q = some o) : q ∈ rs.map Prod.fst := by
  induction rs with
  | nil => simp [findReader] at h
  | cons p rest ih =>
    simp only [findReader] at h
    by_cases hp : p.1 = q
    · subst hp; exact List.mem_cons_self
    · rw [if_neg hp] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem findPatch_mem_map_fst (ps : List (Q × A × Nat)) (q : Q) (v : A × Nat)
    (h : findPatch ps q = some v) : q ∈ ps.map Prod.fst := by
  induction ps with
  | nil => simp [findPatch] at h
  | cons p rest ih =>
    simp only [findPatch] at h
    by_cases hp : p.1 = q
    · subst hp; exact List.mem_cons_self
    · rw [if_neg hp] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem classify_ne_installed (s : OracleState Q A) (q : Q)
    (hne : classify s q ≠ .installed) :
    q ∈ s.reads.map Prod.fst ∨ q ∈ s.patches.map Prod.fst := by
  unfold classify at hne
  cases hr : findReader s.reads q with
  | some o => exact Or.inl (findReader_mem_map_fst s.reads q o hr)
  | none =>
    rw [hr] at hne
    cases hp : findPatch s.patches q with
    | some v => exact Or.inr (findPatch_mem_map_fst s.patches q v hp)
    | none => rw [hp] at hne; exact absurd rfl hne

/-- In raw (non-coalescing) `install`, a dropped patch implies either a point of `pts` hits
`s.reads` or `s.patches`, or `pts` contains a duplicate address (`¬ (pts.map Prod.fst).Nodup`). -/
theorem install_drop_cases_raw (owner : Nat) :
    ∀ (pts : Patch Q A) (s : OracleState Q A) (o : Nat) (q : Q) (a : A) (out : PatchOutcome),
      Aux.patch o q a out ∈ (install owner pts s).2 →
      out ≠ .installed →
      (∃ z ∈ pts, z.1 ∈ s.reads.map Prod.fst ∨ z.1 ∈ s.patches.map Prod.fst) ∨
        ¬ (pts.map Prod.fst).Nodup
  | [], _, _, _, _, _, hm, _ => by simp [install] at hm
  | (q0, a0) :: rest, s, o, q, a, out, hm, hne => by
    simp only [install] at hm
    cases hc : classify s q0 with
    | readBefore r =>
      left
      exact ⟨(q0, a0), List.mem_cons_self, classify_ne_installed s q0 (by rw [hc]; intro h; cases h)⟩
    | patchedBefore p =>
      left
      exact ⟨(q0, a0), List.mem_cons_self, classify_ne_installed s q0 (by rw [hc]; intro h; cases h)⟩
    | installed =>
      simp only [hc, List.mem_cons] at hm
      rcases hm with heq | htail
      · cases heq; exact absurd rfl hne
      · rcases install_drop_cases_raw owner rest { s with patches := (q0, a0, owner) :: s.patches }
          o q a out htail hne with ⟨z, hz, hhit⟩ | hnd
        · rcases hhit with hr | hp
          · left; exact ⟨z, List.mem_cons_of_mem _ hz, Or.inl hr⟩
          · simp only [List.map_cons, List.mem_cons] at hp
            rcases hp with hq0 | hp'
            · right
              simp only [List.map_cons, List.nodup_cons, not_and]
              intro hnotmem _
              exact hnotmem (List.mem_map.mpr ⟨z, hz, hq0⟩)
            · left; exact ⟨z, List.mem_cons_of_mem _ hz, Or.inr hp'⟩
        · right
          simp only [List.map_cons, List.nodup_cons, not_and]
          intro _ hnd'; exact hnd hnd'

theorem install_mem_owner (owner : Nat) :
    ∀ (pts : Patch Q A) (s : OracleState Q A) (o : Nat) (q : Q) (a : A) (out : PatchOutcome),
      Aux.patch o q a out ∈ (install owner pts s).2 → o = owner
  | [], _, _, _, _, _, hm => by simp [install] at hm
  | (q0, a0) :: rest, s, o, q, a, out, hm => by
    simp only [install] at hm
    cases hc : classify s q0 <;> simp only [hc, List.mem_cons] at hm
    · rcases hm with heq | htail
      · cases heq; rfl
      · exact install_mem_owner owner rest _ o q a out htail
    · rcases hm with heq | htail
      · cases heq; rfl
      · exact install_mem_owner owner rest _ o q a out htail
    · rcases hm with heq | htail
      · cases heq; rfl
      · exact install_mem_owner owner rest _ o q a out htail

theorem install_patches_subset (owner : Nat) :
    ∀ (pts : Patch Q A) (s : OracleState Q A) (q : Q),
      q ∈ s.patches.map Prod.fst → q ∈ (install owner pts s).1.patches.map Prod.fst
  | [], _, _, hq => hq
  | (q0, a0) :: rest, s, q, hq => by
    simp only [install]
    cases hc : classify s q0
    · exact install_patches_subset owner rest _ q (List.mem_cons_of_mem _ hq)
    · exact install_patches_subset owner rest _ q hq
    · exact install_patches_subset owner rest _ q hq

theorem runFrom_patches_mono (H : Q → A) {R : Type}
    (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ (s : OracleState Q A) (q : Q),
      q ∈ s.patches.map Prod.fst → q ∈ (T.runFrom H s).final.patches.map Prod.fst := by
  induction T with
  | done r => intro s q hq; exact hq
  | read o q0 next ih =>
    intro s q hq
    exact ih (effective s.patches H q0) { s with reads := (q0, o) :: s.reads } q hq
  | mark e next ih =>
    intro s q hq
    exact ih s q hq
  | program owner p next ih =>
    intro s q hq
    exact ih (install owner p s).1 q (install_patches_subset owner p s q hq)

/-! ### 2. Every read in `(T.runFrom H s).final.reads` is initial, raw, or already patched -/

theorem install_reads_eq (owner : Nat) :
    ∀ (pts : Patch Q A) (s : OracleState Q A),
      (install owner pts s).1.reads = s.reads
  | [], _ => rfl
  | (q0, a0) :: rest, s => by
    simp only [install]
    cases classify s q0 <;> exact install_reads_eq owner rest _

theorem runFrom_reads_subset_raw_or_patches (H : Q → A) {R : Type}
    (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ (s : OracleState Q A) (q : Q),
      q ∈ (T.runFrom H s).final.reads.map Prod.fst →
      q ∈ s.reads.map Prod.fst ∨ q ∈ rawReadAddrs H T s ∨
        q ∈ (T.runFrom H s).final.patches.map Prod.fst := by
  induction T with
  | done r =>
    intro s q hq; exact Or.inl hq
  | read o q0 next ih =>
    intro s q hq
    dsimp only [PTrace.runFrom] at hq ⊢
    have hrec := ih (effective s.patches H q0) { s with reads := (q0, o) :: s.reads } q hq
    rcases hrec with h1 | h2 | h3
    · simp only [List.map_cons, List.mem_cons] at h1
      rcases h1 with rfl | hs
      · cases hf : findPatch s.patches q with
        | none =>
          right; left
          simp only [rawReadAddrs, hf]
          exact List.mem_cons_self
        | some v =>
          right; right
          exact runFrom_patches_mono H (next (effective s.patches H q))
            { s with reads := (q, o) :: s.reads } q (findPatch_mem_map_fst s.patches q v hf)
      · exact Or.inl hs
    · right; left
      dsimp only [rawReadAddrs]
      cases hf : findPatch s.patches q0
      · exact List.mem_cons_of_mem _ h2
      · exact h2
    · exact Or.inr (Or.inr h3)
  | mark e next ih =>
    intro s q hq
    exact ih s q hq
  | program owner p next ih =>
    intro s q hq
    have h := ih (install owner p s).1 q hq
    rw [install_reads_eq] at h
    exact h

theorem callPrefixRun_reads_subset_raw_or_patches
    (T : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (Env : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (k : Nat) (d : Draw Secrets Q A Seed) (q : Q)
    (hq : q ∈ (callPrefixRun T Env ctx C k d).final.reads.map Prod.fst) :
    q ∈ callPrefixRawReads T Env ctx C k d ∨
      q ∈ (callPrefixRun T Env ctx C k d).final.patches.map Prod.fst := by
  have h := runFrom_reads_subset_raw_or_patches d.oracle
    (pre T Env d k C ctx T.base.initial T.base.simInitial 0 0 0) OracleState.empty q hq
  rcases h with h0 | h1 | h2
  · simp [OracleState.empty] at h0
  · exact Or.inl h1
  · exact Or.inr h2

/-! ### 3. `plift` reads, patches, and result -/

theorem runFrom_plift_patches_eq {R : Type} (o : Origin) (p : HonestCall.Program Q A R)
    (H : Q → A) (s : OracleState Q A) :
    ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o p).runFrom H s).final.patches =
      s.patches := by
  induction p generalizing s with
  | done r => rfl
  | ask q next ih =>
    simpa only [plift, lift, embed, PTrace.runFrom] using
      ih (effective s.patches H q) { s with reads := (q, o) :: s.reads }

theorem runFrom_plift_result_eq {R : Type} (o : Origin) (p : HonestCall.Program Q A R)
    (H : Q → A) (s : OracleState Q A) :
    ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o p).runFrom H s).result =
      (progEval (effective s.patches H) p).2 := by
  induction p generalizing s with
  | done r => rfl
  | ask q next ih =>
    simpa only [plift, lift, embed, PTrace.runFrom, progEval] using
      ih (effective s.patches H q) { s with reads := (q, o) :: s.reads }

theorem runFrom_plift_reads_mem {R : Type} (o : Origin) (p : HonestCall.Program Q A R)
    (H : Q → A) (s : OracleState Q A) (q : Q) :
    q ∈ ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o p).runFrom H s).final.reads.map Prod.fst ↔
      q ∈ (progEval (effective s.patches H) p).1.map Prod.fst ∨ q ∈ s.reads.map Prod.fst := by
  induction p generalizing s with
  | done r =>
    simp [plift, lift, embed, PTrace.runFrom, progEval]
  | ask q0 next ih =>
    change q ∈ ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
      o (next (effective s.patches H q0))).runFrom H { s with reads := (q0, o) :: s.reads }).final.reads.map Prod.fst ↔ _
    rw [ih (effective s.patches H q0) { s with reads := (q0, o) :: s.reads }]
    simp only [progEval, List.map_cons, List.mem_cons]
    tauto

/-! ### 4. Raw localization of `ProgrammingFailure` on `simJournal` -/

private theorem auxOf_append_local (l1 l2 : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    auxOf (l1 ++ l2) = auxOf l1 ++ auxOf l2 := by
  induction l1 with
  | nil => rfl
  | cons x l1 ih => cases x <;> simp [auxOf, ih]

private theorem auxOf_map_inr_local (l : List (Aux Q A)) :
    auxOf (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
      (l.map Sum.inr) = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [auxOf, ih]

private theorem runFrom_embed_no_patch {R : Type} (t : Trace Public Request Publication Q A Ctx R)
    (H : Q → A) (s : OracleState Q A) (k : Nat) (q : Q) (a : A) (out : PatchOutcome) :
    Aux.patch k q a out ∉ auxOf ((embed t).runFrom H s).journal := by
  induction t generalizing s with
  | done r => simp [embed, PTrace.runFrom, auxOf]
  | read o q0 next ih =>
    simp only [embed, PTrace.runFrom]
    cases hf : findPatch s.patches q0 with
    | none => simpa only [hf, List.nil_append, auxOf] using ih _ _
    | some v =>
      simp only [hf, List.cons_append, List.nil_append, auxOf, List.mem_cons, reduceCtorEq, false_or]
      exact ih _ _
  | mark e next ih =>
    simp only [embed, PTrace.runFrom, auxOf]
    exact ih _

private theorem runFrom_preTrace_no_patch_local
    (T : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (i : Nat) (c : Ctx) (r : Request) (x : Public) (ss : SimStore) (sc cc : Seed)
    (H : Q → A) (s : OracleState Q A) (k : Nat) (q : Q) (a : A) (out : PatchOutcome) :
    Aux.patch k q a out ∉ auxOf ((preTrace T i c r x ss sc cc).runFrom H s).journal := by
  simp only [preTrace, PTrace.runFrom, runFrom_bind, auxOf, auxOf_append_local, List.mem_append, not_or]
  exact ⟨runFrom_embed_no_patch _ _ _ _ _ _ _, runFrom_embed_no_patch _ _ _ _ _ _ _⟩

private theorem runFrom_pchecked_patch_owner
    (T : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (d : Draw Secrets Q A Seed) (i : Nat) (c : Ctx) (r : Request) (st : Store) (ss : SimStore)
    (H : Q → A) (s : OracleState Q A) (k : Nat) (q : Q) (a : A) (out : PatchOutcome)
    (hm : Aux.patch k q a out ∈ auxOf ((pcheckedCall T .simulated d i c r st ss).runFrom H s).journal) :
    k = i := by
  simp only [pcheckedCall] at hm
  split_ifs at hm
  · rw [simPhaseCall_eq] at hm
    simp only [PTrace.runFrom, runFrom_bind, auxOf, auxOf_append_local, auxOf_map_inr_local,
      List.mem_append, List.not_mem_nil, or_false] at hm
    rcases hm with hpre | hins
    · exact absurd hpre (runFrom_preTrace_no_patch_local T i c r _ ss _ _ H s k q a out)
    · exact install_mem_owner i _ _ k q a out hins
  · simp [PTrace.runFrom, auxOf] at hm

private theorem pscheduled_patch_owners_in
    (T : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (Env : Environment Public Witness Publication Q A Ctx Seed) (d : Draw Secrets Q A Seed)
    (ok : Nat → Prop) (C : Campaign Public Witness Request Publication Q A Ctx) (H : Q → A) :
    ∀ c st ss i j o (s : OracleState Q A),
      CallsOK ok C i →
      ∀ k q a out, Aux.patch k q a out ∈
        auxOf ((pscheduled T Env (fun _ => .simulated) d C c st ss i j o).runFrom H s).journal →
      ok k := by
  induction C with
  | stop b => intro _ _ _ _ _ _ _ _ _ _ _ _ hm; simp [pscheduled, PTrace.runFrom, auxOf] at hm
  | ask q0 next ih =>
    intro c st ss i j o s hok k q a out hm
    simp only [pscheduled, PTrace.runFrom] at hm
    cases hf : findPatch s.patches q0 with
    | none =>
      simp only [hf, List.nil_append, auxOf] at hm
      exact ih _ _ _ _ _ _ _ _ (hok _) k q a out hm
    | some v =>
      simp only [hf, List.cons_append, List.nil_append, auxOf, List.mem_cons, reduceCtorEq, false_or] at hm
      exact ih _ _ _ _ _ _ _ _ (hok _) k q a out hm
  | call r deliver next ih =>
    intro c st ss i j o s hok k q a out hm
    simp only [pscheduled, runFrom_bind, PTrace.runFrom, auxOf, auxOf_append_local, List.mem_append] at hm
    rcases hm with hc | hrest
    · rw [runFrom_pchecked_patch_owner T d i c r st ss H s k q a out hc]
      exact hok.1
    · exact ih _ _ _ _ _ _ _ _ (hok.2 _) k q a out hrest
  | prove x w next ih =>
    intro c st ss i j o s hok k q a out hm
    simp only [pscheduled, runFrom_bind, PTrace.runFrom, auxOf, auxOf_append_local, List.mem_append] at hm
    rcases hm with hex | hrest
    · exact absurd hex (runFrom_embed_no_patch _ _ _ _ _ _ _)
    · exact ih _ _ _ _ _ _ _ _ (hok _) k q a out hrest
  | submit code next ih =>
    intro c st ss i j o s hok k q a out hm
    simp only [pscheduled, runFrom_bind, PTrace.runFrom, auxOf, auxOf_append_local, List.mem_append] at hm
    rcases hm with h1 | h2 | h3
    · exact absurd h1 (runFrom_embed_no_patch _ _ _ _ _ _ _)
    · exact absurd h2 (runFrom_embed_no_patch _ _ _ _ _ _ _)
    · exact ih _ _ _ _ _ _ _ _ (hok _) k q a out h3
  | advance proposed next ih =>
    intro c st ss i j o s hok k q a out hm
    simp only [pscheduled, PTrace.runFrom, auxOf] at hm
    exact ih _ _ _ _ _ _ _ hok k q a out hm

private theorem pre_no_patch_eq
    (T : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (Env : Environment Public Witness Publication Q A Ctx Seed) (d : Draw Secrets Q A Seed) (k : Nat)
    (C : Campaign Public Witness Request Publication Q A Ctx) (H : Q → A) :
    ∀ c st ss i j o (s : OracleState Q A), i ≤ k →
      ∀ q a out, Aux.patch k q a out ∉
        auxOf ((pre T Env d k C c st ss i j o).runFrom H s).journal := by
  induction C with
  | stop b => intro _ _ _ _ _ _ _ _ _ _ _; simp [pre, PTrace.runFrom, auxOf]
  | ask q0 next ih =>
    intro c st ss i j o s hi q a out
    simp only [pre, PTrace.runFrom]
    cases hf : findPatch s.patches q0 with
    | none => simpa only [hf, List.nil_append, auxOf] using ih _ _ _ _ _ _ _ _ hi q a out
    | some v =>
      simp only [hf, List.cons_append, List.nil_append, auxOf, List.mem_cons, reduceCtorEq, false_or]
      exact ih _ _ _ _ _ _ _ _ hi q a out
  | call r deliver next ih =>
    intro c st ss i j o s hi q a out
    by_cases hik : i = k
    · simp [pre, hik, PTrace.runFrom, auxOf]
    · simp only [pre, if_neg hik, runFrom_bind, PTrace.runFrom, auxOf, auxOf_append_local,
        List.mem_append, not_or]
      exact ⟨fun hm => hik (runFrom_pchecked_patch_owner T d i c r st ss H s k q a out hm).symm,
        ih _ _ _ _ _ _ _ _ (by omega) q a out⟩
  | prove x w next ih =>
    intro c st ss i j o s hi q a out
    simp only [pre, runFrom_bind, PTrace.runFrom, auxOf, auxOf_append_local, List.mem_append, not_or]
    exact ⟨runFrom_embed_no_patch _ _ _ _ _ _ _, ih _ _ _ _ _ _ _ _ hi q a out⟩
  | submit code next ih =>
    intro c st ss i j o s hi q a out
    simp only [pre, runFrom_bind, PTrace.runFrom, auxOf, auxOf_append_local, List.mem_append, not_or]
    exact ⟨runFrom_embed_no_patch _ _ _ _ _ _ _, runFrom_embed_no_patch _ _ _ _ _ _ _,
      ih _ _ _ _ _ _ _ _ hi q a out⟩
  | advance proposed next ih =>
    intro c st ss i j o s hi q a out
    simp only [pre, PTrace.runFrom, auxOf]
    exact ih _ _ _ _ _ _ _ hi q a out

private theorem pscheduled_no_patch_lt
    (T : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (Env : Environment Public Witness Publication Q A Ctx Seed) (d : Draw Secrets Q A Seed) (k : Nat)
    (C : Campaign Public Witness Request Publication Q A Ctx) (H : Q → A) :
    ∀ c st ss i j o (s : OracleState Q A), k < i →
      ∀ q a out, Aux.patch k q a out ∉
        auxOf ((pscheduled T Env (fun _ => .simulated) d C c st ss i j o).runFrom H s).journal := by
  intro c st ss i j o s hi q a out hm
  have hok := pscheduled_patch_owners_in T Env d (fun m => i ≤ m) C H c st ss i j o s
    (callsOK_all (fun m => i ≤ m) C i (fun _ h => h)) k q a out hm
  omega

/-- Generic raw-execution localization for `ProgrammingFailure` on `simJournal`:
every dropped patch belongs to some call `owner : Fin calls` reached and allowed by
`callPrefixRun`, and causes a drop in `install owner zPre.result.1.2 zPre.final`. -/
theorem pf_localize_raw
    (T : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (Env : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (calls : Nat) (C : Campaign Public Witness Request Publication Q A Ctx)
    (hCalls : CallsBelow calls C)
    (d : Draw Secrets Q A Seed)
    (hpf : ProgrammingFailure (simJournal T Env ctx C d)) :
    ∃ (owner : Fin calls)
      (h : Halt Public Witness Request Publication Q A Ctx Store SimStore),
      let z := callPrefixRun T Env ctx C owner.val d
      let x := T.base.publicOf d.family h.c h.r
      let zPre := (preTrace T owner.val h.c h.r x h.ss (d.simSamplerCoins owner.val)
        (d.simCodeCoins owner.val)).runFrom d.oracle z.final
      z.result = .inr h ∧
      @decide (T.base.allowed h.c h.r) (T.base.allowedDecidable h.c h.r) = true ∧
      ((∃ e ∈ zPre.result.1.2,
          e.1 ∈ zPre.final.reads.map Prod.fst ∨ e.1 ∈ zPre.final.patches.map Prod.fst) ∨
        ¬ (zPre.result.1.2.map Prod.fst).Nodup) := by
  obtain ⟨owner, q, a, out, hm, hne⟩ := hpf
  have hlt : owner < calls :=
    pscheduled_patch_owners_in T Env d (fun i => i < calls) C d.oracle
      ctx T.base.initial T.base.simInitial 0 0 0 OracleState.empty hCalls owner q a out hm
  let z := callPrefixRun T Env ctx C owner d
  have hnotpre : Aux.patch owner q a out ∉ auxOf z.journal :=
    pre_no_patch_eq T Env d owner C d.oracle ctx T.base.initial T.base.simInitial 0 0 0
      OracleState.empty (Nat.zero_le owner) q a out
  have hsplit : simJournal T Env ctx C d =
      z.journal ++ ((cont T Env d owner z.result).runFrom d.oracle z.final).journal := by
    unfold simJournal
    rw [exec_split T Env ctx C d owner]
    rfl
  rw [hsplit, auxOf_append_local, List.mem_append] at hm
  have hcont : Aux.patch owner q a out ∈
      auxOf ((cont T Env d owner z.result).runFrom d.oracle z.final).journal := by
    rcases hm with hpre | hc
    · exact absurd hpre hnotpre
    · exact hc
  cases hres : z.result with
  | inl res =>
    rw [hres] at hcont
    simp [cont, PTrace.runFrom, auxOf] at hcont
  | inr h =>
    cases hal : @decide (T.base.allowed h.c h.r) (T.base.allowedDecidable h.c h.r) with
    | false =>
      rw [hres] at hcont
      simp only [cont, pscheduled, pcheckedCall, hal, Bool.false_eq_true, ↓reduceIte,
        PTrace.runFrom, runFrom_bind, auxOf, auxOf_append_local, List.nil_append] at hcont
      exact absurd hcont
        (pscheduled_no_patch_lt T Env d owner _ d.oracle h.c h.st h.ss (owner + 1) h.j h.o
          z.final (Nat.lt_succ_self owner) q a out)
    | true =>
      have hJ := simJournal_at_call_allowed T Env ctx C owner d h hres hal
      dsimp only at hJ
      have hm_orig : Aux.patch owner q a out ∈ auxOf (simJournal T Env ctx C d) := by
        rw [hsplit, auxOf_append_local, List.mem_append]; exact Or.inr hcont
      rw [hJ] at hm_orig
      simp only [List.append_assoc, auxOf_append_local, auxOf, auxOf_map_inr_local, List.mem_append,
        List.not_mem_nil, or_false, false_or] at hm_orig
      have hins : Aux.patch owner q a out ∈
          (install owner
            ((preTrace T owner h.c h.r (T.base.publicOf d.family h.c h.r) h.ss
              (d.simSamplerCoins owner) (d.simCodeCoins owner)).runFrom d.oracle z.final).result.1.2
            ((preTrace T owner h.c h.r (T.base.publicOf d.family h.c h.r) h.ss
              (d.simSamplerCoins owner) (d.simCodeCoins owner)).runFrom d.oracle z.final).final).2 := by
        rcases hm_orig with h1 | h2 | h3 | h4
        · exact absurd h1 hnotpre
        · exact absurd h2 (runFrom_preTrace_no_patch_local T owner h.c h.r _ h.ss _ _ d.oracle z.final owner q a out)
        · exact h3
        · exact absurd h4
            (pscheduled_no_patch_lt T Env d owner _ d.oracle h.c h.st _ (owner + 1) h.j h.o _
              (Nat.lt_succ_self owner) q a out)
      refine ⟨⟨owner, hlt⟩, h, hres, hal, ?_⟩
      exact install_drop_cases_raw owner _ _ owner q a out hins hne

end Generic

end AspisRR.PfMass.Local

#check @AspisRR.PfMass.Local.install_drop_cases_raw
#check @AspisRR.PfMass.Local.callPrefixRun_reads_subset_raw_or_patches
#check @AspisRR.PfMass.Local.pf_localize_raw
#print axioms AspisRR.PfMass.Local.pf_localize_raw
