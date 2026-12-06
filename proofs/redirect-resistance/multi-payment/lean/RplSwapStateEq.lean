import RplOracleStateLaws
import RplEffectiveReadback

/-! Generic state-equivalence lemmas for whole-call `SwapClose`:
1. Exact characterization of `plift` result, patches, and read set under `PTrace.runFrom`.
2. Exact formula for `effective (install owner ps s).1.patches H q`.
3. `viewEq_install_vs_read_install`: `ViewEq` between `RP` (which installs `P_full`)
   and `RP_L` (which reads `swapped` from `H2` and installs `P_nontree`).
4. `traceQueries_readTasks`: `readTasks` queries the exact task addresses of `old`
   whenever `H` answers each task with `old`'s target label. -/
noncomputable section
open Classical
namespace ManySpend.RplSwapStateEq
open HonestCall HonestCall.Rev2 HonestCall.RevPublic AspisRR.RealSwap
open ManySpend.Rpl ManySpend.RplOrdered ManySpend.TraceFold
open PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 800000

def traceQueries {Q A R : Type} (H : Q → A) : Program Q A R → List Q
  | .done _ => []
  | .ask q next => q :: traceQueries H (next (H q))

theorem traceQueries_bind {Q A R S : Type} (H : Q → A)
    (p : Program Q A R) (k : R → Program Q A S) :
    traceQueries H (p.bind k) = traceQueries H p ++ traceQueries H (k (evalProgram H p)) := by
  induction p with
  | done r => rfl
  | ask q next ih =>
    simp only [Program.bind, traceQueries, evalProgram, List.cons_append]
    rw [ih (H q)]

theorem runFrom_bind_result_final
    {Pub Req PubOut Q A Ctx R S : Type} [DecidableEq Q]
    (H : Q → A) (T : PTrace Pub Req PubOut Q A Ctx R)
    (k : R → PTrace Pub Req PubOut Q A Ctx S) (s : OracleState Q A) :
    ((T.bind k).runFrom H s).result =
        ((k ((T.runFrom H s).result)).runFrom H (T.runFrom H s).final).result ∧
      ((T.bind k).runFrom H s).final =
        ((k ((T.runFrom H s).result)).runFrom H (T.runFrom H s).final).final := by
  induction T generalizing s with
  | done r => exact ⟨rfl, rfl⟩
  | read o q next ih => exact ih (effective s.patches H q) { s with reads := (q, o) :: s.reads }
  | mark e next ih => exact ih s
  | program owner p next ih => exact ih (install owner p s).1

theorem runFrom_plift_full
    {Pub Req PubOut Q A Ctx R : Type} [DecidableEq Q]
    (H : Q → A) (o : Origin) (p : Program Q A R) (s : OracleState Q A) :
    let run := (plift (Public := Pub) (Request := Req) (Publication := PubOut) (Ctx := Ctx) o p).runFrom H s
    run.result = evalProgram (effective s.patches H) p ∧
      run.final.patches = s.patches ∧
      (∀ q, findReader run.final.reads q = none ↔
        findReader s.reads q = none ∧ q ∉ traceQueries (effective s.patches H) p) := by
  induction p generalizing s with
  | done r =>
    refine ⟨rfl, rfl, fun q => ?_⟩
    simp [plift, lift, embed, PTrace.runFrom, traceQueries]
  | ask q0 next ih =>
    have hstep := ih (effective s.patches H q0) { s with reads := (q0, o) :: s.reads }
    refine ⟨?_, ?_, fun q => ?_⟩
    · simpa [plift, lift, embed, PTrace.runFrom, evalProgram] using hstep.1
    · simpa [plift, lift, embed, PTrace.runFrom] using hstep.2.1
    · change findReader (PTrace.runFrom H (plift o (next (effective s.patches H q0)))
          { s with reads := (q0, o) :: s.reads }).final.reads q = none ↔ _
      rw [hstep.2.2 q]
      simp only [findReader, traceQueries, List.mem_cons, not_or]
      by_cases hq : q0 = q
      · subst hq; simp
      · simp [hq, Ne.symm hq]

theorem effective_step_at {Q A : Type} [DecidableEq Q]
    (owner : Nat) (e : Q × A) (s : OracleState Q A) (H : Q → A) (q : Q) :
    effective (RevPublic.step owner e s).patches H q =
      if q = e.1 ∧ Free s q then e.2 else effective s.patches H q := by
  by_cases hqe : q = e.1
  · subst hqe
    cases hr : findReader s.reads e.1 with
    | some o => simp [RevPublic.step, classify, hr, Free]
    | none =>
      cases hp : findPatch s.patches e.1 with
      | some p => simp [RevPublic.step, classify, hr, hp, Free]
      | none => simp [RevPublic.step, classify, hr, hp, Free, effective, findPatch]
  · simp only [hqe, false_and, ↓reduceIte]
    cases hc : classify s e.1 with
    | installed =>
      have hne : e.1 ≠ q := Ne.symm hqe
      simp [RevPublic.step, hc, effective, findPatch, hne]
    | readBefore => simp [RevPublic.step, hc]
    | patchedBefore => simp [RevPublic.step, hc]

theorem effective_install_at {Q A : Type} [DecidableEq Q]
    (owner : Nat) (ps : Patch Q A) (s : OracleState Q A) (H : Q → A) (q : Q) :
    effective (install owner ps s).1.patches H q =
      if Free s q then
        match ps.find? (fun e => decide (e.1 = q)) with
        | some e => e.2
        | none => effective s.patches H q
      else
        effective s.patches H q := by
  induction ps generalizing s with
  | nil => simp [install]
  | cons e rest ih =>
    rw [install_cons_state, ih (RevPublic.step owner e s)]
    rw [free_step, effective_step_at]
    simp only [List.find?]
    by_cases hqe : e.1 = q
    · subst hqe
      simp only [decide_true]
      by_cases hf : Free s e.1
      · simp [hf]
      · simp [hf]
    · have hne : q ≠ e.1 := Ne.symm hqe
      by_cases hf : Free s q <;> simp [decide_eq_false hqe, hne, hf]

theorem viewEq_install_vs_read_install {Q A : Type} [DecidableEq Q]
    (i : Nat) (s0 sMid : OracleState Q A) (H1 H2 : Q → A)
    (swapped : List Q) (P_full P_nontree : Patch Q A)
    (hMidPatches : sMid.patches = s0.patches)
    (hMidReads : ∀ q, findReader sMid.reads q = none ↔ findReader s0.reads q = none ∧ q ∉ swapped)
    (hFresh : ∀ q ∈ swapped, Free s0 q)
    (hAgreeOut : ∀ q, q ∉ swapped → H2 q = H1 q)
    (hFullMem : ∀ q, q ∈ P_full.map Prod.fst ↔ q ∈ swapped ∨ q ∈ P_nontree.map Prod.fst)
    (hFullSwapped : ∀ q ∈ swapped, ∀ e ∈ P_full, e.1 = q → e.2 = H2 q)
    (hFullOut : ∀ q, q ∉ swapped →
      (P_full.find? (fun e => decide (e.1 = q))).map Prod.snd =
        (P_nontree.find? (fun e => decide (e.1 = q))).map Prod.snd) :
    ViewEq H1 (install i P_full s0).1 H2 (install i P_nontree sMid).1 := by
  intro q
  have hFreeMid : Free sMid q ↔ Free s0 q ∧ q ∉ swapped := by
    simp only [Free, hMidPatches, hMidReads]
    tauto
  constructor
  · rw [effective_install_at, effective_install_at]
    by_cases hq : q ∈ swapped
    · have hf0 : Free s0 q := hFresh q hq
      have hfm : ¬ Free sMid q := fun h => (hFreeMid.mp h).2 hq
      simp only [hf0, ↓reduceIte, hfm]
      have hmemFull : q ∈ P_full.map Prod.fst := (hFullMem q).mpr (Or.inl hq)
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp hmemFull
      cases hfind : P_full.find? (fun e => decide (e.1 = e0.1)) with
      | none =>
        have := List.find?_eq_none.mp hfind e0 he0
        simp at this
      | some e =>
        dsimp only
        have heMem : e ∈ P_full := List.mem_of_find?_eq_some hfind
        have heEq : e.1 = e0.1 := of_decide_eq_true (List.find?_some (p := fun e : Q × A => decide (e.1 = e0.1)) hfind)
        rw [hFullSwapped e0.1 hq e heMem heEq]
        simp only [effective, hMidPatches, hf0.2]
    · have hfEquiv : Free sMid q ↔ Free s0 q := by rw [hFreeMid]; exact ⟨And.left, fun h => ⟨h, hq⟩⟩
      have hEffBase : effective sMid.patches H2 q = effective s0.patches H1 q := by
        rw [hMidPatches]
        simp only [effective, hAgreeOut q hq]
      rw [hEffBase]
      by_cases hf0 : Free s0 q
      · have hfm : Free sMid q := hfEquiv.mpr hf0
        simp only [hf0, hfm, ↓reduceIte]
        have hOut := hFullOut q hq
        cases h1 : P_full.find? (fun e => decide (e.1 = q)) <;>
        cases h2 : P_nontree.find? (fun e => decide (e.1 = q)) <;>
        simp [h1, h2] at hOut ⊢
        exact hOut
      · have hfm : ¬ Free sMid q := fun h => hf0 (hfEquiv.mp h)
        simp only [hf0, hfm, ↓reduceIte]
  · rw [free_install, free_install, hFreeMid, hFullMem]
    tauto

theorem traceQueries_readTasks (H : Bytes → State) (tasks : List Task)
    (tr old : Slot → State)
    (ordered : Triangular Task.target taskAddress tasks)
    (outside : ∀ c, c ∉ tasks.map Task.target → tr c = old c)
    (answers : ∀ a ∈ tasks, H (taskAddress a old) = old a.target) :
    traceQueries H (readTasks tasks (curryReader tr)) = tasks.map (fun a => taskAddress a old) := by
  induction tasks generalizing tr with
  | nil => rfl
  | cons a rest ih =>
    have hHead : a.address (curryReader tr) = taskAddress a old := by
      have h1 : a.address (curryReader tr) = taskAddress a tr := by
        cases a <;> rfl
      rw [h1]
      apply ordered.1
      intro c hc
      exact outside c hc
    dsimp only [readTasks, traceQueries, List.map_cons]
    rw [hHead, answers a List.mem_cons_self]
    congr 1
    have hset : setLabel (curryReader tr) a.target (old a.target) =
        curryReader (fun c => if c = a.target then old a.target else tr c) := by
      funext b n
      simp [setLabel, curryReader]
    rw [hset]
    apply ih (fun c => if c = a.target then old a.target else tr c) ordered.2
    · intro c hc
      by_cases hca : c = a.target
      · subst hca; simp
      · simp only [if_neg hca]
        exact outside c (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hr
          · exact hca rfl
          · exact hc hr)
    · intro b hb
      exact answers b (List.mem_cons_of_mem a hb)

end ManySpend.RplSwapStateEq
end
#print axioms ManySpend.RplSwapStateEq.runFrom_plift_full
#print axioms ManySpend.RplSwapStateEq.effective_install_at
#print axioms ManySpend.RplSwapStateEq.viewEq_install_vs_read_install
#print axioms ManySpend.RplSwapStateEq.traceQueries_readTasks
