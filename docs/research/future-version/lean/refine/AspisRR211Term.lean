import AspisRR211Gen

/-! Round 211, item 3 (reference run and terminal transfer).

* `finG`, `updRoot`, `refProg ρ D k z`: the reference run from the state `z` with `k` trees to come: the
  stage program `midRef`, the tree replaced by the root `ρ j` of call `j`, ..., the final stage.
  A single program in the oracle monad: no history, no tape, no salt, no table.
* `runRefG_tail`: the last reads of the final stage are the reads of the verifier on the outcome.
* `terminal_transfer`: let `Lf` be a log whose last entries are the verifier's reads on the outcome `o`,
  consistent with an oracle `K'`, and with no `danger` input; let `Lr` be `Lf` with `danger` entries
  inserted. If every query that supplies a label is a `danger` input, then the terminal replay of the
  round-64 first-bad event on `Lr` (the whole log, outcome `o`) does not occur.
No restriction on what the adversary submits or queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round211
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree AspisRR.Round186
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round197
open AspisRR.Round198 AspisRR.Round199 AspisRR.Round201 AspisRR.Round202 AspisRR.Round203
open AspisRR.Round207 AspisRR.Round208 AspisRR.Round209 AspisRR.Round210
attribute [local instance] Classical.propDecidable

def finG (D : LiteralByteProtocol.Decoder) : StR → Program Bytes State (Outcome × Bool)
  | .fresh C j xs hs q => runRefG D C j xs hs q
  | .ready f j xs hs q => runRefG D (.call f) j xs hs q
  | .after f j xs hs q root =>
      bind (postRef root) (fun r =>
        runRefG D (f r) (j+1) (Round155.fixedPublic :: xs) (Round155.fixedPublic :: hs) q)

/-- The tree of call `j` is replaced by its root `ρ j`. -/
def updRoot (ρ : Nat → State) : StR → StR
  | .ready f j xs hs q => .after f j xs hs q (ρ j)
  | z => z

def refProg (ρ : Nat → State) (D : LiteralByteProtocol.Decoder) :
    Nat → StR → Program Bytes State (Outcome × Bool)
  | 0, z => finG D z
  | k+1, z => bind (midRef z) (fun z' => refProg ρ D k (updRoot ρ z'))

theorem vt_result (D : LiteralByteProtocol.Decoder) (o : Outcome) (K : Bytes → State) :
    (eval K (Vt D o)).2.1 = o := by
  simp only [Vt, eval_bind, eval]

theorem runRefG_tail (D : LiteralByteProtocol.Decoder) (K : Bytes → State) :
    ∀ {n : Nat} (C : CampN n) (j : Nat) (xs hs : List Public) (q : Nat),
      ∃ P : List (Bytes × State), (eval K (runRefG D C j xs hs q)).1 =
        P ++ (eval K (Vt D (eval K (runRefG D C j xs hs q)).2.1)).1
  | _, .submit P', j, xs, hs, q => by
      refine ⟨(eval K (subRef P' j xs hs q)).1, ?_⟩
      simp only [runRefG, eval_bind, vt_result]
  | _, .ask a f, j, xs, hs, q => by
      obtain ⟨P, hP⟩ := runRefG_tail D K (f (K a)) j xs hs (q+1)
      refine ⟨(a, K a) :: P, ?_⟩
      simp only [runRefG, eval]
      rw [hP]
      rfl
  | _, .call f, j, xs, hs, q => by
      simp only [runRefG]
      exact runRefG_tail D K (f none) (j+1) xs hs q

theorem terminal_transfer (danger : Bytes → Prop) {m : Nat} (labels : Fin m → State)
    (hlab : ∀ (input : Bytes) (j : Fin m), Round56.SuppliedLabel input (labels j) → danger input)
    (D : LiteralByteProtocol.Decoder) (Lr Lf A : List (Bytes × State)) (K' : Bytes → State)
    (o : Outcome) (b : Bool)
    (hIns : InsRel (fun e => danger e.1) Lf Lr)
    (hLf : Lf = A ++ (eval K' (Vt D o)).1)
    (hcons : ∀ q ∈ Lf, q.2 = K' q.1) (hsafe : ∀ q ∈ Lf, ¬ danger q.1) :
    ¬ terminalFirstBadN labels D (Lr, (o, b), [], []) := by
  rintro ⟨input, answer, hmem, j, hj⟩
  have hV : AspisRR.experiment D AspisR33.dV_aspisR33 (Program.done o) = Vt D o := rfl
  have hmem' : (input, answer) ∈
      (eval (OracleProgramReplay.oracleOf Lr) (Vt D o)).1 := by
    unfold Round64.terminal Round56.oracle at hmem
    exact hV ▸ hmem
  set Or := OracleProgramReplay.oracleOf Lr with hOr
  set Of := OracleProgramReplay.oracleOf Lf with hOf
  have hagree : ∀ a, ¬ danger a → Or a = Of a := by
    intro a ha
    have := insrel_cacheWrites danger hIns emptyTable emptyTable (fun _ _ => rfl) a ha
    simp only [hOr, hOf, OracleProgramReplay.oracleOf]
    exact congrArg (fun r => r.getD default) this
  have hvt : ∀ e ∈ (eval K' (Vt D o)).1, e ∈ Lf := by
    intro e he
    rw [hLf]
    exact List.mem_append_right _ he
  have hfO : eval Of (Vt D o) = eval K' (Vt D o) := by
    refine Round182.eval_agrees_on_log _ K' Of (fun e he => ?_)
    exact OracleProgramReplay.oracleOf_eq K' Lf hcons e.1
      (List.mem_map.2 ⟨e, hvt e he, rfl⟩)
  have hsafe' : ∀ e ∈ (eval Of (Vt D o)).1, ¬ danger e.1 := by
    intro e he
    rw [hfO] at he
    exact hsafe e (hvt e he)
  have hr : eval Or (Vt D o) = eval Of (Vt D o) :=
    eval_agree_danger danger (Vt D o) Or Of hagree hsafe'
  rw [hr] at hmem'
  have hin : (input, answer) ∈ Lf := hvt _ (hfO ▸ hmem')
  exact hsafe _ hin (hlab input j hj)

#print axioms vt_result
#print axioms runRefG_tail
#print axioms terminal_transfer
end AspisRR.Round211
end
