import AspisRR205View
import AspisRR199Touch

/-! Round 205, item 1(a): the chain log before stage `m` does not depend on call `m`'s label
block on the no-touch branch.

* `eval_agree`: a program evaluated on two oracles that agree on every address read by the
  first evaluation has the same evaluation.
* `chain_ref`: for `GoodTape`, injective salts and no `TouchLab` of call `m` under the label
  vector `lb`, the program `chainPre` of `m` stages (at the start state of `genN_chain`) has
  the same evaluation (log, last state and last stage output) on the staged oracle `Kl lb` as
  on the staged oracle with call `m`'s label block replaced by any block `c`, in particular
  by the zero block of round 198's `viewRef`.
* `chain_ref_log`: the log of the chain before the tree of stage `m + 1` is round 198's
  reference view followed by the sampler segment, and the cache of the chain at that point is
  `cacheWrites` of it: the same run described by `chain_prefix_log` and by `viewRef`.
No tape, campaign or label vector is restricted beyond `GoodTape`, injectivity and the stated
no-touch event. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round205
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round198 AspisRR.Round199
open AspisRR.Round201 AspisRR.Round202 AspisRR.Round204
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

theorem eval_agree {O : Type} (p : Program Bytes State O) :
    ∀ (K K' : Bytes → State), (∀ e ∈ (eval K p).1, K' e.1 = K e.1) → eval K' p = eval K p := by
  induction p with
  | done o => intro K K' _; rfl
  | ask i k ih =>
    intro K K' h
    have hi : K' i = K i := h (i, K i) (List.mem_cons_self)
    have tl := ih (K i) K K' (fun e he => h e (List.mem_cons_of_mem _ he))
    simp only [eval, hi, tl]

/-- The entries of a sampler segment are at derivation addresses or the empty address, never at
a leaf address. -/
theorem sampler_off (tape : Nat → State) (K : Bytes → State) (a : Nat) (e : Bytes × State)
    (he : e ∈ (stepP tape K a).1) (s : State) : e.1 ≠ LA s := by
  unfold stepP at he
  rw [sampleN_eval] at he
  intro eq
  have hl := congrArg List.length eq
  rw [LA_length] at hl
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at he
  rcases he with ⟨z, hz, rfl⟩ | rfl
  · unfold inputsN at hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    rw [deriveN_length] at hl
    omega
  · simp at hl

section Ref
variable {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder) (τ : Fin n → Coord)
  (H : Bytes → State) (m : Fin n)

/-- The program of `m.val` full stages and the stage program of stage `m.val + 1` of `genN`. -/
def PRE (tape : Nat → State) (m : Nat) : Program Bytes State (YS × St) :=
  chainPre TT (midY tape) (addrY tape) updY m
    (St.fresh C 0 [] [] 0 Round168.Fixed.initial, [])

theorem chain_ref (hg : GoodTape n (tapeOf τ)) (inj : Function.Injective (tauEquiv n τ).2)
    (lb : Fin n → Fin 262142 → State) (c : Fin 262142 → State)
    (nt : ¬ TouchLab C τ H m lb) :
    eval (Kl τ H (Function.update lb m c)) (PRE C (tapeOf τ) m.val) =
      eval (Kl τ H lb) (PRE C (tapeOf τ) m.val) := by
  apply eval_agree
  intro e he
  have hlog := chain_prefix_log (tapeOf τ) (Kl τ H lb) C m.val m.isLt
  have he' : e ∈ (viewN (tapeOf τ) (Kl τ H lb) C m.val).1 ++ (stepP (tapeOf τ) (Kl τ H lb) m.val).1 := by
    rw [← hlog]; exact he
  rcases List.mem_append.mp he' with hv | hs
  · exact Kst_block_agree τ H m hg inj lb c e.1
      (fun p hp eq => nt ⟨e, hv, p, hp, eq⟩)
  · exact Kst_block_agree τ H m hg inj lb c e.1
      (fun p _ eq => sampler_off (tapeOf τ) (Kl τ H lb) m.val e hs _ eq)

theorem chain_ref_log (hg : GoodTape n (tapeOf τ)) (inj : Function.Injective (tauEquiv n τ).2)
    (lb : Fin n → Fin 262142 → State) (nt : ¬ TouchLab C τ H m lb) :
    (eval (Kl τ H lb) (PRE C (tapeOf τ) m.val)).1 =
      (viewRef C τ H m lb).1 ++
        (stepP (tapeOf τ) (Kl τ H (Function.update lb m (fun _ => 0))) m.val).1 := by
  have e1 := chain_ref C τ H m hg inj lb (fun _ => 0) nt
  have e2 := chain_prefix_log (tapeOf τ) (Kl τ H (Function.update lb m (fun _ => 0))) C m.val m.isLt
  rw [← e1]
  exact e2

#print axioms eval_agree
#print axioms sampler_off
#print axioms chain_ref
#print axioms chain_ref_log
end Ref
end AspisRR.Round205
end
