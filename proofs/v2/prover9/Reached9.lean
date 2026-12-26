import End9

namespace V2.Prover9
open Aeneas Aeneas.Std AspisV2Prover V2.Prover7.Withdrawal V2.ProverRefine4
open f5w24_prover
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

private def Earlier (q : Exec OpeningIn) (p : Exec SumIn) : Prop :=
  ∀ a, q = .ok (.Ok a) → ∃ b, p = .ok (.Ok b)

private theorem earlier_bind {B : Type} {x : Result B}
    {k : B → Exec OpeningIn} {l : B → Exec SumIn} (h : ∀ b, Earlier (k b) (l b)) :
    Earlier (bind x k) (bind x l) := by
  intro a run
  obtain ⟨b,eq,ok⟩ := V2.Prover8.Term.bind_result run
  rw [eq,bind_ok]
  exact h b a ok

local macro "advance " n:num : tactic =>
  `(tactic| (
    iterate $n
      refine earlier_bind ?_
      intro x
    cases x
    case Break r =>
      intro a run
      cases r with
      | Ok z => cases z
      | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run))

variable [t : Tape]

theorem sum_reached (lib : PinnedAt Tape.O) {r} (h : replayCall lib = .ok (.Ok r)) :
    ∃ a, sumCall lib = .ok (.Ok a) := by
  unfold replayCall continueAt at h
  obtain ⟨u,hu,hr⟩ := V2.Prover8.Term.bind_result h
  cases u with
  | Err e => cases Result.ok_injective hr
  | Ok u =>
    change replayInput alg () stmt (lo lib) (hi lib) u = _ at hr
    unfold replayInput continueAt at hr
    obtain ⟨v,hv,hr'⟩ := V2.Prover8.Term.bind_result hr
    cases v with
    | Err e => cases Result.ok_injective hr'
    | Ok v =>
      rw [sumCall,hu,continueAt_ok]
      have early : Earlier
          (beforeOpening alg stmt () true (lo lib) (hi lib) u.salt1 u.salt2 u.salt3 u.c1
            u.coeffs u.dc u.encoded u.noised u.base u.d u.pad1 u.pad2)
          (sumInput alg () stmt (lo lib) (hi lib) u) := by
        unfold sumInput beforeOpening beforeSum
        advance 14
        advance 4
        advance 4
        advance 4
        advance 16
        advance 4
        advance 3
        advance 5
        refine earlier_bind ?_
        intro wide _ _
        exact ⟨_,rfl⟩
      exact early v hv

#print axioms sum_reached
end
end V2.Prover9
