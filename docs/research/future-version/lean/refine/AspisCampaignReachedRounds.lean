import AspisCampaignReachedRound

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

attribute [local irreducible] reachedState r1_wire.SemanticTranscript.semantic_validated
  r1_wire.SemanticTranscript.circle_validated SemanticTranscript.next

theorem reached_rounds (H J : Oracle) (initial : State) (p : r1_wire.Prefix)
    (t : SemanticTranscript.T) (ht : t = reachedState H p initial 15)
    (hs : ∀ n, n ≤ 26 →
      r1_wire.SemanticTranscript.semantic_validated (dig J) (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩ =
      r1_wire.SemanticTranscript.semantic_validated (dig H) (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩) :
    r1_semantic.semantic_rounds (dig J) p t = r1_semantic.semantic_rounds (dig H) p t := by
  subst t
  unfold r1_semantic.semantic_rounds
  simp only [lift,bind_tc_eq,bind_ok]
  apply reached_bind
  intro r hr
  cases r with
  | Err e => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
  | Ok vr =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
    apply reached_bind
    intro r hd
    cases r with
    | Err e => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
    | Ok vals =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
      apply reached_bind
      intro running hrun
      try dsimp only
      have rr0 := reached_round H J initial p _ (Array.repeat 10#usize aspis_core.field.QM31.ZERO) running 0#usize (by scalar_tac) rfl hs
      simp only [show (15+(0#usize).val) = 15 from rfl] at rr0
      simp only [rr0]
      apply reached_bind
      intro r hround0
      cases r with
      | Err e => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
      | Ok triple =>
        rcases triple with ⟨running,alpha,t⟩
        have ht := reached_round_next H initial p _ _ alpha _ running 0#usize (by scalar_tac) rfl t hround0
        change t = reachedState H p initial 16 at ht
        subst t
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
        try dsimp only
        change Aeneas.Std.bind (r1_semantic.semantic_round (dig J) p (reachedState H p initial 16) alpha running 1#usize) _ = Aeneas.Std.bind (r1_semantic.semantic_round (dig H) p (reachedState H p initial 16) alpha running 1#usize) _
        have rr1 := reached_round H J initial p _ alpha running 1#usize (by scalar_tac) rfl hs
        simp only [show (15+(1#usize).val) = 16 from rfl] at rr1
        simp only [rr1]
        apply reached_bind
        intro r hround1
        cases r with
        | Err e => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
        | Ok triple =>
          rcases triple with ⟨running,alpha,t⟩
          have ht := reached_round_next H initial p _ _ alpha _ running 1#usize (by scalar_tac) rfl t hround1
          change t = reachedState H p initial 17 at ht
          subst t
          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
          try dsimp only
          change Aeneas.Std.bind (r1_semantic.semantic_round (dig J) p (reachedState H p initial 17) alpha running 2#usize) _ = Aeneas.Std.bind (r1_semantic.semantic_round (dig H) p (reachedState H p initial 17) alpha running 2#usize) _
          have rr2 := reached_round H J initial p _ alpha running 2#usize (by scalar_tac) rfl hs
          simp only [show (15+(2#usize).val) = 17 from rfl] at rr2
          simp only [rr2]
          apply reached_bind
          intro r hround2
          cases r with
          | Err e => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
          | Ok triple =>
            rcases triple with ⟨running,alpha,t⟩
            have ht := reached_round_next H initial p _ _ alpha _ running 2#usize (by scalar_tac) rfl t hround2
            change t = reachedState H p initial 18 at ht
            subst t
            simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
            try dsimp only
            change Aeneas.Std.bind (r1_semantic.semantic_round (dig J) p (reachedState H p initial 18) alpha running 3#usize) _ = Aeneas.Std.bind (r1_semantic.semantic_round (dig H) p (reachedState H p initial 18) alpha running 3#usize) _
            have rr3 := reached_round H J initial p _ alpha running 3#usize (by scalar_tac) rfl hs
            simp only [show (15+(3#usize).val) = 18 from rfl] at rr3
            simp only [rr3]
            apply reached_bind
            intro r hround3
            cases r with
            | Err e => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
            | Ok triple =>
              rcases triple with ⟨running,alpha,t⟩
              have ht := reached_round_next H initial p _ _ alpha _ running 3#usize (by scalar_tac) rfl t hround3
              change t = reachedState H p initial 19 at ht
              subst t
              simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
              try dsimp only
              change Aeneas.Std.bind (r1_semantic.semantic_round (dig J) p (reachedState H p initial 19) alpha running 4#usize) _ = Aeneas.Std.bind (r1_semantic.semantic_round (dig H) p (reachedState H p initial 19) alpha running 4#usize) _
              have rr4 := reached_round H J initial p _ alpha running 4#usize (by scalar_tac) rfl hs
              simp only [show (15+(4#usize).val) = 19 from rfl] at rr4
              simp only [rr4]
              apply reached_bind
              intro r hround4
              cases r with
              | Err e => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
              | Ok triple =>
                rcases triple with ⟨running,alpha,t⟩
                have ht := reached_round_next H initial p _ _ alpha _ running 4#usize (by scalar_tac) rfl t hround4
                change t = reachedState H p initial 20 at ht
                subst t
                simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
                try dsimp only
                change Aeneas.Std.bind (r1_semantic.semantic_round (dig J) p (reachedState H p initial 20) alpha running 5#usize) _ = Aeneas.Std.bind (r1_semantic.semantic_round (dig H) p (reachedState H p initial 20) alpha running 5#usize) _
                have rr5 := reached_round H J initial p _ alpha running 5#usize (by scalar_tac) rfl hs
                simp only [show (15+(5#usize).val) = 20 from rfl] at rr5
                simp only [rr5]
                apply reached_bind
                intro r hround5
                cases r with
                | Err e => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
                | Ok triple =>
                  rcases triple with ⟨running,alpha,t⟩
                  have ht := reached_round_next H initial p _ _ alpha _ running 5#usize (by scalar_tac) rfl t hround5
                  change t = reachedState H p initial 21 at ht
                  subst t
                  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
                  try dsimp only
                  change Aeneas.Std.bind (r1_semantic.semantic_round (dig J) p (reachedState H p initial 21) alpha running 6#usize) _ = Aeneas.Std.bind (r1_semantic.semantic_round (dig H) p (reachedState H p initial 21) alpha running 6#usize) _
                  have rr6 := reached_round H J initial p _ alpha running 6#usize (by scalar_tac) rfl hs
                  simp only [show (15+(6#usize).val) = 21 from rfl] at rr6
                  simp only [rr6]
                  apply reached_bind
                  intro r hround6
                  cases r with
                  | Err e => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
                  | Ok triple =>
                    rcases triple with ⟨running,alpha,t⟩
                    have ht := reached_round_next H initial p _ _ alpha _ running 6#usize (by scalar_tac) rfl t hround6
                    change t = reachedState H p initial 22 at ht
                    subst t
                    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
                    try dsimp only
                    change Aeneas.Std.bind (r1_semantic.semantic_round (dig J) p (reachedState H p initial 22) alpha running 7#usize) _ = Aeneas.Std.bind (r1_semantic.semantic_round (dig H) p (reachedState H p initial 22) alpha running 7#usize) _
                    have rr7 := reached_round H J initial p _ alpha running 7#usize (by scalar_tac) rfl hs
                    simp only [show (15+(7#usize).val) = 22 from rfl] at rr7
                    simp only [rr7]
                    apply reached_bind
                    intro r hround7
                    cases r with
                    | Err e => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
                    | Ok triple =>
                      rcases triple with ⟨running,alpha,t⟩
                      have ht := reached_round_next H initial p _ _ alpha _ running 7#usize (by scalar_tac) rfl t hround7
                      change t = reachedState H p initial 23 at ht
                      subst t
                      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
                      try dsimp only
                      change Aeneas.Std.bind (r1_semantic.semantic_round (dig J) p (reachedState H p initial 23) alpha running 8#usize) _ = Aeneas.Std.bind (r1_semantic.semantic_round (dig H) p (reachedState H p initial 23) alpha running 8#usize) _
                      have rr8 := reached_round H J initial p _ alpha running 8#usize (by scalar_tac) rfl hs
                      simp only [show (15+(8#usize).val) = 23 from rfl] at rr8
                      simp only [rr8]
                      apply reached_bind
                      intro r hround8
                      cases r with
                      | Err e => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
                      | Ok triple =>
                        rcases triple with ⟨running,alpha,t⟩
                        have ht := reached_round_next H initial p _ _ alpha _ running 8#usize (by scalar_tac) rfl t hround8
                        change t = reachedState H p initial 24 at ht
                        subst t
                        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
                        try dsimp only
                        change Aeneas.Std.bind (r1_semantic.semantic_round (dig J) p (reachedState H p initial 24) alpha running 9#usize) _ = Aeneas.Std.bind (r1_semantic.semantic_round (dig H) p (reachedState H p initial 24) alpha running 9#usize) _
                        have rr9 := reached_round H J initial p _ alpha running 9#usize (by scalar_tac) rfl hs
                        simp only [show (15+(9#usize).val) = 24 from rfl] at rr9
                        simp only [rr9]

#print axioms reached_rounds
end AspisCampaign.SemanticCode
end
