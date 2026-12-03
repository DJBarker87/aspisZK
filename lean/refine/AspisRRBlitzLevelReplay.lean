import AspisRRBlitzLevelCost

set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzLevelReplay
open HonestCall HonestCall.Rev2 AspisRR.RealCoupling AspisRR.RealKSBridge AspisRR.RealSimSplit
open AspisRR.BlitzLevel AspisRR.BlitzLevelBridge
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8PairedCommitment
open AspisV8R19.AdaptiveFirstReadLaw
open AspisV8R19.MemoizedProgramLaw (eval)
open AspisR1.DecodedFirstReadUnionBound
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRR.RoundKSC2 (campOrigins)
open AspisRR.RoundKSC3 (routeWeightDec segmentRouteDec)
open AspisRR.RoundKSW4 (NodeDec)
attribute [local instance] Classical.propDecidable

theorem ownCost_walk (T : Table Bytes State) (W : List (CASeg × Bytes × State)) :
    ownCost T (W.map rentry) = routeWeightDec NodeDec T (W.map tg) := by
  induction W generalizing T with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨g,a,v⟩
    cases g <;> simp [rentry, tg, rpair, tagOf, CASeg.toSeg, ownCost, routeWeightDec, ih]

theorem ctable_walk (W : List (CASeg × Bytes × State)) : ctable (W.map rentry) = W.map rpair := by
  induction W with
  | nil => rfl
  | cons x xs ih =>
    change rpair x :: ctable (xs.map rentry) = rpair x :: xs.map rpair
    rw [ih]

theorem ctable_ver (V : List (Bytes × State)) :
    ctable (V.map (fun x => (CEntry.read .verifier x.1 x.2 : CEntry Input Bytes State))) = V := by
  induction V with
  | nil => rfl
  | cons x xs ih => simp [ctable]

theorem route_step (D : Decoder) (pad : Input) (P0 : CProg Input Bytes State) (H : Bytes → State)
    :
    ∀ (n : Nat) (Pc : CProg Input Bytes State) (L : List (Bytes × State)) (h : List (Input × Bool)),
    (∀ look : Bytes → State, (∀ z ∈ L, look z.1 = z.2) → replay look P0 (h.map Prod.snd) = Pc) →
    (∀ z ∈ L, z.2 = H z.1) →
    ∀ T : Table Bytes State, segmentRouteDec NodeDec T (eval H (campOrigins D (advO pad P0) n L h)).2.2 ≤ ownCost T (Pc.run (verifyI D) H) := by
  intro n
  induction n with
  | zero => intro Pc L h _ _ T; exact ownCost_nonneg T _
  | succ n ih =>
    intro Pc L h hgood hgraph T
    have hA : advO pad P0 L h = segO pad Pc := by
      show segO pad (replay (lookupLog L) P0 (h.map Prod.snd)) = segO pad Pc
      rw [hgood (lookupLog L) (fun z hz => lookupLog_graph H L hgraph z hz)]
    have hseg := originEval_segO pad H Pc
    have hrun := run_walk (verifyI D) H Pc
    have hres := fun look v => resume_walk H look v Pc
    have hwg := walk_graph H Pc
    rw [campO_succ, hA, hseg]
    generalize segWalk H Pc = wk at hseg hrun hres hwg ⊢
    rcases wk with ⟨W, _ | ⟨pub, next⟩⟩
    · simp only [outOf, tailOf, List.append_nil] at hrun ⊢
      have hgraphV := eval_graph H (AspisR33.HitMass.verifier D dsep pad)
      generalize eval H (AspisR33.HitMass.verifier D dsep pad) = V at hgraphV ⊢
      rw [tg_snd]
      have hgood' : ∀ look : Bytes → State, (∀ z ∈ L ++ (W.map rpair ++ V.1), look z.1 = z.2) →
          replay look P0 ((h ++ [(pad, V.2)]).map Prod.snd) = CProg.stop := by
        intro look hl
        rw [List.map_append, List.map_singleton, resume_append,
          hgood look (fun z hz => hl z (List.mem_append.mpr (Or.inl hz)))]
        exact hres look V.2 (fun x hx => hl (rpair x)
          (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨x, hx, rfl⟩))))))
      have hgraph' : ∀ z ∈ L ++ (W.map rpair ++ V.1), z.2 = H z.1 := by
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hgraph z hz
        · rcases List.mem_append.mp hz with hz | hz
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
            exact hwg x hx
          · exact hgraphV z hz
      have ihR := ih CProg.stop (L ++ (W.map rpair ++ V.1)) (h ++ [(pad, V.2)]) hgood' hgraph' (applyTrace (applyTrace T (W.map rpair)) V.1)
      have hstop : ownCost (applyTrace (applyTrace T (W.map rpair)) V.1) (CProg.run (verifyI D) H CProg.stop) = 0 := rfl
      rw [hstop] at ihR
      simp only [segmentRouteDec, tg_snd]
      rw [hrun, ownCost_walk]
      linarith
    · simp only [outOf, tailOf] at hrun ⊢
      rw [run_submit] at hrun
      have hgraphV := eval_graph H (AspisR33.HitMass.verifier D dsep pub)
      generalize eval H (AspisR33.HitMass.verifier D dsep pub) = V at hrun hgraphV ⊢
      rw [tg_snd]
      have hgood' : ∀ look : Bytes → State, (∀ z ∈ L ++ (W.map rpair ++ V.1), look z.1 = z.2) →
          replay look P0 ((h ++ [(pub, V.2)]).map Prod.snd) = next V.2 := by
        intro look hl
        rw [List.map_append, List.map_singleton, resume_append,
          hgood look (fun z hz => hl z (List.mem_append.mpr (Or.inl hz)))]
        exact hres look V.2 (fun x hx => hl (rpair x)
          (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨x, hx, rfl⟩))))))
      have hgraph' : ∀ z ∈ L ++ (W.map rpair ++ V.1), z.2 = H z.1 := by
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hgraph z hz
        · rcases List.mem_append.mp hz with hz | hz
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
            exact hwg x hx
          · exact hgraphV z hz
      have ihR := ih (next V.2) (L ++ (W.map rpair ++ V.1)) (h ++ [(pub, V.2)]) hgood' hgraph' (applyTrace (applyTrace T (W.map rpair)) V.1)
      simp only [segmentRouteDec, tg_snd]
      rw [hrun, ownCost_append, ownCost_walk, ctable_walk, ownCost_append, ownCost_ver, ctable_ver, ownCost]
      linarith


/-- The route observer charges no more than the complete coupled execution.
Padding and early truncation do not create additional honest-route cost. -/
theorem campaign_route_le_cost (D : Decoder) (pad : Input) (P : CProg Input Bytes State)
    (H : Bytes → State) (k : Nat) :
    segmentRouteDec NodeDec (fun _ => none) (eval H (campOrigins D (advO pad P) k [] [])).2.2 ≤
      ownCost (fun _ => none) (P.run (verifyI D) H) :=
  route_step D pad P H k P [] [] (fun look _ => resume_nil look P) (fun z hz => by simp at hz) (fun _ => none)

end AspisRR.BlitzLevelReplay
#check @AspisRR.BlitzLevelReplay.campaign_route_le_cost
#print axioms AspisRR.BlitzLevelReplay.campaign_route_le_cost
end
