import AspisRRBlitzB2aW3Journal

/-! Ordered journal-prefix transport through the bounded KS replay. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2aW3
open HonestCall HonestCall.Rev2 AspisRR.RealCoupling AspisRR.RealSimSplit
open AspisRR.RealAssemble AspisRR.RealKSBridge AspisRR.BlitzB2aW2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1.OraclePortStoredExperimentC4

/-- Reads through the nth submission; trailing reads after it are omitted. -/
def cutTable : Nat → List (CEntry Input Bytes State) → List (Bytes × State)
  | 0, _ => []
  | _+1, [] => []
  | n+1, .read _ q a :: R => (q,a) :: cutTable (n+1) R
  | n+1, .submitted _ _ :: R => cutTable n R

theorem cutTable_walk (n : Nat) (W : List (CASeg × Bytes × State))
    (R : List (CEntry Input Bytes State)) :
    cutTable (n+1) (W.map rentry ++ R) = W.map rpair ++ cutTable (n+1) R := by
  induction W with
  | nil => rfl
  | cons x W ih => simp [rentry,rpair,cutTable,ih]

theorem cutTable_ver (n : Nat) (V : List (Bytes × State))
    (R : List (CEntry Input Bytes State)) :
    cutTable (n+1) (V.map (fun z => CEntry.read .verifier z.1 z.2) ++ R) =
      V ++ cutTable (n+1) R := by
  induction V with
  | nil => rfl
  | cons x V ih => simp [cutTable,ih]

theorem cutTable_prefix (pre rest : List (CEntry Input Bytes State)) :
    ∀ n, subCount pre < n → (ctable pre).IsPrefix (cutTable n (pre ++ rest)) := by
  induction pre with
  | nil => intro n hn; exact List.nil_prefix
  | cons e pre ih =>
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      cases e with
      | read g q a =>
        obtain ⟨tail,ht⟩ := ih (n+1) hn
        exact ⟨tail,congrArg (List.cons (q,a)) ht⟩
      | submitted pub v =>
        have hn' : subCount pre < n := by change 1 + subCount pre < n+1 at hn; omega
        exact ih n hn'

theorem camp_log_succ (D : Decoder) (A : AspisRR.RoundKS2.Adv) (H : Bytes → State)
    (n : Nat) (L : List (Bytes × State)) (h : List (Input × Bool)) :
    (eval H (AspisRR.RoundKS2.camp D dsep A (n+1) L h)).1 =
      (eval H (AspisR33.HitMass.original D dsep (A L h))).1 ++
      (eval H (AspisRR.RoundKS2.camp D dsep A n
        (L ++ (eval H (AspisR33.HitMass.original D dsep (A L h))).1)
        (h ++ [(eval H (AspisR33.HitMass.original D dsep (A L h))).2]))).1 := by
  simp only [AspisRR.RoundKS2.camp,eval_bind,AspisR1.OracleProgramRecording.eval_record,
    eval,List.append_nil]

theorem cutTable_replay (D : Decoder) (pad : Input) (P0 : CProg Input Bytes State) (H : Bytes → State) :
    ∀ (n : Nat) (Pc : CProg Input Bytes State) (L : List (Bytes × State)) (h : List (Input × Bool)),
    (∀ look : Bytes → State, (∀ z ∈ L, look z.1 = z.2) → replay look P0 (h.map Prod.snd) = Pc) →
    (∀ z ∈ L, z.2 = H z.1) →
    (cutTable n (Pc.run (verifyI D) H)).IsPrefix
      (eval H (AspisRR.RoundKS2.camp D dsep (advOf pad P0) n L h)).1 := by
  intro n
  induction n with
  | zero => intro Pc L h _ _; rw [cutTable]; exact List.nil_prefix
  | succ n ih =>
    intro Pc L h hgood hgraph
    have hA : advOf pad P0 L h = liveSeg pad Pc := by
      show liveSeg pad (replay (lookupLog L) P0 (h.map Prod.snd)) = liveSeg pad Pc
      rw [hgood (lookupLog L) (fun z hz => lookupLog_graph H L hgraph z hz)]
    have hseg := eval_seg pad H Pc
    have hrun := run_walk (verifyI D) H Pc
    have hres := fun look v => resume_walk H look v Pc
    have hwg := walk_graph H Pc
    rw [camp_log_succ,hA,AspisR33.HitMass.original_eval,hseg]
    generalize segWalk H Pc = w at hseg hrun hres hwg ⊢
    rcases w with ⟨W, _ | ⟨pub,next⟩⟩
    · simp only [outOf,tailOf,List.append_nil] at hrun ⊢
      rw [hrun,← List.append_nil (W.map rentry),cutTable_walk]
      simp only [cutTable,List.append_nil]
      exact ⟨_,(List.append_assoc _ _ _).symm⟩
    · simp only [outOf,tailOf] at hrun ⊢
      rw [run_submit] at hrun
      have hgraphV := eval_graph H (AspisR33.HitMass.verifier D dsep pub)
      generalize eval H (AspisR33.HitMass.verifier D dsep pub) = V at hrun hgraphV ⊢
      have hgood' : ∀ look : Bytes → State, (∀ z ∈ L ++ (W.map rpair ++ V.1), look z.1 = z.2) →
          replay look P0 ((h ++ [(pub,V.2)]).map Prod.snd) = next V.2 := by
        intro look hl
        rw [List.map_append,List.map_singleton,resume_append,
          hgood look (fun z hz => hl z (List.mem_append.mpr (Or.inl hz)))]
        exact hres look V.2 (fun x hx => hl (rpair x)
          (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨x,hx,rfl⟩))))))
      have hgraph' : ∀ z ∈ L ++ (W.map rpair ++ V.1), z.2 = H z.1 := by
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hgraph z hz
        · rcases List.mem_append.mp hz with hz | hz
          · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
            exact hwg x hx
          · exact hgraphV z hz
      obtain ⟨tail,ht⟩ := ih (next V.2) (L ++ (W.map rpair ++ V.1)) (h ++ [(pub,V.2)]) hgood' hgraph'
      rw [hrun,cutTable_walk,cutTable_ver]
      change (W.map rpair ++ (V.1 ++ cutTable n _)).IsPrefix _
      exact ⟨tail,by simpa only [List.append_assoc] using congrArg (fun xs => W.map rpair ++ V.1 ++ xs) ht⟩

/-- Any coupled-log prefix ending before the kth submission embeds in the
actual k-submission lane log. The strict inequality handles trailing reads. -/
theorem ks_prefix_transport (D : Decoder) (pad : Input) (P : CProg Input Bytes State)
    (H : Bytes → State) (k : Nat) (pre : List (CEntry Input Bytes State))
    (hp : pre.IsPrefix (P.run (verifyI D) H)) (hk : subCount pre < k) :
    (ctable pre).IsPrefix (eval H (AspisRR.RoundKS2.camp D dsep (advOf pad P) k [] [])).1 := by
  obtain ⟨rest,hr⟩ := hp
  have hcut := cutTable_prefix pre rest k hk
  rw [hr] at hcut
  exact hcut.trans (cutTable_replay D pad P H k P [] []
    (fun look _ => resume_nil look P) (by simp))

end AspisRR.BlitzB2aW3
#check AspisRR.BlitzB2aW3.cutTable_walk
#print axioms AspisRR.BlitzB2aW3.cutTable_walk
#check AspisRR.BlitzB2aW3.cutTable_ver
#print axioms AspisRR.BlitzB2aW3.cutTable_ver
#check AspisRR.BlitzB2aW3.cutTable_prefix
#print axioms AspisRR.BlitzB2aW3.cutTable_prefix
#check AspisRR.BlitzB2aW3.camp_log_succ
#print axioms AspisRR.BlitzB2aW3.camp_log_succ
#check AspisRR.BlitzB2aW3.cutTable_replay
#print axioms AspisRR.BlitzB2aW3.cutTable_replay
#check AspisRR.BlitzB2aW3.ks_prefix_transport
#print axioms AspisRR.BlitzB2aW3.ks_prefix_transport
