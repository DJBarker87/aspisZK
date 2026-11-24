import AspisRR295Count

/-! A counted submission prefix, replaying earlier verifier passes. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round296
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228

/-- Execute through earlier submissions and stop before the selected verifier pass. -/
def countedSegment {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) :
    {n k : Nat} → CampNK n k → Nat → History → Nat → Program Bytes State (Option Input)
  | _, _, .stop, _, _, _ => .done none
  | _, _, .ask a f, j, h, i => .ask a fun v =>
      countedSegment sample code nc pc D (f v) j
        ⟨put h.table a v, h.log ++ [(a,v)], h.replies⟩ i
  | _, _, .call f, j, h, i =>
      bind (track (sample j (nc j)) h) fun xh =>
        bind (track (code (pc j) xh.1 xh.2) xh.2) fun rh =>
          countedSegment sample code nc pc D (f rh.1.reply) (j+1)
            ⟨rh.2.table, rh.2.log, rh.2.replies ++ [rh.1.reply]⟩ i
  | _, _, .submit P f, j, h, i =>
      bind (track P h) fun ih =>
        match i with
        | 0 => .done (some ih.1)
        | i+1 => bind (track (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 ih.1) ih.2) fun vh =>
            countedSegment sample code nc pc D (f vh.1) j vh.2 i

theorem countedSegment_present {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (H : Bytes → State) (hi : i < k) :
    ∃ inp, (eval H (countedSegment sample code nc pc D C j h i)).2 = some inp := by
  induction C generalizing j h i with
  | stop => omega
  | ask a f ih =>
    simp only [countedSegment, eval]
    exact ih (H a) _ _ _ hi
  | call f ih =>
    simp only [countedSegment, eval_bind]
    exact ih _ _ _ _ hi
  | submit P f ih =>
    cases i with
    | zero =>
      refine ⟨(eval H P).2, ?_⟩
      simp only [countedSegment, eval_bind, track_eval, eval]
    | succ i =>
      simp only [countedSegment, eval_bind, track_eval]
      exact ih _ _ _ _ (by omega)

/-- The selected prover prefix followed by its verifier is a prefix of the run. -/
theorem countedSegment_verifier_prefix {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat)
    (h : History) (acc : List (Input × Bool)) (i : Nat) (H : Bytes → State) (inp : Input)
    (hi : (eval H (countedSegment sample code nc pc D C j h i)).2 = some inp) :
    ∃ tail, (run H (gameNK sample code nc pc D C j xs hs q h acc)).1 =
      (eval H (countedSegment sample code nc pc D C j h i)).1 ++
      (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1 ++ tail := by
  induction C generalizing j xs hs q h acc i with
  | stop => simp [countedSegment, eval] at hi
  | ask a f ih =>
    simp only [countedSegment, eval] at hi ⊢
    obtain ⟨tail, ht⟩ := ih (H a) j xs hs (q+1)
      ⟨put h.table a (H a), h.log ++ [(a,H a)], h.replies⟩ acc i hi
    refine ⟨tail, ?_⟩
    rw [gameNK_ask_data]
    simp only [ht, List.cons_append]
  | call f ih =>
    simp only [countedSegment, eval_bind, track_eval] at hi ⊢
    rw [gameNK_call_data]
    obtain ⟨tail, ht⟩ := ih _ (j+1) _ _ q _ acc i hi
    refine ⟨tail, ?_⟩
    rw [ht]
    simp only [List.append_assoc]
  | submit P f ih =>
    rw [gameNK_sub_data]
    cases i with
    | zero =>
      simp only [countedSegment, eval_bind, track_eval, eval, List.append_nil, Option.some.injEq] at hi ⊢
      subst inp
      exact ⟨_, (List.append_assoc _ _ _).symm⟩
    | succ i =>
      simp only [countedSegment, eval_bind, track_eval] at hi ⊢
      obtain ⟨tail, ht⟩ := ih _ j xs hs _ _ _ i hi
      refine ⟨tail, ?_⟩
      rw [ht]
      simp only [List.append_assoc]

/-- The selected input and verdict occur at the corresponding submission index. -/
theorem countedSegment_submission {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat)
    (h : History) (acc : List (Input × Bool)) (i : Nat) (H : Bytes → State) (inp : Input)
    (hi : (eval H (countedSegment sample code nc pc D C j h i)).2 = some inp) :
    ∃ pre tail, pre.length = i ∧
      (run H (gameNK sample code nc pc D C j xs hs q h acc)).2.1.subs =
      acc ++ pre ++ (inp, (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).2) :: tail := by
  induction C generalizing j xs hs q h acc i with
  | stop => simp [countedSegment, eval] at hi
  | ask a f ih =>
    simp only [countedSegment, eval] at hi
    rw [gameNK_ask_data]
    exact ih (H a) _ _ _ _ _ _ _ hi
  | call f ih =>
    simp only [countedSegment, eval_bind, track_eval] at hi
    rw [gameNK_call_data]
    exact ih _ _ _ _ _ _ _ _ hi
  | submit P f ih =>
    rw [gameNK_sub_data]
    cases i with
    | zero =>
      simp only [countedSegment, eval_bind, track_eval, eval, List.append_nil, Option.some.injEq] at hi
      subst inp
      let L := (eval H P).1
      let v := eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (eval H P).2)
      let h1 : History := ⟨L.foldl (fun tab av => put tab av.1 av.2) h.table, h.log ++ L, h.replies⟩
      let h2 : History := ⟨v.1.foldl (fun tab av => put tab av.1 av.2) h1.table, h1.log ++ v.1, h1.replies⟩
      obtain ⟨tail, ht⟩ := AspisRR.Round294.gameNK_subs_prefix sample code nc pc D (f v.2) j xs hs
        (q + L.length) h2 (acc ++ [((eval H P).2, v.2)]) H
      exact ⟨[], tail, rfl, by simpa only [L, v, h1, h2, List.append_nil, List.append_assoc, List.singleton_append] using ht⟩
    | succ i =>
      simp only [countedSegment, eval_bind, track_eval] at hi
      obtain ⟨pre, tail, hp, ht⟩ := ih _ j xs hs (q + (eval H P).1.length) _
        (acc ++ [((eval H P).2, (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (eval H P).2)).2)]) i hi
      refine ⟨((eval H P).2, (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (eval H P).2)).2) :: pre, tail, by simp [hp], ?_⟩
      simpa only [List.append_assoc, List.singleton_append] using ht

#print axioms countedSegment_submission
#print axioms countedSegment_verifier_prefix
#print axioms countedSegment_present
end AspisRR.Round296
end
