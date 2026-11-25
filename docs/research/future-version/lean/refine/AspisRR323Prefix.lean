import AspisRR323Accepted
import AspisRR320Boundaries

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round323
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.Round226 AspisRR.Round318 AspisRR.Round320 AspisRR.Round321
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

open AspisRR.Round228
theorem gameNKAt_sub_data {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (P : Program Bytes State Input) (f : Bool → CampNK n k) (j : Nat) (xs hs : List Public)
    (q : Nat) (h : History) (acc : List (Input × Bool)) (H : Bytes → State) :
    let L := (eval H P).1
    let inp := (eval H P).2
    let h1 : History := ⟨L.foldl (fun tab av => put tab av.1 av.2) h.table, h.log ++ L, h.replies⟩
    let v := eval H (AspisR33.HitMass.verifier D d inp)
    let h2 : History := ⟨v.1.foldl (fun tab av => put tab av.1 av.2) h1.table, h1.log ++ v.1,
      h1.replies⟩
    let rest := run H (gameNKAt sample code nc pc D d (f v.2) j xs hs (q + L.length) h2
      (acc ++ [(inp, v.2)]))
    run H (gameNKAt sample code nc pc D d (.submit P f) j xs hs q h acc) =
      (L ++ (v.1 ++ rest.1), rest.2.1,
        List.replicate L.length VisitTrace.Origin.adversary ++
          (List.replicate v.1.length VisitTrace.Origin.verifier ++ rest.2.2.1),
        rest.2.2.2) := by
  intro L inp h1 v h2 rest
  simp only [gameNKAt, Round97.run_seq, run_subRun, Round155.run_lift, track_eval,
    List.map_nil, List.nil_append, L, inp, h1, v, h2, rest]


theorem gameNKAt_call_data {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (f : Reply → CampNK n k) (j : Nat) (xs hs : List Public)
    (q : Nat) (h : History) (acc : List (Input × Bool)) (H : Bytes → State) :
    let P := eval H (sample j (nc j))
    let hx : History := ⟨P.1.foldl (fun tab av => put tab av.1 av.2) h.table, h.log ++ P.1, h.replies⟩
    let c := eval H (code (pc j) P.2 hx)
    let h' : History := ⟨c.1.foldl (fun tab av => put tab av.1 av.2) hx.table, hx.log ++ c.1,
      hx.replies ++ [c.2.reply]⟩
    let rest := run H (gameNKAt sample code nc pc D d (f c.2.reply) (j+1) (P.2 :: xs) (P.2 :: hs) q h' acc)
    run H (gameNKAt sample code nc pc D d (.call f) j xs hs q h acc) =
      (P.1 ++ (c.1 ++ rest.1), rest.2.1,
        List.replicate P.1.length VisitTrace.Origin.sampler ++
          (List.replicate c.1.length VisitTrace.Origin.simulator ++ rest.2.2.1),
        ⟨P.2, hx, c.2, rest.1⟩ :: rest.2.2.2) := by
  intro P hx c h' rest
  simp only [gameNKAt, Round97.run_seq, Round155.run_lift, track_eval, invoke, run,
    List.map_nil, List.nil_append, P, hx, c, h', rest]


theorem gameNKAt_ask_data {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (a : Bytes) (f : State → CampNK n k) (j : Nat) (xs hs : List Public)
    (q : Nat) (h : History) (acc : List (Input × Bool)) (H : Bytes → State) :
    run H (gameNKAt sample code nc pc D d (.ask a f) j xs hs q h acc) =
      ((a, H a) :: (run H (gameNKAt sample code nc pc D d (f (H a)) j xs hs (q+1)
          ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩ acc)).1,
        (run H (gameNKAt sample code nc pc D d (f (H a)) j xs hs (q+1)
          ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩ acc)).2.1,
        VisitTrace.Origin.adversary :: (run H (gameNKAt sample code nc pc D d (f (H a)) j xs hs (q+1)
          ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩ acc)).2.2.1,
        (run H (gameNKAt sample code nc pc D d (f (H a)) j xs hs (q+1)
          ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩ acc)).2.2.2) := by
  simp only [gameNKAt, run]


/-- The selected prover prefix followed by its verifier is a prefix of the run. -/
theorem countedSegmentAt_verifier_prefix {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat)
    (h : History) (acc : List (Input × Bool)) (i : Nat) (H : Bytes → State) (inp : Input)
    (hi : (eval H (countedSegmentAt sample code nc pc D d C j h i)).2 = some inp) :
    ∃ tail, (run H (gameNKAt sample code nc pc D d C j xs hs q h acc)).1 =
      (eval H (countedSegmentAt sample code nc pc D d C j h i)).1 ++
      (eval H (AspisR33.HitMass.verifier D d inp)).1 ++ tail := by
  induction C generalizing j xs hs q h acc i with
  | stop => simp [countedSegmentAt, eval] at hi
  | ask a f ih =>
    simp only [countedSegmentAt, eval] at hi ⊢
    obtain ⟨tail, ht⟩ := ih (H a) j xs hs (q+1)
      ⟨put h.table a (H a), h.log ++ [(a,H a)], h.replies⟩ acc i hi
    refine ⟨tail, ?_⟩
    rw [gameNKAt_ask_data]
    simp only [ht, List.cons_append]
  | call f ih =>
    simp only [countedSegmentAt, eval_bind, track_eval] at hi ⊢
    rw [gameNKAt_call_data]
    obtain ⟨tail, ht⟩ := ih _ (j+1) _ _ q _ acc i hi
    refine ⟨tail, ?_⟩
    rw [ht]
    simp only [List.append_assoc]
  | submit P f ih =>
    rw [gameNKAt_sub_data]
    cases i with
    | zero =>
      simp only [countedSegmentAt, eval_bind, track_eval, eval, List.append_nil, Option.some.injEq] at hi ⊢
      subst inp
      exact ⟨_, (List.append_assoc _ _ _).symm⟩
    | succ i =>
      simp only [countedSegmentAt, eval_bind, track_eval] at hi ⊢
      obtain ⟨tail, ht⟩ := ih _ j xs hs _ _ _ i hi
      refine ⟨tail, ?_⟩
      rw [ht]
      simp only [List.append_assoc]


#print axioms gameNKAt_sub_data
#print axioms gameNKAt_call_data
#print axioms gameNKAt_ask_data
#print axioms countedSegmentAt_verifier_prefix
end AspisRR.Round323
end
