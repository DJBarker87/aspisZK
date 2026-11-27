import AspisRR196_191Fixture

/-! Round 191, item 3 (first census piece): the origin list of the `N`-call
experiment, by induction on the campaign, and the sampler-read total
`N * (262144 + 1)` for EVERY interleaving of adversary reads and honest calls.
This is the N-call analogue of round 188's `actual_origins` and `sampler_total`,
proved without a two-call decomposition: each honest call contributes one
sampler segment of length 262145, the adversary's reads and the terminal
verifier's reads contribute none. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round196
open AspisRR.Round191
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

/-- The origin list of the experiment is the game's origin list followed by one
verifier segment. -/
theorem experiment_origins (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (P : Trace SRun Outcome) :
    (run H (VisitTrace.experiment D AspisR33.dV_aspisR33 P)).2.2.1 =
      (run H P).2.2.1 ++ List.replicate
        (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (run H P).2.1.forgery)).1.length
        VisitTrace.Origin.verifier := by
  simp only [VisitTrace.experiment, Round97.run_seq, Round155.run_lift, run, List.append_nil]

/-- One adversary read: an adversary origin, then the rest. -/
theorem origins_hash {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (a : Bytes) (k : State → Adversary) (j : Nat) (xs hs : List Public)
    (q : Nat) (h : History) (H : Bytes → State) :
    (run H (VisitTrace.game sample code nc pc (.hash a k) j xs hs q h)).2.2.1 =
      VisitTrace.Origin.adversary ::
        (run H (VisitTrace.game sample code nc pc (k (H a)) j xs hs (q+1)
          ⟨put h.table a (H a), h.log ++ [(a,H a)], h.replies⟩)).2.2.1 := by
  simp only [VisitTrace.game, run]

/-- One honest call: a sampler segment of the sampler program's length, a
simulator segment, then the rest of the game (at some later state, with the
same adversary read counter `q`); the outcome is the rest's outcome. -/
theorem origins_prove_h {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (i : Nat) (k : Reply → Adversary) (j : Nat) (xs hs : List Public)
    (q : Nat) (h : History) (H : Bytes → State) :
    ∃ (c : Nat) (r : Reply) (xs' hs' : List Public) (h' : History),
      (run H (VisitTrace.game sample code nc pc (.prove_h i k) j xs hs q h)).2.2.1 =
        List.replicate (eval H (sample i (nc j))).1.length VisitTrace.Origin.sampler ++
          (List.replicate c VisitTrace.Origin.simulator ++
          (run H (VisitTrace.game sample code nc pc (k r) (j+1) xs' hs' q h')).2.2.1) ∧
      (run H (VisitTrace.game sample code nc pc (.prove_h i k) j xs hs q h)).2.1 =
        (run H (VisitTrace.game sample code nc pc (k r) (j+1) xs' hs' q h')).2.1 := by
  simp only [VisitTrace.game, Round97.run_seq, Round155.run_lift, track_eval, invoke, run]
  exact ⟨_, _, _, _, _, rfl, rfl⟩

theorem count_replicate_self (m : Nat) :
    ((List.replicate m VisitTrace.Origin.sampler).filter
      (fun o => o = VisitTrace.Origin.sampler)).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, List.filter_cons, ih]

theorem count_replicate_other (m : Nat) (o : VisitTrace.Origin) (ne : o ≠ VisitTrace.Origin.sampler) :
    ((List.replicate m o).filter (fun o => o = VisitTrace.Origin.sampler)).length = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, List.filter_cons, ne, ih]

theorem count_adv_replicate_adv (m : Nat) :
    ((List.replicate m VisitTrace.Origin.adversary).filter
      (fun o => o = VisitTrace.Origin.adversary)).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ih]

theorem count_adv_replicate_other (m : Nat) (o : VisitTrace.Origin) (ne : o ≠ VisitTrace.Origin.adversary) :
    ((List.replicate m o).filter (fun o => o = VisitTrace.Origin.adversary)).length = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, List.filter_cons, ne]

theorem sampleN_length_any (tape : Nat → State) (H : Bytes → State) (a : Nat) (s : Fin 1) :
    (eval H (sampleN tape a s)).1.length = 262144 + 1 := by
  rw [Subsingleton.elim s 0]
  exact sampleN_length tape H a

/-- Sampler-origin count of the game, for every campaign shape. -/
theorem sampler_count_game (tape : Nat → State) (H : Bytes → State) :
    ∀ {n : Nat} (C : CampN n) (k j : Nat) (xs hs : List Public) (q : Nat) (h : History),
      ((run H (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape Round155.tape
        (C.toAdv k) j xs hs q h)).2.2.1.filter
          (fun o => o = VisitTrace.Origin.sampler)).length = n * (262144 + 1) := by
  intro n C
  induction C with
  | submit P =>
    intro k j xs hs q h
    simp only [CampN.toAdv, Round188.game_advOf, Round188.run_advPart]
    simp only [Nat.zero_mul]
    exact count_replicate_other _ _ (by intro h; cases h)
  | ask a f ih =>
    intro k j xs hs q h
    simp only [CampN.toAdv]
    rw [origins_hash]
    simp only [List.filter_cons]
    simpa using ih (H a) k j xs hs (q+1) _
  | call f ih =>
    intro k j xs hs q h
    simp only [CampN.toAdv]
    obtain ⟨c, r, xs', hs', h', e, _⟩ :=
      origins_prove_h (sampleN tape) (callCodeN tape) Round155.tape Round155.tape k
        (fun r => (f r).toAdv (k+1)) j xs hs q h H
    rw [e, List.filter_append, List.filter_append, List.length_append, List.length_append]
    rw [ih r (k+1) (j+1) xs' hs' q h', sampleN_length_any, count_replicate_self,
      count_replicate_other _ _ (by intro h; cases h), Nat.succ_mul]
    omega

/-- The sampler reads of the `N`-call experiment: `N * (262144 + 1)`, for every
campaign (every interleaving, every adversary reply function), every tape,
oracle and decoder. This is `QSc N`. -/
theorem sampler_total_N {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round75.samplerReads H (genN tape C D) = QSc n := by
  unfold Round75.samplerReads
  rw [Round188.samplerReads_origins, genN, experiment_origins, List.filter_append]
  have s := sampler_count_game tape H C 0 0 [] [] 0 Round168.Fixed.initial
  rw [List.length_append, s]
  rw [count_replicate_other _ _ (by intro h; cases h)]
  simp [QSc, leaves]

/-! ### The adversary read counter of the outcome. -/

/-- The experiment returns the game's outcome. -/
theorem experiment_outcome (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (P : Trace SRun Outcome) :
    (run H (VisitTrace.experiment D AspisR33.dV_aspisR33 P)).2.1.1 = (run H P).2.1 := by
  simp only [VisitTrace.experiment, Round97.run_seq, Round155.run_lift, run]

/-- The outcome's hash-call counter is the starting counter plus the number of
adversary origins, for every campaign. -/
theorem hashCalls_game (tape : Nat → State) (H : Bytes → State) :
    ∀ {n : Nat} (C : CampN n) (k j : Nat) (xs hs : List Public) (q : Nat) (h : History),
      (run H (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape Round155.tape
        (C.toAdv k) j xs hs q h)).2.1.hashCalls = q +
      ((run H (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape Round155.tape
        (C.toAdv k) j xs hs q h)).2.2.1.filter
          (fun o => o = VisitTrace.Origin.adversary)).length := by
  intro n C
  induction C with
  | submit P =>
    intro k j xs hs q h
    simp only [CampN.toAdv, Round188.game_advOf, Round188.run_advPart]
    rw [count_adv_replicate_adv]
  | ask a f ih =>
    intro k j xs hs q h
    simp only [CampN.toAdv]
    have e := ih (H a) k j xs hs (q+1) ⟨put h.table a (H a), h.log ++ [(a,H a)], h.replies⟩
    simp only [VisitTrace.game, run, List.filter_cons]
    simp
    omega
  | call f ih =>
    intro k j xs hs q h
    simp only [CampN.toAdv]
    obtain ⟨c, r, xs', hs', h', e, o⟩ :=
      origins_prove_h (sampleN tape) (callCodeN tape) Round155.tape Round155.tape k
        (fun r => (f r).toAdv (k+1)) j xs hs q h H
    rw [o, e, List.filter_append, List.filter_append, List.length_append, List.length_append,
      count_adv_replicate_other _ _ (by intro h; cases h),
      count_adv_replicate_other _ _ (by intro h; cases h), ih r (k+1) (j+1) xs' hs' q h']
    omega

/-- The hash-call budget of the experiment (the erased program's counter) follows
from a budget on the adversary's reads in the campaign. -/
theorem hash_calls_le_N {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (Q_H : Nat)
    (budget : ∀ H : Bytes → State,
      ((run H (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape Round155.tape
        (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).2.2.1.filter
          (fun o => o = VisitTrace.Origin.adversary)).length ≤ Q_H)
    (H : Bytes → State) :
    (eval H (erase (genN tape C D))).2.1.hashCalls ≤ Q_H := by
  apply Round188.counter_le
  rw [genN, experiment_outcome, hashCalls_game tape H C 0 0 [] [] 0 Round168.Fixed.initial]
  simpa using budget H

#print axioms experiment_outcome
#print axioms hashCalls_game
#print axioms hash_calls_le_N
#print axioms count_adv_replicate_adv
#print axioms count_adv_replicate_other
#print axioms experiment_origins
#print axioms origins_hash
#print axioms origins_prove_h
#print axioms sampleN_length_any
#print axioms sampler_count_game
#print axioms sampler_total_N
end AspisRR.Round196
end
