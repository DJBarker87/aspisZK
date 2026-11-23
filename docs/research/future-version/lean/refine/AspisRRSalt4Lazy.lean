import AspisRRSalt4Touch
import AspisRR196_193Classify
import AspisRR195Family

/-! RR-SALT round 4, item 3 (first piece): the real touch arm of `genR2` against the LAZILY
sampled oracle, averaged over the `8 n` seeds.

Round 3's `real_touch_arm` is for a fixed complete oracle. Here it is lifted, as round 195's
`lazyMean_family_bound` lifts the mean of a tape-dependent family, to
`Round154.mass (genR2 ...) (TouchObs ...)`: the mass of the event on the full observation of the
real run, with the same lazy table as every other mass of rounds 154 to 196.

The event `TouchObs P m0 s` is stated on the observation alone: some adversary-origin entry at
position `j` of the log is a real address of call `m0` (any attempt, family, leaf index, with the
seeds `s` of call `m0`), and no EARLIER entry of sampler origin is a real address of call `m0`.
`touch_obs_view` is the deterministic implication to the event of `real_touch_arm2`: the sampler
segment of call `m0` starts, immediately after the view before call `m0`, with the read of a real
address of call `m0` (`view_hit_prefix`), so an adversary-origin hit with no earlier sampler hit
lies strictly before that segment, in the view. The budget `K` is a count of adversary entries of
that view, for every complete oracle and every seed vector; it does not restrict the adversary.

Scope. Adversary-origin entries before the sampler segment of call `m0`; the entries after it,
the honest entries of earlier calls and the terminal verifier are not covered. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt4
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196
open AspisRR.RoundSalt3
attribute [local instance] Classical.propDecidable

/-- `a` is a real salt address of call `m` with seeds `s`: some attempt, family and leaf index. -/
def isAddrR (P : PubData) (m : Nat) (s : CallSeeds) (a : Bytes) : Prop :=
  ∃ (k : Fin 8) (f : Fin 3) (i : Fin 262144), a = addrR P m s k f i

theorem addrR_isAddrR (P : PubData) (m : Nat) (s : CallSeeds) :
    isAddrR P m s (addrR P m s 0 0 0) := ⟨0, 0, 0, rfl⟩

/-- The touch event on the observation: an adversary-origin entry is a real address of call `m0`
and no earlier sampler-origin entry is. -/
def TouchObs (P : PubData) (m0 : Nat) (s : CallSeeds) (z : Round56.Observation) : Prop :=
  ∃ (j : Nat) (e : Bytes × State), z.1[j]? = some e ∧ z.2.2.1[j]? = some VisitTrace.Origin.adversary ∧
    isAddrR P m0 s e.1 ∧
    ¬ ∃ (j' : Nat) (e' : Bytes × State), j' < j ∧ z.1[j']? = some e' ∧
      z.2.2.1[j']? = some VisitTrace.Origin.sampler ∧ isAddrR P m0 s e'.1

theorem viewG_len (cc : RTape → Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) (m : Nat) :
    ∀ {n : Nat} (C : CampN n) (k : Nat) (h : History),
      (viewG cc P acc tape H k C h m).1.length = (viewG cc P acc tape H k C h m).2.length := by
  intro n C
  induction C with
  | submit Q => intro k h; simp only [viewG, List.length_replicate]
  | ask a f ih =>
    intro k h
    simp only [viewG, List.length_cons]
    rw [ih (H a) k]
  | call f ih =>
    intro k h
    by_cases hmk : m ≤ k
    · simp only [viewG, if_pos hmk, List.length_nil]
    · simp only [viewG, if_neg hmk, List.length_append, List.length_replicate]
      rw [ih _ (k+1) _]

/-- The first read of the sampler segment of call `m` is the real address of attempt 0, family 0,
leaf 0 of call `m`. -/
theorem stepPR_head (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) (m : Nat) :
    (stepPR P acc tape H m).1[0]? =
      some (addrR P m (tape m) 0 0 0, H (addrR P m (tape m) 0 0 0)) := by
  unfold stepPR
  rw [sampleR_eval]
  simp only [loopLog, attemptLog, attemptInputs, famInputs, List.map_append, List.append_assoc]
  rw [List.getElem?_append_left (by simp only [List.length_map, List.length_ofFn]; omega)]
  simp only [List.getElem?_map, List.getElem?_ofFn]
  rfl

theorem stepPR_len_pos (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) (m : Nat) :
    0 < (stepPR P acc tape H m).1.length := by
  have := sampleR_length_ge P acc tape H m 0
  unfold stepPR
  omega

/-- One honest call, log and origin projections only (the step equation without the invocation
list). -/
theorem call_parts (cc : RTape → Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) {n : Nat}
    (f : Reply → CampN n) (k j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    (run H (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape
      Round155.tape (Adversary.prove_h k (fun r => ((f r).toAdv (k+1)))) j xs hs q h)).1 =
      (stepPR P acc tape H k).1 ++ ((cG cc P acc tape H k h).1 ++
        (run H (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape
          Round155.tape ((f (cG cc P acc tape H k h).2.reply).toAdv (k+1)) (j+1)
          ((stepPR P acc tape H k).2 :: xs) ((stepPR P acc tape H k).2 :: hs) q
          (hnG cc P acc tape H k h))).1) ∧
    (run H (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape
      Round155.tape (Adversary.prove_h k (fun r => ((f r).toAdv (k+1)))) j xs hs q h)).2.2.1 =
      List.replicate (stepPR P acc tape H k).1.length VisitTrace.Origin.sampler ++
        (List.replicate (cG cc P acc tape H k h).1.length VisitTrace.Origin.simulator ++
          (run H (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape
            Round155.tape ((f (cG cc P acc tape H k h).2.reply).toAdv (k+1)) (j+1)
            ((stepPR P acc tape H k).2 :: xs) ((stepPR P acc tape H k).2 :: hs) q
            (hnG cc P acc tape H k h))).2.2.1) := by
  have e := game_call_stepG cc P acc tape H f k j xs hs q h
  exact ⟨congrArg (fun z => z.1) e, congrArg (fun z => z.2.2.1) e⟩

theorem viewG_call_ge
    (cc : RTape → Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) {n : Nat}
    (f : Reply → CampN n) (k : Nat) (h : History) (m : Nat) (hmk : m ≤ k) :
    (viewG cc P acc tape H k (CampN.call f) h m).1 = [] ∧
      (viewG cc P acc tape H k (CampN.call f) h m).2 = [] := by
  simp only [viewG, if_pos hmk, and_self]

/-- At call `m` itself the run starts with the sampler segment. -/
theorem hit_here (cc : RTape → Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) {n : Nat}
    (f : Reply → CampN n) (k j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    ∃ (R : List (Bytes × State)) (R' : List VisitTrace.Origin),
      (run H (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape
        Round155.tape (Adversary.prove_h k (fun r => ((f r).toAdv (k+1)))) j xs hs q h)).1 =
          (stepPR P acc tape H k).1 ++ R ∧
      (run H (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape
        Round155.tape (Adversary.prove_h k (fun r => ((f r).toAdv (k+1)))) j xs hs q h)).2.2.1 =
          List.replicate (stepPR P acc tape H k).1.length VisitTrace.Origin.sampler ++ R' :=
  ⟨_, _, (call_parts cc P acc tape H f k j xs hs q h).1, (call_parts cc P acc tape H f k j xs hs q h).2⟩

/-- The run of the game is the view, then the sampler segment of call `m`, then the rest;
likewise the origin list (the segment is of sampler origin). -/
theorem view_hit_prefix
    (cc : RTape → Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) (m : Nat) :
    ∀ {n : Nat} (C : CampN n) (k j : Nat) (xs hs : List Public) (q : Nat) (h : History),
      k ≤ m → m < k + n →
        ∃ (R : List (Bytes × State)) (R' : List VisitTrace.Origin),
          (run H (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape
            Round155.tape (C.toAdv k) j xs hs q h)).1 =
              (viewG cc P acc tape H k C h m).1 ++ ((stepPR P acc tape H m).1 ++ R) ∧
          (run H (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape
            Round155.tape (C.toAdv k) j xs hs q h)).2.2.1 =
              (viewG cc P acc tape H k C h m).2 ++
                (List.replicate (stepPR P acc tape H m).1.length VisitTrace.Origin.sampler ++ R') := by
  intro n C
  induction C with
  | submit Q => intro k j xs hs q h h1 h2; omega
  | ask a f ih =>
    intro k j xs hs q h h1 h2
    obtain ⟨R, R', e1, e2⟩ := ih (H a) k j xs hs (q+1)
      ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩ h1 h2
    refine ⟨R, R', ?_, ?_⟩
    · simp only [CampN.toAdv]
      rw [game_hash_named, e1]
      simp only [viewG, List.cons_append]
    · simp only [CampN.toAdv]
      rw [game_hash_named, e2]
      simp only [viewG, List.cons_append]
  | call f ih =>
    intro k j xs hs q h h1 h2
    by_cases hmk : m ≤ k
    · have hkm : m = k := by omega
      obtain ⟨R, R', e1, e2⟩ := hit_here cc P acc tape H f k j xs hs q h
      refine ⟨R, R', ?_, ?_⟩
      · rw [hkm, toAdv_callG, (viewG_call_ge cc P acc tape H f k h k (le_refl k)).1, List.nil_append]
        exact e1
      · rw [hkm, toAdv_callG, (viewG_call_ge cc P acc tape H f k h k (le_refl k)).2, List.nil_append]
        exact e2
    · obtain ⟨R, R', e1, e2⟩ := ih (cG cc P acc tape H k h).2.reply (k+1) (j+1)
        ((stepPR P acc tape H k).2 :: xs) ((stepPR P acc tape H k).2 :: hs) q
        (hnG cc P acc tape H k h) (by omega) (by omega)
      refine ⟨R, R', ?_, ?_⟩
      · rw [toAdv_callG, (call_parts cc P acc tape H f k j xs hs q h).1, e1]
        simp only [viewG, if_neg hmk, List.append_assoc]
      · rw [toAdv_callG, (call_parts cc P acc tape H f k j xs hs q h).2, e2]
        simp only [viewG, if_neg hmk, List.append_assoc]

/-- The log and origin list of any observation that is the view, the sampler segment of call
`m`, then a remainder: a touch of the observation is a touch of the view. -/
theorem touch_of_decomp (P : PubData) (m0 : Nat) (s : CallSeeds)
    (V : List (Bytes × State) × List VisitTrace.Origin) (hlen : V.1.length = V.2.length)
    (S : List (Bytes × State)) (a0 : Bytes × State) (hS : S[0]? = some a0)
    (ha0 : isAddrR P m0 s a0.1) (hpos : 0 < S.length) (z : Round56.Observation)
    (R : List (Bytes × State)) (R' : List VisitTrace.Origin)
    (hlog : z.1 = V.1 ++ (S ++ R))
    (horg : z.2.2.1 = V.2 ++ (List.replicate S.length VisitTrace.Origin.sampler ++ R'))
    (touch : TouchObs P m0 s z) :
    ∃ q ∈ advEntries V, isAddrR P m0 s q := by
  obtain ⟨j, e, hj1, hj2, hj3, hno⟩ := touch
  have hL1 : z.1[V.1.length]? = some a0 := by
    rw [hlog, List.getElem?_append_right (le_refl _)]
    simp only [Nat.sub_self]
    rw [List.getElem?_append_left hpos]
    exact hS
  have hL2 : z.2.2.1[V.1.length]? = some VisitTrace.Origin.sampler := by
    rw [horg, hlen, List.getElem?_append_right (le_refl _)]
    simp only [Nat.sub_self]
    rw [List.getElem?_append_left (by simp only [List.length_replicate]; omega)]
    rw [List.getElem?_replicate]; simp only [hpos, if_true]
  have hjL : j < V.1.length := by
    by_contra hge
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hlt
    · subst heq
      rw [hL2] at hj2
      exact absurd (Option.some.inj hj2) (by decide)
    · exact hno ⟨V.1.length, a0, hlt, hL1, hL2, ha0⟩
  rw [hlog, List.getElem?_append_left hjL] at hj1
  rw [horg, List.getElem?_append_left (by rw [← hlen]; exact hjL)] at hj2
  refine ⟨e.1, ?_, hj3⟩
  unfold advEntries
  rw [List.mem_map]
  refine ⟨(e, VisitTrace.Origin.adversary), ?_, rfl⟩
  rw [List.mem_filter]
  refine ⟨?_, by simp⟩
  rw [List.mem_iff_getElem?]
  exact ⟨j, List.getElem?_zip_eq_some.mpr ⟨hj1, hj2⟩⟩

/-- The deterministic implication: a touch of the observation is a touch of the view. -/
theorem touch_obs_view
    (cc : RTape → Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) (m0 : Nat)
    {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder) (hm : m0 < n)
    (touch : TouchObs P m0 (tape m0)
      (run H (VisitTrace.experiment D AspisR33.dV_aspisR33
        (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape Round155.tape
          (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)))) :
    ∃ q ∈ advEntries (viewG cc P acc tape H 0 C Round168.Fixed.initial m0),
      isAddrR P m0 (tape m0) q := by
  obtain ⟨R, R', e1, e2⟩ := view_hit_prefix cc P acc tape H m0 C 0 0 [] [] 0
    Round168.Fixed.initial (Nat.zero_le _) (by omega)
  obtain ⟨hl, ho, -⟩ := run_experiment_full D H
    (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape Round155.tape
      (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)
  refine touch_of_decomp P m0 (tape m0)
    (viewG cc P acc tape H 0 C Round168.Fixed.initial m0)
    (viewG_len cc P acc tape H m0 C 0 _) (stepPR P acc tape H m0).1
    (addrR P m0 (tape m0) 0 0 0, H (addrR P m0 (tape m0) 0 0 0)) (stepPR_head P acc tape H m0)
    (addrR_isAddrR P m0 (tape m0)) (stepPR_len_pos P acc tape H m0) _
    (R ++ verLog D H (run H (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape
      Round155.tape (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).2.1)
    (R' ++ List.replicate (verLog D H (run H (VisitTrace.game (sampleR P acc tape) (cc tape)
      Round155.tape Round155.tape (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).2.1).length
        VisitTrace.Origin.verifier) ?_ ?_ touch
  · rw [hl, e1]; simp only [List.append_assoc]
  · rw [ho, e2]; simp only [List.append_assoc]

#print axioms stepPR_head
#print axioms view_hit_prefix
#print axioms touch_of_decomp
#print axioms touch_obs_view
end AspisRR.RoundSalt4
end
