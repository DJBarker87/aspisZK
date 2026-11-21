import AspisRR196_191Run
import AspisRR189Outside

/-! Round 192, item 1 (structural part only): in the `N`-call experiment `genN`
of ANY interleaved campaign, every log entry whose origin is `sampler` is an
entry of some call's sampler program, and so its input has width 138 or 0; and
every honest leaf address has width 514. These are the `N`-call analogues of
round 189's `sample_entry_width` and `leaf_width` (which were proved for the two
fixed honest calls). They establish that a sampler read is never the first read
of a salted leaf address, for every `N` and every interleaving. They do not
bound any probability. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round196
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round196
attribute [local instance] Classical.propDecidable

/-- Every sampler-origin entry of the pair (log, origins) satisfies `P`. -/
def SamplerSafe (P : Bytes × State → Prop) (L : List (Bytes × State))
    (O : List VisitTrace.Origin) : Prop :=
  ∀ (i : Nat) (e : Bytes × State), L[i]? = some e → O[i]? = some VisitTrace.Origin.sampler → P e

theorem safe_append (P : Bytes × State → Prop) (A B : List (Bytes × State))
    (X Y : List VisitTrace.Origin) (len : A.length = X.length)
    (a : SamplerSafe P A X) (b : SamplerSafe P B Y) : SamplerSafe P (A ++ B) (X ++ Y) := by
  intro i e hl ho
  by_cases c : i < A.length
  · rw [List.getElem?_append_left c] at hl
    rw [List.getElem?_append_left (by omega)] at ho
    exact a i e hl ho
  · rw [List.getElem?_append_right (by omega)] at hl
    rw [List.getElem?_append_right (by omega)] at ho
    rw [← len] at ho
    exact b _ e hl ho

theorem safe_other (P : Bytes × State → Prop) (L : List (Bytes × State)) (m : Nat)
    (o : VisitTrace.Origin) (ne : o ≠ VisitTrace.Origin.sampler) :
    SamplerSafe P L (List.replicate m o) := by
  intro i e _ ho
  rw [List.getElem?_replicate] at ho
  split at ho
  · cases ho; exact absurd rfl ne
  · cases ho

theorem safe_sampler (P : Bytes × State → Prop) (L : List (Bytes × State))
    (h : ∀ e ∈ L, P e) : SamplerSafe P L (List.replicate L.length VisitTrace.Origin.sampler) := by
  intro i e hl _
  exact h e (List.mem_of_getElem? hl)

theorem safe_nil (P : Bytes × State → Prop) : SamplerSafe P [] [] := by
  intro i e hl; simp at hl

/-- One adversary read, log form. -/
theorem log_hash {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (a : Bytes) (k : State → Adversary) (j : Nat) (xs hs : List Public)
    (q : Nat) (h : History) (H : Bytes → State) :
    (run H (VisitTrace.game sample code nc pc (.hash a k) j xs hs q h)).1 =
      (a,H a) ::
        (run H (VisitTrace.game sample code nc pc (k (H a)) j xs hs (q+1)
          ⟨put h.table a (H a), h.log ++ [(a,H a)], h.replies⟩)).1 := by
  simp only [VisitTrace.game, run]

/-- One honest call, log form with the origin form of round 191. -/
theorem log_prove_h {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (i : Nat) (k : Reply → Adversary) (j : Nat) (xs hs : List Public)
    (q : Nat) (h : History) (H : Bytes → State) :
    ∃ (CL : List (Bytes × State)) (r : Reply) (xs' hs' : List Public) (h' : History),
      (run H (VisitTrace.game sample code nc pc (.prove_h i k) j xs hs q h)).1 =
        (eval H (sample i (nc j))).1 ++ (CL ++
          (run H (VisitTrace.game sample code nc pc (k r) (j+1) xs' hs' q h')).1) ∧
      (run H (VisitTrace.game sample code nc pc (.prove_h i k) j xs hs q h)).2.2.1 =
        List.replicate (eval H (sample i (nc j))).1.length VisitTrace.Origin.sampler ++
          (List.replicate CL.length VisitTrace.Origin.simulator ++
          (run H (VisitTrace.game sample code nc pc (k r) (j+1) xs' hs' q h')).2.2.1) := by
  simp only [VisitTrace.game, Round97.run_seq, Round155.run_lift, track_eval, invoke, run]
  exact ⟨_, _, _, _, _, rfl, rfl⟩

/-- The sampler program's entries, for any call index: derivation reads of width
138 and the trailing empty read. -/
theorem sampleN_entry_width (tape : Nat → State) (H : Bytes → State) (a : Nat)
    (e : Bytes × State) (he : e ∈ (eval H (sampleN tape a 0)).1) :
    e.1.length = 138 ∨ e.1.length = 0 := by
  rw [sampleN_eval] at he
  rcases List.mem_append.mp he with m | m
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
    left
    unfold inputsN at hz
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
    norm_num [deriveN,Round84.privateTag,bytes_length]
  · right
    have : e = ([],H []) := List.mem_singleton.mp m
    subst this
    rfl

theorem game_safe (tape : Nat → State) (H : Bytes → State) :
    ∀ {n : Nat} (C : CampN n) (k j : Nat) (xs hs : List Public) (q : Nat) (h : History),
      SamplerSafe (fun e => e.1.length = 138 ∨ e.1.length = 0)
        (run H (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape Round155.tape
          (C.toAdv k) j xs hs q h)).1
        (run H (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape Round155.tape
          (C.toAdv k) j xs hs q h)).2.2.1 := by
  intro n C
  induction C with
  | submit P =>
    intro k j xs hs q h
    simp only [CampN.toAdv, Round188.game_advOf, Round188.run_advPart]
    exact safe_other _ _ _ _ (by intro h; cases h)
  | ask a f ih =>
    intro k j xs hs q h
    simp only [CampN.toAdv]
    rw [log_hash, origins_hash]
    have one : SamplerSafe (fun e : Bytes × State => e.1.length = 138 ∨ e.1.length = 0) [(a,H a)]
        [VisitTrace.Origin.adversary] := safe_other _ _ 1 _ (by intro h; cases h)
    simpa using safe_append _ [(a,H a)] _ [VisitTrace.Origin.adversary] _ rfl one (ih (H a) k j xs hs (q+1) _)
  | call f ih =>
    intro k j xs hs q h
    simp only [CampN.toAdv]
    obtain ⟨CL, r, xs', hs', h', e1, e2⟩ :=
      log_prove_h (sampleN tape) (callCodeN tape) Round155.tape Round155.tape k
        (fun r => (f r).toAdv (k+1)) j xs hs q h H
    rw [e1, e2]
    have samp := safe_sampler (fun e : Bytes × State => e.1.length = 138 ∨ e.1.length = 0)
      (eval H (sampleN tape k (Round155.tape j))).1
      (fun e he => sampleN_entry_width tape H k e he)
    have rest := safe_append (fun e : Bytes × State => e.1.length = 138 ∨ e.1.length = 0) CL _
      (List.replicate CL.length VisitTrace.Origin.simulator) _ (by simp)
      (safe_other _ _ _ _ (by intro h; cases h)) (ih r (k+1) (j+1) xs' hs' q h')
    exact safe_append _ _ _ _ _ (by simp) samp rest

theorem game_len (tape : Nat → State) (H : Bytes → State) :
    ∀ {n : Nat} (C : CampN n) (k j : Nat) (xs hs : List Public) (q : Nat) (h : History),
      (run H (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape Round155.tape
        (C.toAdv k) j xs hs q h)).1.length =
      (run H (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape Round155.tape
        (C.toAdv k) j xs hs q h)).2.2.1.length := by
  intro n C
  induction C with
  | submit P =>
    intro k j xs hs q h
    simp only [CampN.toAdv, Round188.game_advOf, Round188.run_advPart, List.length_replicate]
  | ask a f ih =>
    intro k j xs hs q h
    simp only [CampN.toAdv]
    rw [log_hash, origins_hash, List.length_cons, List.length_cons,
      ih (H a) k j xs hs (q+1) _]
  | call f ih =>
    intro k j xs hs q h
    simp only [CampN.toAdv]
    obtain ⟨CL, r, xs', hs', h', e1, e2⟩ :=
      log_prove_h (sampleN tape) (callCodeN tape) Round155.tape Round155.tape k
        (fun r => (f r).toAdv (k+1)) j xs hs q h H
    rw [e1, e2]
    simp only [List.length_append, List.length_replicate]
    rw [ih r (k+1) (j+1) xs' hs' q h']

/-- The sampler-origin entries of the full `N`-call experiment (adversary reads,
honest calls in any order, then the terminal verifier) all have width 138 or 0. -/
theorem sampler_entries_narrow {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Nat) (e : Bytes × State)
    (hl : (run H (genN tape C D)).1[i]? = some e)
    (ho : (run H (genN tape C D)).2.2.1[i]? = some VisitTrace.Origin.sampler) :
    e.1.length = 138 ∨ e.1.length = 0 := by
  have log : (run H (genN tape C D)).1 =
      (run H (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape Round155.tape
        (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).1 ++
      (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33
        (run H (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape Round155.tape
          (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).2.1.forgery)).1 := by
    simp only [genN, VisitTrace.experiment, Round97.run_seq, Round155.run_lift, run, List.append_nil]
  have org := experiment_origins D H (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape
    Round155.tape (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)
  rw [log] at hl
  unfold genN at ho
  rw [org] at ho
  exact safe_append (fun e : Bytes × State => e.1.length = 138 ∨ e.1.length = 0) _ _ _ _
    (game_len tape H C 0 0 [] [] 0 Round168.Fixed.initial)
    (game_safe tape H C 0 0 [] [] 0 Round168.Fixed.initial)
    (safe_other _ _ _ VisitTrace.Origin.verifier (by intro h; cases h)) i e hl ho

/-- Every honest leaf address, for any salts, any base leaf and any position, has
the leaf-frame width 514. -/
theorem leaf_width_N (σ : Leaf → Nat → State) (b : Leaf) (i : Nat) :
    (Round163Core.indexedAddress σ b i).length = 514 := by
  rw [Round176.indexed_address_frame]
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate,bytes_length]

theorem leaf_not_sampler_entry (σ : Leaf → Nat → State) (b : Leaf) (i : Nat) :
    ¬ ((Round163Core.indexedAddress σ b i).length = 138 ∨
       (Round163Core.indexedAddress σ b i).length = 0) := by
  rw [leaf_width_N]; omega

#print axioms safe_append
#print axioms log_prove_h
#print axioms sampleN_entry_width
#print axioms game_len
#print axioms game_safe
#print axioms sampler_entries_narrow
#print axioms leaf_width_N
#print axioms leaf_not_sampler_entry
end AspisRR.Round196
end
