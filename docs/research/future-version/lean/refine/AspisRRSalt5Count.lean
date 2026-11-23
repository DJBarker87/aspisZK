import AspisRRSalt4Census

/-! RR-SALT round 5, item 2 (a premise of the generic END theorem that `genR2` does not meet).

The generic consumer of rounds 75 to 170, `AspisRR.Round170.RR_end_collision_partition` (and the
modules it rests on, rounds 75 to 165), takes the premise
`forall H, Round75.samplerReads H T = Q_S` with ONE number `Q_S` for every oracle `H`.
For the model's `genN` this premise holds exactly: `Round191.sampler_total_N` gives `QSc n`.
For `genR2` it is false whenever the acceptance of an attempt depends on the oracle: the number of
sampler reads of a call is the length of the attempt loop's log, between one and eight attempts of
`786432` reads each, plus one tail read.

* `sampler_exact_one`: for the campaign that makes one honest call and then submits `Pr`, the
  sampler-origin count of the game of `genR2` is exactly the length of the sampler segment of call 0.
* `samplerReads_genR2_one`: `Round75.samplerReads H (genR2 ...)` is that length.
* `samplerReads_not_constant`: for the acceptance function `accHead` (accept iff the first answer is
  `0`) and any public data and tape, the oracle that is `0` everywhere gives `786433` sampler reads and
  an oracle that is a fixed non-zero state everywhere gives `8 * 786432 + 1`; so there is no `Q_S`
  with `samplerReads H T = Q_S` for all `H`.
This is a statement about the premise, not about the security of the real run. The corrected form of the
premise is `samplerReads H T <= Q_S`; the modules of rounds 75 to 165 that carry the equality are
listed in the record. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt5
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196
open AspisRR.RoundSalt3 AspisRR.RoundSalt4
attribute [local instance] Classical.propDecidable

def oneCall (Pr : Program Bytes State Input) : CampN 1 := .call fun _ => .submit Pr

theorem sampler_exact_one (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State)
    (Pr : Program Bytes State Input) :
    ((run H (VisitTrace.game (sampleR P acc tape) (callCodeR2 P acc tape)
        Round155.tape Round155.tape ((oneCall Pr).toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).2.2.1.filter
          (fun o => o = VisitTrace.Origin.sampler)).length =
      (eval H (sampleR P acc tape 0 0)).1.length := by
  simp only [oneCall, CampN.toAdv]
  obtain ⟨c, r, xs', hs', h', e, _⟩ :=
    origins_prove_h (sampleR P acc tape) (callCodeR2 P acc tape) Round155.tape Round155.tape 0
      (fun r => Round188.advOf Pr) 0 [] [] 0 Round168.Fixed.initial H
  rw [e, List.filter_append, List.filter_append, List.length_append, List.length_append]
  have i1 : ((run H (VisitTrace.game (sampleR P acc tape) (callCodeR2 P acc tape)
      Round155.tape Round155.tape (Round188.advOf Pr) (0+1) xs' hs' 0 h')).2.2.1.filter
        (fun o => o = VisitTrace.Origin.sampler)).length = 0 := by
    simp only [Round188.game_advOf, Round188.run_advPart]
    exact count_replicate_other _ _ (by intro h; cases h)
  rw [count_replicate_self, count_replicate_other _ _ (by intro h; cases h)]
  rw [Subsingleton.elim (Round155.tape 0) 0]
  omega

theorem samplerReads_genR2_one (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State)
    (Pr : Program Bytes State Input) (D : LiteralByteProtocol.Decoder) :
    Round75.samplerReads H (genR2 P acc tape (oneCall Pr) D) =
      (eval H (sampleR P acc tape 0 0)).1.length := by
  unfold Round75.samplerReads
  rw [Round188.samplerReads_origins, genR2, experiment_origins, List.filter_append]
  rw [List.length_append, sampler_exact_one, count_replicate_other _ _ (by intro h; cases h)]
  exact Nat.add_zero _

/-- Accept an attempt iff the first answer it read is `0`. -/
def accHead : AccFn := fun _ _ v => decide (v.head? = some 0)

theorem head_const (P : PubData) (m : Nat) (s : CallSeeds) (k : Nat) (c : State) :
    ((attemptInputs P m s k).map (fun _ => c)).head? = some c := by
  have hl : (attemptInputs P m s k) ≠ [] := by
    intro h
    have := attemptInputs_length P m s k
    rw [h] at this
    simp at this
  cases hh : attemptInputs P m s k with
  | nil => exact absurd hh hl
  | cons a l => simp

theorem sampler_len_zero (P : PubData) (tape : RTape) :
    (eval (fun _ => (0 : State)) (sampleR P accHead tape 0 0)).1.length = 786432 + 1 := by
  rw [sampleR_eval]
  simp only [loopLog, List.length_append, attemptLog_length, List.length_singleton]
  have : accHead 0 0 ((attemptInputs P 0 (tape 0) 0).map (fun _ => (0 : State))) = true := by
    simp only [accHead, head_const]
    simp
  rw [this]
  simp

theorem loop_len_const (P : PubData) (m : Nat) (s : CallSeeds) (c : State) (hc : c ≠ 0) :
    ∀ (r k : Nat), (loopLog P accHead m s (fun _ => c) k r).length = (r + 1) * 786432 := by
  intro r
  induction r with
  | zero => intro k; simp only [loopLog, attemptLog_length, Nat.zero_add, Nat.one_mul]
  | succ r ih =>
    intro k
    simp only [loopLog, List.length_append, attemptLog_length]
    have : accHead m k ((attemptInputs P m s k).map (fun _ => c)) = false := by
      simp only [accHead, head_const]
      simp [hc]
    rw [this]
    simp only []
    rw [ih (k + 1)]
    omega

theorem sampler_len_const (P : PubData) (tape : RTape) (c : State) (hc : c ≠ 0) :
    (eval (fun _ => c) (sampleR P accHead tape 0 0)).1.length = 8 * 786432 + 1 := by
  rw [sampleR_eval]
  simp only [List.length_append, List.length_singleton]
  rw [loop_len_const P 0 (tape 0) c hc 7 0]

theorem samplerReads_not_constant (P : PubData) (tape : RTape) (Pr : Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (hn : ∃ c : State, c ≠ 0) :
    ¬ ∃ Q_S : Nat, ∀ H : Bytes → State,
      Round75.samplerReads H (genR2 P accHead tape (oneCall Pr) D) = Q_S := by
  rintro ⟨Q, hQ⟩
  obtain ⟨c, hc⟩ := hn
  have a := hQ (fun _ => 0)
  have b := hQ (fun _ => c)
  rw [samplerReads_genR2_one, sampler_len_zero] at a
  rw [samplerReads_genR2_one, sampler_len_const P tape c hc] at b
  omega

theorem state_has_nonzero : ∃ c : State, c ≠ 0 := by
  first | exact ⟨1, one_ne_zero⟩ | exact exists_ne 0

theorem samplerReads_not_constant' (P : PubData) (tape : RTape) (Pr : Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) :
    ¬ ∃ Q_S : Nat, ∀ H : Bytes → State,
      Round75.samplerReads H (genR2 P accHead tape (oneCall Pr) D) = Q_S :=
  samplerReads_not_constant P tape Pr D state_has_nonzero

#print axioms sampler_exact_one
#print axioms samplerReads_genR2_one
#print axioms samplerReads_not_constant
#print axioms samplerReads_not_constant'
end AspisRR.RoundSalt5
end
