import AspisBlitzRustCampW2Simulator
import TraceAppend

/-! One collision charge for the explicit simulator's shared log. This does
not identify Stage2.Bad with a collision in the emitted verifier's trace. -/
set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustCampW2
open FS FS2 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
attribute [local instance] Classical.propDecidable

/-- Every stored transcript is a prefix of the same complete issued-read log. -/
theorem submission_prefix {I A C O : Type} [DecidableEq I]
    (V : C → Program I A O) (bit : O → Bool) (adv : Adversary I A C)
    (H : I → A) (n : Nat) (own full : Log I A) (hist : List (C × Bool))
    (r : Submission I A C O)
    (mem : r ∈ (eval H (simulate V bit adv n own full hist)).2) :
    ∃ tail, full ++ (eval H (simulate V bit adv n own full hist)).1 = r.log ++ tail := by
  induction n generalizing own full hist with
  | zero => simp only [simulate, eval, List.not_mem_nil] at mem
  | succ n ih =>
    simp only [simulate, eval_bind, OracleProgramRecording.eval_record, eval,
      List.append_nil] at mem ⊢
    rcases List.mem_cons.mp mem with head | rest
    · subst r
      refine ⟨(eval H (simulate V bit adv n
        (own ++ (eval H (adv own hist)).1)
        (full ++ (eval H (adv own hist)).1 ++ (eval H (V (eval H (adv own hist)).2)).1)
        (hist ++ [((eval H (adv own hist)).2,bit (eval H (V (eval H (adv own hist)).2)).2)]))).1, ?_⟩
      simp only [List.append_assoc]
    · obtain ⟨tail,ht⟩ := ih _ _ _ rest
      exact ⟨tail, by simpa only [List.append_assoc] using ht⟩

/-- Union of collisions at any recorded submission prefix, using one global
threshold N. There is no factor k and no independence assumption. -/
def prefixCollision {C O : Type} (iv : State) (N : Nat)
    (runs : List (Submission Bytes State C O)) : Prop :=
  ∃ r ∈ runs, BinCombinedMerkleCollision.Coll iv N (r.log, ())

theorem prefix_collision_in_full {C O : Type}
    (V : C → Program Bytes State O) (bit : O → Bool) (adv : Adversary Bytes State C)
    (H : Bytes → State) (k N : Nat) (iv : State)
    (hit : prefixCollision iv N (eval H (simulate V bit adv k [] [] [])).2) :
    BinCombinedMerkleCollision.Coll iv N (eval H (simulate V bit adv k [] [] [])) := by
  obtain ⟨r,hr,hc⟩ := hit
  obtain ⟨tail,ht⟩ := submission_prefix V bit adv H k [] [] [] r hr
  simp only [List.nil_append] at ht
  change hitsBad _ emptyTable _ at hc ⊢
  rw [ht]
  exact TraceAppend.hitsBad_of_prefix _ _ _ _ hc

/-- Actual probability theorem for this explicit simulator, not a Rust Bad
bound. Q counts own reads and R bounds one supplied V invocation for every H. -/
theorem shared_collision_mass {C O : Type}
    (V : C → Program Bytes State O) (bit : O → Bool) (adv : Adversary Bytes State C)
    (k Q R : Nat) (iv : State)
    (bound : ∀ (H : Bytes → State) c, (eval H (V c)).1.length ≤ R)
    (budget : ∀ H : Bytes → State, ownReads V bit adv H k [] [] ≤ Q) :
    lazyMean (simulate V bit adv k [] [] []) emptyTable
      (fun v => indicator (prefixCollision iv (Q+k*R) v.2)) ≤
      BinCombinedMerkleCollision.kappa (Q+k*R) := by
  apply le_trans (AllAddressFiatShamir.lazyMean_mono_of_eval _ _ _ ?_)
    (BinCombinedMerkleCollision.mass iv (Q+k*R) (simulate V bit adv k [] [] []) ?_)
  · intro H
    exact indicator_mono (prefix_collision_in_full V bit adv H k (Q+k*R) iv)
  · intro H
    exact (AspisRR.RoundKS3.firstReads_le_length3 _ _).trans
      (simulation_budget V bit adv H k Q R (bound H) (budget H))

#check submission_prefix
#print axioms submission_prefix
#check prefix_collision_in_full
#print axioms prefix_collision_in_full
#check shared_collision_mass
#print axioms shared_collision_mass
end AspisBlitzRustCampW2
