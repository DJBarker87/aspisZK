import AspisBlitzRustConvCampaign
import AspisDigExtension

/-! One shared collision charge for filtered-model feedback coupling.
R remains a verdict function: no emitted Rust read bound is used. -/
set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustConv
open FS FS2 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisV8R19.OracleFiniteSupport
open AspisRefine.Extension AspisBlitzRustCampW2
attribute [local instance] Classical.propDecidable
-- Keep averages symbolic: never normalize the enormous finite oracle space.
attribute [local irreducible] mean

/-- Recorded replies really are the supplied verifier's replies. -/
theorem submission_reply {I A C : Type} [DecidableEq I]
    (V : C → Program I A Bool) (adv : Adversary I A C) (H : I → A)
    (n : Nat) (own full : Log I A) (hist : List (C × Bool))
    (r : Submission I A C Bool)
    (mem : r ∈ (eval H (simulate V id adv n own full hist)).2) :
    r.reply = (eval H (V r.context)).2 := by
  induction n generalizing own full hist with
  | zero => simp only [simulate, eval, List.not_mem_nil] at mem
  | succ n ih =>
    simp only [simulate, eval_bind, OracleProgramRecording.eval_record, eval,
      List.append_nil] at mem
    rcases List.mem_cons.mp mem with head | rest
    · subst r; rfl
    · exact ih _ _ _ rest

/-- Local forward/converse facts and two accepted-event coverage facts imply
prefix coverage of disagreements. These are explicitly generic interfaces;
none is asserted for the emitted source by this module. -/
theorem directional_prefix_coverage {C : Type}
    (V : C → Program Bytes State Bool) (S : C → Bool) (R : C → Bool)
    (bad bad' : C → Prop) (adv : Adversary Bytes State C) (H : Bytes → State)
    (k N : Nat) (iv : State)
    (rejects : ∀ c, S c = true → R c = false)
    (forward : ∀ c, R c = true → ¬ bad c → (eval H (V c)).2 = true)
    (reverse : ∀ c, S c = false → (eval H (V c)).2 = true → ¬ bad' c → R c = true)
    (cf : ∀ r ∈ (eval H (simulate (filtered S V) id adv k [] [] [])).2,
      R r.context = true → bad r.context → BinCombinedMerkleCollision.Coll iv N (r.log, ()))
    (cr : ∀ r ∈ (eval H (simulate (filtered S V) id adv k [] [] [])).2,
      r.reply = true → bad' r.context → BinCombinedMerkleCollision.Coll iv N (r.log, ())) :
    ∀ r ∈ (eval H (simulate (filtered S V) id adv k [] [] [])).2,
      R r.context ≠ r.reply → BinCombinedMerkleCollision.Coll iv N (r.log, ()) := by
  intro r hr ne
  have reply := submission_reply (filtered S V) adv H k [] [] [] r hr
  have fv : r.reply = (if S r.context then false else (eval H (V r.context)).2) := by
    rw [reply]
    cases hs : S r.context <;> simp [filtered, hs, eval]
  have hit := filtered_disagreement S (fun c => (eval H (V c)).2) R bad bad'
    rejects forward reverse r.context (by simpa only [← fv] using ne)
  rcases hit with ⟨accept,hbad⟩ | ⟨hs,accept,hbad⟩
  · exact cf r hr accept hbad
  · exact cr r hr (by simp [fv,hs,accept]) hbad

/-- Coupling error on any finite domain covering the filtered model program.
Only the MODEL read bound Rm is charged. The event may also depend on H,
so a fixed private extractor coin can be supplied by the caller. The theorem
still requires that the same event on the same visible view is intended. -/
theorem campaign_event_mass {C : Type}
    (V : C → Program Bytes State Bool) (S : C → Bool)
    (R : (Bytes → State) → C → Bool) (adv : Adversary Bytes State C)
    (k Q Rm : Nat) (iv : State)
    (bound : ∀ H c, (eval H (V c)).1.length ≤ Rm)
    (budget : ∀ H, ownReads (filtered S V) id adv H k [] [] ≤ Q)
    (covered : ∀ H r, r ∈ (eval H (simulate (filtered S V) id adv k [] [] [])).2 →
      R H r.context ≠ r.reply →
        BinCombinedMerkleCollision.Coll iv (Q+k*Rm) (r.log, ()))
    (s : Finset Bytes)
    (hs : support (simulate (filtered S V) id adv k [] [] []) ⊆ s)
    (g : Bytes → State) (event : (Bytes → State) → List (C × Bool) → Prop) :
    mean (fun h : {q // q ∈ s} → State =>
      indicator (event (extendWith s h g) (direct (R (extendWith s h g)) adv
        (extendWith s h g) k [] []))) ≤
    mean (fun h : {q // q ∈ s} → State =>
      indicator (event (extendWith s h g) (interaction (filtered S V) id adv
        (extendWith s h g) k [] []))) + BinCombinedMerkleCollision.kappa (Q+k*Rm) := by
  have coll : mean (fun h : {q // q ∈ s} → State =>
      indicator (prefixCollision iv (Q+k*Rm)
        (eval (extendWith s h g) (simulate (filtered S V) id adv k [] [] [])).2)) ≤
        BinCombinedMerkleCollision.kappa (Q+k*Rm) := by
    rw [finite_support_extension_law _ s hs g
      (fun v => indicator (prefixCollision iv (Q+k*Rm) v.2))]
    exact shared_collision_mass (filtered S V) id adv k Q Rm iv
      (fun H c => (filtered_reads S V H c).trans (bound H c)) budget
  calc
    _ ≤ mean (fun h : {q // q ∈ s} → State =>
        indicator (event (extendWith s h g) (interaction (filtered S V) id adv
          (extendWith s h g) k [] [])) +
        indicator (prefixCollision iv (Q+k*Rm)
          (eval (extendWith s h g) (simulate (filtered S V) id adv k [] [] [])).2)) := by
      apply mean_mono
      intro h
      apply le_trans (indicator_mono ?_) (indicator_or_le _ _)
      intro hit
      rcases views_eq_or_prefix_collision V S (R (extendWith s h g)) adv
        (extendWith s h g) k (Q+k*Rm) iv (covered (extendWith s h g)) with eq | hc
      · exact Or.inl (eq ▸ hit)
      · exact Or.inr hc
    _ ≤ _ := by
      rw [mean_add]
      exact add_le_add (le_refl _) coll

#check submission_reply
#print axioms submission_reply
#check directional_prefix_coverage
#print axioms directional_prefix_coverage
#check campaign_event_mass
#print axioms campaign_event_mass
end AspisBlitzRustConv
