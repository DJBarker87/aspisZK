import AspisBlitzRustConvMass

/-! Model-side extractor logs along Rust feedback. This is a ghost replay,
not a purported emitted SHA trace. Only model reads are charged in coupling. -/
set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustConvW2
open FS FS2 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisV8R19.OracleFiniteSupport AspisRefine.Extension
open AspisBlitzRustCampW2 AspisBlitzRustConv
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- Each record stores the cumulative adversary+MODEL log after this input.
The adversary sees only its own reads and R's replies. V's bit is discarded.
For filtered V, rejected syntax contributes no verifier reads. -/
def shadow {I A C : Type} (V : C → Program I A Bool) (R : C → Bool)
    (adv : Adversary I A C) (H : I → A) :
    Nat → Log I A → Log I A → List (C × Bool) → List (Submission I A C Bool)
  | 0, _, _, _ => []
  | n+1, own, full, hist =>
    let a := eval H (adv own hist)
    let log := full ++ a.1 ++ (eval H (V a.2)).1
    ⟨a.2,R a.2,log⟩ :: shadow V R adv H n (own ++ a.1) log (hist ++ [(a.2,R a.2)])

/-- The ghost log does not change the direct Rust-feedback experiment. -/
theorem shadow_view {I A C : Type} (V : C → Program I A Bool) (R : C → Bool)
    (adv : Adversary I A C) (H : I → A) (n : Nat)
    (own full : Log I A) (hist : List (C × Bool)) :
    (shadow V R adv H n own full hist).map (fun r => (r.context,r.reply)) =
      direct R adv H n own hist := by
  induction n generalizing own full hist with
  | zero => rfl
  | succ n ih => simp only [shadow,direct,List.map_cons,ih]

/-- Matching feedback reconstructs exactly the same cumulative model log at
EVERY submission. This is stronger than equality of visible verdicts alone. -/
theorem shadow_eq_model_of_view_eq {I A C : Type} [DecidableEq I]
    (V : C → Program I A Bool) (R : C → Bool)
    (adv : Adversary I A C) (H : I → A) (n : Nat)
    (own full : Log I A) (hist : List (C × Bool))
    (same : direct R adv H n own hist = interaction V id adv H n own hist) :
    shadow V R adv H n own full hist = (eval H (simulate V id adv n own full hist)).2 := by
  induction n generalizing own full hist with
  | zero => rfl
  | succ n ih =>
    simp only [direct,interaction] at same
    have head := (List.cons.inj same).1
    have reply : R (eval H (adv own hist)).2 = (eval H (V (eval H (adv own hist)).2)).2 :=
      congrArg Prod.snd head
    have tail := (List.cons.inj same).2
    simp only [reply] at tail
    simp only [shadow,simulate,eval_bind,OracleProgramRecording.eval_record,eval,List.append_nil]
    rw [reply]
    exact congrArg (List.cons _) (ih _ _ _ tail)

/-- Any extractor on the recorded model-side log transports without changing
its coins or cut. A source-log extractor is deliberately not asserted equal. -/
theorem logged_event_containment {C : Type}
    (V : C → Program Bytes State Bool) (S : C → Bool) (R : C → Bool)
    (adv : Adversary Bytes State C) (H : Bytes → State) (k N : Nat) (iv : State)
    (covered : ∀ r ∈ (eval H (simulate (filtered S V) id adv k [] [] [])).2,
      R r.context ≠ r.reply → BinCombinedMerkleCollision.Coll iv N (r.log, ()))
    (event : List (Submission Bytes State C Bool) → Prop)
    (hit : event (shadow (filtered S V) R adv H k [] [] [])) :
    event (eval H (simulate (filtered S V) id adv k [] [] [])).2 ∨
      prefixCollision iv N (eval H (simulate (filtered S V) id adv k [] [] [])).2 := by
  rcases views_eq_or_prefix_collision V S R adv H k N iv covered with eq | bad
  · exact Or.inl (shadow_eq_model_of_view_eq (filtered S V) R adv H k [] [] [] eq ▸ hit)
  · exact Or.inr bad

/-- Generic extractor-aware coupling. The event may choose ANY failing
accepted submission and inspect its whole model-side log. Every local source
and coverage obligation remains visible in covered; no Rust instantiation is
claimed. Unlike campaign_event_mass, event need not be a function of the view. -/
theorem logged_campaign_mass {C : Type}
    (V : C → Program Bytes State Bool) (S : C → Bool)
    (R : (Bytes → State) → C → Bool) (adv : Adversary Bytes State C)
    (k Q Rm : Nat) (iv : State)
    (bound : ∀ H c, (eval H (V c)).1.length ≤ Rm)
    (budget : ∀ H, ownReads (filtered S V) id adv H k [] [] ≤ Q)
    (covered : ∀ H r, r ∈ (eval H (simulate (filtered S V) id adv k [] [] [])).2 →
      R H r.context ≠ r.reply → BinCombinedMerkleCollision.Coll iv (Q+k*Rm) (r.log, ()))
    (s : Finset Bytes) (hs : support (simulate (filtered S V) id adv k [] [] []) ⊆ s)
    (g : Bytes → State)
    (event : (Bytes → State) → List (Submission Bytes State C Bool) → Prop) :
    mean (fun h : {q // q ∈ s} → State => indicator
      (event (extendWith s h g) (shadow (filtered S V) (R (extendWith s h g)) adv
        (extendWith s h g) k [] [] []))) ≤
    mean (fun h : {q // q ∈ s} → State => indicator
      (event (extendWith s h g)
        (eval (extendWith s h g) (simulate (filtered S V) id adv k [] [] [])).2)) +
      BinCombinedMerkleCollision.kappa (Q+k*Rm) := by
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
        indicator (event (extendWith s h g)
          (eval (extendWith s h g) (simulate (filtered S V) id adv k [] [] [])).2) +
        indicator (prefixCollision iv (Q+k*Rm)
          (eval (extendWith s h g) (simulate (filtered S V) id adv k [] [] [])).2)) := by
      apply mean_mono
      intro h
      exact (indicator_mono (logged_event_containment V S (R (extendWith s h g)) adv
        (extendWith s h g) k (Q+k*Rm) iv (covered (extendWith s h g)) (event (extendWith s h g)))).trans
        (indicator_or_le _ _)
    _ ≤ _ := by rw [mean_add]; exact add_le_add (le_refl _) coll

/-- Fixed-coin failure event reads each submission's explicit MODEL log.
There are no honest submissions: C and each statement are adversary-selected. -/
def extractionFailure {I A C Coin W : Type} (extract : Coin → C → Log I A → Option W)
    (coin : Coin) (runs : List (Submission I A C Bool)) : Prop :=
  ∃ r ∈ runs, r.reply = true ∧ extract coin r.context r.log = none

#check shadow_view
#print axioms shadow_view
#check shadow_eq_model_of_view_eq
#print axioms shadow_eq_model_of_view_eq
#check logged_event_containment
#print axioms logged_event_containment
#check logged_campaign_mass
#print axioms logged_campaign_mass
end AspisBlitzRustConvW2
