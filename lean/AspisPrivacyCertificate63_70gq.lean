import AspisPrivacyCertificate63_70gn
import AspisPrivacyCertificate63_70gp

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open AspisRR.Fixed AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35





open PTOP.ComposeFactor38P PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP




/-- A published start answer's original native transcript consumer is
public. Every source/root/site/replay join is supplied internally. -/
theorem native_published_start_consumer_public70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (k : Fin 8) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub)
    (a e : (Occurrence33 × Bytes) × State)
    (producer_read_added : a ∈ nativeHistory68 s0 store x u)
    (read_added : e ∈ nativeHistory68 s0 store x u)
    (attempt_added : (callSite36s a.1.1).1 = k.val)
    (start_added : (callSite36s a.1.1).2 = .semanticStart ∨ (callSite36s a.1.1).2 = .openingStart)
    (consumer_added : TranscriptConsumer70 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun j => u (.inl j)) (fun _ => x (anchor57 s0 store)) e.1.2)
    (window_added : a.2 ∈ windows56 s0.publicInput.pubBytes.length e.1.2) :
    ¬hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) e.1.2 := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  let domain := sourceWhole35 s store (cut38 store) (fun j => u (.inl j)) (fun _ => x (anchor57 s0 store))
  have public_s : s.publicInput = s0.publicInput := (withCoins_public50 s0 (jointCoins62 u)).1
  have precheck := (labelled_guarded_read_attempt36s H s store a producer_read_added).1
  have safe := good_source_safe65 s0 store publish0 Dc67 x u good_added
  have faithful := eval_value65 H (honestCallGuarded21 s store) (a.1.2,a.2)
    (labelled_source_read36s H s store a producer_read_added)
  have origin := native_start_origin70 s0 store x u guard_added c2width_added a producer_read_added start_added
  rcases origin with ⟨p,address_p,site_p⟩ | ⟨p,address_p,site_p⟩
  · have shape : Shape35 s0.publicInput.pubBytes.length .semanticStart a.1.2 := by
      rw [← address_p]
      have sh : Shape35 s.publicInput.pubBytes.length .semanticStart (semanticRoot36s p) :=
        semantic_start_shape35 s.publicInput _
      rwa [public_s] at sh
    have dom := native_classified_domain70 s0 store x u a producer_read_added .semanticStart .transcriptState shape rfl
    let point : TranscriptPoint70 H s store domain := ⟨a.1.2,.semanticStart,trivial,(by rw [public_s]; exact shape),dom⟩
    have uses := native_start_consumer_rows70 s0 store x u guard_added c2width_added precheck safe point (Or.inl rfl)
      e read_added consumer_added (by change H a.1.2 ∈ _; rwa [faithful])
    rcases uses with ⟨q,root_q,site_q⟩ | ⟨q,root_q,site_q⟩
    · have roots : semanticRoot36s p = semanticRoot36s q := address_p.trans root_q
      have sites := source_prefix_point_keys36s s store (cut38 store) (fun j => u (.inl j))
        (fun _ => x (anchor57 s0 store)) guard_added precheck safe (.start p) (.start q) roots
      have attempts : q.attempt = k.val := (congrArg Prod.fst sites).symm.trans
        ((congrArg Prod.fst site_p).trans attempt_added)
      apply native_published_zero_consumers_public70 s0 store publish0 x u k pub published_added e read_added
      exact Or.inl (by simpa only [attempts] using site_q)
    · exact False.elim (different_kinds35 _ (public_guard35 s0.publicInput guard_added).1
        .semanticStart .openingStart _ _ shape (opening_start_shape35 _ _ _) (by decide) root_q)
  · have shape : Shape35 s0.publicInput.pubBytes.length .openingStart a.1.2 := by
      rw [← address_p]
      exact opening_start_shape35 _ _ _
    have dom := native_classified_domain70 s0 store x u a producer_read_added .openingStart .transcriptState shape rfl
    let point : TranscriptPoint70 H s store domain := ⟨a.1.2,.openingStart,trivial,(by rw [public_s]; exact shape),dom⟩
    have uses := native_start_consumer_rows70 s0 store x u guard_added c2width_added precheck safe point (Or.inr rfl)
      e read_added consumer_added (by change H a.1.2 ∈ _; rwa [faithful])
    rcases uses with ⟨q,root_q,site_q⟩ | ⟨q,root_q,site_q⟩
    · exact False.elim (different_kinds35 _ (public_guard35 s0.publicInput guard_added).1
        .openingStart .semanticStart _ _ shape (semantic_start_shape35 s0.publicInput _) (by decide) root_q)
    · have roots : (OpeningFrame5.start s.variant p.semanticState).address =
          (OpeningFrame5.start s.variant q.source.semanticState).address := address_p.trans root_q
      have attempts := source_opening_start_key35 s store (cut38 store) (fun j => u (.inl j))
        (fun _ => x (anchor57 s0 store)) guard_added precheck safe p.attempt q.source.attempt p.target q.source.target
        p.reached q.source.reached p.material q.source.material p.context q.source.context p.seed q.source.seed
        p.semanticState q.source.semanticState p.opened q.source.opened (congrArg H roots)
      have attempt_q : q.source.attempt = k.val := attempts.symm.trans
        ((congrArg Prod.fst site_p).trans attempt_added)
      apply native_published_zero_consumers_public70 s0 store publish0 x u k pub published_added e read_added
      exact Or.inr (by simpa only [attempt_q] using site_q)

#print axioms native_published_start_consumer_public70
end PTOP.AspisPrivacyCertificate62
