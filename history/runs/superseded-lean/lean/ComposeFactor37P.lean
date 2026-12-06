import ComposeSeparation36P
/- Pass 36 pivot port of lean/ComposeFactor37.lean (sha256 18dea3def4e5aa13): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Factor-law attachment, step (2): attempt slices of the role carrier.
The attempt coordinate of every reached role is the retry counter. -/
noncomputable section
open Classical
namespace PTOP.ComposeFactor37P
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeSeparation36sP
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PVSim.Round23 PVSim.Round23.Provenance
open PrivacyGame PrivacyGame.Chain
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

theorem slice_index37 {O : Type} (p : Code33 O) (bound : AllRoles33 (fun r => r.1 < 8) p)
    (r : Occurrence33) (hr : r ∈ roles33 p) : ((fullEncode33 p r).1 : Nat) = r.1 := by
  have rb := roles_property33 p _ bound r hr
  simp only [fullEncode33,Nat.mod_eq_of_lt rb]

/-- Roles of different attempts are different coordinates of the role carrier. -/
theorem attempt_disjoint37 {O : Type} (p : Code33 O) (bound : AllRoles33 (fun r => r.1 < 8) p)
    (r s : Occurrence33) (hr : r ∈ roles33 p) (hs : s ∈ roles33 p) (different : r.1 ≠ s.1) :
    fullEncode33 p r ≠ fullEncode33 p s := by
  intro eq
  apply different
  rw [← slice_index37 p bound r hr,← slice_index37 p bound s hs,eq]

/-- For the guarded call every role lies in an attempt slice below 8, and the
slice coordinate of a role is exactly its retry counter (call_range33). -/
theorem guarded_slice37 {C D : Type} (s : CallInputs21 C D) (store : Store) :
    ∀ r ∈ roles33 (guarded33 s store), r.1 < 8 ∧ ((fullEncode33 (guarded33 s store) r).1 : Nat) = r.1 := by
  intro r hr
  have bound : AllRoles33 (fun r => r.1 < 8) (guarded33 s store) :=
    all_mono33 _ (guarded_range33 s store).1 (fun r h => h.2)
  exact ⟨roles_property33 _ _ bound r hr,slice_index37 _ bound r hr⟩

theorem guarded_attempt_disjoint37 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (r t : Occurrence33) (hr : r ∈ roles33 (guarded33 s store)) (ht : t ∈ roles33 (guarded33 s store))
    (different : r.1 ≠ t.1) : fullEncode33 (guarded33 s store) r ≠ fullEncode33 (guarded33 s store) t :=
  attempt_disjoint37 _ (all_mono33 _ (guarded_range33 s store).1 (fun r h => h.2)) r t hr ht different

#print axioms attempt_disjoint37
#print axioms guarded_attempt_disjoint37

/-- A retry whose nonce equals an earlier reached attempt's nonce cannot reserve:
the threaded store already holds it. The digest is irrelevant. -/
theorem reserved_reread37 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (i j : Nat) (target : Store) (before : i < j) (reached : Reached35 H s 8 0 store j target)
    (earlier later : Secrets)
    (oldOk : getSecrets (s.data i).coins (s.data i).available = .ok earlier)
    (same : later.nonce = earlier.nonce) (digest : State) :
    reserve digest later.nonce target = none := by
  have nonces := reached_nonces35 H s 8 0 store j target reached
  simp only [Nat.sub_zero] at nonces
  have member : later.nonce ∈ target.map Prod.snd := by
    rw [nonces,same]
    exact earlier_nonce35 s (store.map Prod.snd) i j before earlier oldOk
  have old := (nonce_mem35 target later.nonce).mpr member
  simp only [reserve,ite_eq_left old]

/-- The prelude of that retry returns the terminal reservation rejection with the
store unchanged; the precommit answer is not an argument of this result. -/
theorem reservation_prelude37 (H : Hash) (d : AttemptData) (x : AspisRR.Public) (sec : Secrets)
    (ok : getSecrets d.coins d.available = .ok sec)
    (reserved : reserve (answer H (ExtraFrame.statement x.pubBytes)) sec.nonce d.store = none) :
    (eval H (preludeProgram14m d x)).2.store = d.store ∧
      (prelude ⟨x,d.variant⟩ d.witness d.coins H (eraseEncoder d.encoder) d.available d.store).outcome =
        .Rejected .reservation := by
  rw [preludeProgram14m,preludeCode_eval]
  change (prelude ⟨x,d.variant⟩ d.witness d.coins H (eraseEncoder d.encoder) d.available d.store).store = d.store ∧ _
  unfold prelude
  rw [ok]
  simp only [reserved]
  exact ⟨trivial,trivial⟩

/-- The store after any attempt is a function of the statement digest, the coins
and the previous store only; no oracle coordinate other than the shared statement
answer enters. -/
theorem attempt_store37 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store) :
    (eval H (attemptCode21 s k store)).2.store =
      match getSecrets (s.data k).coins (s.data k).available with
      | .error _ => store
      | .ok sec => match reserve (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce store with
        | none => store
        | some ns => ns := by
  rw [attempt_store35]
  change (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)).2.store = _
  rw [preludeProgram14m,preludeCode_eval]
  change (prelude ⟨s.publicInput,s.variant⟩ _ _ H _ _ _).store = _
  unfold prelude
  have same : getSecrets (s.data k).coins (s.data k).available =
      getSecrets (attemptData7 (backbone21 s).data k store).coins (attemptData7 (backbone21 s).data k store).available := rfl
  rw [same]
  cases hs : getSecrets (attemptData7 (backbone21 s).data k store).coins
      (attemptData7 (backbone21 s).data k store).available with
  | error os => rfl
  | ok sec =>
    have hres : reserve (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce
        (attemptData7 (backbone21 s).data k store).store =
        reserve (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce store := rfl
    simp only [hres]
    cases hr : reserve (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce store with
    | none => rfl
    | some ns => simp only [material_store35]

#print axioms reserved_reread37
#print axioms reservation_prelude37
#print axioms attempt_store37

/-- The only intended cross-attempt rereads of the guarded call are the shared
statement and the precommit of an equal nonce. Every other equal-address pair of reads
in different attempts forces AnswerCollision30. -/
theorem cross_attempt_reread37 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (x y : (Occurrence33 × Bytes) × State)
    (hx : x ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (guarded33 s store)).1)
    (hy : y ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (guarded33 s store)).1)
    (equal : x.1.2 = y.1.2) (different : x.1.1.1 ≠ y.1.1.1) :
    (callSite36s x.1.1).2 = .statement ∧ (callSite36s y.1.1).2 = .statement ∨
    ((callSite36s x.1.1).2 = .precommit ∧ (callSite36s y.1.1).2 = .precommit ∧
      (s.data x.1.1.1).coins.1 = (s.data y.1.1.1).coins.1) := by
  rcases source_whole_history_hit36s s store cut u sigma guard precheck c2width safe x y hx hy equal with h | h | h
  · exact (different (by simpa only [callSite36s] using congrArg Prod.fst h)).elim
  · exact Or.inl h
  · exact Or.inr h

#print axioms cross_attempt_reread37

end PTOP.ComposeFactor37P
end
