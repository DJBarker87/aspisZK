import ComposeWidths35P
/- Pass 36 pivot port of lean/ComposeSeparation36.lean (sha256 c841c5e8d3b0c4b1): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! The all-site separation claim must include the pre-reservation precommit
read.  This file checks that boundary using the actual native retry loop.
The width table and its encoder attachments are imported unchanged. -/
noncomputable section
open Classical
namespace PTOP.ComposeSeparation36sP
variable (pivot : Fin 10 → Bool)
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
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

def word36s (b : Fin 256) : State := fun _ => b

def repeatInput36s {C D : Type} (s : CallInputs21 C D) : CallInputs21 C D :=
  {s with data := fun k => {s.data k with
    coins := (word36s 1,fun _ => (word36s 1,word36s 1)), available := fun _ => true}}

def secrets36s : Secrets := ⟨word36s 1,word36s 1,word36s 1⟩

theorem secrets_ok36s {C D : Type} (s : CallInputs21 C D) (k : Nat) :
    getSecrets ((repeatInput36s s).data k).coins ((repeatInput36s s).data k).available =
      .ok secrets36s := by
  have nz : nonzero (word36s 1) := ⟨0,by decide⟩
  simp [repeatInput36s,getSecrets,nz,entropy,List.finRange_succ,secrets36s]

theorem repeat_precheck36s {C D : Type} (s : CallInputs21 C D) :
    publicPrecheck21 (repeatInput36s s) = publicPrecheck21 s := rfl

def precommit36s (x : AspisRR.Public) (v : Fin 256) : Bytes :=
  (ExtraFrame.precommit x.pubBytes v (word36s 3) (word36s 1)).address

def mask36s : Bytes :=
  (ExtraFrame.maskSeed (word36s 1) (word36s 3) (word36s 1) (word36s 1)).address

def retryHash36s (x : AspisRR.Public) (v : Fin 256) : Hash := fun a =>
  if a = x.pubBytes then word36s 3 else
  if a = precommit36s x v then word36s 1 else
  if a = mask36s then word36s 2 else rejectBlock31

theorem retry_hash_values36s (x : AspisRR.Public) (v : Fin 256)
    (guard : sourcePublicCheck x = true) :
    retryHash36s x v x.pubBytes = word36s 3 ∧
    retryHash36s x v (precommit36s x v) = word36s 1 ∧
    retryHash36s x v mask36s = word36s 2 ∧
    ∀ seed i, retryHash36s x v (ExtraFrame.expand false seed i).address = rejectBlock31 := by
  have sep (ka kb : Kind35) (a b : Bytes) (ha : Shape35 x.pubBytes.length ka a)
      (hb : Shape35 x.pubBytes.length kb b) (ne : ka ≠ kb) : a ≠ b :=
    different_kinds35 _ (public_guard35 x guard).1 ka kb a b ha hb ne
  have p := extra_shape35 x guard (.precommit x.pubBytes v (word36s 3) (word36s 1)) rfl
  have m := extra_shape35 x guard (.maskSeed (word36s 1) (word36s 3) (word36s 1) (word36s 1)) trivial
  have st := extra_shape35 x guard (.statement x.pubBytes) rfl
  have ps : precommit36s x v ≠ x.pubBytes := sep .precommit .statement _ _ p st (by decide)
  have ms : mask36s ≠ x.pubBytes := sep .maskSeed .statement _ _ m st (by decide)
  have mp : mask36s ≠ precommit36s x v := sep .maskSeed .precommit _ _ m p (by decide)
  refine ⟨by simp [retryHash36s],by simp [retryHash36s,ps],by simp [retryHash36s,ms,mp],?_⟩
  intro seed i
  have e := extra_shape35 x guard (.expand false seed i) trivial
  have es := sep .maskStream .statement _ _ e st (by decide)
  have ep := sep .maskStream .precommit _ _ e p (by decide)
  have em := sep .maskStream .maskSeed _ _ e m (by decide)
  change (ExtraFrame.expand false seed i).address ≠ x.pubBytes at es
  change (ExtraFrame.expand false seed i).address ≠ precommit36s x v at ep
  change (ExtraFrame.expand false seed i).address ≠ mask36s at em
  simp only [retryHash36s,if_neg es,if_neg ep,if_neg em]

theorem sample_hash36s (H : Hash) (seed : State)
    (same : ∀ i, H (ExtraFrame.expand false seed i).address = rejectBlock31)
    (fuel : Nat) (cursor : Cursor) :
    sample H false seed fuel cursor = sample rejectHash31 false seed fuel cursor := by
  induction fuel generalizing cursor with
  | zero => rfl
  | succ fuel ih =>
    have nextEq : next H false seed cursor = next rejectHash31 false seed cursor := by
      simp only [next,answer,rejectHash31]
      split <;> simp only [same]
    simp only [sample,nextEq,ih]

theorem reject_sample_trace36s (seed : State) :
    (sample rejectHash31 false seed 16 initial).trace =
      [.expand false seed 0,.expand false seed 1] := by
  simp [sample,next,initial,answer,rejectHash31,candidate_reject31]

theorem reject_stream36s (H : Hash) (seed : State)
    (same : ∀ i, H (ExtraFrame.expand false seed i).address = rejectBlock31) :
    (stream H false seed 21375 initial).value = none ∧
    (stream H false seed 21375 initial).trace =
      [.expand false seed 0,.expand false seed 1] := by
  have eq := sample_hash36s H seed same 16 initial
  have rejected := initial_reject_sample31 false seed
  simp only [stream,eq,rejected]
  exact ⟨trivial,reject_sample_trace36s seed⟩

def firstFrames36s (x : AspisRR.Public) (v : Fin 256) : Prelude.Trace :=
  [.statement x.pubBytes,.precommit x.pubBytes v (word36s 3) (word36s 1),
    .maskSeed (word36s 1) (word36s 3) (word36s 1) (word36s 1),
    .expand false (word36s 2) 0,.expand false (word36s 2) 1]

def secondFrames36s (x : AspisRR.Public) (v : Fin 256) : Prelude.Trace :=
  [.statement x.pubBytes,.precommit x.pubBytes v (word36s 3) (word36s 1)]

theorem prelude_first36s {C D : Type} (s : CallInputs21 C D) (k : Nat)
    (guard : sourcePublicCheck s.publicInput = true) :
    eval (retryHash36s s.publicInput s.variant)
      (preludeProgram14m (attemptData7 (backbone21 (repeatInput36s s)).data k []) s.publicInput) =
    (reads (retryHash36s s.publicInput s.variant) (firstFrames36s s.publicInput s.variant),
      ⟨.Rejected .maskExhausted,[(word36s 3,word36s 1)],firstFrames36s s.publicInput s.variant⟩) := by
  have vals := retry_hash_values36s s.publicInput s.variant guard
  have pv : retryHash36s s.publicInput s.variant (ExtraFrame.statement s.publicInput.pubBytes).address = word36s 3 := vals.1
  have bv : retryHash36s s.publicInput s.variant
      (ExtraFrame.precommit s.publicInput.pubBytes s.variant (word36s 3) (word36s 1)).address = word36s 1 := vals.2.1
  have mv : retryHash36s s.publicInput s.variant
      (ExtraFrame.maskSeed (word36s 1) (word36s 3) (word36s 1) (word36s 1)).address = word36s 2 := vals.2.2.1
  have stream := reject_stream36s (retryHash36s s.publicInput s.variant) (word36s 2) (vals.2.2.2 _)
  rw [preludeProgram14m,preludeCode_eval]
  simp only [attemptData7,backbone21,repeatInput36s]
  change (reads _ (prelude _ _ _ _ _ _ []).trace,finiteResult (prelude _ _ _ _ _ _ [])) = _
  have ok := secrets_ok36s s k
  simp only [repeatInput36s] at ok
  simp [prelude,ok,secrets36s,reserve,material,maskFrame,answer,pv,bv,mv,
    vals.2.2.1,stream.1,stream.2,firstFrames36s,finiteResult,finiteOutcome]

theorem prelude_second36s {C D : Type} (s : CallInputs21 C D) (k : Nat)
    (guard : sourcePublicCheck s.publicInput = true) :
    eval (retryHash36s s.publicInput s.variant)
      (preludeProgram14m (attemptData7 (backbone21 (repeatInput36s s)).data k
        [(word36s 3,word36s 1)]) s.publicInput) =
    (reads (retryHash36s s.publicInput s.variant) (secondFrames36s s.publicInput s.variant),
      ⟨.Rejected .reservation,[(word36s 3,word36s 1)],secondFrames36s s.publicInput s.variant⟩) := by
  have vals := retry_hash_values36s s.publicInput s.variant guard
  have pv : retryHash36s s.publicInput s.variant (ExtraFrame.statement s.publicInput.pubBytes).address = word36s 3 := vals.1
  have bv : retryHash36s s.publicInput s.variant
      (ExtraFrame.precommit s.publicInput.pubBytes s.variant (word36s 3) (word36s 1)).address = word36s 1 := vals.2.1
  have mv : retryHash36s s.publicInput s.variant
      (ExtraFrame.maskSeed (word36s 1) (word36s 3) (word36s 1) (word36s 1)).address = word36s 2 := vals.2.2.1
  rw [preludeProgram14m,preludeCode_eval]
  simp only [attemptData7,backbone21,repeatInput36s]
  change (reads _ (prelude _ _ _ _ _ _ _).trace,finiteResult (prelude _ _ _ _ _ _ _)) = _
  have ok := secrets_ok36s s k
  simp only [repeatInput36s] at ok
  simp [prelude,ok,secrets36s,reserve,answer,pv,bv,mv,
    secondFrames36s,finiteResult,finiteOutcome]

attribute [local irreducible] Prelude.stream Prelude.sample saltsCode foldedTreeCode6 treeCode
  c2Code3 rowsCode3 Semantic.rows Semantic.root Semantic.tree circleSample4 circleTry4 circleMap4 qpow4
set_option maxHeartbeats 60000

theorem entered_nonce_key36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (i j : Nat) (si sj : Store)
    (ri : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store i si) (rj : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store j sj)
    (qi : MaterialEntry35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data i si) s.publicInput)
    (qj : MaterialEntry35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data j sj) s.publicInput)
    (mi mj : List Nat)
    (maskI : (Prelude.stream (sourceHash35 s store cut u sigma) false ((sourceHash35 s store cut u sigma) (entryMask35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data i si) s.publicInput qi)) 21375 initial).value = some mi)
    (maskJ : (Prelude.stream (sourceHash35 s store cut u sigma) false ((sourceHash35 s store cut u sigma) (entryMask35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data j sj) s.publicInput qj)) 21375 initial).value = some mj)
 (equal : qi.sec.nonce = qj.sec.nonce) : i = j := by
  rcases lt_trichotomy i j with before | same | after
  · exact (entry_nonce_distinct35 (sourceHash35 s store cut u sigma) s store i j si sj before rj qi qj equal).elim
  · exact same
  · exact (entry_nonce_distinct35 (sourceHash35 s store cut u sigma) s store j i sj si after ri qj qi equal.symm).elim

theorem source_seed_keys36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (i j : Nat) (si sj : Store)
    (ri : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store i si) (rj : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store j sj)
    (qi : MaterialEntry35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data i si) s.publicInput)
    (qj : MaterialEntry35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data j sj) s.publicInput)
    (mi mj : List Nat)
    (maskI : (Prelude.stream (sourceHash35 s store cut u sigma) false ((sourceHash35 s store cut u sigma) (entryMask35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data i si) s.publicInput qi)) 21375 initial).value = some mi)
    (maskJ : (Prelude.stream (sourceHash35 s store cut u sigma) false ((sourceHash35 s store cut u sigma) (entryMask35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data j sj) s.publicInput qj)) 21375 initial).value = some mj)

    (equal : (sourceHash35 s store cut u sigma) (entrySource35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data i si) s.publicInput qi) =
      (sourceHash35 s store cut u sigma) (entrySource35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data j sj) s.publicInput qj)) : i = j := by
  have di := source_derivation_domains35 s store cut u sigma guard precheck i si ri qi mi maskI
  have dj := source_derivation_domains35 s store cut u sigma guard precheck j sj rj qj mj maskJ
  have inputs := source_injective35 s store cut u sigma guard safe di.1 dj.1 equal
  exact entered_nonce_key36s s store cut u sigma guard precheck safe i j si sj ri rj qi qj mi mj maskI maskJ
    (source_nonce35 _ _ _ _ _ _ _ _ inputs)

theorem pool_binding_keys36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (i j : Nat) (si sj : Store)
    (ri : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store i si) (rj : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store j sj)
    (qi : MaterialEntry35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data i si) s.publicInput)
    (qj : MaterialEntry35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data j sj) s.publicInput)
    (mi mj : List Nat)
    (maskI : (Prelude.stream (sourceHash35 s store cut u sigma) false ((sourceHash35 s store cut u sigma) (entryMask35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data i si) s.publicInput qi)) 21375 initial).value = some mi)
    (maskJ : (Prelude.stream (sourceHash35 s store cut u sigma) false ((sourceHash35 s store cut u sigma) (entryMask35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data j sj) s.publicInput qj)) 21375 initial).value = some mj)

    (equal : (sourceHash35 s store cut u sigma) (entryBinding35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data i si) s.publicInput qi) =
      (sourceHash35 s store cut u sigma) (entryBinding35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data j sj) s.publicInput qj)) : i = j := by
  have di := source_derivation_domains35 s store cut u sigma guard precheck i si ri qi mi maskI
  have dj := source_derivation_domains35 s store cut u sigma guard precheck j sj rj qj mj maskJ
  have inputs := source_injective35 s store cut u sigma guard safe di.2.1 dj.2.1 equal
  exact entered_nonce_key36s s store cut u sigma guard precheck safe i j si sj ri rj qi qj mi mj maskI maskJ
    (binding_nonce35 _ _ _ _ _ _ inputs)

theorem precommit_entered_keys36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (i j : Nat) (si sj : Store)
    (ri : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store i si) (rj : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store j sj)
    (qi : MaterialEntry35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data i si) s.publicInput)
    (qj : MaterialEntry35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data j sj) s.publicInput)
    (mi mj : List Nat)
    (maskI : (Prelude.stream (sourceHash35 s store cut u sigma) false ((sourceHash35 s store cut u sigma) (entryMask35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data i si) s.publicInput qi)) 21375 initial).value = some mi)
    (maskJ : (Prelude.stream (sourceHash35 s store cut u sigma) false ((sourceHash35 s store cut u sigma) (entryMask35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data j sj) s.publicInput qj)) 21375 initial).value = some mj)

    (equal : (ExtraFrame.precommit s.publicInput.pubBytes s.variant
      ((sourceHash35 s store cut u sigma) s.publicInput.pubBytes) qi.sec.nonce).address =
      (ExtraFrame.precommit s.publicInput.pubBytes s.variant
      ((sourceHash35 s store cut u sigma) s.publicInput.pubBytes) qj.sec.nonce).address) : i = j := by
  exact entered_nonce_key36s s store cut u sigma guard precheck safe i j si sj ri rj qi qj mi mj maskI maskJ
    ((precommit_inputs35 _ _ _ _ _ _ _).mp equal).2.2

theorem mask_stream_keys36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (i j : Nat) (si sj : Store)
    (ri : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store i si) (rj : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store j sj)
    (qi : MaterialEntry35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data i si) s.publicInput)
    (qj : MaterialEntry35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data j sj) s.publicInput)
    (mi mj : List Nat)
    (maskI : (Prelude.stream (sourceHash35 s store cut u sigma) false ((sourceHash35 s store cut u sigma) (entryMask35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data i si) s.publicInput qi)) 21375 initial).value = some mi)
    (maskJ : (Prelude.stream (sourceHash35 s store cut u sigma) false ((sourceHash35 s store cut u sigma) (entryMask35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data j sj) s.publicInput qj)) 21375 initial).value = some mj)
 (a b : Nat) (ab : a < 2^64) (bb : b < 2^64)
    (equal : (ExtraFrame.expand false
      ((sourceHash35 s store cut u sigma) (entryMask35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data i si) s.publicInput qi)) a).address =
      (ExtraFrame.expand false
      ((sourceHash35 s store cut u sigma) (entryMask35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data j sj) s.publicInput qj)) b).address) :
    i = j ∧ a = b := by
  have inputs := expand_inputs35 false _ _ a b ab bb equal
  exact ⟨source_mask_seed_keys35 s store cut u sigma guard precheck safe i j si sj ri rj qi qj inputs.1,inputs.2⟩

theorem d_stream_keys36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (i j : Nat) (si sj : Store)
    (ri : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store i si) (rj : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store j sj)
    (qi : MaterialEntry35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data i si) s.publicInput)
    (qj : MaterialEntry35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data j sj) s.publicInput)
    (mi mj : List Nat)
    (maskI : (Prelude.stream (sourceHash35 s store cut u sigma) false ((sourceHash35 s store cut u sigma) (entryMask35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data i si) s.publicInput qi)) 21375 initial).value = some mi)
    (maskJ : (Prelude.stream (sourceHash35 s store cut u sigma) false ((sourceHash35 s store cut u sigma) (entryMask35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data j sj) s.publicInput qj)) 21375 initial).value = some mj)
 (a b : Nat) (ab : a < 2^64) (bb : b < 2^64)
    (equal : (ExtraFrame.expand true
      ((sourceHash35 s store cut u sigma) (entryDSeed35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data i si) s.publicInput qi)) a).address =
      (ExtraFrame.expand true
      ((sourceHash35 s store cut u sigma) (entryDSeed35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data j sj) s.publicInput qj)) b).address) :
    i = j ∧ a = b := by
  have inputs := expand_inputs35 true _ _ a b ab bb equal
  exact ⟨source_d_seed_keys35 s store cut u sigma guard precheck safe i j si sj ri rj qi qj
    mi mj maskI maskJ inputs.1,inputs.2⟩


def openingB136s {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (variant : Fin 256) (state : State) (attempt : Nat)
    (ctx : Context) (seed : State) (w : Vector5 1024) (word : Vector5 (2^18)) : Block5 :=
  let b0 := openingB035 H a m variant state w
  let q1 := a.fold (openingStem35 H a m variant state).1 (ordinarySample5 b0.squeezed) false
  let w1 := a.fold (n := 256) w (ordinarySample5 b0.squeezed) true
  let d := foldedInput35 H ctx seed attempt (fun i => (foldedPayload5 a word i).1)
  blockAnswers5 H b0.advanced 30
    (bytes (eval H (foldedTreeCode6 x d 18)).2.1 ++ (a.encode (a.round q1 w1)).1)

def openingFourMessages36s {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (variant : Fin 256) (state : State) (attempt : Nat)
    (ctx : Context) (seed : State) (w : Vector5 1024) (word : Vector5 (2^18)) (row : Nat) : Bytes :=
  if row < 2 then openingMessages35 H a m variant state row else
  if row = 2 then (a.encode (a.round (openingStem35 H a m variant state).1 w)).1 else
  (openingB136s H a m x variant state attempt ctx seed w word).payload

 theorem opening_four_two_state36s {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (variant : Fin 256) (state : State) (attempt : Nat)
    (ctx : Context) (seed : State) (w : Vector5 1024) (word : Vector5 (2^18)) :
    railBefore35 H (OpeningFrame5.start variant state).address
      (openingRail35 (openingFourMessages36s H a m x variant state attempt ctx seed w word)) 2 =
        (openingStem35 H a m variant state).2.1.advanced := by rfl

 theorem opening_four_three_state36s {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (variant : Fin 256) (state : State) (attempt : Nat)
    (ctx : Context) (seed : State) (w : Vector5 1024) (word : Vector5 (2^18)) :
    railBefore35 H (OpeningFrame5.start variant state).address
      (openingRail35 (openingFourMessages36s H a m x variant state attempt ctx seed w word)) 3 =
        (openingB035 H a m variant state w).advanced := by rfl

 theorem opening_four_four_state36s {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (variant : Fin 256) (state : State) (attempt : Nat)
    (ctx : Context) (seed : State) (w : Vector5 1024) (word : Vector5 (2^18)) :
    railBefore35 H (OpeningFrame5.start variant state).address
      (openingRail35 (openingFourMessages36s H a m x variant state attempt ctx seed w word)) 4 =
        (openingB136s H a m x variant state attempt ctx seed w word).advanced := by rfl

 theorem opening_query_before36s {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (variant : Fin 256) (state : State) (attempt : Nat)
    (ctx : Context) (seed : State) (w : Vector5 1024) (word : Vector5 (2^18)) :
    (openingQuery35 H a m x variant state attempt ctx seed w word).1 =
        (openingB136s H a m x variant state attempt ctx seed w word).advanced := by rfl

 theorem opening_b0_reads36s {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (variant : Fin 256) (state : State) (attempt : Nat)
    (ctx : Context) (seed : State) (w : Vector5 1024) (supported : variant = 2)
    (weights : a.weights (restrictMaterial5 m)
      (ordinarySample5 (openingStem35 H a m variant state).2.1.squeezed) = some w) :
    ∀ v ∈ (openingB035 H a m variant state w).reads,
      v ∈ (eval H (openingCode a m x variant state attempt ctx seed)).1 := by
  intro v member
  simp only [openingCode,show ¬ variant ≠ 2 by simpa using supported,ite_false,
    eval,eval_bind,blockCode5_eval]
  simp only [openingStem35] at weights
  rw [weights]
  simp only [eval_bind,blockCode5_eval]
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  apply List.mem_append_right
  apply List.mem_append_left
  exact member

 theorem after_tree_block_reads36s {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (q1 w1 : Vector5 256) (x : AspisRR.Public) (b0 : Block5) (o : OpeningResult6)
    (t : State × List SEvent) :
    ∀ v ∈ (blockAnswers5 H b0.advanced 30 (bytes t.1 ++ (a.encode (a.round q1 w1)).1)).reads,
      v ∈ (eval H (afterTree6 a m q1 w1 x b0 o t)).1 := by
  intro v member
  simp only [afterTree6,eval_bind,blockCode5_eval]
  exact List.mem_append_left _ member

 theorem after_alpha_block_reads36s {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (attempt : Nat) (ctx : Context) (seed : State)
    (q w : Vector5 1024) (o : OpeningResult6) (b0 : Block5) (word : Vector5 (2^18))
    (allocated : a.evaluate (a.fold q (ordinarySample5 b0.squeezed) false) = some word) :
    ∀ v ∈ (blockAnswers5 H b0.advanced 30
      (bytes (eval H (foldedTreeCode6 x (foldedInput35 H ctx seed attempt
        (fun i => (foldedPayload5 a word i).1)) 18)).2.1 ++
      (a.encode (a.round (a.fold q (ordinarySample5 b0.squeezed) false)
        (a.fold (n := 256) w (ordinarySample5 b0.squeezed) true))).1)).reads,
      v ∈ (eval H (afterAlpha06 a m x attempt ctx seed q w o b0)).1 := by
  intro v member
  simp only [afterAlpha06,allocated]
  apply bind_tail_reads35 H _ _ v
  rw [record_eval]
  dsimp only
  apply bind_tail_reads35 H _ _ v
  exact after_tree_block_reads36s H a m _ _ x b0 _ _ v member

 theorem opening_b1_reads36s {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (variant : Fin 256) (state : State) (attempt : Nat)
    (ctx : Context) (seed : State) (w : Vector5 1024) (word : Vector5 (2^18)) (supported : variant = 2)
    (weights : a.weights (restrictMaterial5 m)
      (ordinarySample5 (openingStem35 H a m variant state).2.1.squeezed) = some w)
    (allocated : a.evaluate (a.fold (openingStem35 H a m variant state).1
      (ordinarySample5 (openingB035 H a m variant state w).squeezed) false) = some word) :
    ∀ v ∈ (openingB136s H a m x variant state attempt ctx seed w word).reads,
      v ∈ (eval H (openingCode a m x variant state attempt ctx seed)).1 := by
  intro v member
  apply opening_after_alpha_reads35 H a m x variant state attempt ctx seed w supported weights v
  exact after_alpha_block_reads36s H a (restrictMaterial5 m) x attempt ctx seed
    (openingStem35 H a m variant state).1 w (openingStem35 H a m variant state).2.2
    (openingB035 H a m variant state w) word allocated v member

theorem opening_four_block_reads36s {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (variant : Fin 256) (state : State) (attempt : Nat)
    (ctx : Context) (seed : State) (w : Vector5 1024) (word : Vector5 (2^18)) (supported : variant = 2)
    (weights : a.weights (restrictMaterial5 m)
      (ordinarySample5 (openingStem35 H a m variant state).2.1.squeezed) = some w)
    (allocated : a.evaluate (a.fold (openingStem35 H a m variant state).1
      (ordinarySample5 (openingB035 H a m variant state w).squeezed) false) = some word)
    (i : Nat) (ib : i < 4) :
    ∀ v ∈ (eval H (blockCode5
      (railBefore35 H (OpeningFrame5.start variant state).address
        (openingRail35 (openingFourMessages36s H a m x variant state attempt ctx seed w word)) i)
      (27+i) (openingFourMessages36s H a m x variant state attempt ctx seed w word i))).1,
      v ∈ (eval H (openingCode a m x variant state attempt ctx seed)).1 := by
  intro v member
  by_cases first : i < 2
  · have same : (eval H (blockCode5
        (railBefore35 H (OpeningFrame5.start variant state).address
          (openingRail35 (openingFourMessages36s H a m x variant state attempt ctx seed w word)) i)
        (27+i) (openingFourMessages36s H a m x variant state attempt ctx seed w word i))).1 =
        (eval H (blockCode5
        (railBefore35 H (OpeningFrame5.start variant state).address
          (openingRail35 (openingMessages35 H a m variant state)) i)
        (27+i) (openingMessages35 H a m variant state i))).1 := by
      interval_cases i <;> rfl
    rw [same] at member
    apply opening_first_reads35 H a m x variant state attempt ctx seed supported v
    exact opening_rows_reads35 H (OpeningFrame5.start variant state).address
      (openingMessages35 H a m variant state) 0 2 i first v (by simpa only [Nat.zero_add] using member)
  · have cases : i = 2 ∨ i = 3 := by omega
    rcases cases with rfl | rfl
    · apply opening_b0_reads36s H a m x variant state attempt ctx seed w supported weights v
      rw [blockCode5_eval] at member
      exact member
    · apply opening_b1_reads36s H a m x variant state attempt ctx seed w word supported weights allocated v
      rw [blockCode5_eval] at member
      exact member

theorem opening_four_read_domain36s {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (variant : Fin 256) (state : State) (attempt : Nat)
    (ctx : Context) (seed : State) (w : Vector5 1024) (word : Vector5 (2^18)) (supported : variant = 2)
    (weights : a.weights (restrictMaterial5 m)
      (ordinarySample5 (openingStem35 H a m variant state).2.1.squeezed) = some w)
    (allocated : a.evaluate (a.fold (openingStem35 H a m variant state).1
      (ordinarySample5 (openingB035 H a m variant state w).squeezed) false) = some word) :
    RailDomain35 H (readDomain35 (eval H (openingCode a m x variant state attempt ctx seed)).1)
      (OpeningFrame5.start variant state).address
      (openingRail35 (openingFourMessages36s H a m x variant state attempt ctx seed w word)) 4 := by
  refine ⟨⟨_,opening_start_reads35 H a m x variant state attempt ctx seed supported⟩,?_⟩
  intro i ib
  have reads := opening_four_block_reads36s H a m x variant state attempt ctx seed w word supported weights allocated i ib
  let z := blockAnswers5 H
    (railBefore35 H (OpeningFrame5.start variant state).address
      (openingRail35 (openingFourMessages36s H a m x variant state attempt ctx seed w word)) i)
    (27+i) (openingFourMessages36s H a m x variant state attempt ctx seed w word i)
  constructor
  · refine ⟨z.absorbed,reads _ ?_⟩
    rw [blockCode5_eval]
    exact List.mem_cons_self
  · refine ⟨z.advanced,reads _ ?_⟩
    rw [blockCode5_eval]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem opening_three_block_reads36s {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (variant : Fin 256) (state : State) (attempt : Nat)
    (ctx : Context) (seed : State) (w : Vector5 1024) (word : Vector5 (2^18)) (supported : variant = 2)
    (weights : a.weights (restrictMaterial5 m)
      (ordinarySample5 (openingStem35 H a m variant state).2.1.squeezed) = some w)
    (i : Nat) (ib : i < 3) :
    ∀ v ∈ (eval H (blockCode5
      (railBefore35 H (OpeningFrame5.start variant state).address
        (openingRail35 (openingFourMessages36s H a m x variant state attempt ctx seed w word)) i)
      (27+i) (openingFourMessages36s H a m x variant state attempt ctx seed w word i))).1,
      v ∈ (eval H (openingCode a m x variant state attempt ctx seed)).1 := by
  intro v member
  by_cases first : i < 2
  · have same : (eval H (blockCode5
        (railBefore35 H (OpeningFrame5.start variant state).address
          (openingRail35 (openingFourMessages36s H a m x variant state attempt ctx seed w word)) i)
        (27+i) (openingFourMessages36s H a m x variant state attempt ctx seed w word i))).1 =
        (eval H (blockCode5
        (railBefore35 H (OpeningFrame5.start variant state).address
          (openingRail35 (openingMessages35 H a m variant state)) i)
        (27+i) (openingMessages35 H a m variant state i))).1 := by
      interval_cases i <;> rfl
    rw [same] at member
    apply opening_first_reads35 H a m x variant state attempt ctx seed supported v
    exact opening_rows_reads35 H (OpeningFrame5.start variant state).address
      (openingMessages35 H a m variant state) 0 2 i first v (by simpa only [Nat.zero_add] using member)
  · have same : i = 2 := by omega
    subst i
    apply opening_b0_reads36s H a m x variant state attempt ctx seed w supported weights v
    rw [blockCode5_eval] at member
    exact member

theorem opening_three_read_domain36s {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (variant : Fin 256) (state : State) (attempt : Nat)
    (ctx : Context) (seed : State) (w : Vector5 1024) (word : Vector5 (2^18)) (supported : variant = 2)
    (weights : a.weights (restrictMaterial5 m)
      (ordinarySample5 (openingStem35 H a m variant state).2.1.squeezed) = some w)
 :
    RailDomain35 H (readDomain35 (eval H (openingCode a m x variant state attempt ctx seed)).1)
      (OpeningFrame5.start variant state).address
      (openingRail35 (openingFourMessages36s H a m x variant state attempt ctx seed w word)) 3 := by
  refine ⟨⟨_,opening_start_reads35 H a m x variant state attempt ctx seed supported⟩,?_⟩
  intro i ib
  have reads := opening_three_block_reads36s H a m x variant state attempt ctx seed w word supported weights i ib
  let z := blockAnswers5 H
    (railBefore35 H (OpeningFrame5.start variant state).address
      (openingRail35 (openingFourMessages36s H a m x variant state attempt ctx seed w word)) i)
    (27+i) (openingFourMessages36s H a m x variant state attempt ctx seed w word i)
  constructor
  · refine ⟨z.absorbed,reads _ ?_⟩
    rw [blockCode5_eval]
    exact List.mem_cons_self
  · refine ⟨z.advanced,reads _ ?_⟩
    rw [blockCode5_eval]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem opening_four_messages_width36s {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (variant : Fin 256) (state : State) (attempt : Nat)
    (ctx : Context) (seed : State) (w : Vector5 1024) (word : Vector5 (2^18)) (i : Nat) (ib : i < 4) :
    (openingFourMessages36s H a m x variant state attempt ctx seed w word i).length =
      openingPayloadWidth35 (27+i) := by
  by_cases first : i < 2
  · rw [openingFourMessages36s,if_pos first]
    exact opening_messages_width35 H a m variant state i first
  · have cases : i = 2 ∨ i = 3 := by omega
    rcases cases with rfl | rfl
    · simp only [openingFourMessages36s,show ¬ (2:Nat) < 2 by omega,ite_false,ite_true]
      exact (a.encode _).property
    · simp only [openingFourMessages36s,show ¬ (3:Nat) < 2 by omega,ite_false,
        show (3:Nat) ≠ 2 by omega,openingB136s,blockAnswers5,List.length_append,bytes_length]
      rw [(a.encode _).property]
      rfl

section NativeOpening36s
variable {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (precheck : publicPrecheck21 s = true) (k : Nat) (target : Store)
    (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (m : Material5) (ctx : Context) (seed state : State)
    (opened : sourceOpeningMaterial35 (sourceHash35 s store cut u sigma) s k target = some (m,ctx,seed,state))
    (w : Vector5 1024) (word : Vector5 (2^18))
    (weights : sourceWeights35 (sourceHash35 s store cut u sigma) s m state w)
    (allocated : sourceEvaluation35 (sourceHash35 s store cut u sigma) s m state w word)

include precheck reached opened weights allocated in
theorem source_opening_four_domain36s :
    RailDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma)
      (OpeningFrame5.start s.variant state).address
      (openingRail35 (openingFourMessages36s (sourceHash35 s store cut u sigma) (backbone21 s).arith5 m
        s.publicInput s.variant state (nonceId (s.data k).coins.1) ctx seed w word)) 4 := by
  let H := sourceHash35 s store cut u sigma
  let messages := openingFourMessages36s H (backbone21 s).arith5 m s.publicInput s.variant state
    (nonceId (s.data k).coins.1) ctx seed w word
  have supported : s.variant = 2 := of_decide_eq_true (Bool.and_eq_true_iff.mp precheck).1
  have included : ∀ v ∈ (eval H (openingCode (backbone21 s).arith5 m s.publicInput s.variant state
      (nonceId (s.data k).coins.1) ctx seed)).1, v ∈ (eval H (honestCallGuarded21 s store)).1 := by
    intro v member
    apply reached_guarded_reads35 H s store k target precheck reached v
    exact opening_attempt_reads35 H s k target m ctx seed state opened v member
  have nativeDomain := rail_domain_mono35 H _ _ (OpeningFrame5.start s.variant state).address
    (openingRail35 messages) 4 (readDomain_mono35 _ _ included)
    (opening_four_read_domain36s H (backbone21 s).arith5 m s.publicInput s.variant state
      (nonceId (s.data k).coins.1) ctx seed w word supported weights allocated)
  apply source_rail_domain35 s store cut u sigma _ _ 4 nativeDomain
    .openingStart .transcriptState (opening_start_shape35 _ _ _) rfl
  intro i ib
  exact ⟨openingKind35 (27+i),.transcriptState,
    source_opening_shape35 _ _ _ _ (by omega) (by omega)
      (opening_four_messages_width36s H _ _ _ _ _ _ _ _ _ _ i ib),opening_kind_whole35 (27+i)⟩
include precheck reached opened weights in
theorem source_opening_three_domain36s :
    RailDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma)
      (OpeningFrame5.start s.variant state).address
      (openingRail35 (openingFourMessages36s (sourceHash35 s store cut u sigma) (backbone21 s).arith5 m
        s.publicInput s.variant state (nonceId (s.data k).coins.1) ctx seed w word)) 3 := by
  let H := sourceHash35 s store cut u sigma
  let messages := openingFourMessages36s H (backbone21 s).arith5 m s.publicInput s.variant state
    (nonceId (s.data k).coins.1) ctx seed w word
  have supported : s.variant = 2 := of_decide_eq_true (Bool.and_eq_true_iff.mp precheck).1
  have included : ∀ v ∈ (eval H (openingCode (backbone21 s).arith5 m s.publicInput s.variant state
      (nonceId (s.data k).coins.1) ctx seed)).1, v ∈ (eval H (honestCallGuarded21 s store)).1 := by
    intro v member
    apply reached_guarded_reads35 H s store k target precheck reached v
    exact opening_attempt_reads35 H s k target m ctx seed state opened v member
  have nativeDomain := rail_domain_mono35 H _ _ (OpeningFrame5.start s.variant state).address
    (openingRail35 messages) 3 (readDomain_mono35 _ _ included)
    (opening_three_read_domain36s H (backbone21 s).arith5 m s.publicInput s.variant state
      (nonceId (s.data k).coins.1) ctx seed w word supported weights)
  apply source_rail_domain35 s store cut u sigma _ _ 3 nativeDomain
    .openingStart .transcriptState (opening_start_shape35 _ _ _) rfl
  intro i ib
  exact ⟨openingKind35 (27+i),.transcriptState,
    source_opening_shape35 _ _ _ _ (by omega) (by omega)
      (opening_four_messages_width36s H _ _ _ _ _ _ _ _ _ _ i (by omega)),opening_kind_whole35 (27+i)⟩
end NativeOpening36s

/-- Data and existing native reach receipts for a scan, including exhaustion.
No query-success or separation assertion is a field. -/
structure ScannedAttempt36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) where
  attempt : Nat
  target : Store
  reached : Reached35 H s 8 0 store attempt target
  material : Material5
  context : Context
  seed : State
  semanticState : State
  opened : sourceOpeningMaterial35 H s attempt target = some (material,context,seed,semanticState)
  weights : Vector5 1024
  word : Vector5 (2^18)
  weightsReceipt : sourceWeights35 H s material semanticState weights
  evaluationReceipt : sourceEvaluation35 H s material semanticState weights word

def scannerQuery36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (p : ScannedAttempt36s H s store) : State × Bytes :=
  sourceQuery35 H s p.attempt p.material p.context p.seed p.semanticState p.weights p.word

def scannerRoot36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (p : ScannedAttempt36s H s store) : Bytes :=
  (OpeningFrame5.absorb (scannerQuery36s H s store p).1 31 (scannerQuery36s H s store p).2).address

def scannerRail36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (p : ScannedAttempt36s H s store) : Nat → State → Bytes :=
  openingRail35 (openingFourMessages36s H (backbone21 s).arith5 p.material s.publicInput s.variant
    p.semanticState (nonceId (s.data p.attempt).coins.1) p.context p.seed p.weights p.word)

theorem scanner_before36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (p : ScannedAttempt36s H s store) :
    railBefore35 H (OpeningFrame5.start s.variant p.semanticState).address
      (scannerRail36s H s store p) 4 = (scannerQuery36s H s store p).1 := by
  exact (opening_four_four_state36s H _ _ _ _ _ _ _ _ _ _).trans
    (opening_query_before36s H _ _ _ _ _ _ _ _ _ _).symm

theorem source_scanner_rail_domain36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (precheck : publicPrecheck21 s = true) (p : ScannedAttempt36s (sourceHash35 s store cut u sigma) s store) :
    RailDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma)
      (OpeningFrame5.start s.variant p.semanticState).address (scannerRail36s (sourceHash35 s store cut u sigma) s store p) 4 :=
  source_opening_four_domain36s s store cut u sigma precheck p.attempt p.target p.reached p.material
    p.context p.seed p.semanticState p.opened p.weights p.word p.weightsReceipt p.evaluationReceipt

theorem source_scanner_orbit_domain36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (precheck : publicPrecheck21 s = true) (p : ScannedAttempt36s (sourceHash35 s store cut u sigma) s store) :
    OrbitDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma)
      (scannerRoot36s (sourceHash35 s store cut u sigma) s store p) 8 := by
  let H := sourceHash35 s store cut u sigma
  exact source_query_domain35 s store cut u sigma _ _
    (opening_query_width35 H (backbone21 s).arith5 p.material s.publicInput s.variant p.semanticState
      (nonceId (s.data p.attempt).coins.1) p.context p.seed p.weights p.word)
    (query_reached_reads35 H s store p.attempt p.target precheck p.reached p.material p.context
      p.seed p.semanticState p.opened p.weights p.word
      (of_decide_eq_true (Bool.and_eq_true_iff.mp precheck).1) p.weightsReceipt p.evaluationReceipt)

theorem source_scanner_root_key36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (a b : ScannedAttempt36s (sourceHash35 s store cut u sigma) s store)
    (equal : scannerRoot36s (sourceHash35 s store cut u sigma) s store a =
      scannerRoot36s (sourceHash35 s store cut u sigma) s store b) : a.attempt = b.attempt := by
  let H := sourceHash35 s store cut u sigma
  have before := source_opening_operand35 _ _ _ _ _ _ equal
  have anchors := rail_anchor35 H (sourceWhole35 s store cut u sigma)
    (OpeningFrame5.start s.variant a.semanticState).address (OpeningFrame5.start s.variant b.semanticState).address
    (scannerRail36s H s store a) (scannerRail36s H s store b) 4
    (source_scanner_rail_domain36s s store cut u sigma precheck a)
    (source_scanner_rail_domain36s s store cut u sigma precheck b)
    (source_injective35 s store cut u sigma guard safe)
    (fun i _ st sv eq => opening_rail_operands35 _ _ i st sv eq) 4 (by omega)
    ((scanner_before36s H s store a).trans (before.trans (scanner_before36s H s store b).symm))
  exact source_opening_start_key35 s store cut u sigma guard precheck safe a.attempt b.attempt a.target b.target
    a.reached b.reached a.material b.material a.context b.context a.seed b.seed a.semanticState b.semanticState
    a.opened b.opened (congrArg H anchors)

/-- Global scanner join, with the actual attempt counter and all eight pairs.
The native scan may accept or exhaust; no success atom is assumed. -/
theorem source_scanner_pairs_key36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (a b : ScannedAttempt36s (sourceHash35 s store cut u sigma) s store)
    (i j : Nat) (ib : i ≤ 8) (jb : j ≤ 8) (pa pb : Bool)
    (equal : phaseInput35 (advanceOrbit35 (sourceHash35 s store cut u sigma)
      (sourceHash35 s store cut u sigma (scannerRoot36s (sourceHash35 s store cut u sigma) s store a)) i) pa =
      phaseInput35 (advanceOrbit35 (sourceHash35 s store cut u sigma)
      (sourceHash35 s store cut u sigma (scannerRoot36s (sourceHash35 s store cut u sigma) s store b)) j) pb) :
    a.attempt = b.attempt ∧ i = j ∧ pa = pb := by
  let H := sourceHash35 s store cut u sigma
  have phases := phase_key35 _ _ pa pb equal
  have width (p : ScannedAttempt36s H s store) : (scannerRoot36s H s store p).length ≠ 33 := by
    rw [scannerRoot36s,source_opening_length35]
    omega
  have keys := orbit_injective35 H (sourceWhole35 s store cut u sigma)
    (scannerRoot36s H s store a) (scannerRoot36s H s store b) 8
    (source_scanner_orbit_domain36s s store cut u sigma precheck a)
    (source_scanner_orbit_domain36s s store cut u sigma precheck b)
    (source_injective35 s store cut u sigma guard safe) (width a) (width b) i j ib jb phases.1
  exact ⟨source_scanner_root_key36s s store cut u sigma guard precheck safe a b keys.1,keys.2,phases.2⟩

theorem orbit_nonadvance36s (H : Hash) (D : Set Bytes) (root other : Bytes) (cap : Nat)
    (domain : OrbitDomain35 H D root cap) (injective : Set.InjOn H D) (member : other ∈ D)
    (different : root ≠ other) (width : other.length ≠ 33) (i : Nat) (ib : i ≤ cap) :
    advanceOrbit35 H (H root) i ≠ H other := by
  intro equal
  cases i with
  | zero => exact different (injective domain.1 member equal)
  | succ i =>
    have inputs := injective (domain.2 i (by omega)) member equal
    exact width ((congrArg List.length inputs).symm.trans (phase_lengths35 _).2.1)

/-- Every selected continuation state is from the retained advance orbit.
The scanner still reads its unused suffix before selecting this state. -/
theorem scanner_selected_orbit36s (H : Hash) (cap : Nat) (seed : State) (qs positions : List Nat) (state : State)
    (accepted : scanPairs5 (pairsAnswers5 H cap seed) qs seed = .accepted positions state) :
    ∃ i, i ≤ cap ∧ state = advanceOrbit35 H seed i := by
  induction cap generalizing seed qs with
  | zero =>
    simp only [pairsAnswers5,scanPairs5] at accepted
    split at accepted
    · cases accepted
      exact ⟨0,by omega,rfl⟩
    · contradiction
  | succ cap ih =>
    simp only [pairsAnswers5,scanPairs5] at accepted
    split at accepted
    · cases accepted
      exact ⟨1,by omega,rfl⟩
    · obtain ⟨i,ib,stateEq⟩ := ih (H (OpeningFrame5.advance seed).address) _ accepted
      exact ⟨i+1,by omega,stateEq.trans (orbit_shift35 H seed i)⟩

theorem source_opening_four_phase_keys36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (a b : ScannedAttempt36s (sourceHash35 s store cut u sigma) s store)
    (i j : Nat) (ib : i < 4) (jb : j < 4) (pa pb : Bool)
    (equal : phaseInput35 (sourceHash35 s store cut u sigma
      (scannerRail36s (sourceHash35 s store cut u sigma) s store a i
        (railBefore35 (sourceHash35 s store cut u sigma) (OpeningFrame5.start s.variant a.semanticState).address
          (scannerRail36s (sourceHash35 s store cut u sigma) s store a) i))) pa =
      phaseInput35 (sourceHash35 s store cut u sigma
      (scannerRail36s (sourceHash35 s store cut u sigma) s store b j
        (railBefore35 (sourceHash35 s store cut u sigma) (OpeningFrame5.start s.variant b.semanticState).address
          (scannerRail36s (sourceHash35 s store cut u sigma) s store b) j))) pb) :
    a.attempt = b.attempt ∧ i = j ∧ pa = pb := by
  let H := sourceHash35 s store cut u sigma
  have keys := rail_phase_key35 H (sourceWhole35 s store cut u sigma) _ _ _ _ 4
    (source_scanner_rail_domain36s s store cut u sigma precheck a)
    (source_scanner_rail_domain36s s store cut u sigma precheck b)
    (source_injective35 s store cut u sigma guard safe)
    (fun row _ st sv eq => opening_rail_operands35 _ _ row st sv eq)
    (fun row rh col ch st sv eq => opening_rail_rows35 _ _ row col (by omega) (by omega) st sv eq)
    i j ib jb pa pb equal
  exact ⟨source_opening_start_key35 s store cut u sigma guard precheck safe a.attempt b.attempt a.target b.target
    a.reached b.reached a.material b.material a.context b.context a.seed b.seed a.semanticState b.semanticState
    a.opened b.opened (congrArg H keys.1),keys.2.1,keys.2.2⟩

theorem source_scanner_other_phase36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (a : ScannedAttempt36s (sourceHash35 s store cut u sigma) s store)
    (other : Bytes) (member : other ∈ sourceWhole35 s store cut u sigma)
    (kind : Kind35) (shape : Shape35 s.publicInput.pubBytes.length kind other)
    (different : kind ≠ .open31) (width : other.length ≠ 33)
    (i : Nat) (ib : i ≤ 8) (pa pb : Bool) :
    phaseInput35 (advanceOrbit35 (sourceHash35 s store cut u sigma)
      (sourceHash35 s store cut u sigma (scannerRoot36s (sourceHash35 s store cut u sigma) s store a)) i) pa ≠
      phaseInput35 (sourceHash35 s store cut u sigma other) pb := by
  intro equal
  let H := sourceHash35 s store cut u sigma
  have rootShape : Shape35 s.publicInput.pubBytes.length .open31 (scannerRoot36s H s store a) := by
    exact source_opening_shape35 _ _ 31 _ (by omega) (by omega)
      (opening_query_width35 H _ _ _ _ _ _ _ _ _ _)
  have unequal : scannerRoot36s H s store a ≠ other :=
    different_kinds35 _ (public_guard35 s.publicInput guard).1 .open31 kind _ _ rootShape shape different.symm
  exact orbit_nonadvance36s H (sourceWhole35 s store cut u sigma) _ other 8
    (source_scanner_orbit_domain36s s store cut u sigma precheck a)
    (source_injective35 s store cut u sigma guard safe) member unequal width i ib
    (phase_key35 _ _ pa pb equal).1

def scannerReceipt36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (p : ScannedAttempt36s H s store) : QueryReceipt5 :=
  queryAnswers5 H (scannerQuery36s H s store p).1 (scannerQuery36s H s store p).2

theorem query_selected_orbit36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (p : ScannedAttempt36s H s store) (positions : List Nat) (selected : State)
    (accepted : (scannerReceipt36s H s store p).outcome = .accepted positions selected) :
    ∃ i, i ≤ 8 ∧ selected = advanceOrbit35 H (H (scannerRoot36s H s store p)) i := by
  exact scanner_selected_orbit36s H 8 _ [] positions selected accepted

theorem finish_query_rho_reads36s (H : Hash) (o : OpeningResult6) (qr : QueryReceipt5)
    (positions : List Nat) (selected : State) (accepted : qr.outcome = .accepted positions selected) :
    ∀ v ∈ (blockAnswers5 H selected 32 []).reads,
      v ∈ (eval H (finishQuery6 o qr)).1 := by
  simp only [finishQuery6,accepted,eval_bind,blockCode5_eval,eval,List.append_nil]
  exact fun _ member => member

theorem after_tree_rho_reads36s {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (q1 w1 : Vector5 256) (x : AspisRR.Public) (b0 : Block5) (o : OpeningResult6)
    (t : State × List SEvent) (positions : List Nat) (selected : State)
    (accepted : (queryAnswers5 H (afterTreeQuery35 H a q1 w1 b0 t).1
      (afterTreeQuery35 H a q1 w1 b0 t).2).outcome = .accepted positions selected) :
    ∀ v ∈ (blockAnswers5 H selected 32 []).reads,
      v ∈ (eval H (afterTree6 a m q1 w1 x b0 o t)).1 := by
  intro v member
  simp only [afterTree6]
  apply bind_tail_reads35 H _ _ v
  rw [blockCode5_eval]
  dsimp only
  apply bind_tail_reads35 H _ _ v
  rw [queryCode5_eval]
  exact finish_query_rho_reads36s H _ _ positions selected accepted v member

theorem after_alpha_rho_reads36s {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (attempt : Nat) (ctx : Context) (seed : State)
    (q w : Vector5 1024) (o : OpeningResult6) (b0 : Block5) (word : Vector5 (2^18))
    (allocated : a.evaluate (a.fold q (ordinarySample5 b0.squeezed) false) = some word)
    (positions : List Nat) (selected : State)
    (accepted : (queryAnswers5 H (foldedQuery35 H a x attempt ctx seed q w b0 word).1
      (foldedQuery35 H a x attempt ctx seed q w b0 word).2).outcome = .accepted positions selected) :
    ∀ v ∈ (blockAnswers5 H selected 32 []).reads,
      v ∈ (eval H (afterAlpha06 a m x attempt ctx seed q w o b0)).1 := by
  intro v member
  simp only [afterAlpha06,allocated]
  apply bind_tail_reads35 H _ _ v
  rw [record_eval]
  dsimp only
  apply bind_tail_reads35 H _ _ v
  exact after_tree_rho_reads36s H a m _ _ x b0 _ _ positions selected accepted v member

theorem opening_rho_reads36s {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (variant : Fin 256) (state : State) (attempt : Nat)
    (ctx : Context) (seed : State) (w : Vector5 1024) (word : Vector5 (2^18)) (supported : variant = 2)
    (weights : a.weights (restrictMaterial5 m)
      (ordinarySample5 (openingStem35 H a m variant state).2.1.squeezed) = some w)
    (allocated : a.evaluate (a.fold (openingStem35 H a m variant state).1
      (ordinarySample5 (openingB035 H a m variant state w).squeezed) false) = some word)
    (positions : List Nat) (selected : State)
    (accepted : (queryAnswers5 H (openingQuery35 H a m x variant state attempt ctx seed w word).1
      (openingQuery35 H a m x variant state attempt ctx seed w word).2).outcome = .accepted positions selected) :
    ∀ v ∈ (blockAnswers5 H selected 32 []).reads,
      v ∈ (eval H (openingCode a m x variant state attempt ctx seed)).1 := by
  intro v member
  apply opening_after_alpha_reads35 H a m x variant state attempt ctx seed w supported weights v
  exact after_alpha_rho_reads36s H a (restrictMaterial5 m) x attempt ctx seed
    (openingStem35 H a m variant state).1 w (openingStem35 H a m variant state).2.2
    (openingB035 H a m variant state w) word allocated positions selected accepted v member

theorem source_rho_absorb_domain36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (precheck : publicPrecheck21 s = true)
    (p : ScannedAttempt36s (sourceHash35 s store cut u sigma) s store)
    (positions : List Nat) (selected : State)
    (accepted : (scannerReceipt36s (sourceHash35 s store cut u sigma) s store p).outcome = .accepted positions selected) :
    (OpeningFrame5.absorb selected 32 []).address ∈ sourceWhole35 s store cut u sigma := by
  let H := sourceHash35 s store cut u sigma
  apply source_read_whole35 s store cut u sigma _ (H (OpeningFrame5.absorb selected 32 []).address) _
    .open32 .transcriptState (source_opening_shape35 _ _ 32 [] (by omega) (by omega) rfl) rfl
  apply reached_guarded_reads35 H s store p.attempt p.target precheck p.reached
  apply opening_attempt_reads35 H s p.attempt p.target p.material p.context p.seed p.semanticState p.opened
  apply opening_rho_reads36s H (backbone21 s).arith5 p.material s.publicInput s.variant p.semanticState
    (nonceId (s.data p.attempt).coins.1) p.context p.seed p.weights p.word
    (of_decide_eq_true (Bool.and_eq_true_iff.mp precheck).1) p.weightsReceipt p.evaluationReceipt positions selected accepted
  exact List.mem_cons_self

theorem source_rho_phase_keys36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (a b : ScannedAttempt36s (sourceHash35 s store cut u sigma) s store)
    (positionsA positionsB : List Nat) (selectedA selectedB : State)
    (acceptedA : (scannerReceipt36s (sourceHash35 s store cut u sigma) s store a).outcome = .accepted positionsA selectedA)
    (acceptedB : (scannerReceipt36s (sourceHash35 s store cut u sigma) s store b).outcome = .accepted positionsB selectedB)
    (pa pb : Bool)
    (equal : phaseInput35 (sourceHash35 s store cut u sigma (OpeningFrame5.absorb selectedA 32 []).address) pa =
      phaseInput35 (sourceHash35 s store cut u sigma (OpeningFrame5.absorb selectedB 32 []).address) pb) :
    a.attempt = b.attempt ∧ pa = pb := by
  let H := sourceHash35 s store cut u sigma
  have phases := phase_key35 _ _ pa pb equal
  have inputs := source_injective35 s store cut u sigma guard safe
    (source_rho_absorb_domain36s s store cut u sigma precheck a positionsA selectedA acceptedA)
    (source_rho_absorb_domain36s s store cut u sigma precheck b positionsB selectedB acceptedB) phases.1
  have states := source_opening_operand35 _ _ _ _ _ _ inputs
  obtain ⟨i,ib,ai⟩ := query_selected_orbit36s H s store a positionsA selectedA acceptedA
  obtain ⟨j,jb,bj⟩ := query_selected_orbit36s H s store b positionsB selectedB acceptedB
  have keys := source_scanner_pairs_key36s s store cut u sigma guard precheck safe a b i j ib jb false false
    (congrArg (fun st => phaseInput35 st false) (ai.symm.trans (states.trans bj)))
  exact ⟨keys.1,phases.2⟩

structure WeightedAttempt36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) where
  attempt : Nat
  target : Store
  reached : Reached35 H s 8 0 store attempt target
  material : Material5
  context : Context
  seed : State
  semanticState : State
  opened : sourceOpeningMaterial35 H s attempt target = some (material,context,seed,semanticState)
  weights : Vector5 1024
  weightsReceipt : sourceWeights35 H s material semanticState weights

def weightedOfScan36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (p : ScannedAttempt36s H s store) : WeightedAttempt36s H s store :=
  ⟨p.attempt,p.target,p.reached,p.material,p.context,p.seed,p.semanticState,p.opened,p.weights,p.weightsReceipt⟩

def weightedRail36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (p : WeightedAttempt36s H s store) : Nat → State → Bytes :=
  openingRail35 (openingFourMessages36s H (backbone21 s).arith5 p.material s.publicInput s.variant
    p.semanticState (nonceId (s.data p.attempt).coins.1) p.context p.seed p.weights (fun _ _ => 0))

theorem source_weighted_rail_domain36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (precheck : publicPrecheck21 s = true) (p : WeightedAttempt36s (sourceHash35 s store cut u sigma) s store) :
    RailDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma)
      (OpeningFrame5.start s.variant p.semanticState).address (weightedRail36s (sourceHash35 s store cut u sigma) s store p) 3 :=
  source_opening_three_domain36s s store cut u sigma precheck p.attempt p.target p.reached p.material
    p.context p.seed p.semanticState p.opened p.weights (fun _ _ => 0) p.weightsReceipt

theorem source_weighted_phase_keys36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (a b : WeightedAttempt36s (sourceHash35 s store cut u sigma) s store)
    (i j : Nat) (ib : i < 3) (jb : j < 3) (pa pb : Bool)
    (equal : phaseInput35 (sourceHash35 s store cut u sigma
      (weightedRail36s (sourceHash35 s store cut u sigma) s store a i
        (railBefore35 (sourceHash35 s store cut u sigma) (OpeningFrame5.start s.variant a.semanticState).address
          (weightedRail36s (sourceHash35 s store cut u sigma) s store a) i))) pa =
      phaseInput35 (sourceHash35 s store cut u sigma
      (weightedRail36s (sourceHash35 s store cut u sigma) s store b j
        (railBefore35 (sourceHash35 s store cut u sigma) (OpeningFrame5.start s.variant b.semanticState).address
          (weightedRail36s (sourceHash35 s store cut u sigma) s store b) j))) pb) :
    a.attempt = b.attempt ∧ i = j ∧ pa = pb := by
  let H := sourceHash35 s store cut u sigma
  have keys := rail_phase_key35 H (sourceWhole35 s store cut u sigma) _ _ _ _ 3
    (source_weighted_rail_domain36s s store cut u sigma precheck a)
    (source_weighted_rail_domain36s s store cut u sigma precheck b)
    (source_injective35 s store cut u sigma guard safe)
    (fun row _ st sv eq => opening_rail_operands35 _ _ row st sv eq)
    (fun row rh col ch st sv eq => opening_rail_rows35 _ _ row col (by omega) (by omega) st sv eq)
    i j ib jb pa pb equal
  exact ⟨source_opening_start_key35 s store cut u sigma guard precheck safe a.attempt b.attempt a.target b.target
    a.reached b.reached a.material b.material a.context b.context a.seed b.seed a.semanticState b.semanticState
    a.opened b.opened (congrArg H keys.1),keys.2.1,keys.2.2⟩

theorem source_weighted_scanned_phase_keys36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (a : WeightedAttempt36s (sourceHash35 s store cut u sigma) s store)
    (b : ScannedAttempt36s (sourceHash35 s store cut u sigma) s store)
    (i j : Nat) (ib : i < 3) (jb : j < 4) (pa pb : Bool)
    (equal : phaseInput35 (sourceHash35 s store cut u sigma
      (weightedRail36s (sourceHash35 s store cut u sigma) s store a i
        (railBefore35 (sourceHash35 s store cut u sigma) (OpeningFrame5.start s.variant a.semanticState).address
          (weightedRail36s (sourceHash35 s store cut u sigma) s store a) i))) pa =
      phaseInput35 (sourceHash35 s store cut u sigma
      (scannerRail36s (sourceHash35 s store cut u sigma) s store b j
        (railBefore35 (sourceHash35 s store cut u sigma) (OpeningFrame5.start s.variant b.semanticState).address
          (scannerRail36s (sourceHash35 s store cut u sigma) s store b) j))) pb) :
    a.attempt = b.attempt ∧ i = j ∧ pa = pb := by
  let H := sourceHash35 s store cut u sigma
  have keys := rail_phase_key_cuts35 H (sourceWhole35 s store cut u sigma) _ _ _ _ 3 4
    (source_weighted_rail_domain36s s store cut u sigma precheck a)
    (source_scanner_rail_domain36s s store cut u sigma precheck b)
    (source_injective35 s store cut u sigma guard safe)
    (fun row _ st sv eq => opening_rail_operands35 _ _ row st sv eq)
    (fun row rh col ch st sv eq => opening_rail_rows35 _ _ row col (by omega) (by omega) st sv eq)
    i j ib jb pa pb equal
  exact ⟨source_opening_start_key35 s store cut u sigma guard precheck safe a.attempt b.attempt a.target b.target
    a.reached b.reached a.material b.material a.context b.context a.seed b.seed a.semanticState b.semanticState
    a.opened b.opened (congrArg H keys.1),keys.2.1,keys.2.2⟩

theorem source_weighted_absorb_keys36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (a b : WeightedAttempt36s (sourceHash35 s store cut u sigma) s store)
    (i j : Nat) (ib : i < 3) (jb : j < 3)
    (equal : weightedRail36s (sourceHash35 s store cut u sigma) s store a i
        (railBefore35 (sourceHash35 s store cut u sigma) (OpeningFrame5.start s.variant a.semanticState).address
          (weightedRail36s (sourceHash35 s store cut u sigma) s store a) i) =
      weightedRail36s (sourceHash35 s store cut u sigma) s store b j
        (railBefore35 (sourceHash35 s store cut u sigma) (OpeningFrame5.start s.variant b.semanticState).address
          (weightedRail36s (sourceHash35 s store cut u sigma) s store b) j)) : a.attempt = b.attempt ∧ i = j := by
  have keys := source_weighted_phase_keys36s s store cut u sigma guard precheck safe a b i j ib jb false false
    (congrArg (fun addr => phaseInput35 (sourceHash35 s store cut u sigma addr) false) equal)
  exact ⟨keys.1,keys.2.1⟩

def nativeLabelHash36s (H : Hash) : (Occurrence33 × Bytes) → State := fun ra => H ra.2

def unlabelRead36s (e : (Occurrence33 × Bytes) × State) : Bytes × State := (e.1.2,e.2)

theorem erase_eval36s {O : Type} (H : Hash) (p : Code33 O) :
    eval H (erase33 p) = ((eval (nativeLabelHash36s H) p).1.map unlabelRead36s,
      (eval (nativeLabelHash36s H) p).2) := by
  induction p with
  | done o => rfl
  | ask ra k ih =>
    simp only [erase33,eval,nativeLabelHash36s,List.map_cons,unlabelRead36s,ih]

theorem eval_record33_36s {O : Type} (H : Hash) (p : Code33 O) :
    eval (nativeLabelHash36s H) (record33 p) =
      ((eval (nativeLabelHash36s H) p).1,
      ((eval (nativeLabelHash36s H) p).1.map unlabelRead36s,(eval (nativeLabelHash36s H) p).2)) := by
  induction p with
  | done o => rfl
  | ask ra k ih =>
    simp only [record33,eval,eval_bind,ih,List.append_nil,List.map_cons,unlabelRead36s,nativeLabelHash36s]

def markReads36s (a : Nat) (b : Block33) : Nat → List (Bytes × State) → List ((Occurrence33 × Bytes) × State)
  | _,[] => []
  | j,(addr,value)::rest => (((a,b,j),addr),value)::markReads36s a b (j+1) rest

theorem mark_eval36s {O : Type} (H : Hash) (a : Nat) (b : Block33) (p : Program Bytes State O) (j : Nat) :
    eval (nativeLabelHash36s H) (mark33 a b p j) = (markReads36s a b j (eval H p).1,(eval H p).2) := by
  induction p generalizing j with
  | done o => rfl
  | ask addr k ih => simp only [mark33,eval,nativeLabelHash36s,ih,markReads36s]

theorem mark_reads_length36s (a : Nat) (b : Block33) (j : Nat) (rs : List (Bytes × State)) :
    (markReads36s a b j rs).length = rs.length := by
  induction rs generalizing j with
  | nil => rfl
  | cons r rs ih => cases r; simp only [markReads36s,List.length_cons,ih]

theorem mark_reads_unlabel36s (a : Nat) (b : Block33) (j : Nat) (rs : List (Bytes × State)) :
    (markReads36s a b j rs).map unlabelRead36s = rs := by
  induction rs generalizing j with
  | nil => rfl
  | cons r rs ih => cases r; simp only [markReads36s,List.map_cons,unlabelRead36s,ih]

theorem mark_reads_get36s (a : Nat) (b : Block33) (j : Nat) (rs : List (Bytes × State)) (i : Nat)
    (ib : i < rs.length) :
    (markReads36s a b j rs)[i]? = some (((a,b,j+i),rs[i].1),rs[i].2) := by
  induction rs generalizing j i with
  | nil => simp at ib
  | cons r rs ih =>
    cases r with
    | mk addr value =>
      cases i with
      | zero => simp only [markReads36s,List.getElem?_cons_zero,List.getElem_cons_zero,Nat.add_zero]
      | succ i =>
        simpa only [markReads36s,List.getElem?_cons_succ,List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm 1 i]
          using ih (j+1) i (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using ib)

theorem mark_reads_member36s (a : Nat) (b : Block33) (j : Nat) (rs : List (Bytes × State))
    (e : (Occurrence33 × Bytes) × State) (member : e ∈ markReads36s a b j rs) :
    ∃ (i : Nat) (ib : i < rs.length), e = (((a,b,j+i),(rs[i]'ib).1),(rs[i]'ib).2) := by
  obtain ⟨i,ib,seen⟩ := List.getElem_of_mem member
  have bound : i < rs.length := by simpa only [mark_reads_length36s] using ib
  have lookup := mark_reads_get36s a b j rs i bound
  rw [List.getElem?_eq_getElem ib] at lookup
  exact ⟨i,bound,seen.symm.trans (Option.some.inj lookup)⟩

theorem labelled_guarded_native36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) :
    eval H (honestCallGuarded21 s store) =
      ((eval (nativeLabelHash36s H) (guarded33 s store)).1.map unlabelRead36s,
        (eval (nativeLabelHash36s H) (guarded33 s store)).2) := by
  simpa only [erase_guarded33,guarded_fallback32] using erase_eval36s H (guarded33 s store)

theorem labelled_attempt_native36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store) :
    eval H (attemptCode21 s k store) =
      ((eval (nativeLabelHash36s H) (attempt33 s k store)).1.map unlabelRead36s,
        (eval (nativeLabelHash36s H) (attempt33 s k store)).2) := by
  simpa only [erase_attempt33] using erase_eval36s H (attempt33 s k store)

theorem labelled_call_native36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (fuel k : Nat) (store : Store) :
    (eval (nativeLabelHash36s H) (call33 s fuel k store)).2 = (eval H (callCode21 s fuel k store)).2 := by
  exact (congrArg Prod.snd (erase_eval36s H (call33 s fuel k store))).symm.trans
    (congrArg (fun p => (eval H p).2) (erase_call33 s fuel k store))

theorem labelled_call_read_attempt36s {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (fuel k : Nat) (store : Store) (e : (Occurrence33 × Bytes) × State)
    (member : e ∈ (eval (nativeLabelHash36s H) (call33 s fuel k store)).1) :
    ∃ j target, Reached35 H s fuel k store j target ∧
      e ∈ (eval (nativeLabelHash36s H) (attempt33 s j target)).1 := by
  induction fuel generalizing k store with
  | zero => simp only [call33,eval,List.not_mem_nil] at member
  | succ fuel ih =>
    simp only [call33,eval_bind,eval_record33_36s] at member
    rcases List.mem_append.mp member with here | later
    · exact ⟨k,store,.here fuel k store,here⟩
    · have same : (eval (nativeLabelHash36s H) (attempt33 s k store)).2 =
          (eval H (attemptCode21 s k store)).2 :=
        (congrArg Prod.snd (labelled_attempt_native36s H s k store)).symm
      cases out : (eval (nativeLabelHash36s H) (attempt33 s k store)).2.outcome with
      | refused why =>
        simp only [out,eval_bind,eval,List.append_nil] at later
        obtain ⟨j,target,reached,seen⟩ := ih (k+1) _ later
        refine ⟨j,target,?_,seen⟩
        have refused : (eval H (attemptCode21 s k store)).2.outcome = .refused why := by rw [← same]; exact out
        rw [same] at reached
        exact .next fuel k store why j target refused reached
      | terminal why => simp only [out,eval,List.not_mem_nil] at later
      | published pub => simp only [out,eval,List.not_mem_nil] at later

theorem labelled_guarded_read_attempt36s {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (store : Store) (e : (Occurrence33 × Bytes) × State)
    (member : e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1) :
    publicPrecheck21 s = true ∧ ∃ target, Reached35 H s 8 0 store e.1.1.1 target ∧
      e ∈ (eval (nativeLabelHash36s H) (attempt33 s e.1.1.1 target)).1 := by
  unfold guarded33 at member
  split at member
  · rename_i precheck
    obtain ⟨j,target,reached,seen⟩ := labelled_call_read_attempt36s H s 8 0 store e member
    have bounds := eval_all33 _ _ (nativeLabelHash36s H) (attempt_bounds33 s j target).1 e seen
    have index : e.1.1.1 = j := bounds.1
    exact ⟨precheck,target,index.symm ▸ reached,index.symm ▸ seen⟩
  · simp only [eval,List.not_mem_nil] at member

theorem labelled_source_read36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (e : (Occurrence33 × Bytes) × State)
    (member : e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1) :
    unlabelRead36s e ∈ (eval H (honestCallGuarded21 s store)).1 := by
  rw [labelled_guarded_native36s H s store]
  exact List.mem_map.mpr ⟨e,member,rfl⟩

theorem labelled_prelude_reads36s (H : Hash) (a : Nat) (d : AttemptData) (x : AspisRR.Public) :
    (eval (nativeLabelHash36s H) (prelude33 a ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).1 =
    match getSecrets d.coins d.available with
    | .error _ => []
    | .ok sec =>
      let digest := H x.pubBytes
      let binding := (ExtraFrame.precommit x.pubBytes d.variant digest sec.nonce).address
      [(((a,Block33.statement,0),x.pubBytes),digest),(((a,Block33.precommit,0),binding),H binding)] ++
        match reserve digest sec.nonce d.store with
        | none => []
        | some ns => (eval (nativeLabelHash36s H)
            (material33 a d.encoder d.witness ⟨digest,H binding,sec.nonce⟩ sec ns)).1 := by
  unfold prelude33
  cases hs : getSecrets d.coins d.available with
  | error os => rfl
  | ok sec =>
    simp only [eval_bind,mark_eval36s,askAll,eval,answerAt,ExtraFrame.address,
      List.getElem?_cons_zero,Option.getD_some,markReads36s]
    cases reserve (H x.pubBytes) sec.nonce d.store <;>
      simp only [eval_bind,eval,List.append_nil,List.cons_append,List.nil_append]

theorem entry_context_values36s (H : Hash) (d : AttemptData) (x : AspisRR.Public) (q : MaterialEntry35 H d x) :
    entryContext35 H d x q = ⟨H x.pubBytes,
      H (ExtraFrame.precommit x.pubBytes d.variant (H x.pubBytes) q.sec.nonce).address,q.sec.nonce⟩ := rfl

theorem prelude_header_paths36s (H : Hash) (a : Nat) (d : AttemptData) (x : AspisRR.Public)
    (tail : Secrets → Store → List ((Occurrence33 × Bytes) × State))
    (e : (Occurrence33 × Bytes) × State)
    (member : e ∈ (match getSecrets d.coins d.available with
      | .error _ => []
      | .ok sec =>
        let digest := H x.pubBytes
        let binding := (ExtraFrame.precommit x.pubBytes d.variant digest sec.nonce).address
        [(((a,Block33.statement,0),x.pubBytes),digest),(((a,Block33.precommit,0),binding),H binding)] ++
          match reserve digest sec.nonce d.store with
          | none => []
          | some ns => tail sec ns)) :
    (e.1.1 = (a,.statement,0) ∧ e.1.2 = x.pubBytes) ∨
    (∃ sec, getSecrets d.coins d.available = .ok sec ∧ e.1.1 = (a,.precommit,0) ∧
      e.1.2 = (ExtraFrame.precommit x.pubBytes d.variant (H x.pubBytes) sec.nonce).address) ∨
    (∃ sec ns, getSecrets d.coins d.available = .ok sec ∧ reserve (H x.pubBytes) sec.nonce d.store = some ns ∧
      e ∈ tail sec ns) := by
  cases hs : getSecrets d.coins d.available with
  | error os => simp only [hs,List.not_mem_nil] at member
  | ok sec =>
    simp only [hs,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with (rfl | rfl) | later
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨sec,rfl,rfl,rfl⟩)
    · cases reserved : reserve (H x.pubBytes) sec.nonce d.store with
      | none => simp only [reserved,List.not_mem_nil] at later
      | some ns => exact Or.inr (Or.inr ⟨sec,ns,rfl,reserved,by simpa only [reserved] using later⟩)

theorem labelled_prelude_paths36s (H : Hash) (a : Nat) (d : AttemptData) (x : AspisRR.Public)
    (e : (Occurrence33 × Bytes) × State)
    (member : e ∈ (eval (nativeLabelHash36s H)
      (prelude33 a ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).1) :
    (e.1.1 = (a,.statement,0) ∧ e.1.2 = x.pubBytes) ∨
    (∃ sec, getSecrets d.coins d.available = .ok sec ∧ e.1.1 = (a,.precommit,0) ∧
      e.1.2 = (ExtraFrame.precommit x.pubBytes d.variant (H x.pubBytes) sec.nonce).address) ∨
    (∃ q : MaterialEntry35 H d x, e ∈ (eval (nativeLabelHash36s H)
      (material33 a d.encoder d.witness (entryContext35 H d x q) q.sec q.nextStore)).1) := by
  rw [labelled_prelude_reads36s] at member
  have paths := prelude_header_paths36s H a d x
    (fun sec ns => (eval (nativeLabelHash36s H)
      (material33 a d.encoder d.witness ⟨H x.pubBytes,
        H (ExtraFrame.precommit x.pubBytes d.variant (H x.pubBytes) sec.nonce).address,sec.nonce⟩ sec ns)).1) e member
  rcases paths with here | there | ⟨sec,ns,secrets,reserved,later⟩
  · exact Or.inl here
  · exact Or.inr (Or.inl there)
  · let q : MaterialEntry35 H d x := ⟨sec,ns,secrets,reserved⟩
    refine Or.inr (Or.inr ⟨q,?_⟩)
    rw [entry_context_values36s]
    exact later


def labelledPrelude36s {C D : Type} (s : CallInputs21 C D) (k : Nat) (store : Store) : Code33 Prelude.Result :=
  let d := attemptData7 (backbone21 s).data k store
  prelude33 k ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder d.available d.store

def labelledAfter36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store) : Code33 Result6 :=
  let b := backbone21 s
  let d := attemptData7 b.data k store
  let r := (eval (nativeLabelHash36s H) (record33 (labelledPrelude36s s k store))).2
  let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
  afterPrelude33 k d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5 r

theorem labelled_attempt_reads36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store) :
    (eval (nativeLabelHash36s H) (attempt33 s k store)).1 =
      (eval (nativeLabelHash36s H) (labelledPrelude36s s k store)).1 ++
      (eval (nativeLabelHash36s H) (labelledAfter36s H s k store)).1 := by
  simp only [attempt33,labelledPrelude36s,labelledAfter36s,eval_bind,eval_record33_36s,eval,List.append_nil]

theorem labelled_attempt_prefix36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store) :
    (eval (nativeLabelHash36s H) (labelledPrelude36s s k store)).2 =
      (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)).2 := by
  exact (congrArg Prod.snd (erase_eval36s H (labelledPrelude36s s k store))).symm.trans
    (congrArg (fun p => (eval H p).2) (erase_prelude33 _ _ _ _ _ _ _))

theorem mark_reads_role36s (a : Nat) (b : Block33) (j : Nat) (rs : List (Bytes × State))
    (e : (Occurrence33 × Bytes) × State) (member : e ∈ markReads36s a b j rs) :
    e.1.1.1 = a ∧ e.1.1.2.1 = b ∧ j ≤ e.1.1.2.2 := by
  obtain ⟨i,ib,rfl⟩ := mark_reads_member36s a b j rs e member
  exact ⟨rfl,rfl,by change j ≤ j+i; omega⟩

def blockFilter36s (b : Block33) (rs : List ((Occurrence33 × Bytes) × State)) : List ((Occurrence33 × Bytes) × State) :=
  rs.filter (fun e => decide (e.1.1.2.1 = b))

theorem filter_append36s (b : Block33) (xs ys : List ((Occurrence33 × Bytes) × State)) :
    blockFilter36s b (xs ++ ys) = blockFilter36s b xs ++ blockFilter36s b ys := List.filter_append xs ys

theorem filter_mark36s (a : Nat) (b c : Block33) (j : Nat) (rs : List (Bytes × State)) :
    blockFilter36s c (markReads36s a b j rs) = if b = c then markReads36s a b j rs else [] := by
  induction rs generalizing j with
  | nil => simp only [markReads36s,blockFilter36s,List.filter_nil,ite_self]
  | cons r rs ih =>
    cases r
    simp only [blockFilter36s] at ih ⊢
    by_cases same : b = c
    · subst c
      simp only [markReads36s,List.filter_cons,decide_true,ite_true,ih]
    · simp only [markReads36s,List.filter_cons,ih,same,decide_false,Bool.false_eq_true,ite_false]


def materialOptionReads36s {A B : Type} (a : Nat) (ms mb sb ds db c1 c2 : List (Bytes × State))
    (mask : Option A) (source : Option B) : List ((Occurrence33 × Bytes) × State) :=
  markReads36s a .maskSeed 0 ms ++ markReads36s a .maskStream 0 mb ++
    (match mask with
    | none => []
    | some _ => markReads36s a .sourceBinding 0 sb ++ markReads36s a .dSeed 0 ds ++
      markReads36s a .dStream 0 db ++
      (match source with
      | none => []
      | some _ => markReads36s a .c1Salts 0 c1 ++ markReads36s a .c2Salts 0 c2))

def materialReadsAt36s (H : Hash) (a : Nat) (enc : Encoder480) (w : Witness) (c : Context)
    (sec : Secrets) (maskCount sourceCount : Nat) : List ((Occurrence33 × Bytes) × State) :=
  let mf := (maskFrame c sec.root).address
  let sf := (sourceFrame c sec.root).address
  let bf := (bindingFrame c).address
  let df := (ExtraFrame.dSeed (H bf) (H sf)).address
  let mask := eval H (streamCode false (H mf) maskCount initial)
  let source := eval H (streamCode true (H df) sourceCount initial)
  materialOptionReads36s a [(mf,H mf)] mask.1 [(sf,H sf),(bf,H bf)] [(df,H df)] source.1
    (eval H (saltsCode c sec.saltSeed 0x71 (List.range (2^18)))).1
    (eval H (saltsCode c sec.saltSeed 0xf1 (List.range (2^18)))).1 mask.2.value source.2.value

def materialReads36s (H : Hash) (a : Nat) (enc : Encoder480) (w : Witness) (c : Context)
    (sec : Secrets) : List ((Occurrence33 × Bytes) × State) := materialReadsAt36s H a enc w c sec 21375 4096

theorem eval_bind_reads36s {Addr Ans A B : Type} (H : Addr → Ans) (p : Program Addr Ans A)
    (f : A → Program Addr Ans B) :
    (eval H (bind p f)).1 = (eval H p).1 ++ (eval H (f (eval H p).2)).1 := by rw [eval_bind]

theorem eval_done_reads36s {Addr Ans O : Type} (H : Addr → Ans) (o : O) :
    (eval H (.done o)).1 = [] := rfl

theorem mark_eval_reads36s {O : Type} (H : Hash) (a : Nat) (b : Block33) (p : Program Bytes State O) (j : Nat) :
    (eval (nativeLabelHash36s H) (mark33 a b p j)).1 = markReads36s a b j (eval H p).1 :=
  congrArg Prod.fst (mark_eval36s H a b p j)

theorem mark_eval_result36s {O : Type} (H : Hash) (a : Nat) (b : Block33) (p : Program Bytes State O) (j : Nat) :
    (eval (nativeLabelHash36s H) (mark33 a b p j)).2 = (eval H p).2 :=
  congrArg Prod.snd (mark_eval36s H a b p j)

theorem eval_askAll_done36s (H : Hash) (addrs : List Bytes) :
    eval H (askAll addrs .done) = (addrs.map (fun addr => (addr,H addr)),addrs.map H) := by
  simp only [askAll_eval,eval,List.append_nil]


theorem filter_nil36s (b : Block33) : blockFilter36s b [] = [] := rfl

theorem mark_reads_nil36s (a : Nat) (b : Block33) (j : Nat) : markReads36s a b j [] = [] := rfl

theorem labelled_material_reads36s (H : Hash) (a : Nat) (enc : Encoder480) (w : Witness) (c : Context)
    (sec : Secrets) (store : Store) :
    (eval (nativeLabelHash36s H) (material33 a enc w c sec store)).1 = materialReads36s H a enc w c sec := by
  simp only [material33,materialReads36s,materialReadsAt36s,materialOptionReads36s,eval_bind_reads36s,mark_eval_reads36s,mark_eval_result36s,
    eval_askAll_done36s,List.map_cons,List.map_nil,answerAt,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some]
  cases hm : (eval H (streamCode false (H (maskFrame c sec.root).address) 21375 initial)).2.value with
  | none => simp only [hm,eval_done_reads36s,List.append_nil]
  | some ms =>
    cases hd : (eval H (streamCode true (H (ExtraFrame.dSeed (H (bindingFrame c).address)
      (H (sourceFrame c sec.root).address)).address) 4096 initial)).2.value <;>
      simp only [hm,hd,eval_bind_reads36s,mark_eval_reads36s,mark_eval_result36s,eval_done_reads36s,
        eval_askAll_done36s,List.map_cons,List.map_nil,answerAt,List.getElem?_cons_zero,
        List.getElem?_cons_succ,Option.getD_some,List.append_nil,List.append_assoc]


def materialReadShape36s (a : Nat) (ms mb sb ds db c1 c2 : List (Bytes × State))
    (maskOk sourceOk : Bool) : List ((Occurrence33 × Bytes) × State) :=
  markReads36s a .maskSeed 0 ms ++ markReads36s a .maskStream 0 mb ++
  if maskOk then markReads36s a .sourceBinding 0 sb ++ markReads36s a .dSeed 0 ds ++
    markReads36s a .dStream 0 db ++
    (if sourceOk then markReads36s a .c1Salts 0 c1 ++ markReads36s a .c2Salts 0 c2 else []) else []

def materialBlockShape36s (ms mb sb ds db c1 c2 : List (Bytes × State))
    (maskOk sourceOk : Bool) (b : Block33) : List (Bytes × State) :=
  match b with
  | .maskSeed => ms
  | .maskStream => mb
  | .sourceBinding => if maskOk then sb else []
  | .dSeed => if maskOk then ds else []
  | .dStream => if maskOk then db else []
  | .c1Salts => if maskOk && sourceOk then c1 else []
  | .c2Salts => if maskOk && sourceOk then c2 else []
  | _ => []

theorem filter_material_shape36s (a : Nat) (ms mb sb ds db c1 c2 : List (Bytes × State))
    (maskOk sourceOk : Bool) (b : Block33) :
    blockFilter36s b (materialReadShape36s a ms mb sb ds db c1 c2 maskOk sourceOk) =
      markReads36s a b 0 (materialBlockShape36s ms mb sb ds db c1 c2 maskOk sourceOk b) := by
  cases maskOk <;> cases sourceOk <;> cases b <;>
    simp only [materialReadShape36s,materialBlockShape36s,Bool.false_eq_true,ite_false,ite_true,
      Bool.and_false,Bool.and_true,filter_append36s,filter_mark36s,filter_nil36s,
      reduceCtorEq,List.append_nil,List.nil_append,mark_reads_nil36s]

theorem option_match_isSome36s {A B : Type} (o : Option A) (no yes : B) :
    (match o with | none => no | some _ => yes) = if o.isSome then yes else no := by cases o <;> rfl

theorem filter_material_option_shape36s {A B : Type} (a : Nat) (ms mb sb ds db c1 c2 : List (Bytes × State))
    (mask : Option A) (source : Option B) (b : Block33) :
    blockFilter36s b (materialOptionReads36s a ms mb sb ds db c1 c2 mask source) =
      markReads36s a b 0 (materialBlockShape36s ms mb sb ds db c1 c2 mask.isSome source.isSome b) := by
  cases mask with
  | none =>
    cases source with
    | none => exact filter_material_shape36s a ms mb sb ds db c1 c2 false false b
    | some value => exact filter_material_shape36s a ms mb sb ds db c1 c2 false true b
  | some value =>
    cases source with
    | none => exact filter_material_shape36s a ms mb sb ds db c1 c2 true false b
    | some value => exact filter_material_shape36s a ms mb sb ds db c1 c2 true true b

def materialBlockReadsAt36s (H : Hash) (c : Context) (sec : Secrets) (maskCount sourceCount : Nat) (b : Block33) : List (Bytes × State) :=
  let mf := (maskFrame c sec.root).address
  let sf := (sourceFrame c sec.root).address
  let bf := (bindingFrame c).address
  let df := (ExtraFrame.dSeed (H bf) (H sf)).address
  let mask := eval H (streamCode false (H mf) maskCount initial)
  let source := eval H (streamCode true (H df) sourceCount initial)
  materialBlockShape36s [(mf,H mf)] mask.1 [(sf,H sf),(bf,H bf)] [(df,H df)] source.1
    (eval H (saltsCode c sec.saltSeed 0x71 (List.range (2^18)))).1
    (eval H (saltsCode c sec.saltSeed 0xf1 (List.range (2^18)))).1
    mask.2.value.isSome source.2.value.isSome b
def materialBlockReads36s (H : Hash) (c : Context) (sec : Secrets) (b : Block33) : List (Bytes × State) :=
  materialBlockReadsAt36s H c sec 21375 4096 b

theorem material_filter_at36s (H : Hash) (a : Nat) (enc : Encoder480) (w : Witness) (c : Context)
    (sec : Secrets) (maskCount sourceCount : Nat) (b : Block33) :
    blockFilter36s b (materialReadsAt36s H a enc w c sec maskCount sourceCount) =
      markReads36s a b 0 (materialBlockReadsAt36s H c sec maskCount sourceCount b) := by
  let mf := (maskFrame c sec.root).address
  let sf := (sourceFrame c sec.root).address
  let bf := (bindingFrame c).address
  let df := (ExtraFrame.dSeed (H bf) (H sf)).address
  let mask := eval H (streamCode false (H mf) maskCount initial)
  let source := eval H (streamCode true (H df) sourceCount initial)
  exact filter_material_option_shape36s a [(mf,H mf)] mask.1 [(sf,H sf),(bf,H bf)] [(df,H df)] source.1
    (eval H (saltsCode c sec.saltSeed 0x71 (List.range (2^18)))).1
    (eval H (saltsCode c sec.saltSeed 0xf1 (List.range (2^18)))).1
    mask.2.value source.2.value b

theorem material_filter36s (H : Hash) (a : Nat) (enc : Encoder480) (w : Witness) (c : Context)
    (sec : Secrets) (b : Block33) :
    blockFilter36s b (materialReads36s H a enc w c sec) =
      markReads36s a b 0 (materialBlockReads36s H c sec b) :=
  material_filter_at36s H a enc w c sec 21375 4096 b

theorem labelled_material_slot36s (H : Hash) (a : Nat) (enc : Encoder480) (w : Witness) (c : Context)
    (sec : Secrets) (store : Store) (e : (Occurrence33 × Bytes) × State)
    (member : e ∈ (eval (nativeLabelHash36s H) (material33 a enc w c sec store)).1) :
    ∃ (i : Nat) (ib : i < (materialBlockReads36s H c sec e.1.1.2.1).length),
      e = (((a,e.1.1.2.1,i),((materialBlockReads36s H c sec e.1.1.2.1)[i]'ib).1),
        ((materialBlockReads36s H c sec e.1.1.2.1)[i]'ib).2) := by
  have seen : e ∈ blockFilter36s e.1.1.2.1 (materialReads36s H a enc w c sec) := by
    exact List.mem_filter.mpr ⟨by simpa only [labelled_material_reads36s] using member,by simp⟩
  rw [material_filter36s] at seen
  obtain ⟨i,ib,equal⟩ := mark_reads_member36s a e.1.1.2.1 0 _ e seen
  exact ⟨i,ib,by simpa only [Nat.zero_add] using equal⟩

def afterPrefixResult36s (H : Hash) (d : AttemptData) (x : AspisRR.Public) (h : AspisRR.History)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (r : List (Bytes × State) × Prelude.Result) : List (Bytes × State) × JointCall SRun :=
  eval H (afterPrelude314m d x h helper padding enc mask r)

def afterArithmeticResult36s {C : Type} (H : Hash) (d : AttemptData) (x : AspisRR.Public) (h : AspisRR.History)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (a4 : Arith4 C) (r : List (Bytes × State) × Prelude.Result) : List (Bytes × State) × Result4 :=
  let p := afterPrefixResult36s H d x h helper padding enc mask r
  eval H (afterPrefix4 a4 d x helper padding enc mask (r.1 ++ p.1,p.2))

def afterOpeningResult36s {C D : Type} (H : Hash) (d : AttemptData) (x : AspisRR.Public) (h : AspisRR.History)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (a4 : Arith4 C) (a5 : Arith5 D) (r : List (Bytes × State) × Prelude.Result) : List (Bytes × State) × Result6 :=
  let p := afterPrefixResult36s H d x h helper padding enc mask r
  let q := afterArithmeticResult36s H d x h helper padding enc mask a4 r
  eval H (afterPrefix6 a5 d x helper padding enc mask ((r.1 ++ p.1) ++ q.1,q.2))

def afterBlockReads36s {C D : Type} (H : Hash) (d : AttemptData) (x : AspisRR.Public) (h : AspisRR.History)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (a4 : Arith4 C) (a5 : Arith5 D) (r : List (Bytes × State) × Prelude.Result) (b : Block33) : List (Bytes × State) :=
  match b with
  | .prefixTranscript => (afterPrefixResult36s H d x h helper padding enc mask r).1
  | .arithmetic => (afterArithmeticResult36s H d x h helper padding enc mask a4 r).1
  | .opening => (afterOpeningResult36s H d x h helper padding enc mask a4 a5 r).1
  | _ => []

theorem labelled_after_reads36s {C D : Type} (H : Hash) (a : Nat) (d : AttemptData) (x : AspisRR.Public) (h : AspisRR.History)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (a4 : Arith4 C) (a5 : Arith5 D) (r : List (Bytes × State) × Prelude.Result) :
    (eval (nativeLabelHash36s H) (afterPrelude33 a d x h helper padding enc mask a4 a5 r)).1 =
      markReads36s a .prefixTranscript 0 (afterPrefixResult36s H d x h helper padding enc mask r).1 ++
      markReads36s a .arithmetic 0 (afterArithmeticResult36s H d x h helper padding enc mask a4 r).1 ++
      markReads36s a .opening 0 (afterOpeningResult36s H d x h helper padding enc mask a4 a5 r).1 := by
  simp only [afterPrelude33,afterPrefixResult36s,afterArithmeticResult36s,afterOpeningResult36s,
    eval_bind_reads36s,eval_record33_36s,mark_eval_reads36s,mark_eval_result36s,mark_reads_unlabel36s,List.append_assoc]

theorem filter_after_shape36s (a : Nat) (prefixReads arithmetic opening : List (Bytes × State)) (b : Block33) :
    blockFilter36s b (markReads36s a .prefixTranscript 0 prefixReads ++ markReads36s a .arithmetic 0 arithmetic ++
      markReads36s a .opening 0 opening) =
    markReads36s a b 0 (match b with
      | .prefixTranscript => prefixReads | .arithmetic => arithmetic | .opening => opening | _ => []) := by
  cases b <;> simp only [filter_append36s,filter_mark36s,reduceCtorEq,ite_true,ite_false,
    List.append_nil,List.nil_append,mark_reads_nil36s]

theorem labelled_after_slot36s {C D : Type} (H : Hash) (a : Nat) (d : AttemptData) (x : AspisRR.Public) (h : AspisRR.History)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (a4 : Arith4 C) (a5 : Arith5 D) (r : List (Bytes × State) × Prelude.Result)
    (e : (Occurrence33 × Bytes) × State)
    (member : e ∈ (eval (nativeLabelHash36s H) (afterPrelude33 a d x h helper padding enc mask a4 a5 r)).1) :
    ∃ (i : Nat) (ib : i < (afterBlockReads36s H d x h helper padding enc mask a4 a5 r e.1.1.2.1).length),
      e = (((a,e.1.1.2.1,i),((afterBlockReads36s H d x h helper padding enc mask a4 a5 r e.1.1.2.1)[i]'ib).1),
        ((afterBlockReads36s H d x h helper padding enc mask a4 a5 r e.1.1.2.1)[i]'ib).2) := by
  have seen : e ∈ blockFilter36s e.1.1.2.1
      (eval (nativeLabelHash36s H) (afterPrelude33 a d x h helper padding enc mask a4 a5 r)).1 :=
    List.mem_filter.mpr ⟨member,by simp⟩
  rw [labelled_after_reads36s,filter_after_shape36s] at seen
  obtain ⟨i,ib,equal⟩ := mark_reads_member36s a e.1.1.2.1 0 _ e seen
  exact ⟨i,ib,by simpa only [Nat.zero_add,afterBlockReads36s] using equal⟩

def pairRows36s {A B : Type} (f g : A → B) (xs : List A) : List B := xs.flatMap (fun x => [f x,g x])

theorem pair_rows_length36s {A B : Type} (f g : A → B) (xs : List A) :
    (pairRows36s f g xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [pairRows36s,List.flatMap_cons,List.flatMap_nil,List.length_append,
      List.length_cons,List.length_nil,show 1+ (1+0) = 2 by omega] at *; omega

theorem pair_rows_even36s {A B : Type} (f g : A → B) (xs : List A) (i : Nat) (ib : i < xs.length) :
    (pairRows36s f g xs)[2*i]? = some (f (xs[i]'ib)) := by
  induction xs generalizing i with
  | nil => simp at ib
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have bound : i < xs.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using ib
      simpa only [pairRows36s,List.flatMap_cons,List.cons_append,List.nil_append,
        show 2*(i+1) = (2*i+1)+1 by omega,List.getElem?_cons_succ,List.getElem_cons_succ] using ih i bound

theorem pair_rows_odd36s {A B : Type} (f g : A → B) (xs : List A) (i : Nat) (ib : i < xs.length) :
    (pairRows36s f g xs)[2*i+1]? = some (g (xs[i]'ib)) := by
  induction xs generalizing i with
  | nil => simp at ib
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have bound : i < xs.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using ib
      simpa only [pairRows36s,List.flatMap_cons,List.cons_append,List.nil_append,
        show 2*(i+1)+1 = ((2*i+1)+1)+1 by omega,List.getElem?_cons_succ,List.getElem_cons_succ] using ih i bound

theorem salts_pair_rows36s (H : Hash) (c : Context) (seed : State) (tag : Fin 256) (indices : List Nat) :
    (eval H (saltsCode c seed tag indices)).1 = pairRows36s
      (fun _ => ((bindingFrame c).address,answer H (bindingFrame c)))
      (fun i => ((saltFrame H c seed tag i).address,answer H (saltFrame H c seed tag i))) indices := by
  simp only [saltsCode_eval,reads,pairRows36s,List.map_flatMap,List.map_cons,List.map_nil]

theorem salts_native_slot36s (H : Hash) (c : Context) (seed : State) (tag : Fin 256)
    (i : Nat) (ib : i < 2*2^18) :
    (eval H (saltsCode c seed tag (List.range (2^18)))).1[i]? =
      if i % 2 = 0 then some ((bindingFrame c).address,answer H (bindingFrame c)) else
        some ((saltFrame H c seed tag (i/2)).address,answer H (saltFrame H c seed tag (i/2))) := by
  have bound : i/2 < (List.range (2^18)).length := by rw [List.length_range]; omega
  rw [salts_pair_rows36s]
  by_cases even : i % 2 = 0
  · rw [if_pos even,show i = 2*(i/2) by omega,pair_rows_even36s _ _ _ _ bound]
  · rw [if_neg even,show i = 2*(i/2)+1 by omega,pair_rows_odd36s _ _ _ _ bound]
    simp only [List.getElem_range,show (2*(i/2)+1)/2 = i/2 by omega]

theorem salts_native_length36s (H : Hash) (c : Context) (seed : State) (tag : Fin 256) :
    (eval H (saltsCode c seed tag (List.range (2^18)))).1.length = 2*2^18 := by
  rw [salts_pair_rows36s,pair_rows_length36s,List.length_range]

theorem forest_ordinal_key36s (h l m i j : Nat)
    (ib : i < PModel.width h l) (jb : j < PModel.width h m)
    (equal : PModel.offset h l+i = PModel.offset h m+j) : l = m ∧ i = j := by
  rcases lt_trichotomy l m with before | same | after
  · have separation := Semantic.offset_mono h (l+1) m (by omega)
    simp only [PModel.offset] at separation
    omega
  · subst m
    exact ⟨rfl,by omega⟩
  · have separation := Semantic.offset_mono h (m+1) l (by omega)
    simp only [PModel.offset] at separation
    omega

theorem forest_ordinal_inverse36s (h n index : Nat) (bound : index < PModel.offset h n) :
    ∃ level, level < n ∧ ∃ i, i < PModel.width h level ∧ index = PModel.offset h level+i := by
  induction n with
  | zero => simp only [PModel.offset] at bound; omega
  | succ n ih =>
    by_cases previous : index < PModel.offset h n
    · obtain ⟨level,lb,i,ib,same⟩ := ih previous
      exact ⟨level,by omega,i,ib,same⟩
    · refine ⟨n,by omega,index-PModel.offset h n,?_,by omega⟩
      simp only [PModel.offset] at bound
      omega

theorem forest_tree_site36s (h tree l i : Nat) (height : h = 18) (lb : l ≤ h)
    (ib : i < PModel.width h l) :
    treeSite33 tree (PModel.offset h l+i) =
      if l = 0 then .leaf tree i else .internal tree (PModel.offset h l+i-2^18) := by
  subst h
  by_cases zero : l = 0
  · subst l
    change i < 2^18 at ib
    rw [show PModel.offset 18 0 = 0 from rfl,Nat.zero_add,if_pos rfl]
    rw [treeSite33,if_pos ib]
  · have initial := Semantic.offset_mono 18 1 l (by omega)
    change 2^18 ≤ PModel.offset 18 l at initial
    have earlier : ¬ PModel.offset 18 l+i < 2^18 := by omega
    rw [treeSite33,if_neg earlier,if_neg zero]

def treeReadAddress36s (x : AspisRR.Public) (H : Hash) (d : PModel.Input) : Nat → Nat → Bytes
  | 0,i => AspisRR.Repaired.frameAddress x (.leaf 0x71 (d.payload i) (d.salt i))
  | l+1,i => AspisRR.Repaired.frameAddress x (.node (PModel.foldRow x H d l (2*i)) (PModel.foldRow x H d l (2*i+1)))

theorem body_ordinal_slot36s (x : AspisRR.Public) (H : Hash) (d : PModel.Input) (h index : Nat)
    (bound : index < PModel.offset h (h+1)) :
    ∃ l, l ≤ h ∧ ∃ i, i < PModel.width h l ∧ index = PModel.offset h l+i ∧
      (eval H (treeBodyCode3 x d h)).1[index]? = some (treeReadAddress36s x H d l i,PModel.foldRow x H d l i) := by
  obtain ⟨l,lb,i,ib,same⟩ := forest_ordinal_inverse36s h (h+1) index bound
  refine ⟨l,by omega,i,ib,same,?_⟩
  rw [same]
  cases l with
  | zero => simpa only [PModel.offset,Nat.zero_add,treeReadAddress36s,PModel.foldRow] using body_leaf_slot10 x H d h i ib
  | succ l => exact body_node_slot10 x H d h l i (by omega) ib

def entryReady36s (H : Hash) (d : AttemptData) (x : AspisRR.Public) (q : MaterialEntry35 H d x)
    (ms ds : List Nat) : Ready :=
  let c := entryContext35 H d x q
  finiteReady ⟨eraseEncoder d.encoder d.witness ⟨ms⟩ ds,
    (fun i => answer H (saltFrame H c q.sec.saltSeed 0x71 i)),
    (fun i => answer H (saltFrame H c q.sec.saltSeed 0xf1 i)),ms,ds⟩

theorem entry_accepted36s (H : Hash) (d : AttemptData) (x : AspisRR.Public) (q : MaterialEntry35 H d x)
    (ms ds : List Nat)
    (maskOk : (Prelude.stream H false (H (entryMask35 H d x q)) 21375 initial).value = some ms)
    (sourceOk : (Prelude.stream H true (H (entryDSeed35 H d x q)) 4096 initial).value = some ds) :
    (eval H (preludeProgram14m d x)).2.outcome = .Accepted (entryReady36s H d x q ms ds) := by
  rw [preludeProgram14m,preludeCode_eval]
  change finiteOutcome (prelude ⟨x,d.variant⟩ d.witness d.coins H (eraseEncoder d.encoder) d.available d.store).outcome = _
  unfold prelude
  rw [q.secrets]
  dsimp only
  have reserved : reserve (answer H (.statement x.pubBytes)) q.sec.nonce d.store = some q.nextStore := q.reservation
  rw [reserved]
  change finiteOutcome (material H (eraseEncoder d.encoder) d.witness (entryContext35 H d x q) q.sec q.nextStore).outcome = _
  have hm : (Prelude.stream H false (answer H (maskFrame (entryContext35 H d x q) q.sec.root))
    21375 initial).value = some ms := maskOk
  have hd : (Prelude.stream H true (answer H (.dSeed (answer H (bindingFrame (entryContext35 H d x q)))
    (answer H (sourceFrame (entryContext35 H d x q) q.sec.root)))) 4096 initial).value = some ds := sourceOk
  simp only [material,hm,hd,finiteOutcome,entryReady36s]

inductive TreeFlavour36s where
  | c1 | c2 | folded
  deriving DecidableEq

def treeTag36s : TreeFlavour36s → Fin 256
  | .c1 => 0x71 | .c2 => 0xf1 | .folded => 0x72

def treeBackend36s (H : Hash) : TreeFlavour36s → Hash
  | .c1 => H | .c2 => Semantic.c2Hash H | .folded => foldedHash6 H

def nativeTreeCode36s (x : AspisRR.Public) (d : PModel.Input) (height : Nat) :
    TreeFlavour36s → Program Bytes State (State × List SEvent)
  | .c1 => treeBodyCode3 x d height | .c2 => c2Code3 x d height | .folded => foldedTreeCode6 x d height

def nativeTreeAddress36s (x : AspisRR.Public) (H : Hash) (d : PModel.Input) (tree : TreeFlavour36s) : Nat → Nat → Bytes
  | 0,i => AspisRR.Repaired.frameAddress x (.leaf (treeTag36s tree) (d.payload i) (d.salt i))
  | l+1,i => AspisRR.Repaired.frameAddress x (.node (PModel.foldRow x (treeBackend36s H tree) d l (2*i))
      (PModel.foldRow x (treeBackend36s H tree) d l (2*i+1)))

theorem native_tree_leaf_slot36s (x : AspisRR.Public) (H : Hash) (d : PModel.Input) (tree : TreeFlavour36s)
    (height i : Nat) (ib : i < PModel.width height 0) :
    (eval H (nativeTreeCode36s x d height tree)).1[i]? =
      some (nativeTreeAddress36s x H d tree 0 i,PModel.foldRow x (treeBackend36s H tree) d 0 i) := by
  cases tree
  · exact body_leaf_slot10 x H d height i ib
  · exact c2_leaf_slot10 x H d height i ib
  · exact folded_leaf_slot10 x H d height i ib

theorem native_tree_node_slot36s (x : AspisRR.Public) (H : Hash) (d : PModel.Input) (tree : TreeFlavour36s)
    (height l i : Nat) (lb : l < height) (ib : i < PModel.width height (l+1)) :
    (eval H (nativeTreeCode36s x d height tree)).1[PModel.offset height (l+1)+i]? =
      some (nativeTreeAddress36s x H d tree (l+1) i,PModel.foldRow x (treeBackend36s H tree) d (l+1) i) := by
  cases tree
  · exact body_node_slot10 x H d height l i lb ib
  · exact c2_node_slot10 x H d height l i lb ib
  · exact folded_node_slot10 x H d height l i lb ib

theorem native_tree_ordinal36s (x : AspisRR.Public) (H : Hash) (d : PModel.Input) (tree : TreeFlavour36s)
    (height index : Nat) (bound : index < PModel.offset height (height+1)) :
    ∃ l, l ≤ height ∧ ∃ i, i < PModel.width height l ∧ index = PModel.offset height l+i ∧
      (eval H (nativeTreeCode36s x d height tree)).1[index]? =
        some (nativeTreeAddress36s x H d tree l i,PModel.foldRow x (treeBackend36s H tree) d l i) := by
  obtain ⟨l,lb,i,ib,same⟩ := forest_ordinal_inverse36s height (height+1) index bound
  refine ⟨l,by omega,i,ib,same,?_⟩
  rw [same]
  cases l with
  | zero => simpa only [PModel.offset,Nat.zero_add] using native_tree_leaf_slot36s x H d tree height i ib
  | succ l => exact native_tree_node_slot36s x H d tree height l i (by omega) ib

theorem body_tree_count36s (x : AspisRR.Public) (H : Hash) (d : PModel.Input) (height : Nat) :
    (eval H (treeBodyCode3 x d height)).1.length = PModel.offset height (height+1) := by
  rw [treeCode_eval3]
  simp only [bodyEvents3,sreads_append,List.length_append]
  change (sreads x (PModel.closed x H d height (PModel.foldRow x H d height 0) height)).length+0 = _
  rw [Nat.add_zero]
  exact closed_reads_length10 x H d height _ height

theorem native_tree_count36s (x : AspisRR.Public) (H : Hash) (d : PModel.Input) (tree : TreeFlavour36s) (height : Nat) :
    (eval H (nativeTreeCode36s x d height tree)).1.length = PModel.offset height (height+1) := by
  cases tree
  · exact body_tree_count36s x H d height
  · simp only [nativeTreeCode36s,c2Code3,eval_bind,readdress3_eval,eval,List.append_nil,List.length_map]
    exact body_tree_count36s x (Semantic.c2Hash H) d height
  · simp only [nativeTreeCode36s,foldedTreeCode6,eval_bind,readdress3_eval,eval,List.append_nil,List.length_map]
    exact body_tree_count36s x (foldedHash6 H) d height

theorem native_tree_member36s (x : AspisRR.Public) (H : Hash) (d : PModel.Input) (tree : TreeFlavour36s)
    (height : Nat) (e : Bytes × State) (member : e ∈ (eval H (nativeTreeCode36s x d height tree)).1) :
    ∃ l, l ≤ height ∧ ∃ i, i < PModel.width height l ∧
      e = (nativeTreeAddress36s x H d tree l i,PModel.foldRow x (treeBackend36s H tree) d l i) := by
  obtain ⟨index,ib,seen⟩ := List.getElem_of_mem member
  obtain ⟨l,lb,i,bound,same,slot⟩ := native_tree_ordinal36s x H d tree height index
    (by simpa only [native_tree_count36s] using ib)
  rw [List.getElem?_eq_getElem ib] at slot
  exact ⟨l,lb,i,bound,seen.symm.trans (Option.some.inj slot)⟩

theorem native_tree_fold36s (x : AspisRR.Public) (H : Hash) (d : PModel.Input) (tree : TreeFlavour36s)
    (f : Forest35) (height : Nat) (tag : f.tag = treeTag36s tree)
    (payload : ∀ i, i < PModel.width height 0 → d.payload i = f.payload i)
    (salt : ∀ i, i < PModel.width height 0 → d.salt i = H (forestSaltAddress35 f i))
    (l : Nat) (lb : l ≤ height) (i : Nat) (ib : i < PModel.width height l) :
    PModel.foldRow x (treeBackend36s H tree) d l i = H (forestAddress35 H f l i) := by
  cases tree
  · exact c1_fold_forest35 x H d f height tag payload salt l lb i ib
  · exact c2_fold_forest35 x H d f height tag payload salt l lb i ib
  · exact folded_fold_forest35 x H d f height tag payload salt l lb i ib

theorem native_tree_address36s (x : AspisRR.Public) (H : Hash) (d : PModel.Input) (tree : TreeFlavour36s)
    (f : Forest35) (height : Nat) (tag : f.tag = treeTag36s tree)
    (payload : ∀ i, i < PModel.width height 0 → d.payload i = f.payload i)
    (salt : ∀ i, i < PModel.width height 0 → d.salt i = H (forestSaltAddress35 f i))
    (l : Nat) (lb : l ≤ height) (i : Nat) (ib : i < PModel.width height l) :
    nativeTreeAddress36s x H d tree l i = forestAddress35 H f l i := by
  cases l with
  | zero =>
    simp only [nativeTreeAddress36s,forestAddress35,AspisRR.Repaired.frameAddress,saltedLeafAddress,
      AspisR1.BinMerkle32Leaf.leafInput,payload i ib,salt i ib,tag]
  | succ l =>
    have bounds := child_bounds35 height l i (by omega) ib
    simp only [nativeTreeAddress36s,forestAddress35,AspisRR.Repaired.frameAddress]
    rw [native_tree_fold36s x H d tree f height tag payload salt l (by omega) (2*i) bounds.1,
      native_tree_fold36s x H d tree f height tag payload salt l (by omega) (2*i+1) bounds.2]

theorem native_forest_raw_keys36s (x : AspisRR.Public) (H : Hash) (D : Set Bytes)
    (d e : PModel.Input) (tree other : TreeFlavour36s) (f g : Forest35) (height : Nat)
    (tf : f.tag = treeTag36s tree) (tg : g.tag = treeTag36s other)
    (pf : ∀ i, i < PModel.width height 0 → d.payload i = f.payload i)
    (pg : ∀ i, i < PModel.width height 0 → e.payload i = g.payload i)
    (sf : ∀ i, i < PModel.width height 0 → d.salt i = H (forestSaltAddress35 f i))
    (sg : ∀ i, i < PModel.width height 0 → e.salt i = H (forestSaltAddress35 g i))
    (df : ForestDomain35 H D height f) (dg : ForestDomain35 H D height g)
    (injective : Set.InjOn H D) (wordBound : PModel.width height 0 ≤ 2^32)
    (l m i j : Nat) (lb : l ≤ height) (mb : m ≤ height)
    (ib : i < PModel.width height l) (jb : j < PModel.width height m)
    (equal : nativeTreeAddress36s x H d tree l i = nativeTreeAddress36s x H e other m j) :
    f.nonce = g.nonce ∧ f.tag = g.tag ∧ l = m ∧ i = j := by
  have inputs := (native_tree_address36s x H d tree f height tf pf sf l lb i ib).symm.trans
    (equal.trans (native_tree_address36s x H e other g height tg pg sg m mb j jb))
  exact forest_labels35 H D height f g df dg injective wordBound l m i j lb mb ib jb (congrArg H inputs)

theorem opening_marker36s (s : State) (row : Nat) (payload : Bytes) :
    (OpeningFrame5.absorb s row payload).address[33]? = some (AspisR1.RawTranscriptFrameBytes.label row) := by
  simp only [OpeningFrame5.address,List.append_assoc]
  rw [show 33 = 32+1 from rfl,after_state_index35]
  rfl

theorem semantic_opening_absorb_ne36s (s t : State) (r q : Nat) (tag : Fin 256) (p payload : Bytes)
    (rb : r < 27) (ql : 27 ≤ q) (qb : q < 40) :
    semanticAbsorbAddress s r tag p ≠ (OpeningFrame5.absorb t q payload).address := by
  intro equal
  have marks := congrArg (fun addr : Bytes => addr[33]?) equal
  rw [(semantic_marker35 s r tag p).2,opening_marker36s] at marks
  have rows := label_injective35 r q (by omega) qb (Option.some.inj marks)
  omega

theorem semantic_phase_rows36s (H : Hash) (D : Set Bytes) (injective : Set.InjOn H D)
    (s t : State) (r q : Nat) (tag tag' : Fin 256) (p payload : Bytes) (rb : r < 27) (qb : q < 27)
    (ha : semanticAbsorbAddress s r tag p ∈ D) (hb : semanticAbsorbAddress t q tag' payload ∈ D)
    (pa pb : Bool)
    (equal : phaseInput35 (H (semanticAbsorbAddress s r tag p)) pa =
      phaseInput35 (H (semanticAbsorbAddress t q tag' payload)) pb) : r = q ∧ pa = pb := by
  have phases := phase_key35 _ _ pa pb equal
  have inputs := injective ha hb phases.1
  exact ⟨semantic_row35 s t r q tag tag' p payload rb qb inputs,phases.2⟩

theorem opening_phase_rows36s (H : Hash) (D : Set Bytes) (injective : Set.InjOn H D)
    (s t : State) (r q : Nat) (p payload : Bytes) (rb : r < 40) (qb : q < 40)
    (ha : (OpeningFrame5.absorb s r p).address ∈ D) (hb : (OpeningFrame5.absorb t q payload).address ∈ D)
    (pa pb : Bool)
    (equal : phaseInput35 (H (OpeningFrame5.absorb s r p).address) pa =
      phaseInput35 (H (OpeningFrame5.absorb t q payload).address) pb) : r = q ∧ pa = pb := by
  have phases := phase_key35 _ _ pa pb equal
  have inputs := injective ha hb phases.1
  exact ⟨opening_row35 s t r q p payload rb qb inputs,phases.2⟩

theorem semantic_opening_phase_ne36s (H : Hash) (D : Set Bytes) (injective : Set.InjOn H D)
    (s t : State) (r q : Nat) (tag : Fin 256) (p payload : Bytes) (rb : r < 27) (ql : 27 ≤ q) (qb : q < 40)
    (ha : semanticAbsorbAddress s r tag p ∈ D) (hb : (OpeningFrame5.absorb t q payload).address ∈ D)
    (pa pb : Bool) : phaseInput35 (H (semanticAbsorbAddress s r tag p)) pa ≠
      phaseInput35 (H (OpeningFrame5.absorb t q payload).address) pb := by
  intro equal
  exact semantic_opening_absorb_ne36s s t r q tag p payload rb ql qb
    (injective ha hb (phase_key35 _ _ pa pb equal).1)

def chainReads36s {A : Type} (T : Nat → List A) : Nat → Nat → List A
  | _,0 => []
  | row,n+1 => T row ++ chainReads36s T (row+1) n

theorem chain_reads_count36s {A : Type} (T : Nat → List A) (width : Nat)
    (lengths : ∀ row, (T row).length = width) (row n : Nat) :
    (chainReads36s T row n).length = width*n := by
  induction n generalizing row with
  | zero => simp only [chainReads36s,List.length_nil,Nat.mul_zero]
  | succ n ih => simp only [chainReads36s,List.length_append,lengths,ih,Nat.mul_succ]; omega

theorem chain_reads_slot36s {A : Type} (T : Nat → List A) (width : Nat)
    (lengths : ∀ row, (T row).length = width) (row n i p : Nat) (ib : i < n) (pb : p < width) :
    (chainReads36s T row n)[width*i+p]? = (T (row+i))[p]? := by
  induction n generalizing row i with
  | zero => omega
  | succ n ih =>
    rw [chainReads36s]
    cases i with
    | zero =>
      simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero]
      exact List.getElem?_append_left (by rw [lengths]; exact pb)
    | succ i =>
      rw [List.getElem?_append_right (by rw [lengths]; simp only [Nat.mul_succ]; omega),lengths,
        show width*(i+1)+p-width = width*i+p by simp only [Nat.mul_succ]; omega]
      simpa only [Nat.add_assoc,Nat.add_comm 1 i] using ih (row+1) i (by omega)

def semanticReadChunk36s (x : AspisRR.Public) (H : Hash) (root : Bytes)
    (messages : Nat → Fin 256 × Bytes) (row : Nat) : List (Bytes × State) :=
  (eval H (stepCode3 x (railBefore35 H root (semanticRail35 messages) row)
    row (messages row).1 (messages row).2)).1

theorem semantic_chunk_count36s (x : AspisRR.Public) (H : Hash) (root : Bytes)
    (messages : Nat → Fin 256 × Bytes) (row : Nat) :
    (semanticReadChunk36s x H root messages row).length = 3 := by rw [semanticReadChunk36s,step_reads35]; rfl

theorem semantic_chain_reads36s (x : AspisRR.Public) (H : Hash) (root : Bytes)
    (messages : Nat → Fin 256 × Bytes) (row n : Nat) :
    (eval H (rowsCode3 x messages row n (railBefore35 H root (semanticRail35 messages) row))).1 =
      chainReads36s (semanticReadChunk36s x H root messages) row n := by
  induction n generalizing row with
  | zero => simp only [rowsCode3,eval,chainReads36s]
  | succ n ih =>
    simp only [rowsCode3,eval_bind,eval,List.append_nil,step_rail_state35,chainReads36s,semanticReadChunk36s,ih]

def semanticRowAddress36s (H : Hash) (root : Bytes) (messages : Nat → Fin 256 × Bytes)
    (row : Nat) (phase : Fin 3) : Bytes :=
  let absorb := semanticRail35 messages row (railBefore35 H root (semanticRail35 messages) row)
  if phase.val = 0 then absorb else phaseInput35 (H absorb) (decide (phase.val = 2))

theorem semantic_chunk_slot36s (x : AspisRR.Public) (H : Hash) (root : Bytes)
    (messages : Nat → Fin 256 × Bytes) (row : Nat) (phase : Fin 3) :
    (semanticReadChunk36s x H root messages row)[phase.val]? =
      some (semanticRowAddress36s H root messages row phase,H (semanticRowAddress36s H root messages row phase)) := by
  fin_cases phase <;> rfl

theorem semantic_chain_slot36s (x : AspisRR.Public) (H : Hash) (root : Bytes)
    (messages : Nat → Fin 256 × Bytes) (row n i : Nat) (ib : i < n) (phase : Fin 3) :
    (eval H (rowsCode3 x messages row n (railBefore35 H root (semanticRail35 messages) row))).1[3*i+phase.val]? =
      some (semanticRowAddress36s H root messages (row+i) phase,H (semanticRowAddress36s H root messages (row+i) phase)) := by
  rw [semantic_chain_reads36s,chain_reads_slot36s _ 3 (semantic_chunk_count36s x H root messages) row n i phase.val ib phase.isLt,
    semantic_chunk_slot36s]

theorem pairs_answers_slot36s (H : Hash) (cap : Nat) (seed : State) (i : Nat) (ib : i < cap) :
    (pairsAnswers5 H cap seed)[i]? = some ⟨advanceOrbit35 H seed i,
      H (challengeInput (advanceOrbit35 H seed i)),advanceOrbit35 H seed (i+1)⟩ := by
  induction cap generalizing seed i with
  | zero => omega
  | succ cap ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [pairsAnswers5,List.getElem?_cons_succ]
      have previous := ih (H (advanceInput seed)) i (by omega)
      rw [show (OpeningFrame5.advance seed).address = advanceInput seed from rfl]
      simpa only [orbit_shift35,Nat.add_assoc] using previous

theorem pairs_read_slots36s (H : Hash) (cap : Nat) (seed : State) (i : Nat) (ib : i < cap) (advance : Bool) :
    (eval H (pairsCode5 cap seed)).1[2*i+(if advance then 1 else 0)]? =
      some (phaseInput35 (advanceOrbit35 H seed i) advance,H (phaseInput35 (advanceOrbit35 H seed i) advance)) := by
  rw [pairsCode5_eval]
  change (pairRows36s (fun p : Pair5 => ((OpeningFrame5.squeeze p.before).address,p.squeezed))
    (fun p : Pair5 => ((OpeningFrame5.advance p.before).address,p.advanced)) (pairsAnswers5 H cap seed))[2*i+(if advance then 1 else 0)]? = _
  have bound : i < (pairsAnswers5 H cap seed).length := by rw [pairsAnswers5_length]; exact ib
  have selected := pairs_answers_slot36s H cap seed i ib
  rw [List.getElem?_eq_getElem bound] at selected
  cases advance
  · rw [if_neg (by decide : ¬ false = true),Nat.add_zero,pair_rows_even36s _ _ _ i bound,Option.some.inj selected]
    rfl
  · rw [if_pos rfl,pair_rows_odd36s _ _ _ i bound,Option.some.inj selected]
    rfl

def openingReadChunk36s (H : Hash) (root : Bytes) (messages : Nat → Bytes) (row : Nat) : List (Bytes × State) :=
  (eval H (blockCode5 (railBefore35 H root (openingRail35 messages) row) (27+row) (messages row))).1

theorem opening_chunk_count36s (H : Hash) (root : Bytes) (messages : Nat → Bytes) (row : Nat) :
    (openingReadChunk36s H root messages row).length = 3 := by rw [openingReadChunk36s,blockCode5_eval]; rfl

theorem opening_block_state36s (H : Hash) (root : Bytes) (messages : Nat → Bytes) (row : Nat) :
    (eval H (blockCode5 (railBefore35 H root (openingRail35 messages) row) (27+row) (messages row))).2.advanced =
      railBefore35 H root (openingRail35 messages) (row+1) := by rfl

theorem opening_chain_reads36s (H : Hash) (root : Bytes) (messages : Nat → Bytes) (row n : Nat) :
    (eval H (openingRowsCode35 messages row n (railBefore35 H root (openingRail35 messages) row))).1 =
      chainReads36s (openingReadChunk36s H root messages) row n := by
  induction n generalizing row with
  | zero => rfl
  | succ n ih =>
    simp only [openingRowsCode35,eval_bind,opening_block_state36s,chainReads36s,openingReadChunk36s,ih]

def openingRowAddress36s (H : Hash) (root : Bytes) (messages : Nat → Bytes) (row : Nat) (phase : Fin 3) : Bytes :=
  let absorb := openingRail35 messages row (railBefore35 H root (openingRail35 messages) row)
  if phase.val = 0 then absorb else phaseInput35 (H absorb) (decide (phase.val = 2))

theorem opening_chunk_slot36s (H : Hash) (root : Bytes) (messages : Nat → Bytes) (row : Nat) (phase : Fin 3) :
    (openingReadChunk36s H root messages row)[phase.val]? =
      some (openingRowAddress36s H root messages row phase,H (openingRowAddress36s H root messages row phase)) := by
  fin_cases phase <;> rfl

theorem opening_chain_slot36s (H : Hash) (root : Bytes) (messages : Nat → Bytes)
    (row n i : Nat) (ib : i < n) (phase : Fin 3) :
    (eval H (openingRowsCode35 messages row n (railBefore35 H root (openingRail35 messages) row))).1[3*i+phase.val]? =
      some (openingRowAddress36s H root messages (row+i) phase,H (openingRowAddress36s H root messages (row+i) phase)) := by
  rw [opening_chain_reads36s,chain_reads_slot36s _ 3 (opening_chunk_count36s H root messages) row n i phase.val ib phase.isLt,
    opening_chunk_slot36s]

theorem flatmap_fixed_count36s {A B : Type} (f : A → List B) (width : Nat)
    (lengths : ∀ a, (f a).length = width) (xs : List A) :
    (xs.flatMap f).length = width*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.length_append,lengths,ih,List.length_cons,Nat.mul_succ]; omega

theorem flatmap_fixed_slot36s {A B : Type} (f : A → List B) (width : Nat)
    (lengths : ∀ a, (f a).length = width) (xs : List A) (i p : Nat) (ib : i < xs.length) (pb : p < width) :
    (xs.flatMap f)[width*i+p]? = (f (xs[i]'ib))[p]? := by
  induction xs generalizing i with
  | nil => simp at ib
  | cons x xs ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [Nat.mul_zero,Nat.zero_add,List.getElem_cons_zero]
      exact List.getElem?_append_left (by rw [lengths]; exact pb)
    | succ i =>
      rw [List.getElem?_append_right (by rw [lengths]; simp only [Nat.mul_succ]; omega),lengths,
        show width*(i+1)+p-width = width*i+p by simp only [Nat.mul_succ]; omega]
      simpa only [List.getElem_cons_succ] using ih i (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using ib)

def rowSlotRead36s (x : AspisRR.Public) (z : Row4) (phase : Fin 3) : Bytes × State :=
  if phase.val = 0 then (semanticAbsorbAddress z.before z.row z.tag z.payload,z.absorbed) else
  if phase.val = 1 then (challengeInput z.absorbed,z.squeezed) else (advanceInput z.absorbed,z.advanced)

theorem row_slot_read36s (x : AspisRR.Public) (z : Row4) (phase : Fin 3) :
    (z.reads x)[phase.val]? = some (rowSlotRead36s x z phase) := by fin_cases phase <;> rfl

theorem row_chain_slots36s (x : AspisRR.Public) (H : Hash) (row : Nat) (state : State) (rows : List Row4)
    (chain : RowChain35 x H row state rows) (i : Nat) (ib : i < rows.length) (phase : Fin 3) :
    ∃ z, rows[i]? = some z ∧ z.row = row+i ∧
      (rows.flatMap (fun z => z.reads x))[3*i+phase.val]? = some (rowSlotRead36s x z phase) := by
  let z := rows[i]'ib
  have hit : rows[i]? = some z := List.getElem?_eq_getElem ib
  refine ⟨z,hit,row_chain_row35 x H row state rows chain i z hit,?_⟩
  rw [flatmap_fixed_slot36s _ 3 (fun z => by rfl) rows i phase.val ib phase.isLt,row_slot_read36s]

theorem tree_body_prefix36s (x : AspisRR.Public) (H : Hash) (d : PModel.Input) (height : Nat) :
    (eval H (treeCode x d height)).1 = (eval H (treeBodyCode3 x d height)).1 ++
      [(AspisRR.Repaired.frameAddress x (.start (PModel.foldRow x H d height 0)),
        H (AspisRR.Repaired.frameAddress x (.start (PModel.foldRow x H d height 0))))] := by
  exact tree_body_prefix35 x H d height

theorem c1_full_count36s (x : AspisRR.Public) (H : Hash) (d : PModel.Input) (height : Nat) :
    (eval H (treeCode x d height)).1.length = PModel.offset height (height+1)+1 := by
  rw [tree_body_prefix36s,List.length_append,body_tree_count36s]
  rfl

def stateAfterTwo36s (x : AspisRR.Public) (H : Hash) (state : State) : State :=
  (eval H (rowsCode3 x (fun _ => (0,[])) 0 2 state)).2.state

theorem semantic_trace_cases36s (x : AspisRR.Public) (H : Hash) (attempt : Nat) (coins : Coins)
    (store : Store) (r : Ready) (state : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).1 =
      (eval H (rowsCode3 x (fun _ => (0,[])) 0 2 state)).1 ∨
    ∃ hs, (∃ sem, (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).2.outcome = .success sem) ∧
      (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).1 =
        (eval H (rowsCode3 x (fun _ => (0,[])) 0 2 state)).1 ++
        (eval H (c2Code3 x (Semantic.c2Input attempt r hs (fun _ => enc (restrictReady r))) 18)).1 ++
        (eval H (rowsCode3 x (Semantic.payloads
          (eval H (c2Code3 x (Semantic.c2Input attempt r hs (fun _ => enc (restrictReady r))) 18)).2.1
          (mask (restrictReady r) hs)) 2 13 (stateAfterTwo36s x H state))).1 := by
  simp only [semanticCode,eval_bind,stepCode3_eval]
  split
  · left
    rw [rows_two_trace35]
    simp only [eval,stepCode3_eval,List.append_nil]
  · split
    · left
      rw [rows_two_trace35]
      simp only [eval,stepCode3_eval,List.append_nil]
    · split
      · left
        rw [rows_two_trace35]
        simp only [eval,stepCode3_eval,List.append_nil]
      · split
        · left
          rw [rows_two_trace35]
          simp only [eval,stepCode3_eval,List.append_nil]
        · rename_i hs hpad hlen hsum
          right
          refine ⟨hs,?_,?_⟩
          · simp only [eval_bind,eval]
            exact ⟨_,rfl⟩
          · rw [rows_two_trace35]
            simp only [stateAfterTwo36s,rows_two_state35,eval_bind,eval,stepCode3_eval,List.append_nil,List.append_assoc]

theorem height18_count36s : PModel.offset 18 19+1 = 2*2^18 := by
  simpa only [show 19 = 18+1 from rfl,Nat.pow_succ,Nat.mul_comm] using Semantic.offset_full 18

theorem prefix_c1_site36s (i : Nat) (bound : i < PModel.offset 18 19) :
    site33 .prefixTranscript i = treeSite33 0 i := by
  have count := height18_count36s
  simp only [site33]
  unfold prefixSite33
  have positive : 0 < (2^18 : Nat) := by positivity
  generalize hN : (2^18 : Nat) = n at *
  rw [if_pos (by omega)]

theorem prefix_start_site36s : site33 .prefixTranscript (PModel.offset 18 19) = .semanticStart := by
  have count := height18_count36s
  simp only [site33]
  unfold prefixSite33
  have positive : 0 < (2^18 : Nat) := by positivity
  generalize hN : (2^18 : Nat) = n at *
  rw [if_neg (by omega),if_pos (by omega)]

theorem prefix_first_site36s (row : Nat) (bound : row < 2) (phase : Fin 3) :
    site33 .prefixTranscript (2*2^18+3*row+phase.val) = .semantic row phase.val := by
  simp only [site33]
  unfold prefixSite33
  have positive : 0 < (2^18 : Nat) := by positivity
  generalize hN : (2^18 : Nat) = n at *
  rw [if_neg (by omega),if_neg (by omega),if_pos (by omega)]
  congr 1 <;> omega

theorem prefix_c2_site36s (i : Nat) (bound : i < PModel.offset 18 19) :
    site33 .prefixTranscript (2*2^18+6+i) = treeSite33 1 i := by
  have count := height18_count36s
  simp only [site33]
  unfold prefixSite33
  have positive : 0 < (2^18 : Nat) := by positivity
  generalize hN : (2^18 : Nat) = n at *
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
  congr 1
  omega

theorem prefix_later_site36s (row : Nat) (bound : row < 13) (phase : Fin 3) :
    site33 .prefixTranscript (4*2^18+5+3*row+phase.val) = .semantic (2+row) phase.val := by
  simp only [site33]
  unfold prefixSite33
  have positive : 0 < (2^18 : Nat) := by positivity
  generalize hN : (2^18 : Nat) = n at *
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  congr 1 <;> omega

theorem arithmetic_site36s (row : Nat) (phase : Fin 3) :
    site33 .arithmetic (3*row+phase.val) = .semantic (15+row) phase.val := by
  simp only [site33]
  congr 1 <;> omega

theorem salts_site36s (tree i : Nat) (advance : Bool) :
    saltSite33 tree (2*i+(if advance then 1 else 0)) = if advance then .salt tree i else .poolBinding := by
  cases advance
  · simp only [Bool.false_eq_true,ite_false,Nat.add_zero,saltSite33,show 2*i % 2 = 0 by omega,ite_true]
  · simp only [ite_true,saltSite33,show ¬ (2*i+1)%2 = 0 by omega,ite_false,show (2*i+1)/2 = i by omega]

theorem opening_start_site36s : site33 .opening 0 = .openingStart := by simp only [site33,openingSite33,ite_true]

theorem opening_first_site36s (row : Nat) (bound : row < 3) (phase : Fin 3) :
    site33 .opening (1+3*row+phase.val) = .opening (27+row) phase.val := by
  simp only [site33]
  unfold openingSite33
  have positive : 0 < (2^18 : Nat) := by positivity
  generalize hN : (2^18 : Nat) = n at *
  rw [if_neg (by omega),if_pos (by omega)]
  congr 1 <;> omega

theorem opening_salts_site36s (i : Nat) (bound : i < 2*2^18) :
    site33 .opening (10+i) = saltSite33 2 i := by
  simp only [site33]
  unfold openingSite33
  have positive : 0 < (2^18 : Nat) := by positivity
  generalize hN : (2^18 : Nat) = n at *
  rw [if_neg (by omega),if_neg (by omega),if_pos (by omega)]
  congr 1
  omega

theorem opening_tree_site36s (i : Nat) (bound : i < PModel.offset 18 19) :
    site33 .opening (10+2*2^18+i) = treeSite33 2 i := by
  have count := height18_count36s
  simp only [site33]
  unfold openingSite33
  have positive : 0 < (2^18 : Nat) := by positivity
  generalize hN : (2^18 : Nat) = n at *
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
  congr 1
  omega

theorem opening_thirty_site36s (phase : Fin 3) :
    site33 .opening (9+4*2^18+phase.val) = .opening 30 phase.val := by
  simp only [site33]
  unfold openingSite33
  have positive : 0 < (2^18 : Nat) := by positivity
  generalize hN : (2^18 : Nat) = n at *
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
  congr 1
  omega

theorem opening_query_site36s : site33 .opening (12+4*2^18) = .queryAbsorb := by
  simp only [site33]
  unfold openingSite33
  have positive : 0 < (2^18 : Nat) := by positivity
  generalize hN : (2^18 : Nat) = n at *
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos rfl]

theorem opening_pair_site36s (i : Nat) (bound : i < 8) (advance : Bool) :
    site33 .opening (13+4*2^18+2*i+(if advance then 1 else 0)) = .queryPair i (if advance then 1 else 0) := by
  have small : (if advance then 1 else 0) < (2 : Nat) := by split <;> omega
  simp only [site33]
  unfold openingSite33
  have positive : 0 < (2^18 : Nat) := by positivity
  generalize hN : (2^18 : Nat) = n at *
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
  congr 1 <;> omega

theorem opening_rho_site36s (phase : Fin 3) :
    site33 .opening (29+4*2^18+phase.val) = .opening 32 phase.val := by
  simp only [site33]
  unfold openingSite33
  have positive : 0 < (2^18 : Nat) := by positivity
  generalize hN : (2^18 : Nat) = n at *
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  congr 1
  omega

theorem query_root_slot36s (H : Hash) (state : State) (payload : Bytes) :
    (eval H (queryCode5 state payload)).1[0]? =
      some ((OpeningFrame5.absorb state 31 payload).address,H (OpeningFrame5.absorb state 31 payload).address) := rfl

theorem query_pair_slot36s (H : Hash) (state : State) (payload : Bytes) (i : Nat) (bound : i < 8) (advance : Bool) :
    (eval H (queryCode5 state payload)).1[1+2*i+(if advance then 1 else 0)]? =
      some (phaseInput35 (advanceOrbit35 H (H (OpeningFrame5.absorb state 31 payload).address) i) advance,
        H (phaseInput35 (advanceOrbit35 H (H (OpeningFrame5.absorb state 31 payload).address) i) advance)) := by
  rw [show 1+2*i+(if advance then 1 else 0) = (2*i+(if advance then 1 else 0))+1 by omega]
  simp only [queryCode5_eval,queryAnswers5,QueryReceipt5.reads,List.getElem?_cons_succ]
  simpa only [pairsCode5_eval] using pairs_read_slots36s H 8 (H (OpeningFrame5.absorb state 31 payload).address) i bound advance

def callSite36s (r : Occurrence33) : Nat × Site33 := (r.1,site33 r.2.1 r.2.2)

/-- The source repeats pool-binding inputs, and it re-asks a precommit when
an already-reserved nonce is supplied on a retry. Those deterministic binding
rereads use the same cached answer. All other sites retain attempt and site. -/
def IntendedSite36s {C D : Type} (s : CallInputs21 C D) (a b : Nat × Site33) : Prop :=
  a = b ∨ (a.2 = .statement ∧ b.2 = .statement) ∨
    (a.2 = .precommit ∧ b.2 = .precommit ∧ (s.data a.1).coins.1 = (s.data b.1).coins.1)

def Intended36s {C D : Type} (s : CallInputs21 C D) (a b : Occurrence33) : Prop :=
  IntendedSite36s s (callSite36s a) (callSite36s b)

theorem entropy_nonce36s (nonce : State) (t : PrivateTape) (available : Fin 16 → Bool)
    (indices : List (Fin 16)) (sec : Secrets) (ok : entropy nonce t available indices = .ok sec) : sec.nonce = nonce := by
  induction indices with
  | nil => simp only [entropy] at ok; cases ok
  | cons i rest ih =>
    simp only [entropy] at ok
    split at ok
    · contradiction
    · split at ok
      · exact congrArg Secrets.nonce (Except.ok.inj ok).symm
      · exact ih ok

theorem get_secrets_nonce36s (coins : Coins) (available : Fin 16 → Bool) (sec : Secrets)
    (ok : getSecrets coins available = .ok sec) : sec.nonce = coins.1 := by
  unfold getSecrets at ok
  split at ok
  · exact entropy_nonce36s coins.1 coins.2 available _ sec ok
  · contradiction

structure SourceEntry36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) where
  attempt : Nat
  target : Store
  reached : Reached35 H s 8 0 store attempt target
  entry : MaterialEntry35 H (attemptData7 (backbone21 s).data attempt target) s.publicInput

def sourceEntryData36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) (e : SourceEntry36s H s store) : AttemptData :=
  attemptData7 (backbone21 s).data e.attempt e.target

structure SourceDEntry36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) where
  source : SourceEntry36s H s store
  maskWords : List Nat
  maskOk : (Prelude.stream H false (H (entryMask35 H (sourceEntryData36s H s store source)
    s.publicInput source.entry)) 21375 initial).value = some maskWords

def treeNumber36s : TreeFlavour36s → Nat | .c1 => 0 | .c2 => 1 | .folded => 2

theorem tree_tag_injective36s : Function.Injective treeTag36s := by
  intro a b same
  cases a <;> cases b <;> first | rfl | cases (congrArg Fin.val same)

inductive PreludePoint36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) where
  | statement (attempt : Nat)
  | precommit (attempt : Nat) (target : Store) (reached : Reached35 H s 8 0 store attempt target)
      (sec : Secrets) (secrets : getSecrets (s.data attempt).coins (s.data attempt).available = .ok sec)
  | maskSeed (e : SourceEntry36s H s store)
  | maskBlock (e : SourceEntry36s H s store) (index : Nat) (bound : index < 2^64)
  | sourceSeed (e : SourceEntry36s H s store)
  | poolBinding (e : SourceEntry36s H s store)
  | dSeed (e : SourceDEntry36s H s store)
  | dBlock (e : SourceDEntry36s H s store) (index : Nat) (bound : index < 2^64)
  | salt (e : SourceEntry36s H s store) (tree : TreeFlavour36s) (index : Nat) (bound : index < 2^32)

def preludePointSite36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} :
    PreludePoint36s H s store → Nat × Site33
  | .statement k => (k,.statement)
  | .precommit k _ _ _ _ => (k,.precommit)
  | .maskSeed e => (e.attempt,.maskSeed)
  | .maskBlock e i _ => (e.attempt,.maskBlock i)
  | .sourceSeed e => (e.attempt,.sourceSeed)
  | .poolBinding e => (e.attempt,.poolBinding)
  | .dSeed e => (e.source.attempt,.dSeed)
  | .dBlock e i _ => (e.source.attempt,.dBlock i)
  | .salt e tree i _ => (e.attempt,.salt (treeNumber36s tree) i)

def preludePointFrame36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} : PreludePoint36s H s store → ExtraFrame
  | .statement _ => .statement s.publicInput.pubBytes
  | .precommit _ _ _ sec _ => .precommit s.publicInput.pubBytes s.variant (H s.publicInput.pubBytes) sec.nonce
  | .maskSeed e => maskFrame (entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry) e.entry.sec.root
  | .maskBlock e i _ => .expand false (H (entryMask35 H (sourceEntryData36s H s store e) s.publicInput e.entry)) i
  | .sourceSeed e => sourceFrame (entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry) e.entry.sec.root
  | .poolBinding e => bindingFrame (entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry)
  | .dSeed e => .dSeed (H (entryBinding35 H (sourceEntryData36s H s store e.source) s.publicInput e.source.entry))
      (H (entrySource35 H (sourceEntryData36s H s store e.source) s.publicInput e.source.entry))
  | .dBlock e i _ => .expand true (H (entryDSeed35 H (sourceEntryData36s H s store e.source) s.publicInput e.source.entry)) i
  | .salt e tree i _ => .salt (H (entryBinding35 H (sourceEntryData36s H s store e) s.publicInput e.entry))
      e.entry.sec.nonce (treeTag36s tree) i e.entry.sec.saltSeed

theorem prelude_point_operands36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) (p : PreludePoint36s H s store) :
    PublicOperands35 s.publicInput (preludePointFrame36s p) := by cases p <;> first | rfl | trivial

theorem source_entry_key36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (a b : SourceEntry36s H s store) (equal : a.entry.sec.nonce = b.entry.sec.nonce) : a.attempt = b.attempt := by
  rcases lt_trichotomy a.attempt b.attempt with before | same | after
  · exact (entry_nonce_distinct35 H s store a.attempt b.attempt a.target b.target before b.reached a.entry b.entry equal).elim
  · exact same
  · exact (entry_nonce_distinct35 H s store b.attempt a.attempt b.target a.target after a.reached b.entry a.entry equal.symm).elim

def preludePointKind36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} : PreludePoint36s H s store → Kind35
  | .statement _ => .statement | .precommit _ _ _ _ _ => .precommit
  | .maskSeed _ => .maskSeed | .maskBlock _ _ _ => .maskStream
  | .sourceSeed _ => .sourceSeed | .poolBinding _ => .binding
  | .dSeed _ => .dSeed | .dBlock _ _ _ => .dStream | .salt _ _ _ _ => .salt

theorem prelude_point_kind36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) (p : PreludePoint36s H s store) :
    extraKind35 (preludePointFrame36s p) = preludePointKind36s p := by cases p <;> rfl

theorem prelude_point_shape36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (guard : sourcePublicCheck s.publicInput = true) (p : PreludePoint36s H s store) :
    Shape35 s.publicInput.pubBytes.length (preludePointKind36s p) (preludePointFrame36s p).address := by
  rw [← prelude_point_kind36s H s store p]
  exact extra_shape35 s.publicInput guard _ (prelude_point_operands36s H s store p)

theorem source_entry_mask_key36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (a b : SourceEntry36s (sourceHash35 s store cut u sigma) s store)
    (equal : sourceHash35 s store cut u sigma (entryMask35 (sourceHash35 s store cut u sigma)
      (sourceEntryData36s _ s store a) s.publicInput a.entry) =
      sourceHash35 s store cut u sigma (entryMask35 (sourceHash35 s store cut u sigma)
      (sourceEntryData36s _ s store b) s.publicInput b.entry)) : a.attempt = b.attempt := by
  exact source_mask_seed_keys35 s store cut u sigma guard precheck safe a.attempt b.attempt a.target b.target
    a.reached b.reached a.entry b.entry equal

theorem source_d_entry_key36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (a b : SourceDEntry36s (sourceHash35 s store cut u sigma) s store)
    (equal : sourceHash35 s store cut u sigma (entryDSeed35 (sourceHash35 s store cut u sigma)
      (sourceEntryData36s _ s store a.source) s.publicInput a.source.entry) =
      sourceHash35 s store cut u sigma (entryDSeed35 (sourceHash35 s store cut u sigma)
      (sourceEntryData36s _ s store b.source) s.publicInput b.source.entry)) : a.source.attempt = b.source.attempt := by
  exact source_d_seed_keys35 s store cut u sigma guard precheck safe a.source.attempt b.source.attempt
    a.source.target b.source.target a.source.reached b.source.reached a.source.entry b.source.entry
    a.maskWords b.maskWords a.maskOk b.maskOk equal

theorem prelude_point_keys36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (p q : PreludePoint36s (sourceHash35 s store cut u sigma) s store)
    (equal : (preludePointFrame36s p).address = (preludePointFrame36s q).address) :
    IntendedSite36s s (preludePointSite36s p) (preludePointSite36s q) := by
  let H := sourceHash35 s store cut u sigma
  have sameKind : preludePointKind36s p = preludePointKind36s q := by
    by_contra different
    exact different_kinds35 _ (public_guard35 s.publicInput guard).1 _ _ _ _
      (prelude_point_shape36s H s store guard p) (prelude_point_shape36s H s store guard q) different equal
  cases p <;> cases q <;> simp only [preludePointKind36s,reduceCtorEq] at sameKind
  case statement.statement a b => exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  case precommit.precommit a sa ra secA ha b sb rb secB hb =>
    have nonces := ((precommit_inputs35 s.publicInput.pubBytes s.variant s.variant
      (H s.publicInput.pubBytes) secA.nonce (H s.publicInput.pubBytes) secB.nonce).mp equal).2.2
    have leftNonce := get_secrets_nonce36s (s.data a).coins (s.data a).available secA ha
    have rightNonce := get_secrets_nonce36s (s.data b).coins (s.data b).available secB hb
    exact Or.inr (Or.inr ⟨rfl,rfl,leftNonce.symm.trans (nonces.trans rightNonce)⟩)
  case maskSeed.maskSeed a b =>
    have attempts := source_entry_key36s H s store a b (mask_nonce35 _ _ _ _ _ _ _ _ equal)
    exact Or.inl (Prod.ext attempts rfl)
  case maskBlock.maskBlock a i ib b j jb =>
    have operands := expand_inputs35 false _ _ i j ib jb equal
    have attempts := source_entry_mask_key36s s store cut u sigma guard precheck safe a b operands.1
    exact Or.inl (Prod.ext attempts (congrArg Site33.maskBlock operands.2))
  case sourceSeed.sourceSeed a b =>
    have attempts := source_entry_key36s H s store a b (source_nonce35 _ _ _ _ _ _ _ _ equal)
    exact Or.inl (Prod.ext attempts rfl)
  case poolBinding.poolBinding a b =>
    have attempts := source_entry_key36s H s store a b (binding_nonce35 _ _ _ _ _ _ equal)
    exact Or.inl (Prod.ext attempts rfl)
  case dSeed.dSeed a b =>
    have attempts := source_d_entry_key36s s store cut u sigma guard precheck safe a b (congrArg H equal)
    exact Or.inl (Prod.ext attempts rfl)
  case dBlock.dBlock a i ib b j jb =>
    have operands := expand_inputs35 true _ _ i j ib jb equal
    have attempts := source_d_entry_key36s s store cut u sigma guard precheck safe a b operands.1
    exact Or.inl (Prod.ext attempts (congrArg Site33.dBlock operands.2))
  case salt.salt a tree i ib b other j jb =>
    have operands := salt_inputs35 _ _ _ _ _ _ (treeTag36s tree) (treeTag36s other) i j ib jb equal
    have attempts := source_entry_key36s H s store a b operands.2.1
    have trees := tree_tag_injective36s operands.2.2.1
    have indices := operands.2.2.2.1
    exact Or.inl (Prod.ext attempts (congrArg₂ Site33.salt (congrArg treeNumber36s trees) indices))

theorem gate_bound36s {A : Type} (available : Bool) (xs : List A) (i : Nat)
    (bound : i < (if available then xs else []).length) : available = true := by
  cases available
  · simp only [Bool.false_eq_true,ite_false,List.length_nil] at bound
    omega
  · rfl

theorem option_enabled36s {A : Type} (o : Option A) (enabled : o.isSome = true) : ∃ a, o = some a := by
  cases o
  · contradiction
  · exact ⟨_,rfl⟩

theorem labelled_prelude_record_native36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store) :
    (eval (nativeLabelHash36s H) (record33 (labelledPrelude36s s k store))).2 =
      eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput) := by
  simp only [eval_record33_36s]
  have native := (erase_eval36s H (labelledPrelude36s s k store)).symm
  simpa only [labelledPrelude36s,erase_prelude33,preludeProgram14m] using native

theorem labelled_after_native_program36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store) :
    labelledAfter36s H s k store =
      let b := backbone21 s
      let d := attemptData7 b.data k store
      afterPrelude33 k d s.publicInput s.history s.helper (paddingAt14m H b (padding21 s) d)
        b.encodeC2 b.maskSum b.arith4 b.arith5 (eval H (preludeProgram14m d s.publicInput)) := by
  unfold labelledAfter36s
  rw [labelled_prelude_record_native36s]
  rfl

theorem honest_prefix_factor36s (H : Hash) (d : AttemptData) (x : AspisRR.Public) (h : AspisRR.History)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    eval H (honestCode3 (fun _ : Unit => d) () x h helper padding enc mask) =
      let r := eval H (preludeProgram14m d x)
      let after := afterPrefixResult36s H d x h helper padding enc mask r
      (r.1 ++ after.1,after.2) := by
  have factor : honestCode3 (fun _ : Unit => d) () x h helper padding enc mask =
      bind (record (preludeProgram14m d x)) (afterPrelude314m d x h helper padding enc mask) := rfl
  rw [factor,eval_bind,record_eval]
  rfl

theorem source_prefix_factor36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store) :
    sourcePrefix335 H s k store =
      let b := backbone21 s
      let d := attemptData7 b.data k store
      let r := eval H (preludeProgram14m d s.publicInput)
      let after := afterPrefixResult36s H d s.publicInput s.history s.helper (paddingAt14m H b (padding21 s) d)
        b.encodeC2 b.maskSum r
      (r.1 ++ after.1,after.2) := by
  exact honest_prefix_factor36s H _ _ _ _ _ _ _

theorem salts_point36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (e : SourceEntry36s H s store) (tree : TreeFlavour36s) (i : Nat)
    (bound : i < (eval H (saltsCode (entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry)
      e.entry.sec.saltSeed (treeTag36s tree) (List.range (2^18)))).1.length) :
    ∃ p : PreludePoint36s H s store,
      preludePointSite36s p = (e.attempt,saltSite33 (treeNumber36s tree) i) ∧
      (preludePointFrame36s p).address =
        ((eval H (saltsCode (entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry)
          e.entry.sec.saltSeed (treeTag36s tree) (List.range (2^18)))).1[i]'bound).1 := by
  have ib : i < 2*2^18 := by simpa only [salts_native_length36s] using bound
  have slot := salts_native_slot36s H (entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry)
    e.entry.sec.saltSeed (treeTag36s tree) i ib
  rw [List.getElem?_eq_getElem bound] at slot
  by_cases even : i % 2 = 0
  · rw [if_pos even] at slot
    refine ⟨.poolBinding e,?_,?_⟩
    · simp only [preludePointSite36s,saltSite33,if_pos even]
    · exact (congrArg Prod.fst (Option.some.inj slot)).symm
  · rw [if_neg even] at slot
    refine ⟨.salt e tree (i/2) (by omega),?_,?_⟩
    · simp only [preludePointSite36s,saltSite33,if_neg even]
    · exact (congrArg Prod.fst (Option.some.inj slot)).symm

theorem material_mask_seed_point36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (e : SourceEntry36s H s store) (i : Nat)
    (bound : i < (materialBlockReads36s H (entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry)
      e.entry.sec .maskSeed).length) :
    ∃ p : PreludePoint36s H s store, preludePointSite36s p = (e.attempt,site33 .maskSeed i) ∧
      (preludePointFrame36s p).address =
        ((materialBlockReads36s H (entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry)
          e.entry.sec .maskSeed)[i]'bound).1 := by
  have zero : i = 0 := by change i < 1 at bound; omega
  subst i
  exact ⟨.maskSeed e,rfl,rfl⟩

theorem slot_address36s (rs : List (Bytes × State)) (i : Nat) (bound : i < rs.length)
    (addr : Bytes) (value : State) (slot : rs[i]? = some (addr,value)) : addr = (rs[i]'bound).1 := by
  rw [List.getElem?_eq_getElem bound] at slot
  exact (congrArg Prod.fst (Option.some.inj slot)).symm

theorem material_mask_list_at36s (H : Hash) (c : Context) (sec : Secrets) (maskCount sourceCount : Nat) :
    materialBlockReadsAt36s H c sec maskCount sourceCount .maskStream =
      (eval H (streamCode false (answer H (maskFrame c sec.root)) maskCount initial)).1 := rfl

theorem material_mask_list36s (H : Hash) (c : Context) (sec : Secrets) :
    materialBlockReads36s H c sec .maskStream =
      (eval H (streamCode false (answer H (maskFrame c sec.root)) 21375 initial)).1 :=
  material_mask_list_at36s H c sec 21375 4096

theorem material_mask_stream_point36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (e : SourceEntry36s H s store) (i : Nat)
    (bound : i < (materialBlockReads36s H (entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry)
      e.entry.sec .maskStream).length) :
    ∃ p : PreludePoint36s H s store, preludePointSite36s p = (e.attempt,site33 .maskStream i) ∧
      (preludePointFrame36s p).address =
        ((materialBlockReads36s H (entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry)
          e.entry.sec .maskStream)[i]'bound).1 := by
  let seed := H (entryMask35 H (sourceEntryData36s H s store e) s.publicInput e.entry)
  have ib : i < (eval H (streamCode false seed 21375 initial)).1.length := by
    simpa only [material_mask_list36s,seed,entryMask35,entryContext35,answer] using bound
  have capacity := native_stream_capacity35 H false seed 21375 (by omega)
  have nativeSlot := native_stream_slot35 H false seed 21375 (by omega) i ib
  have slot : (materialBlockReads36s H (entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry)
      e.entry.sec .maskStream)[i]? = some ((ExtraFrame.expand false seed i).address,answer H (ExtraFrame.expand false seed i)) := by
    rw [material_mask_list36s]
    simpa only [seed,entryMask35,entryContext35,answer] using nativeSlot
  refine ⟨.maskBlock e i (by omega),rfl,?_⟩
  change (ExtraFrame.expand false seed i).address = _
  exact slot_address36s _ i bound _ _ slot

theorem material_shape_mask_gate36s (ms mb sb ds db c1 c2 : List (Bytes × State))
    (maskOk sourceOk : Bool) (b : Block33) (notSeed : b ≠ .maskSeed) (notStream : b ≠ .maskStream)
    (i : Nat) (bound : i < (materialBlockShape36s ms mb sb ds db c1 c2 maskOk sourceOk b).length) : maskOk = true := by
  cases maskOk <;> cases sourceOk <;> cases b <;> simp_all [materialBlockShape36s]

theorem material_mask_gate_at36s (H : Hash) (c : Context) (sec : Secrets) (maskCount sourceCount : Nat)
    (b : Block33) (notSeed : b ≠ .maskSeed) (notStream : b ≠ .maskStream)
    (i : Nat) (bound : i < (materialBlockReadsAt36s H c sec maskCount sourceCount b).length) :
    (eval H (streamCode false (answer H (maskFrame c sec.root)) maskCount initial)).2.value.isSome = true := by
  exact material_shape_mask_gate36s _ _ _ _ _ _ _ _ _ b notSeed notStream i bound

theorem material_mask_gate36s (H : Hash) (c : Context) (sec : Secrets)
    (b : Block33) (notSeed : b ≠ .maskSeed) (notStream : b ≠ .maskStream)
    (i : Nat) (bound : i < (materialBlockReads36s H c sec b).length) :
    (eval H (streamCode false (answer H (maskFrame c sec.root)) 21375 initial)).2.value.isSome = true :=
  material_mask_gate_at36s H c sec 21375 4096 b notSeed notStream i bound

theorem material_binding_list_at36s (H : Hash) (c : Context) (sec : Secrets) (maskCount sourceCount : Nat)
    (enabled : (eval H (streamCode false (answer H (maskFrame c sec.root)) maskCount initial)).2.value.isSome = true) :
    materialBlockReadsAt36s H c sec maskCount sourceCount .sourceBinding =
      [((sourceFrame c sec.root).address,answer H (sourceFrame c sec.root)),((bindingFrame c).address,answer H (bindingFrame c))] := by
  simp only [answer] at enabled
  simp only [materialBlockReadsAt36s,materialBlockShape36s,answer,enabled,ite_true]

theorem material_dseed_list_at36s (H : Hash) (c : Context) (sec : Secrets) (maskCount sourceCount : Nat)
    (enabled : (eval H (streamCode false (answer H (maskFrame c sec.root)) maskCount initial)).2.value.isSome = true) :
    materialBlockReadsAt36s H c sec maskCount sourceCount .dSeed =
      let addr := (ExtraFrame.dSeed (answer H (bindingFrame c)) (answer H (sourceFrame c sec.root))).address
      [(addr,H addr)] := by
  simp only [answer] at enabled
  simp only [materialBlockReadsAt36s,materialBlockShape36s,answer,enabled,ite_true]

theorem material_dstream_list_at36s (H : Hash) (c : Context) (sec : Secrets) (maskCount sourceCount : Nat)
    (enabled : (eval H (streamCode false (answer H (maskFrame c sec.root)) maskCount initial)).2.value.isSome = true) :
    materialBlockReadsAt36s H c sec maskCount sourceCount .dStream =
      (eval H (streamCode true (answer H (.dSeed (answer H (bindingFrame c)) (answer H (sourceFrame c sec.root)))) sourceCount initial)).1 := by
  simp only [answer] at enabled
  simp only [materialBlockReadsAt36s,materialBlockShape36s,answer,enabled,ite_true]

theorem material_source_binding_point36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (e : SourceEntry36s H s store) (i : Nat)
    (bound : i < (materialBlockReads36s H (entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry)
      e.entry.sec .sourceBinding).length) :
    ∃ p : PreludePoint36s H s store, preludePointSite36s p = (e.attempt,site33 .sourceBinding i) ∧
      (preludePointFrame36s p).address =
        ((materialBlockReads36s H (entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry)
          e.entry.sec .sourceBinding)[i]'bound).1 := by
  let c := entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry
  have enabled := material_mask_gate36s H c e.entry.sec .sourceBinding (by decide) (by decide) i bound
  have raw := material_binding_list_at36s H c e.entry.sec 21375 4096 enabled
  have ib : i < 2 := by
    have br := bound
    rw [materialBlockReads36s,raw] at br
    exact br
  have alternatives : i = 0 ∨ i = 1 := by omega
  rcases alternatives with rfl | rfl
  · refine ⟨.sourceSeed e,rfl,?_⟩
    apply slot_address36s _ 0 bound _ (answer H (sourceFrame c e.entry.sec.root))
    rw [materialBlockReads36s,raw]
    rfl
  · refine ⟨.poolBinding e,rfl,?_⟩
    apply slot_address36s _ 1 bound _ (answer H (bindingFrame c))
    rw [materialBlockReads36s,raw]
    rfl

theorem source_d_entry_of_enabled36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (e : SourceEntry36s H s store)
    (enabled : (eval H (streamCode false (answer H (maskFrame
      (entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry) e.entry.sec.root)) 21375 initial)).2.value.isSome = true) :
    ∃ d : SourceDEntry36s H s store, d.source = e := by
  obtain ⟨ms,hm⟩ := option_enabled36s _ enabled
  refine ⟨⟨e,ms,?_⟩,rfl⟩
  simpa only [streamCode_eval,entryMask35,entryContext35,answer] using hm

theorem material_d_seed_point36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (e : SourceEntry36s H s store) (i : Nat)
    (bound : i < (materialBlockReads36s H (entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry)
      e.entry.sec .dSeed).length) :
    ∃ p : PreludePoint36s H s store, preludePointSite36s p = (e.attempt,site33 .dSeed i) ∧
      (preludePointFrame36s p).address =
        ((materialBlockReads36s H (entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry)
          e.entry.sec .dSeed)[i]'bound).1 := by
  let c := entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry
  have enabled := material_mask_gate36s H c e.entry.sec .dSeed (by decide) (by decide) i bound
  have raw := material_dseed_list_at36s H c e.entry.sec 21375 4096 enabled
  obtain ⟨ms,hm⟩ := option_enabled36s _ enabled
  have maskOk : (Prelude.stream H false (H (entryMask35 H (sourceEntryData36s H s store e) s.publicInput e.entry)) 21375 initial).value = some ms := by
    simpa only [streamCode_eval,entryMask35,entryContext35,answer,c] using hm
  let de : SourceDEntry36s H s store := ⟨e,ms,maskOk⟩
  have zero : i = 0 := by
    have br := bound
    rw [materialBlockReads36s,raw] at br
    change i < 1 at br
    omega
  subst i
  refine ⟨.dSeed de,?_,?_⟩
  · simp only [preludePointSite36s,de,site33]
  · apply slot_address36s _ 0 bound _ (H (preludePointFrame36s (.dSeed de)).address)
    rw [materialBlockReads36s,raw]
    simp only [preludePointFrame36s,de,entryBinding35,entrySource35,entryContext35,answer,c]
    rfl

theorem material_d_stream_point36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (e : SourceEntry36s H s store) (i : Nat)
    (bound : i < (materialBlockReads36s H (entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry)
      e.entry.sec .dStream).length) :
    ∃ p : PreludePoint36s H s store, preludePointSite36s p = (e.attempt,site33 .dStream i) ∧
      (preludePointFrame36s p).address =
        ((materialBlockReads36s H (entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry)
          e.entry.sec .dStream)[i]'bound).1 := by
  let c := entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry
  have enabled := material_mask_gate36s H c e.entry.sec .dStream (by decide) (by decide) i bound
  have raw := material_dstream_list_at36s H c e.entry.sec 21375 4096 enabled
  obtain ⟨ms,hm⟩ := option_enabled36s _ enabled
  have maskOk : (Prelude.stream H false (H (entryMask35 H (sourceEntryData36s H s store e) s.publicInput e.entry)) 21375 initial).value = some ms := by
    simpa only [streamCode_eval,entryMask35,entryContext35,answer,c] using hm
  let de : SourceDEntry36s H s store := ⟨e,ms,maskOk⟩
  let seed := H (entryDSeed35 H (sourceEntryData36s H s store e) s.publicInput e.entry)
  have ib : i < (eval H (streamCode true seed 4096 initial)).1.length := by
    have br := bound
    rw [materialBlockReads36s,raw] at br
    simpa only [seed,entryDSeed35,entrySource35,entryBinding35,entryContext35,answer,c] using br
  have capacity := native_stream_capacity35 H true seed 4096 (by omega)
  have nativeSlot := native_stream_slot35 H true seed 4096 (by omega) i ib
  have slot : (materialBlockReads36s H c e.entry.sec .dStream)[i]? =
      some ((ExtraFrame.expand true seed i).address,answer H (ExtraFrame.expand true seed i)) := by
    rw [materialBlockReads36s,raw]
    simpa only [seed,entryDSeed35,entrySource35,entryBinding35,entryContext35,answer,c] using nativeSlot
  refine ⟨.dBlock de i (by omega),rfl,?_⟩
  change (ExtraFrame.expand true seed i).address = _
  exact slot_address36s _ i bound _ _ slot

def saltsBlock36s (second : Bool) : Block33 := if second then .c2Salts else .c1Salts

def saltsTree36s (second : Bool) : TreeFlavour36s := if second then .c2 else .c1

theorem salts_block_site36s (second : Bool) (i : Nat) :
    site33 (saltsBlock36s second) i = saltSite33 (treeNumber36s (saltsTree36s second)) i := by cases second <;> rfl

theorem material_shape_salts_gate36s (ms mb sb ds db c1 c2 : List (Bytes × State))
    (maskOk sourceOk : Bool) (b : Block33) (which : b = .c1Salts ∨ b = .c2Salts)
    (i : Nat) (bound : i < (materialBlockShape36s ms mb sb ds db c1 c2 maskOk sourceOk b).length) :
    maskOk && sourceOk = true := by
  rcases which with rfl | rfl <;> cases maskOk <;> cases sourceOk <;> simp_all [materialBlockShape36s]

theorem material_salts_gate_at36s (H : Hash) (c : Context) (sec : Secrets) (maskCount sourceCount : Nat)
    (b : Block33) (which : b = .c1Salts ∨ b = .c2Salts)
    (i : Nat) (bound : i < (materialBlockReadsAt36s H c sec maskCount sourceCount b).length) :
    (eval H (streamCode false (answer H (maskFrame c sec.root)) maskCount initial)).2.value.isSome &&
      (eval H (streamCode true (answer H (.dSeed (answer H (bindingFrame c))
        (answer H (sourceFrame c sec.root)))) sourceCount initial)).2.value.isSome = true := by
  exact material_shape_salts_gate36s _ _ _ _ _ _ _ _ _ b which i bound

theorem decide_bool36s (b : Bool) : decide (b = true) = b := by cases b <;> rfl

theorem material_salts_list_at36s (H : Hash) (c : Context) (sec : Secrets) (maskCount sourceCount : Nat) (second : Bool)
    (enabled : (eval H (streamCode false (answer H (maskFrame c sec.root)) maskCount initial)).2.value.isSome &&
      (eval H (streamCode true (answer H (.dSeed (answer H (bindingFrame c))
        (answer H (sourceFrame c sec.root)))) sourceCount initial)).2.value.isSome = true) :
    materialBlockReadsAt36s H c sec maskCount sourceCount (saltsBlock36s second) =
      (eval H (saltsCode c sec.saltSeed (treeTag36s (saltsTree36s second)) (List.range (2^18)))).1 := by
  have normalized : ((eval H (streamCode false (answer H (maskFrame c sec.root)) maskCount initial)).2.value.isSome &&
      (eval H (streamCode true (answer H (.dSeed (answer H (bindingFrame c))
        (answer H (sourceFrame c sec.root)))) sourceCount initial)).2.value.isSome) = true := by
    simpa only [decide_bool36s] using enabled
  simp only [answer] at normalized
  cases second <;>
    simp only [saltsBlock36s,saltsTree36s,Bool.false_eq_true,ite_false,ite_true,treeTag36s,
      materialBlockReadsAt36s,materialBlockShape36s,answer,normalized]

theorem list_get_address36s (xs ys : List (Bytes × State)) (equal : xs = ys) (i : Nat)
    (ib : i < xs.length) (jb : i < ys.length) : (xs[i]'ib).1 = (ys[i]'jb).1 := by cases equal; rfl

attribute [local irreducible] materialBlockReadsAt36s

theorem material_salts_point36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (e : SourceEntry36s H s store) (second : Bool) (i : Nat)
    (bound : i < (materialBlockReads36s H (entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry)
      e.entry.sec (saltsBlock36s second)).length) :
    ∃ p : PreludePoint36s H s store, preludePointSite36s p = (e.attempt,site33 (saltsBlock36s second) i) ∧
      (preludePointFrame36s p).address =
        ((materialBlockReads36s H (entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry)
          e.entry.sec (saltsBlock36s second))[i]'bound).1 := by
  let c := entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry
  have which : saltsBlock36s second = .c1Salts ∨ saltsBlock36s second = .c2Salts := by
    cases second
    · exact Or.inl rfl
    · exact Or.inr rfl
  have enabled := material_salts_gate_at36s H c e.entry.sec 21375 4096 _ which i bound
  have raw := material_salts_list_at36s H c e.entry.sec 21375 4096 second enabled
  have rawList : materialBlockReads36s H c e.entry.sec (saltsBlock36s second) =
      (eval H (saltsCode c e.entry.sec.saltSeed (treeTag36s (saltsTree36s second)) (List.range (2^18)))).1 := raw
  have sizes := congrArg List.length rawList
  have ib : i < (eval H (saltsCode c e.entry.sec.saltSeed (treeTag36s (saltsTree36s second)) (List.range (2^18)))).1.length := by
    rw [← sizes]
    exact bound
  obtain ⟨p,site,addr⟩ := salts_point36s H s store e (saltsTree36s second) i ib
  refine ⟨p,site.trans (congrArg (fun t => (e.attempt,t)) (salts_block_site36s second i).symm),?_⟩
  exact addr.trans (list_get_address36s _ _ rawList i bound ib).symm


theorem material_block_point36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (e : SourceEntry36s H s store) (b : Block33) (i : Nat)
    (bound : i < (materialBlockReads36s H (entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry)
      e.entry.sec b).length) :
    ∃ p : PreludePoint36s H s store, preludePointSite36s p = (e.attempt,site33 b i) ∧
      (preludePointFrame36s p).address =
        ((materialBlockReads36s H (entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry)
          e.entry.sec b)[i]'bound).1 := by
  cases b with
  | maskSeed => exact material_mask_seed_point36s H s store e i bound
  | maskStream => exact material_mask_stream_point36s H s store e i bound
  | sourceBinding => exact material_source_binding_point36s H s store e i bound
  | dSeed => exact material_d_seed_point36s H s store e i bound
  | dStream => exact material_d_stream_point36s H s store e i bound
  | c1Salts => exact material_salts_point36s H s store e false i bound
  | c2Salts => exact material_salts_point36s H s store e true i bound
  | statement | precommit | prefixTranscript | arithmetic | opening =>
    simp only [materialBlockReads36s,materialBlockReadsAt36s,materialBlockShape36s,List.length_nil] at bound
    omega

theorem labelled_material_point36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (se : SourceEntry36s H s store) (e : (Occurrence33 × Bytes) × State)
    (member : e ∈ (eval (nativeLabelHash36s H) (material33 se.attempt
      (sourceEntryData36s H s store se).encoder (sourceEntryData36s H s store se).witness
      (entryContext35 H (sourceEntryData36s H s store se) s.publicInput se.entry) se.entry.sec se.entry.nextStore)).1) :
    ∃ p : PreludePoint36s H s store, preludePointSite36s p = callSite36s e.1.1 ∧
      (preludePointFrame36s p).address = e.1.2 := by
  obtain ⟨i,ib,slot⟩ := labelled_material_slot36s H se.attempt _ _ _ _ _ e member
  obtain ⟨p,site,addr⟩ := material_block_point36s H s store se e.1.1.2.1 i ib
  refine ⟨p,site.trans ?_,addr.trans ?_⟩
  · rw [slot]; rfl
  · exact (congrArg (fun t => t.1.2) slot).symm

theorem labelled_prelude_point36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (k : Nat) (target : Store) (reached : Reached35 H s 8 0 store k target)
    (e : (Occurrence33 × Bytes) × State)
    (member : e ∈ (eval (nativeLabelHash36s H) (labelledPrelude36s s k target)).1) :
    ∃ p : PreludePoint36s H s store, preludePointSite36s p = callSite36s e.1.1 ∧
      (preludePointFrame36s p).address = e.1.2 := by
  rcases labelled_prelude_paths36s H k (attemptData7 (backbone21 s).data k target) s.publicInput e member with
    ⟨role,addr⟩ | ⟨sec,secrets,role,addr⟩ | ⟨q,seen⟩
  · refine ⟨.statement k,?_,addr.symm⟩
    rw [callSite36s,role]; rfl
  · have hs : getSecrets (s.data k).coins (s.data k).available = .ok sec := secrets
    refine ⟨.precommit k target reached sec hs,?_,?_⟩
    · rw [callSite36s,role]; rfl
    · exact addr.symm
  · exact labelled_material_point36s H s store ⟨k,target,reached,q⟩ e seen

theorem source_prelude_hit36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true) (safe : ¬ sourceBad35 s store cut u sigma)
    (k l : Nat) (a b : Store)
    (ka : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k a)
    (lb : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store l b)
    (x y : (Occurrence33 × Bytes) × State)
    (hx : x ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (labelledPrelude36s s k a)).1)
    (hy : y ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (labelledPrelude36s s l b)).1)
    (equal : x.1.2 = y.1.2) : Intended36s s x.1.1 y.1.1 := by
  obtain ⟨p,px,pa⟩ := labelled_prelude_point36s _ s store k a ka x hx
  obtain ⟨q,qy,qa⟩ := labelled_prelude_point36s _ s store l b lb y hy
  have keys := prelude_point_keys36s s store cut u sigma guard precheck safe p q (pa.trans (equal.trans qa.symm))
  simpa only [Intended36s,px,qy] using keys

theorem source_arithmetic_factor36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store) :
    sourcePrefix435 H s k store =
      let b := backbone21 s
      let d := attemptData7 b.data k store
      let r := eval H (preludeProgram14m d s.publicInput)
      let pad := paddingAt14m H b (padding21 s) d
      let after := afterPrefixResult36s H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum r
      let ar := afterArithmeticResult36s H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 r
      ((r.1 ++ after.1) ++ ar.1,ar.2) := by
  simp only [sourcePrefix435,honestCode4,eval_bind,record_eval]
  rw [honest_prefix_factor36s]
  rfl

theorem prefix_rejected_reads36s (H : Hash) (d : AttemptData) (x : AspisRR.Public) (h : AspisRR.History)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (r : List (Bytes × State) × Prelude.Result) (why : Prelude.Rejection)
    (rejected : r.2.outcome = .Rejected why) :
    (afterPrefixResult36s H d x h helper padding enc mask r).1 = [] := by
  simp only [afterPrefixResult36s,afterPrelude314m,rejected,eval]

theorem prefix_accepted_reads36s (H : Hash) (d : AttemptData) (x : AspisRR.Public) (h : AspisRR.History)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (r : List (Bytes × State) × Prelude.Result) (ready : Ready)
    (accepted : r.2.outcome = .Accepted ready) :
    (afterPrefixResult36s H d x h helper padding enc mask r).1 =
      (eval H (treeCode x (input (nonceId d.coins.1) ready) 18)).1 ++
      (eval H (semanticCode x (nonceId d.coins.1) d.coins r.2.store ready
        (lastState3 (eval H (treeCode x (input (nonceId d.coins.1) ready) 18)).2)
        (r.2.trace.map EEvent.read ++ (eval H (treeCode x (input (nonceId d.coins.1) ready) 18)).2.events.map
          (fun e => .structured (relocate r.2.trace.length e))) helper (Semantic.applyPadding padding) enc mask)).1 := by
  simp only [afterPrefixResult36s,afterPrelude314m,accepted,eval_bind,eval,List.append_nil]

structure SemanticRail36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) (domain : Set Bytes) where
  attempt : Nat
  target : Store
  reached : Reached35 H s 8 0 store attempt target
  ready : Ready
  source : PreludeSource35 H (attemptData7 (backbone21 s).data attempt target) s.publicInput ready
  accepted : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data attempt target) s.publicInput)).2.outcome = .Accepted ready
  messages : Nat → Fin 256 × Bytes
  cap : Nat
  capBound : cap ≤ 27
  payloadWidth : ∀ i, i < cap → (messages i).2.length = semanticPayloadWidth35 i
  reads : RailDomain35 H domain
    (sourceSemanticRoot35 H (attemptData7 (backbone21 s).data attempt target) s.publicInput ready source)
    (semanticRail35 messages) cap

def semanticRoot36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : SemanticRail36s H s store domain) : Bytes :=
  sourceSemanticRoot35 H (attemptData7 (backbone21 s).data p.attempt p.target) s.publicInput p.ready p.source

def semanticAbsorb36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : SemanticRail36s H s store domain) (i : Nat) : Bytes :=
  semanticRail35 p.messages i (railBefore35 H (semanticRoot36s p) (semanticRail35 p.messages) i)

theorem source_semantic_cuts_keys36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (p q : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (i j : Nat) (ib : i < p.cap) (jb : j < q.cap) (a b : Bool)
    (equal : phaseInput35 (sourceHash35 s store cut u sigma (semanticAbsorb36s p i)) a =
      phaseInput35 (sourceHash35 s store cut u sigma (semanticAbsorb36s q j)) b) :
    p.attempt = q.attempt ∧ i = j ∧ a = b := by
  let H := sourceHash35 s store cut u sigma
  have keys := rail_phase_key_cuts35 H (sourceWhole35 s store cut u sigma)
    (semanticRoot36s p) (semanticRoot36s q) (semanticRail35 p.messages) (semanticRail35 q.messages)
    p.cap q.cap p.reads q.reads (source_injective35 s store cut u sigma guard safe)
    (fun row _ st sv eq => semantic_rail_operands35 _ _ row st sv eq)
    (fun row rh col ch st sv eq => semantic_rail_rows35 _ _ row col (by have := p.capBound; omega)
      (by have := q.capBound; omega) st sv eq) i j ib jb a b equal
  have roots := semantic_start_operand35 s.publicInput _ _ keys.1
  have trees := source_c1_labels35 s store cut u sigma guard precheck safe p.attempt q.attempt p.target q.target
    p.reached q.reached p.ready q.ready p.source q.source p.accepted q.accepted
    18 18 0 0 (by omega) (by omega) (by simp [PModel.width]) (by simp [PModel.width]) roots
  exact ⟨trees.1,keys.2.1,keys.2.2⟩

theorem append_slot_cases36s {A : Type} (xs ys : List A) (i : Nat) (a : A)
    (slot : (xs ++ ys)[i]? = some a) :
    (i < xs.length ∧ xs[i]? = some a) ∨
      (xs.length ≤ i ∧ ys[i-xs.length]? = some a) := by
  by_cases ib : i < xs.length
  · exact Or.inl ⟨ib,by rwa [List.getElem?_append_left ib] at slot⟩
  · exact Or.inr ⟨by omega,by rwa [List.getElem?_append_right (by omega)] at slot⟩

theorem slot_bound36s {A : Type} (xs : List A) (i : Nat) (a : A) (slot : xs[i]? = some a) : i < xs.length := by
  by_contra outside
  rw [List.getElem?_eq_none (by omega)] at slot
  contradiction

theorem slot_singleton36s {A : Type} (a b : A) (i : Nat) (slot : [a][i]? = some b) : i = 0 ∧ a = b := by
  have bound := slot_bound36s [a] i b slot
  have zero : i = 0 := by simp only [List.length_singleton] at bound; omega
  subst i
  exact ⟨rfl,Option.some.inj slot⟩

def prefixSemantic36s (H : Hash) (d : AttemptData) (x : AspisRR.Public)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (r : List (Bytes × State) × Prelude.Result) (ready : Ready) : Program Bytes State Semantic.Run :=
  let tree := (eval H (treeCode x (input (nonceId d.coins.1) ready) 18)).2
  semanticCode x (nonceId d.coins.1) d.coins r.2.store ready (lastState3 tree)
    (r.2.trace.map EEvent.read ++ tree.events.map (fun e => .structured (relocate r.2.trace.length e)))
    helper (Semantic.applyPadding padding) enc mask

theorem prefix_tree_or_semantic36s (H : Hash) (d : AttemptData) (x : AspisRR.Public) (h : AspisRR.History)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (r : List (Bytes × State) × Prelude.Result) (ready : Ready) (accepted : r.2.outcome = .Accepted ready)
    (i : Nat) (e : Bytes × State) (slot : (afterPrefixResult36s H d x h helper padding enc mask r).1[i]? = some e) :
    ((eval H (treeBodyCode3 x (input (nonceId d.coins.1) ready) 18)).1[i]? = some e) ∨
    (i = 2*2^18-1 ∧ e =
      (AspisRR.Repaired.frameAddress x (.start (PModel.foldRow x H (input (nonceId d.coins.1) ready) 18 0)),
       H (AspisRR.Repaired.frameAddress x (.start (PModel.foldRow x H (input (nonceId d.coins.1) ready) 18 0))))) ∨
    (2*2^18 ≤ i ∧ (eval H (prefixSemantic36s H d x helper padding enc mask r ready)).1[i-2*2^18]? = some e) := by
  rw [prefix_accepted_reads36s H d x h helper padding enc mask r ready accepted] at slot
  rcases append_slot_cases36s _ _ i e slot with ⟨ib,treeSlot⟩ | ⟨ib,semSlot⟩
  · rw [tree_body_prefix36s] at treeSlot
    rcases append_slot_cases36s _ _ i e treeSlot with ⟨_,body⟩ | ⟨ib,start⟩
    · exact Or.inl body
    · obtain ⟨zero,same⟩ := slot_singleton36s _ _ _ start
      have count : (eval H (treeBodyCode3 x (input (nonceId d.coins.1) ready) 18)).1.length = 2*2^18-1 := by
        rw [body_tree_count36s]
        change PModel.offset 18 19 = 2*2^18-1
        have count := height18_count36s
        omega
      rw [count] at ib zero
      exact Or.inr (Or.inl ⟨by omega,same.symm⟩)
  · have count : (eval H (treeCode x (input (nonceId d.coins.1) ready) 18)).1.length = 2*2^18 := by
      rw [c1_full_count36s,height18_count36s]
    rw [count] at ib semSlot
    refine Or.inr (Or.inr ⟨ib,?_⟩)
    simpa only [prefixSemantic36s] using semSlot

def sourceArithmetic36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store) :=
  let b := backbone21 s
  let d := attemptData7 b.data k store
  eval H (afterPrefix4 b.arith4 d s.publicInput s.helper (paddingAt14m H b (padding21 s) d)
    b.encodeC2 b.maskSum (sourcePrefix335 H s k store))

def sourceOpening36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store) :=
  let b := backbone21 s
  let d := attemptData7 b.data k store
  eval H (afterPrefix6 b.arith5 d s.publicInput s.helper (paddingAt14m H b (padding21 s) d)
    b.encodeC2 b.maskSum (sourcePrefix435 H s k store))

theorem source_arithmetic_native36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store) :
    sourceArithmetic36s H s k store =
      let b := backbone21 s
      let d := attemptData7 b.data k store
      afterArithmeticResult36s H d s.publicInput s.history s.helper (paddingAt14m H b (padding21 s) d)
        b.encodeC2 b.maskSum b.arith4 (eval H (preludeProgram14m d s.publicInput)) := by
  unfold sourceArithmetic36s
  rw [source_prefix_factor36s]
  rfl

theorem source_opening_native36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store) :
    sourceOpening36s H s k store =
      let b := backbone21 s
      let d := attemptData7 b.data k store
      afterOpeningResult36s H d s.publicInput s.history s.helper (paddingAt14m H b (padding21 s) d)
        b.encodeC2 b.maskSum b.arith4 b.arith5 (eval H (preludeProgram14m d s.publicInput)) := by
  unfold sourceOpening36s
  rw [source_arithmetic_factor36s]
  rfl

theorem source_arithmetic_absent36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (absent : sourceMaterial335 H s k store = none) : (sourceArithmetic36s H s k store).1 = [] := by
  simp only [sourceMaterial335] at absent
  simp only [sourceArithmetic36s,afterPrefix4,absent,eval]

theorem source_arithmetic_rows36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (q : ArithmeticPrefix35 H s k store) :
    (sourceArithmetic36s H s k store).1 = (arithmeticRows35 H s k store q).flatMap (fun z => z.reads s.publicInput) := by
  have entered := q.entered
  simp only [sourceMaterial335] at entered
  simp only [sourceArithmetic36s,afterPrefix4,entered,suffixCode4,eval_bind]
  rw [sumcheckCode_path _ _ _ _ _ _ _ _ _ q.path]
  cases stopped : q.result.cut with
  | some why => simp only [stopped,arithmeticRows35,eval,List.append_nil]
  | none => simp only [stopped,arithmeticRows35,eval_bind,eval,List.append_nil,circle_read_list35,List.flatMap_append]

theorem source_arithmetic_slot36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (i : Nat) (e : Bytes × State) (slot : (sourceArithmetic36s H s k store).1[i]? = some e) :
    ∃ (q : ArithmeticPrefix35 H s k store) (z : Row4),
      (arithmeticRows35 H s k store q)[i/3]? = some z ∧ z.row = 15+i/3 ∧
      e = rowSlotRead36s s.publicInput z ⟨i%3,by omega⟩ := by
  cases entered : sourceMaterial335 H s k store with
  | none => rw [source_arithmetic_absent36s H s k store entered] at slot; simp at slot
  | some m =>
    obtain ⟨q⟩ := arithmetic_prefix35 H s k store m entered
    rw [source_arithmetic_rows36s H s k store q] at slot
    have bound := slot_bound36s _ i e slot
    rw [flatmap_fixed_count36s _ 3 (fun z => by rfl)] at bound
    obtain ⟨z,seen,row,raw⟩ := row_chain_slots36s s.publicInput H 15 _ _
      (arithmetic_rows_chain35 H s k store q) (i/3) (by omega) ⟨i%3,by omega⟩
    rw [show 3*(i/3)+(⟨i%3,by omega⟩ : Fin 3).val = i by change 3*(i/3)+i%3=i; omega] at raw
    exact ⟨q,z,seen,row,(Option.some.inj (slot.symm.trans raw))⟩

def rawPhase36s (H : Hash) (addr : Bytes) (phase : Fin 3) : Bytes :=
  if phase.val = 0 then addr else phaseInput35 (H addr) (decide (phase.val = 2))

theorem phase_length36s (s : State) (b : Bool) : (phaseInput35 s b).length = 33 := by
  cases b
  · exact (phase_lengths35 s).1
  · exact (phase_lengths35 s).2.1

theorem raw_phase_keys36s (H : Hash) (a b : Bytes) (wideA : 34 ≤ a.length) (wideB : 34 ≤ b.length)
    (p q : Fin 3) (equal : rawPhase36s H a p = rawPhase36s H b q) : H a = H b ∧ p = q := by
  by_cases p0 : p.val = 0
  · by_cases q0 : q.val = 0
    · rw [rawPhase36s,rawPhase36s,if_pos p0,if_pos q0] at equal
      exact ⟨congrArg H equal,Fin.ext (p0.trans q0.symm)⟩
    · rw [rawPhase36s,rawPhase36s,if_pos p0,if_neg q0] at equal
      have lengths := congrArg List.length equal
      rw [phase_length36s] at lengths
      omega
  · by_cases q0 : q.val = 0
    · rw [rawPhase36s,rawPhase36s,if_neg p0,if_pos q0] at equal
      have lengths := congrArg List.length equal
      rw [phase_length36s] at lengths
      omega
    · rw [rawPhase36s,rawPhase36s,if_neg p0,if_neg q0] at equal
      have keys := phase_key35 _ _ _ _ equal
      refine ⟨keys.1,?_⟩
      have pb := p.isLt
      have qb := q.isLt
      have same := keys.2
      fin_cases p <;> fin_cases q <;> simp_all

theorem row_slot_address36s (x : AspisRR.Public) (H : Hash) (z : Row4)
    (absorbed : z.absorbed = H (semanticAbsorbAddress z.before z.row z.tag z.payload)) (p : Fin 3) :
    (rowSlotRead36s x z p).1 = rawPhase36s H (semanticAbsorbAddress z.before z.row z.tag z.payload) p := by
  fin_cases p <;> simp only [rowSlotRead36s,rawPhase36s,absorbed] <;> rfl

theorem source_arithmetic_raw_keys36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma) (a b : Nat) (sa sb : Store)
    (ra : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a sa)
    (rb : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store b sb)
    (qa : ArithmeticPrefix35 (sourceHash35 s store cut u sigma) s a sa)
    (qb : ArithmeticPrefix35 (sourceHash35 s store cut u sigma) s b sb)
    (i j : Nat) (z w : Row4)
    (za : (arithmeticRows35 (sourceHash35 s store cut u sigma) s a sa qa)[i]? = some z)
    (wb : (arithmeticRows35 (sourceHash35 s store cut u sigma) s b sb qb)[j]? = some w)
    (p q : Fin 3) (equal : (rowSlotRead36s s.publicInput z p).1 = (rowSlotRead36s s.publicInput w q).1) :
    a = b ∧ i = j ∧ p = q := by
  let H := sourceHash35 s store cut u sigma
  have az := (row_chain_answers35 s.publicInput H 15 _ _ (arithmetic_rows_chain35 H s a sa qa)
    z (List.mem_of_getElem? za)).1
  have bw := (row_chain_answers35 s.publicInput H 15 _ _ (arithmetic_rows_chain35 H s b sb qb)
    w (List.mem_of_getElem? wb)).1
  rw [row_slot_address36s _ H z az,row_slot_address36s _ H w bw] at equal
  have ap : 34 ≤ (semanticAbsorbAddress z.before z.row z.tag z.payload).length := by rw [semantic_length35]; omega
  have bp : 34 ≤ (semanticAbsorbAddress w.before w.row w.tag w.payload).length := by rw [semantic_length35]; omega
  have states := raw_phase_keys36s H _ _ ap bp p q equal
  have values : z.absorbed = w.absorbed := az.trans (states.1.trans bw.symm)
  have keys := source_arithmetic_all_keys35 s store cut u sigma guard precheck safe a b sa sb ra rb qa qb
    i j z w za wb false false (congrArg (fun st => phaseInput35 st false) values)
  exact ⟨keys.1,keys.2.1,states.2⟩

theorem source_semantic_raw_keys36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (p q : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (i j : Nat) (ib : i < p.cap) (jb : j < q.cap) (a b : Fin 3)
    (equal : rawPhase36s (sourceHash35 s store cut u sigma) (semanticAbsorb36s p i) a =
      rawPhase36s (sourceHash35 s store cut u sigma) (semanticAbsorb36s q j) b) :
    p.attempt = q.attempt ∧ i = j ∧ a = b := by
  have pa : 34 ≤ (semanticAbsorb36s p i).length := by
    simp only [semanticAbsorb36s,semanticRail35,semantic_length35]; omega
  have pb : 34 ≤ (semanticAbsorb36s q j).length := by
    simp only [semanticAbsorb36s,semanticRail35,semantic_length35]; omega
  have states := raw_phase_keys36s _ _ _ pa pb a b equal
  have keys := source_semantic_cuts_keys36s s store cut u sigma guard precheck safe p q i j ib jb false false
    (congrArg (fun st => phaseInput35 st false) states.1)
  exact ⟨keys.1,keys.2.1,states.2⟩

theorem source_arithmetic_slots_hit36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma) (a b : Nat) (sa sb : Store)
    (ra : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a sa)
    (rb : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store b sb)
    (i j : Nat) (x y : Bytes × State)
    (sx : (sourceArithmetic36s (sourceHash35 s store cut u sigma) s a sa).1[i]? = some x)
    (sy : (sourceArithmetic36s (sourceHash35 s store cut u sigma) s b sb).1[j]? = some y)
    (equal : x.1 = y.1) : a = b ∧ i = j := by
  obtain ⟨qa,z,za,zrow,zread⟩ := source_arithmetic_slot36s _ s a sa i x sx
  obtain ⟨qb,w,wb,wrow,wread⟩ := source_arithmetic_slot36s _ s b sb j y sy
  rw [zread,wread] at equal
  have keys := source_arithmetic_raw_keys36s s store cut u sigma guard precheck safe a b sa sb ra rb qa qb
    (i/3) (j/3) z w za wb ⟨i%3,by omega⟩ ⟨j%3,by omega⟩ equal
  refine ⟨keys.1,?_⟩
  have phases : i%3 = j%3 := congrArg Fin.val keys.2.2
  omega

structure OpenedAttempt36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) where
  attempt : Nat
  target : Store
  reached : Reached35 H s 8 0 store attempt target
  material : Material5
  context : Context
  seed : State
  semanticState : State
  opened : sourceOpeningMaterial35 H s attempt target = some (material,context,seed,semanticState)

structure OpeningRail36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) (domain : Set Bytes) where
  source : OpenedAttempt36s H s store
  messages : Nat → Bytes
  cap : Nat
  capBound : cap ≤ 4
  payloadWidth : ∀ i, i < cap → (messages i).length = openingPayloadWidth35 (27+i)
  reads : RailDomain35 H domain (OpeningFrame5.start s.variant source.semanticState).address (openingRail35 messages) cap

def openingAbsorb36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : OpeningRail36s H s store domain) (i : Nat) : Bytes :=
  openingRail35 p.messages i (railBefore35 H (OpeningFrame5.start s.variant p.source.semanticState).address
    (openingRail35 p.messages) i)

theorem source_opening_cuts_keys36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (p q : OpeningRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (i j : Nat) (ib : i < p.cap) (jb : j < q.cap) (a b : Bool)
    (equal : phaseInput35 (sourceHash35 s store cut u sigma (openingAbsorb36s p i)) a =
      phaseInput35 (sourceHash35 s store cut u sigma (openingAbsorb36s q j)) b) :
    p.source.attempt = q.source.attempt ∧ i = j ∧ a = b := by
  let H := sourceHash35 s store cut u sigma
  have keys := rail_phase_key_cuts35 H (sourceWhole35 s store cut u sigma)
    (OpeningFrame5.start s.variant p.source.semanticState).address (OpeningFrame5.start s.variant q.source.semanticState).address
    (openingRail35 p.messages) (openingRail35 q.messages) p.cap q.cap p.reads q.reads
    (source_injective35 s store cut u sigma guard safe)
    (fun row _ st sv eq => opening_rail_operands35 _ _ row st sv eq)
    (fun row rh col ch st sv eq => opening_rail_rows35 _ _ row col (by have := p.capBound; omega)
      (by have := q.capBound; omega) st sv eq) i j ib jb a b equal
  have attempts := source_opening_start_key35 s store cut u sigma guard precheck safe
    p.source.attempt q.source.attempt p.source.target q.source.target p.source.reached q.source.reached
    p.source.material q.source.material p.source.context q.source.context p.source.seed q.source.seed
    p.source.semanticState q.source.semanticState p.source.opened q.source.opened (congrArg H keys.1)
  exact ⟨attempts,keys.2.1,keys.2.2⟩

theorem source_opening_raw_keys36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (p q : OpeningRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (i j : Nat) (ib : i < p.cap) (jb : j < q.cap) (a b : Fin 3)
    (equal : rawPhase36s (sourceHash35 s store cut u sigma) (openingAbsorb36s p i) a =
      rawPhase36s (sourceHash35 s store cut u sigma) (openingAbsorb36s q j) b) :
    p.source.attempt = q.source.attempt ∧ i = j ∧ a = b := by
  have pa : 34 ≤ (openingAbsorb36s p i).length := by
    simp only [openingAbsorb36s,openingRail35,source_opening_length35]; omega
  have pb : 34 ≤ (openingAbsorb36s q j).length := by
    simp only [openingAbsorb36s,openingRail35,source_opening_length35]; omega
  have states := raw_phase_keys36s _ _ _ pa pb a b equal
  have keys := source_opening_cuts_keys36s s store cut u sigma guard precheck safe p q i j ib jb false false
    (congrArg (fun st => phaseInput35 st false) states.1)
  exact ⟨keys.1,keys.2.1,states.2⟩

structure NativeForest36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) (domain : Set Bytes) where
  source : SourceEntry36s H s store
  input : PModel.Input
  tree : TreeFlavour36s
  forest : Forest35
  nonce : forest.nonce = source.entry.sec.nonce
  tag : forest.tag = treeTag36s tree
  payload : ∀ i, i < PModel.width 18 0 → input.payload i = forest.payload i
  salt : ∀ i, i < PModel.width 18 0 → input.salt i = H (forestSaltAddress35 forest i)
  payloadWidth : ∀ i, i < PModel.width 18 0 → (forest.payload i).length = (if tree = .c1 then 480 else 128)
  reads : ForestDomain35 H domain 18 forest

structure ForestPoint36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) (domain : Set Bytes) where
  source : NativeForest36s H s store domain
  level : Nat
  levelBound : level ≤ 18
  index : Nat
  indexBound : index < PModel.width 18 level

def forestPointSite36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : ForestPoint36s H s store domain) : Nat × Site33 :=
  (p.source.source.attempt,treeSite33 (treeNumber36s p.source.tree) (PModel.offset 18 p.level+p.index))

def forestPointAddress36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : ForestPoint36s H s store domain) : Bytes := forestAddress35 H p.source.forest p.level p.index

theorem source_forest_point_keys36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (safe : ¬ sourceBad35 s store cut u sigma)
    (p q : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (equal : forestPointAddress36s p = forestPointAddress36s q) : forestPointSite36s p = forestPointSite36s q := by
  let H := sourceHash35 s store cut u sigma
  have keys := forest_labels35 H (sourceWhole35 s store cut u sigma) 18 p.source.forest q.source.forest
    p.source.reads q.source.reads (source_injective35 s store cut u sigma guard safe)
    (width_word_bound35 18 (by omega)) p.level q.level p.index q.index p.levelBound q.levelBound
    p.indexBound q.indexBound (congrArg H equal)
  have attempts := source_entry_key36s H s store p.source.source q.source.source
    (p.source.nonce.symm.trans (keys.1.trans q.source.nonce))
  have trees := tree_tag_injective36s (p.source.tag.symm.trans (keys.2.1.trans q.source.tag))
  simp only [forestPointSite36s,attempts,trees,keys.2.2.1,keys.2.2.2]

theorem native_forest_slot36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) (domain : Set Bytes)
    (f : NativeForest36s H s store domain) (i : Nat) (e : Bytes × State)
    (slot : (eval H (nativeTreeCode36s s.publicInput f.input 18 f.tree)).1[i]? = some e) :
    ∃ p : ForestPoint36s H s store domain,
      forestPointSite36s p = (f.source.attempt,treeSite33 (treeNumber36s f.tree) i) ∧ forestPointAddress36s p = e.1 := by
  have bound := slot_bound36s _ i e slot
  rw [native_tree_count36s] at bound
  obtain ⟨l,lb,j,jb,ordinal,native⟩ := native_tree_ordinal36s s.publicInput H f.input f.tree 18 i bound
  have same := Option.some.inj (native.symm.trans slot)
  refine ⟨⟨f,l,lb,j,jb⟩,?_,?_⟩
  · simp only [forestPointSite36s,ordinal]
  · exact (native_tree_address36s s.publicInput H f.input f.tree f.forest 18 f.tag f.payload f.salt
      l lb j jb).symm.trans (congrArg Prod.fst same)

def sourceReadyEntry36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (k : Nat) (target : Store) (reached : Reached35 H s 8 0 store k target) (ready : Ready)
    (q : PreludeSource35 H (attemptData7 (backbone21 s).data k target) s.publicInput ready) : SourceEntry36s H s store :=
  ⟨k,target,reached,⟨q.sec,q.nextStore,q.secrets,q.reservation⟩⟩

def sourceC1Forest36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (ready : Ready) (q : PreludeSource35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data k target) s.publicInput ready)
    (accepted : (eval (sourceHash35 s store cut u sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).2.outcome = .Accepted ready) :
    NativeForest36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma) := by
  let H := sourceHash35 s store cut u sigma
  refine ⟨sourceReadyEntry36s H s store k target reached ready q,input (nonceId (s.data k).coins.1) ready,.c1,
    preludeForest35 H (attemptData7 (backbone21 s).data k target) s.publicInput ready q 0x71 ready.payload,
    rfl,rfl,fun _ _ => rfl,?_,?_,source_c1_domain35 s store cut u sigma guard precheck k target reached ready q accepted⟩
  · intro i ib
    exact (retained_salts35 H _ s.publicInput ready q i (by simpa only [PModel.width,Nat.sub_zero] using ib)).1
  · intro i ib
    exact accepted_width35 H _ s.publicInput guard ready accepted i

def treeKind36s : TreeFlavour36s → Kind35 | .c1 => .c1 | .c2 => .c2 | .folded => .folded

def forestPointKind36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : ForestPoint36s H s store domain) : Kind35 := if p.level = 0 then treeKind36s p.source.tree else .parent

theorem forest_leaf_shape36s (P : Nat) (f : Forest35) (tree : TreeFlavour36s) (tag : f.tag = treeTag36s tree)
    (i : Nat) (width : (f.payload i).length = if tree = .c1 then 480 else 128) (H : Hash) :
    Shape35 P (treeKind36s tree) (forestAddress35 H f 0 i) := by
  cases tree <;> rw [forestAddress35,tag] <;>
    apply leaf_shape35 P _ _ _ (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) <;>
    simp only [width,treeKind36s,length35,reduceCtorEq,ite_true,ite_false]

theorem forest_point_shape36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) (domain : Set Bytes)
    (p : ForestPoint36s H s store domain) :
    Shape35 s.publicInput.pubBytes.length (forestPointKind36s p) (forestPointAddress36s p) := by
  cases lv : p.level with
  | zero =>
    simp only [forestPointKind36s,lv,ite_true,forestPointAddress36s]
    exact forest_leaf_shape36s _ p.source.forest p.source.tree p.source.tag p.index
      (p.source.payloadWidth p.index (by simpa only [lv] using p.indexBound)) H
  | succ l =>
    simp only [forestPointKind36s,lv,Nat.succ_ne_zero,ite_false,forestPointAddress36s,forestAddress35]
    exact parent_shape35 _ _ _

theorem prelude_forest_kinds36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : PreludePoint36s H s store) (q : ForestPoint36s H s store domain) :
    preludePointKind36s p ≠ forestPointKind36s q := by
  by_cases zero : q.level = 0
  · rw [forestPointKind36s,if_pos zero]
    cases p <;> cases q.source.tree <;> simp [preludePointKind36s,treeKind36s]
  · rw [forestPointKind36s,if_neg zero]
    cases p <;> simp [preludePointKind36s]

theorem source_prelude_forest_ne36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true)
    (p : PreludePoint36s (sourceHash35 s store cut u sigma) s store)
    (q : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma)) :
    (preludePointFrame36s p).address ≠ forestPointAddress36s q := by
  exact different_kinds35 _ (public_guard35 s.publicInput guard).1 _ _ _ _
    (prelude_point_shape36s _ s store guard p) (forest_point_shape36s _ s store _ q)
    (prelude_forest_kinds36s p q)

def sourceC2Forest36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (ready : Ready) (q : PreludeSource35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data k target) s.publicInput ready) (hs : List Semantic.Q)
    (included : ∀ v ∈ (eval (sourceHash35 s store cut u sigma)
      (c2Code3 s.publicInput (Semantic.c2Input (nonceId (s.data k).coins.1) ready hs
        (fun _ => (backbone21 s).encodeC2 (restrictReady ready))) 18)).1,
      v ∈ (eval (sourceHash35 s store cut u sigma) (honestCallGuarded21 s store)).1) :
    NativeForest36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma) := by
  let H := sourceHash35 s store cut u sigma
  let d := attemptData7 (backbone21 s).data k target
  let ti := Semantic.c2Input (nonceId (s.data k).coins.1) ready hs
    (fun _ => (backbone21 s).encodeC2 (restrictReady ready))
  let f := preludeForest35 H d s.publicInput ready q 0xf1 ti.payload
  refine ⟨sourceReadyEntry36s H s store k target reached ready q,ti,.c2,f,rfl,rfl,fun _ _ => rfl,?_,?_,?_⟩
  · intro i ib
    exact (retained_salts35 H d s.publicInput ready q i (by simpa only [PModel.width,Nat.sub_zero] using ib)).2
  · intro i ib
    exact c2width (restrictReady ready) hs i
  · apply forest_whole_domain35 s.publicInput guard
      (sourceAddresses35 s store) (sourceAnchor35 s store) (sourceShared35 s store)
      28427056 (honestCallGuarded21 s store) cut u sigma (source_cover35 s store)
      (read_counts21 H s store).2 f 18 .c2 (Or.inr (Or.inl rfl)) rfl
    · intro i ib
      simp only [f,preludeForest35,ti,Semantic.c2Input,c2width,length35]
    · apply forest_domain_mono35 H _ _ 18 f _ (c2_source_domain35 H d s.publicInput ready q
        (nonceId (s.data k).coins.1) hs (fun _ => (backbone21 s).encodeC2 (restrictReady ready)))
      apply readDomain_mono35
      intro v member
      rcases List.mem_append.mp member with pre | tree
      · exact prelude_reached_reads35 H s store k target precheck reached v pre
      · exact included v tree

theorem sourceFoldedForest36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (p : ScannedAttempt36s (sourceHash35 s store cut u sigma) s store) :
    ∃ f : NativeForest36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma),
      f.input = foldedInput35 (sourceHash35 s store cut u sigma) p.context p.seed (nonceId (s.data p.attempt).coins.1)
        (fun i => (foldedPayload5 (backbone21 s).arith5 p.word i).1) ∧ f.tree = .folded ∧ f.source.attempt = p.attempt := by
  let H := sourceHash35 s store cut u sigma
  let d := attemptData7 (backbone21 s).data p.attempt p.target
  obtain ⟨arith,_,_⟩ := opening_arithmetic_state35 H s p.attempt p.target p.material p.context p.seed p.semanticState p.opened
  obtain ⟨ready,sem,accepted,_,_⟩ := arithmetic_material_data35 H s p.attempt p.target arith
  obtain ⟨q⟩ := prelude_source35 H d s.publicInput ready accepted
  obtain ⟨sec,secrets,nonce,seed⟩ := opening_secrets35 d s.publicInput (sourcePrefix435 H s p.attempt p.target).1
    s.helper (paddingAt14m H (backbone21 s) (padding21 s) d) (backbone21 s).encodeC2 (backbone21 s).maskSum
    (sourcePrefix435 H s p.attempt p.target).2 p.material p.context p.seed p.semanticState p.opened
  have sameSec : sec = q.sec := Except.ok.inj (secrets.symm.trans q.secrets)
  refine ⟨⟨sourceReadyEntry36s H s store p.attempt p.target p.reached ready q,
    foldedInput35 H p.context p.seed (nonceId (s.data p.attempt).coins.1)
      (fun i => (foldedPayload5 (backbone21 s).arith5 p.word i).1),.folded,
    foldedForest35 H p.context p.seed (fun i => (foldedPayload5 (backbone21 s).arith5 p.word i).1),
    nonce.trans (congrArg Secrets.nonce sameSec),rfl,fun _ _ => rfl,?_,?_,?_⟩,rfl,rfl,rfl⟩
  · intro i ib
    exact salt_lookup H p.context p.seed 0x72 i (by simpa only [PModel.width,Nat.sub_zero] using ib)
  · intro i ib
    exact (foldedPayload5 (backbone21 s).arith5 p.word i).property
  · exact source_folded_domain35 s store cut u sigma guard precheck p.attempt p.target p.reached p.material p.context
      p.seed p.semanticState p.opened p.weights p.word (of_decide_eq_true (Bool.and_eq_true_iff.mp precheck).1)
      p.weightsReceipt p.evaluationReceipt

theorem raw_phase_inputs_ne36s (H : Hash) (domain : Set Bytes) (injective : Set.InjOn H domain)
    (a b : Bytes) (ha : a ∈ domain) (hb : b ∈ domain) (wideA : 34 ≤ a.length) (wideB : 34 ≤ b.length)
    (different : a ≠ b) (p q : Fin 3) : rawPhase36s H a p ≠ rawPhase36s H b q := by
  intro equal
  exact different (injective ha hb (raw_phase_keys36s H a b wideA wideB p q equal).1)

def rawPhaseKind36s (kind : Kind35) (phase : Fin 3) : Kind35 :=
  if phase.val = 0 then kind else if phase.val = 2 then .advance else .squeeze

theorem raw_phase_shape36s (P : Nat) (H : Hash) (a : Bytes) (kind : Kind35) (shape : Shape35 P kind a) (phase : Fin 3) :
    Shape35 P (rawPhaseKind36s kind phase) (rawPhase36s H a phase) := by
  fin_cases phase
  · exact shape
  · exact squeeze_shape35 P (H a)
  · exact advance_shape35 P (H a)

theorem source_semantic_opening_raw_ne36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (safe : ¬ sourceBad35 s store cut u sigma)
    (p : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : OpeningRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (i j : Nat) (ib : i < p.cap) (jb : j < q.cap) (a b : Fin 3) :
    rawPhase36s (sourceHash35 s store cut u sigma) (semanticAbsorb36s p i) a ≠
      rawPhase36s (sourceHash35 s store cut u sigma) (openingAbsorb36s q j) b := by
  apply raw_phase_inputs_ne36s _ _ (source_injective35 s store cut u sigma guard safe) _ _
    (p.reads.2 i ib).1 (q.reads.2 j jb).1
  · simp only [semanticAbsorb36s,semanticRail35,semantic_length35]; omega
  · simp only [openingAbsorb36s,openingRail35,source_opening_length35]; omega
  · exact semantic_opening_absorb_ne36s _ _ i (27+j) _ _ _ (by have := p.capBound; omega) (by omega)
      (by have := q.capBound; omega)

theorem source_semantic_arithmetic_raw_ne36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (p : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (prefixBound : p.cap ≤ 15) (k : Nat) (target : Store)
    (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (q : ArithmeticPrefix35 (sourceHash35 s store cut u sigma) s k target)
    (i j : Nat) (ib : i < p.cap) (z : Row4) (slot : (arithmeticRows35 (sourceHash35 s store cut u sigma) s k target q)[j]? = some z)
    (a b : Fin 3) : rawPhase36s (sourceHash35 s store cut u sigma) (semanticAbsorb36s p i) a ≠
      (rowSlotRead36s s.publicInput z b).1 := by
  let H := sourceHash35 s store cut u sigma
  have az := (row_chain_answers35 s.publicInput H 15 _ _ (arithmetic_rows_chain35 H s k target q)
    z (List.mem_of_getElem? slot)).1
  rw [row_slot_address36s _ H z az]
  have zd := (source_arithmetic_rows_domain35 s store cut u sigma precheck k target reached q) z (List.mem_of_getElem? slot)
  have zb := arithmetic_rows_bounds35 H s k target q z (List.mem_of_getElem? slot)
  simp only [AspisRR.Repaired.frameAddress] at zd
  apply raw_phase_inputs_ne36s H _ (source_injective35 s store cut u sigma guard safe) _ _ (p.reads.2 i ib).1 zd.1
  · simp only [semanticAbsorb36s,semanticRail35,semantic_length35]; omega
  · rw [semantic_length35]; omega
  · intro equal
    have rows := semantic_row35 _ _ i z.row (p.messages i).1 z.tag (p.messages i).2 z.payload
      (by have := p.capBound; omega) zb.2 equal
    omega

theorem source_arithmetic_opening_raw_ne36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (p : OpeningRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (q : ArithmeticPrefix35 (sourceHash35 s store cut u sigma) s k target)
    (i j : Nat) (ib : i < p.cap) (z : Row4) (slot : (arithmeticRows35 (sourceHash35 s store cut u sigma) s k target q)[j]? = some z)
    (a b : Fin 3) : (rowSlotRead36s s.publicInput z a).1 ≠
      rawPhase36s (sourceHash35 s store cut u sigma) (openingAbsorb36s p i) b := by
  let H := sourceHash35 s store cut u sigma
  have az := (row_chain_answers35 s.publicInput H 15 _ _ (arithmetic_rows_chain35 H s k target q)
    z (List.mem_of_getElem? slot)).1
  rw [row_slot_address36s _ H z az]
  have zd := (source_arithmetic_rows_domain35 s store cut u sigma precheck k target reached q) z (List.mem_of_getElem? slot)
  have zb := arithmetic_rows_bounds35 H s k target q z (List.mem_of_getElem? slot)
  simp only [AspisRR.Repaired.frameAddress] at zd
  apply raw_phase_inputs_ne36s H _ (source_injective35 s store cut u sigma guard safe) _ _ zd.1 (p.reads.2 i ib).1
  · rw [semantic_length35]; omega
  · simp only [openingAbsorb36s,openingRail35,source_opening_length35]; omega
  · exact semantic_opening_absorb_ne36s _ _ z.row (27+i) _ _ _ zb.2 (by omega) (by have := p.capBound; omega)

def sourceFirstRail36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (precheck : publicPrecheck21 s = true)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (ready : Ready) (q : PreludeSource35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data k target) s.publicInput ready)
    (accepted : (eval (sourceHash35 s store cut u sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).2.outcome = .Accepted ready) :
    SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma) := by
  refine ⟨k,target,reached,ready,q,accepted,(fun _ => (0,[])),2,(by omega),?_,
    source_first_rail_domain35 s store cut u sigma precheck k target reached ready q accepted⟩
  intro i ib
  interval_cases i <;> rfl

def sourceSemanticRail36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (precheck : publicPrecheck21 s = true)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (ready : Ready) (q : PreludeSource35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data k target) s.publicInput ready)
    (accepted : (eval (sourceHash35 s store cut u sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).2.outcome = .Accepted ready)
    (messages : Nat → Fin 256 × Bytes) (cap : Nat) (bound : cap ≤ 15)
    (widths : ∀ i, i < cap → (messages i).2.length = semanticPayloadWidth35 i)
    (included : ∀ v ∈ (eval (sourceHash35 s store cut u sigma) (rowsCode3 s.publicInput messages 0 cap
      (sourceHash35 s store cut u sigma (sourceSemanticRoot35 (sourceHash35 s store cut u sigma)
        (attemptData7 (backbone21 s).data k target) s.publicInput ready q)))).1,
      v ∈ (eval (sourceHash35 s store cut u sigma) (honestCallGuarded21 s store)).1) :
    SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma) := by
  let H := sourceHash35 s store cut u sigma
  let root := sourceSemanticRoot35 H (attemptData7 (backbone21 s).data k target) s.publicInput ready q
  refine ⟨k,target,reached,ready,q,accepted,messages,cap,(by omega),widths,?_⟩
  apply source_rail_domain35 s store cut u sigma root (semanticRail35 messages) cap _
    .semanticStart .transcriptState (semantic_start_shape35 s.publicInput _) rfl
  · intro i ib
    exact ⟨semanticKind35 i,.transcriptState,semantic_shape35 _ _ _ _ _ (by omega) (widths i ib),semantic_kind_whole35 i⟩
  · apply rail_domain_mono35 H _ _ root (semanticRail35 messages) cap _ (rows_rail_domain35 s.publicInput H root messages cap)
    apply readDomain_mono35
    intro v member
    rcases List.mem_cons.mp member with rfl | later
    · exact first_rows_reached_reads35 H s store k target precheck reached ready q accepted _ List.mem_cons_self
    · exact included v later

theorem semantic_all_slots36s (x : AspisRR.Public) (H : Hash) (root : Bytes)
    (messages : Nat → Fin 256 × Bytes) (row n index : Nat) (e : Bytes × State)
    (slot : (eval H (rowsCode3 x messages row n (railBefore35 H root (semanticRail35 messages) row))).1[index]? = some e) :
    index/3 < n ∧ e = (semanticRowAddress36s H root messages (row+index/3) ⟨index%3,by omega⟩,
      H (semanticRowAddress36s H root messages (row+index/3) ⟨index%3,by omega⟩)) := by
  have bound := slot_bound36s _ index e slot
  rw [semantic_chain_reads36s,chain_reads_count36s _ 3 (semantic_chunk_count36s x H root messages)] at bound
  have ib : index/3 < n := by omega
  have native := semantic_chain_slot36s x H root messages row n (index/3) ib ⟨index%3,by omega⟩
  rw [show 3*(index/3)+(⟨index%3,by omega⟩ : Fin 3).val = index by change 3*(index/3)+index%3=index; omega] at native
  exact ⟨ib,Option.some.inj (slot.symm.trans native)⟩

inductive PrefixPoint36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) (domain : Set Bytes) where
  | forest (p : ForestPoint36s H s store domain)
  | start (p : SemanticRail36s H s store domain)
  | row (p : SemanticRail36s H s store domain) (index : Nat) (bound : index < p.cap) (phase : Fin 3)

def prefixPointSite36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes} :
    PrefixPoint36s H s store domain → Nat × Site33
  | .forest p => forestPointSite36s p
  | .start p => (p.attempt,.semanticStart)
  | .row p i _ phase => (p.attempt,.semantic i phase.val)

def prefixPointAddress36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes} :
    PrefixPoint36s H s store domain → Bytes
  | .forest p => forestPointAddress36s p
  | .start p => semanticRoot36s p
  | .row p i _ phase => rawPhase36s H (semanticAbsorb36s p i) phase

def prefixPointKind36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes} :
    PrefixPoint36s H s store domain → Kind35
  | .forest p => forestPointKind36s p
  | .start _ => .semanticStart
  | .row _ i _ phase => rawPhaseKind36s (semanticKind35 i) phase

theorem prefix_point_shape36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) (domain : Set Bytes)
    (p : PrefixPoint36s H s store domain) :
    Shape35 s.publicInput.pubBytes.length (prefixPointKind36s p) (prefixPointAddress36s p) := by
  cases p with
  | forest f => exact forest_point_shape36s H s store domain f
  | start r => exact semantic_start_shape35 s.publicInput _
  | row r i ib phase =>
    exact raw_phase_shape36s _ H _ (semanticKind35 i)
      (semantic_shape35 _ _ i _ _ (by have := r.capBound; omega) (r.payloadWidth i ib)) phase

theorem forest_semantic_start_kind36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : ForestPoint36s H s store domain) : forestPointKind36s p ≠ .semanticStart := by
  unfold forestPointKind36s
  split_ifs <;> cases p.source.tree <;> decide

theorem forest_semantic_row_kind36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : ForestPoint36s H s store domain) (i : Nat) (phase : Fin 3) :
    forestPointKind36s p ≠ rawPhaseKind36s (semanticKind35 i) phase := by
  unfold forestPointKind36s rawPhaseKind36s semanticKind35
  split_ifs <;> cases p.source.tree <;> decide

theorem start_semantic_row_kind36s (i : Nat) (phase : Fin 3) :
    Kind35.semanticStart ≠ rawPhaseKind36s (semanticKind35 i) phase := by
  unfold rawPhaseKind36s semanticKind35
  split_ifs <;> decide

theorem source_prefix_point_keys36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (p q : PrefixPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (equal : prefixPointAddress36s p = prefixPointAddress36s q) : prefixPointSite36s p = prefixPointSite36s q := by
  let H := sourceHash35 s store cut u sigma
  have different (x y : PrefixPoint36s H s store (sourceWhole35 s store cut u sigma))
      (kinds : prefixPointKind36s x ≠ prefixPointKind36s y) : prefixPointAddress36s x ≠ prefixPointAddress36s y :=
    different_kinds35 _ (public_guard35 s.publicInput guard).1 _ _ _ _
      (prefix_point_shape36s H s store _ x) (prefix_point_shape36s H s store _ y) kinds
  cases p with
  | forest f =>
    cases q with
    | forest g => exact source_forest_point_keys36s s store cut u sigma guard safe f g equal
    | start r => exact (different (.forest f) (.start r) (forest_semantic_start_kind36s f) equal).elim
    | row r i ib phase => exact (different (.forest f) (.row r i ib phase) (forest_semantic_row_kind36s f i phase) equal).elim
  | start r =>
    cases q with
    | forest f => exact (different (.forest f) (.start r) (forest_semantic_start_kind36s f) equal.symm).elim
    | start t =>
      have roots := semantic_start_operand35 s.publicInput _ _ equal
      have keys := source_c1_labels35 s store cut u sigma guard precheck safe r.attempt t.attempt r.target t.target
        r.reached t.reached r.ready t.ready r.source t.source r.accepted t.accepted
        18 18 0 0 (by omega) (by omega) (by simp [PModel.width]) (by simp [PModel.width]) roots
      exact Prod.ext keys.1 rfl
    | row t i ib phase => exact (different (.start r) (.row t i ib phase) (start_semantic_row_kind36s i phase) equal).elim
  | row r i ib phase =>
    cases q with
    | forest f => exact (different (.forest f) (.row r i ib phase) (forest_semantic_row_kind36s f i phase) equal.symm).elim
    | start t => exact (different (.start t) (.row r i ib phase) (start_semantic_row_kind36s i phase) equal.symm).elim
    | row t j jb other =>
      have keys := source_semantic_raw_keys36s s store cut u sigma guard precheck safe r t i j ib jb phase other equal
      exact Prod.ext keys.1 (congrArg₂ Site33.semantic keys.2.1 (congrArg Fin.val keys.2.2))

theorem two_rows_count36s (x : AspisRR.Public) (H : Hash) (state : State) :
    (eval H (rowsCode3 x (fun _ => (0,[])) 0 2 state)).1.length = 6 := by
  rw [rows_two_trace35]
  rfl

theorem semantic_slot_parts36s (x : AspisRR.Public) (H : Hash) (attempt : Nat) (coins : Coins)
    (store : Store) (ready : Ready) (state : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (i : Nat) (e : Bytes × State)
    (slot : (eval H (semanticCode x attempt coins store ready state prior helper pad enc mask)).1[i]? = some e) :
    ((eval H (rowsCode3 x (fun _ => (0,[])) 0 2 state)).1[i]? = some e) ∨
    ∃ hs,
      (eval H (semanticCode x attempt coins store ready state prior helper pad enc mask)).1 =
        (eval H (rowsCode3 x (fun _ => (0,[])) 0 2 state)).1 ++
        (eval H (c2Code3 x (Semantic.c2Input attempt ready hs (fun _ => enc (restrictReady ready))) 18)).1 ++
        (eval H (rowsCode3 x (Semantic.payloads
          (eval H (c2Code3 x (Semantic.c2Input attempt ready hs (fun _ => enc (restrictReady ready))) 18)).2.1
          (mask (restrictReady ready) hs)) 2 13 (stateAfterTwo36s x H state))).1 ∧
      ((6 ≤ i ∧ (eval H (c2Code3 x (Semantic.c2Input attempt ready hs (fun _ => enc (restrictReady ready))) 18)).1[i-6]? = some e) ∨
      (6+PModel.offset 18 19 ≤ i ∧ (eval H (rowsCode3 x (Semantic.payloads
          (eval H (c2Code3 x (Semantic.c2Input attempt ready hs (fun _ => enc (restrictReady ready))) 18)).2.1
          (mask (restrictReady ready) hs)) 2 13 (stateAfterTwo36s x H state))).1[i-(6+PModel.offset 18 19)]? = some e)) := by
  rcases semantic_trace_cases36s x H attempt coins store ready state prior helper pad enc mask with short | ⟨hs,_,long⟩
  · exact Or.inl (by rwa [short] at slot)
  · rw [long,List.append_assoc] at slot
    rcases append_slot_cases36s _ _ i e slot with ⟨_,first⟩ | ⟨ib,later⟩
    · exact Or.inl first
    · rw [two_rows_count36s] at ib later
      refine Or.inr ⟨hs,long,?_⟩
      rcases append_slot_cases36s _ _ (i-6) e later with ⟨_,tree⟩ | ⟨bound,rows⟩
      · exact Or.inl ⟨ib,tree⟩
      · have count : (eval H (c2Code3 x (Semantic.c2Input attempt ready hs (fun _ => enc (restrictReady ready))) 18)).1.length =
            PModel.offset 18 19 := native_tree_count36s x H _ .c2 18
        rw [count] at bound rows
        exact Or.inr ⟨by omega,by simpa only [Nat.sub_sub] using rows⟩

theorem semantic_reached_reads36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (k : Nat) (target : Store) (precheck : publicPrecheck21 s = true) (reached : Reached35 H s 8 0 store k target)
    (ready : Ready) (accepted : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).2.outcome = .Accepted ready) :
    ∀ v ∈ (eval H (semanticProgram35 H (attemptData7 (backbone21 s).data k target) s.publicInput ready s.helper
      (paddingAt14m H (backbone21 s) (padding21 s) (attemptData7 (backbone21 s).data k target))
      (backbone21 s).encodeC2 (backbone21 s).maskSum)).1,
      v ∈ (eval H (honestCallGuarded21 s store)).1 := by
  intro v member
  apply reached_guarded_reads35 H s store k target precheck reached v
  have same := congrArg Prod.fst (ComposeObligations26P.attempt_body26 H s k target)
  dsimp only at same
  rw [same]
  exact semantic_honest_reads35 H _ _ s.history s.helper _ (backbone21 s).encodeC2 (backbone21 s).maskSum
    (backbone21 s).arith4 (backbone21 s).arith5 ready accepted v member

theorem semantic_two_rail36s (x : AspisRR.Public) (H : Hash) (root : Bytes) (c2 : State) (mask : Semantic.Q) :
    railBefore35 H root (semanticRail35 (Semantic.payloads c2 mask)) 2 = stateAfterTwo36s x H (H root) := by
  have state := rows_rail_state35 x H root (Semantic.payloads c2 mask) 0 2
  change (eval H (rowsCode3 x (Semantic.payloads c2 mask) 0 2 (H root))).2.state =
    railBefore35 H root (semanticRail35 (Semantic.payloads c2 mask)) 2 at state
  rw [rows_two_code35 x _ (H root) rfl rfl] at state
  exact state.symm

#check semantic_two_rail36s

theorem fifteen_in_three_segments36s (x : AspisRR.Public) (H : Hash) (state root : State) (mask : Semantic.Q)
    (middle : List (Bytes × State)) :
    ∀ v ∈ (eval H (rowsCode3 x (Semantic.payloads root mask) 0 15 state)).1,
      v ∈ (eval H (rowsCode3 x (fun _ => (0,[])) 0 2 state)).1 ++ middle ++
        (eval H (rowsCode3 x (Semantic.payloads root mask) 2 13 (stateAfterTwo36s x H state))).1 := by
  intro v member
  rw [rows_fifteen_split35,← rows_two_state35] at member
  rcases List.mem_append.mp member with first | last
  · exact List.mem_append_left _ (List.mem_append_left _ first)
  · exact List.mem_append_right _ last


def sourceTranscript36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (target : Store) :=
  let b := backbone21 s
  let d := attemptData7 b.data k target
  afterPrefixResult36s H d s.publicInput s.history s.helper (paddingAt14m H b (padding21 s) d)
    b.encodeC2 b.maskSum (eval H (preludeProgram14m d s.publicInput))

theorem source_semantic_root_reads36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (k : Nat) (target : Store) (precheck : publicPrecheck21 s = true) (reached : Reached35 H s 8 0 store k target)
    (ready : Ready) (q : PreludeSource35 H (attemptData7 (backbone21 s).data k target) s.publicInput ready)
    (accepted : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).2.outcome = .Accepted ready) :
    let d := attemptData7 (backbone21 s).data k target
    let r := eval H (preludeProgram14m d s.publicInput)
    let pad := paddingAt14m H (backbone21 s) (padding21 s) d
    let tree := (eval H (treeCode s.publicInput (input (nonceId d.coins.1) ready) 18)).2
    let prior := r.2.trace.map EEvent.read ++ tree.events.map (fun e => .structured (relocate r.2.trace.length e))
    ∀ v ∈ (eval H (semanticCode s.publicInput (nonceId d.coins.1) d.coins r.2.store ready
      (H (sourceSemanticRoot35 H d s.publicInput ready q)) prior s.helper (Semantic.applyPadding pad)
        (backbone21 s).encodeC2 (backbone21 s).maskSum)).1,
      v ∈ (eval H (honestCallGuarded21 s store)).1 := by
  dsimp only
  intro v member
  apply semantic_reached_reads36s H s store k target precheck reached ready accepted v
  simpa only [semanticProgram35,native_semantic_state35 H _ s.publicInput ready q] using member

#check source_semantic_root_reads36s

attribute [local irreducible] sourceHash35

theorem semantic_rail_slot_point36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) (domain : Set Bytes)
    (p : SemanticRail36s H s store domain) (row n index : Nat) (within : row+n ≤ p.cap) (e : Bytes × State)
    (slot : (eval H (rowsCode3 s.publicInput p.messages row n
      (railBefore35 H (semanticRoot36s p) (semanticRail35 p.messages) row))).1[index]? = some e) :
    ∃ q : PrefixPoint36s H s store domain,
      prefixPointSite36s q = (p.attempt,.semantic (row+index/3) (index%3)) ∧ prefixPointAddress36s q = e.1 := by
  have seen := semantic_all_slots36s s.publicInput H (semanticRoot36s p) p.messages row n index e slot
  refine ⟨.row p (row+index/3) (by omega) ⟨index%3,by omega⟩,rfl,?_⟩
  simpa only [prefixPointAddress36s,semanticAbsorb36s,semanticRowAddress36s,rawPhase36s]
    using (congrArg Prod.fst seen.2).symm

#print axioms semantic_rail_slot_point36s
theorem first_semantic_ordinal36s (i : Nat) (bound : i/3 < 2) :
    Site33.semantic (i/3) (i%3) = site33 .prefixTranscript (2*2^18+i) := by
  let phase : Fin 3 := ⟨i%3,by omega⟩
  have ordinal : 2*2^18+3*(i/3)+phase.val = 2*2^18+i := by dsimp only [phase]; omega
  exact (prefix_first_site36s (i/3) bound phase).symm.trans (congrArg (site33 .prefixTranscript) ordinal)

theorem later_semantic_ordinal36s (i : Nat) (bound : i/3 < 13) :
    Site33.semantic (2+i/3) (i%3) = site33 .prefixTranscript (4*2^18+5+i) := by
  let phase : Fin 3 := ⟨i%3,by omega⟩
  have ordinal : 4*2^18+5+3*(i/3)+phase.val = 4*2^18+5+i := by dsimp only [phase]; omega
  exact (prefix_later_site36s (i/3) bound phase).symm.trans (congrArg (site33 .prefixTranscript) ordinal)

#print axioms first_semantic_ordinal36s
#print axioms later_semantic_ordinal36s

theorem source_first_slot_point36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (precheck : publicPrecheck21 s = true) (k : Nat) (target : Store)
    (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (ready : Ready) (q : PreludeSource35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data k target) s.publicInput ready)
    (accepted : (eval (sourceHash35 s store cut u sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).2.outcome = .Accepted ready)
    (i : Nat) (e : Bytes × State)
    (slot : (eval (sourceHash35 s store cut u sigma) (rowsCode3 s.publicInput (fun _ => (0,[])) 0 2
      (sourceHash35 s store cut u sigma (sourceSemanticRoot35 (sourceHash35 s store cut u sigma)
        (attemptData7 (backbone21 s).data k target) s.publicInput ready q)))).1[i]? = some e) :
    ∃ p : PrefixPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma),
      prefixPointSite36s p = (k,.semantic (i/3) (i%3)) ∧ prefixPointAddress36s p = e.1 := by
  let H := sourceHash35 s store cut u sigma
  let f := sourceFirstRail36s s store cut u sigma precheck k target reached ready q accepted
  have fm : f.messages = (fun _ => (0,[])) := rfl
  have fa : f.attempt = k := rfl
  have native : (eval H (rowsCode3 s.publicInput f.messages 0 2
      (railBefore35 H (semanticRoot36s f) (semanticRail35 f.messages) 0))).1[i]? = some e := by
    rw [fm]
    exact slot
  obtain ⟨p,site,addr⟩ := semantic_rail_slot_point36s H s store _ f 0 2 i (by change 2 ≤ 2; omega) e native
  refine ⟨p,?_,addr⟩
  simpa only [fa,Nat.zero_add] using site

#print axioms source_first_slot_point36s

attribute [local irreducible] forestAddress35 sourceSemanticRoot35 PModel.foldRow

theorem source_semantic_rail_fields36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (precheck : publicPrecheck21 s = true)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (ready : Ready) (q : PreludeSource35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data k target) s.publicInput ready)
    (accepted : (eval (sourceHash35 s store cut u sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).2.outcome = .Accepted ready)
    (messages : Nat → Fin 256 × Bytes) (cap : Nat) (bound : cap ≤ 15)
    (widths : ∀ i, i < cap → (messages i).2.length = semanticPayloadWidth35 i)
    (included : ∀ v ∈ (eval (sourceHash35 s store cut u sigma) (rowsCode3 s.publicInput messages 0 cap
      (sourceHash35 s store cut u sigma (sourceSemanticRoot35 (sourceHash35 s store cut u sigma)
        (attemptData7 (backbone21 s).data k target) s.publicInput ready q)))).1,
      v ∈ (eval (sourceHash35 s store cut u sigma) (honestCallGuarded21 s store)).1) :
    let f := sourceSemanticRail36s s store cut u sigma precheck k target reached ready q accepted messages cap bound widths included
    f.attempt = k ∧ f.messages = messages ∧ f.cap = cap ∧
      semanticRoot36s f = sourceSemanticRoot35 (sourceHash35 s store cut u sigma)
        (attemptData7 (backbone21 s).data k target) s.publicInput ready q := by
  exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms source_semantic_rail_fields36s
attribute [local irreducible] sourceSemanticRail36s

theorem source_first_rail_fields36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (precheck : publicPrecheck21 s = true)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (ready : Ready) (q : PreludeSource35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data k target) s.publicInput ready)
    (accepted : (eval (sourceHash35 s store cut u sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).2.outcome = .Accepted ready) :
    let f := sourceFirstRail36s s store cut u sigma precheck k target reached ready q accepted
    f.attempt = k ∧ semanticRoot36s f = sourceSemanticRoot35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data k target) s.publicInput ready q := by
  exact ⟨rfl,rfl⟩

#print axioms source_first_rail_fields36s
attribute [local irreducible] sourceFirstRail36s

theorem source_c1_forest_fields36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (ready : Ready) (q : PreludeSource35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data k target) s.publicInput ready)
    (accepted : (eval (sourceHash35 s store cut u sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).2.outcome = .Accepted ready) :
    let f := sourceC1Forest36s s store cut u sigma guard precheck k target reached ready q accepted
    f.input = input (nonceId (s.data k).coins.1) ready ∧ f.tree = .c1 ∧ f.source.attempt = k := by
  exact ⟨rfl,rfl,rfl⟩

#print axioms source_c1_forest_fields36s
attribute [local irreducible] sourceC1Forest36s

theorem source_c2_forest_fields36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (ready : Ready) (q : PreludeSource35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data k target) s.publicInput ready) (hs : List Semantic.Q)
    (included : ∀ v ∈ (eval (sourceHash35 s store cut u sigma)
      (c2Code3 s.publicInput (Semantic.c2Input (nonceId (s.data k).coins.1) ready hs
        (fun _ => (backbone21 s).encodeC2 (restrictReady ready))) 18)).1,
      v ∈ (eval (sourceHash35 s store cut u sigma) (honestCallGuarded21 s store)).1) :
    let f := sourceC2Forest36s s store cut u sigma guard precheck c2width k target reached ready q hs included
    f.input = Semantic.c2Input (nonceId (s.data k).coins.1) ready hs
      (fun _ => (backbone21 s).encodeC2 (restrictReady ready)) ∧ f.tree = .c2 ∧ f.source.attempt = k := by
  exact ⟨rfl,rfl,rfl⟩

#print axioms source_c2_forest_fields36s
attribute [local irreducible] sourceC2Forest36s

def c2At36s (x : AspisRR.Public) (attempt : Nat) (ready : Ready) (hs : List Semantic.Q)
    (enc : Semantic.EncodeC2) : Program Bytes State (State × List SEvent) :=
  c2Code3 x (Semantic.c2Input attempt ready hs (fun _ => enc (restrictReady ready))) 18

theorem c2_at_code36s (x : AspisRR.Public) (attempt : Nat) (ready : Ready) (hs : List Semantic.Q)
    (enc : Semantic.EncodeC2) : c2At36s x attempt ready hs enc =
      c2Code3 x (Semantic.c2Input attempt ready hs (fun _ => enc (restrictReady ready))) 18 := rfl

attribute [local irreducible] c2At36s

theorem source_c2_slot_point36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (ready : Ready) (q : PreludeSource35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data k target) s.publicInput ready) (hs : List Semantic.Q)
    (included : ∀ v ∈ (eval (sourceHash35 s store cut u sigma)
      (c2At36s s.publicInput (nonceId (s.data k).coins.1) ready hs (backbone21 s).encodeC2)).1,
      v ∈ (eval (sourceHash35 s store cut u sigma) (honestCallGuarded21 s store)).1)
    (i : Nat) (e : Bytes × State) (slot : (eval (sourceHash35 s store cut u sigma)
      (c2At36s s.publicInput (nonceId (s.data k).coins.1) ready hs (backbone21 s).encodeC2)).1[i]? = some e) :
    ∃ p : PrefixPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma),
      prefixPointSite36s p = (k,treeSite33 1 i) ∧ prefixPointAddress36s p = e.1 := by
  let H := sourceHash35 s store cut u sigma
  let ti := Semantic.c2Input (nonceId (s.data k).coins.1) ready hs (fun _ => (backbone21 s).encodeC2 (restrictReady ready))
  have includedNative : ∀ v ∈ (eval H (c2Code3 s.publicInput ti 18)).1,
      v ∈ (eval H (honestCallGuarded21 s store)).1 := by
    intro v member
    apply included v
    rw [c2_at_code36s]
    exact member
  let f := sourceC2Forest36s s store cut u sigma guard precheck c2width k target reached ready q hs includedNative
  have fields := source_c2_forest_fields36s s store cut u sigma guard precheck c2width k target reached ready q hs includedNative
  have fi : f.input = ti := fields.1
  have ft : f.tree = .c2 := fields.2.1
  have fa : f.source.attempt = k := fields.2.2
  have native : (eval H (nativeTreeCode36s s.publicInput f.input 18 f.tree)).1[i]? = some e := by
    rw [fi,ft]
    rw [c2_at_code36s] at slot
    exact slot
  obtain ⟨p,site,addr⟩ := native_forest_slot36s H s store _ f i e native
  have trees : treeNumber36s f.tree = 1 := congrArg treeNumber36s ft
  have targetSite : (f.source.attempt,treeSite33 (treeNumber36s f.tree) i) = (k,treeSite33 1 i) :=
    Prod.ext fa (congrArg (fun tr => treeSite33 tr i) trees)
  exact ⟨.forest p,site.trans targetSite,addr⟩


#print axioms source_c2_slot_point36s

theorem source_later_slot_point36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (precheck : publicPrecheck21 s = true) (k : Nat) (target : Store)
    (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (ready : Ready) (q : PreludeSource35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data k target) s.publicInput ready)
    (accepted : (eval (sourceHash35 s store cut u sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).2.outcome = .Accepted ready)
    (messages : Nat → Fin 256 × Bytes)
    (widths : ∀ i, i < 15 → (messages i).2.length = semanticPayloadWidth35 i)
    (included : ∀ v ∈ (eval (sourceHash35 s store cut u sigma) (rowsCode3 s.publicInput messages 0 15
      (sourceHash35 s store cut u sigma (sourceSemanticRoot35 (sourceHash35 s store cut u sigma)
        (attemptData7 (backbone21 s).data k target) s.publicInput ready q)))).1,
      v ∈ (eval (sourceHash35 s store cut u sigma) (honestCallGuarded21 s store)).1)
    (i : Nat) (e : Bytes × State) (slot : (eval (sourceHash35 s store cut u sigma) (rowsCode3 s.publicInput messages 2 13
      (railBefore35 (sourceHash35 s store cut u sigma)
        (sourceSemanticRoot35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data k target) s.publicInput ready q)
        (semanticRail35 messages) 2))).1[i]? = some e) :
    ∃ p : PrefixPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma),
      prefixPointSite36s p = (k,.semantic (2+i/3) (i%3)) ∧ prefixPointAddress36s p = e.1 := by
  let H := sourceHash35 s store cut u sigma
  let f := sourceSemanticRail36s s store cut u sigma precheck k target reached ready q accepted messages 15 (by omega) widths included
  have fields := source_semantic_rail_fields36s s store cut u sigma precheck k target reached ready q accepted messages 15 (by omega) widths included
  have fm : f.messages = messages := fields.2.1
  have fa : f.attempt = k := fields.1
  have fr : semanticRoot36s f = sourceSemanticRoot35 H (attemptData7 (backbone21 s).data k target) s.publicInput ready q := fields.2.2.2
  have fc : f.cap = 15 := fields.2.2.1
  have native : (eval H (rowsCode3 s.publicInput f.messages 2 13
      (railBefore35 H (semanticRoot36s f) (semanticRail35 f.messages) 2))).1[i]? = some e := by
    rw [fm,fr]
    exact slot
  obtain ⟨p,site,addr⟩ := semantic_rail_slot_point36s H s store _ f 2 13 i (by rw [fc]) e native
  exact ⟨p,site.trans (Prod.ext fa rfl),addr⟩


#print axioms source_later_slot_point36s

theorem opening_context_shape36s (d : AttemptData) (x : AspisRR.Public) (rs : List (Bytes × State))
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (o : Result4) (m : Material5) (ctx : Context) (seed state : State) (sec : Secrets)
    (secrets : getSecrets d.coins d.available = .ok sec)
    (opened : openingMaterial6 d x rs helper padding enc mask o = some (m,ctx,seed,state)) :
    ctx = ⟨received rs x.pubBytes,
      received rs (ExtraFrame.precommit x.pubBytes d.variant (received rs x.pubBytes) sec.nonce).address,sec.nonce⟩ ∧
      seed = sec.saltSeed := by
  simp only [openingMaterial6,secrets] at opened
  split at opened
  · simp_all only [Except.ok.injEq,Option.some.injEq,Prod.mk.injEq]
    exact ⟨opened.2.1.symm,trivial⟩
  · contradiction

theorem prelude_header_native36s (H : Hash) (d : AttemptData) (x : AspisRR.Public) (sec : Secrets)
    (secrets : getSecrets d.coins d.available = .ok sec) :
    (x.pubBytes,H x.pubBytes) ∈ (eval H (preludeProgram14m d x)).1 ∧
    ((ExtraFrame.precommit x.pubBytes d.variant (H x.pubBytes) sec.nonce).address,
      H (ExtraFrame.precommit x.pubBytes d.variant (H x.pubBytes) sec.nonce).address) ∈
        (eval H (preludeProgram14m d x)).1 := by
  let p := prelude33 0 ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store
  have first : (((0,Block33.statement,0),x.pubBytes),H x.pubBytes) ∈ (eval (nativeLabelHash36s H) p).1 := by
    rw [labelled_prelude_reads36s,secrets]
    exact List.mem_append_left _ List.mem_cons_self
  have second : (((0,Block33.precommit,0),(ExtraFrame.precommit x.pubBytes d.variant (H x.pubBytes) sec.nonce).address),
      H (ExtraFrame.precommit x.pubBytes d.variant (H x.pubBytes) sec.nonce).address) ∈
        (eval (nativeLabelHash36s H) p).1 := by
    rw [labelled_prelude_reads36s,secrets]
    exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have native : (eval H (preludeProgram14m d x)).1 = (eval (nativeLabelHash36s H) p).1.map unlabelRead36s := by
    simpa only [p,erase_prelude33,preludeProgram14m] using (congrArg Prod.fst (erase_eval36s H p))
  constructor <;> rw [native]
  · exact List.mem_map.mpr ⟨_,first,rfl⟩
  · exact List.mem_map.mpr ⟨_,second,rfl⟩

theorem prelude_four_prefix_reads36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (target : Store) :
    ∀ v ∈ (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).1,
      v ∈ (sourcePrefix435 H s k target).1 := by
  intro v member
  rw [source_arithmetic_factor36s]
  exact List.mem_append_left _ (List.mem_append_left _ member)

#print axioms opening_context_shape36s
#print axioms prelude_header_native36s
#print axioms prelude_four_prefix_reads36s

attribute [local irreducible] eval semanticCode semanticProgram35

theorem semantic_program_root_code36s (H : Hash) (d : AttemptData) (x : AspisRR.Public) (ready : Ready)
    (q : PreludeSource35 H d x ready) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    semanticProgram35 H d x ready helper padding enc mask =
      let r := eval H (preludeProgram14m d x)
      let tree := (eval H (treeCode x (input (nonceId d.coins.1) ready) 18)).2
      let prior := r.2.trace.map EEvent.read ++ tree.events.map (fun e => .structured (relocate r.2.trace.length e))
      semanticCode x (nonceId d.coins.1) d.coins r.2.store ready (H (sourceSemanticRoot35 H d x ready q)) prior
        helper (Semantic.applyPadding padding) enc mask := by
  simp only [semanticProgram35,native_semantic_state35 H d x ready q]

#print axioms semantic_program_root_code36s

/-- Primitive slot adapters are supplied separately from this parametric
list-layout proof. No source separation or hash-injectivity premise occurs here. -/
def SemanticPartsLabel36s {P : Type} (k : Nat) (site : P → Nat × Site33) (addr : P → Bytes)
    (i : Nat) (e : Bytes × State) : Prop :=
  (∃ p, i/3 < 2 ∧ site p = (k,.semantic (i/3) (i%3)) ∧ addr p = e.1) ∨
  (∃ p, 6 ≤ i ∧ i-6 < PModel.offset 18 19 ∧ site p = (k,treeSite33 1 (i-6)) ∧ addr p = e.1) ∨
  (∃ p, 6+PModel.offset 18 19 ≤ i ∧ (i-(6+PModel.offset 18 19))/3 < 13 ∧
    site p = (k,.semantic (2+(i-(6+PModel.offset 18 19))/3) ((i-(6+PModel.offset 18 19))%3)) ∧ addr p = e.1)

theorem semantic_layout_points36s {P : Type} (H : Hash) (x : AspisRR.Public) (attempt : Nat) (coins : Coins)
    (store : Store) (ready : Ready) (root : Bytes) (prior : List EEvent) (helper : Semantic.Helper)
    (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (R : List (Bytes × State))
    (k : Nat) (site : P → Nat × Site33) (addr : P → Bytes)
    (lift : ∀ v ∈ (eval H (semanticCode x attempt coins store ready (H root) prior helper pad enc mask)).1, v ∈ R)
    (first : ∀ i e, (eval H (rowsCode3 x (fun _ => (0,[])) 0 2 (H root))).1[i]? = some e →
      ∃ p, site p = (k,.semantic (i/3) (i%3)) ∧ addr p = e.1)
    (second : ∀ hs, (∀ v ∈ (eval H (c2At36s x attempt ready hs enc)).1, v ∈ R) →
      ∀ i e, (eval H (c2At36s x attempt ready hs enc)).1[i]? = some e →
        ∃ p, site p = (k,treeSite33 1 i) ∧ addr p = e.1)
    (later : ∀ messages : Nat → Fin 256 × Bytes,
      (∀ i, i < 15 → (messages i).2.length = semanticPayloadWidth35 i) →
      (∀ v ∈ (eval H (rowsCode3 x messages 0 15 (H root))).1, v ∈ R) →
      ∀ i e, (eval H (rowsCode3 x messages 2 13 (railBefore35 H root (semanticRail35 messages) 2))).1[i]? = some e →
        ∃ p, site p = (k,.semantic (2+i/3) (i%3)) ∧ addr p = e.1)
    (i : Nat) (e : Bytes × State)
    (slot : (eval H (semanticCode x attempt coins store ready (H root) prior helper pad enc mask)).1[i]? = some e) :
    SemanticPartsLabel36s k site addr i e := by
  rcases semantic_slot_parts36s x H attempt coins store ready (H root) prior helper pad enc mask i e slot with
    front | ⟨hs,trace,parts⟩
  · obtain ⟨p,seen,raw⟩ := first i e front
    have bound := slot_bound36s _ i e front
    rw [two_rows_count36s] at bound
    exact Or.inl ⟨p,by omega,seen,raw⟩
  · let ti := Semantic.c2Input attempt ready hs (fun _ => enc (restrictReady ready))
    let messages := Semantic.payloads (eval H (c2Code3 x ti 18)).2.1 (mask (restrictReady ready) hs)
    have c2reads : ∀ v ∈ (eval H (c2At36s x attempt ready hs enc)).1, v ∈ R := by
      intro v member
      apply lift v
      rw [trace]
      apply List.mem_append_left
      apply List.mem_append_right
      simpa only [c2_at_code36s,ti] using member
    rcases parts with ⟨lower,middle⟩ | ⟨lower,back⟩
    · have native : (eval H (c2At36s x attempt ready hs enc)).1[i-6]? = some e := by
        simpa only [c2_at_code36s] using middle
      obtain ⟨p,seen,raw⟩ := second hs c2reads (i-6) e native
      have bound := slot_bound36s _ (i-6) e middle
      have count : (eval H (c2Code3 x ti 18)).1.length = PModel.offset 18 19 := native_tree_count36s x H ti .c2 18
      rw [count] at bound
      exact Or.inr (Or.inl ⟨p,lower,bound,seen,raw⟩)
    · have rows : ∀ v ∈ (eval H (rowsCode3 x messages 0 15 (H root))).1, v ∈ R := by
        intro v member
        apply lift v
        rw [trace]
        exact fifteen_in_three_segments36s x H (H root) _ _ _ v member
      rw [← semantic_two_rail36s x H root (eval H (c2Code3 x ti 18)).2.1 (mask (restrictReady ready) hs)] at back
      let j := i-(6+PModel.offset 18 19)
      obtain ⟨p,seen,raw⟩ := later messages (semantic_prefix_payload_width35 _ _) rows j e back
      have bound := slot_bound36s _ j e back
      rw [semantic_chain_reads36s,chain_reads_count36s _ 3 (semantic_chunk_count36s x H root messages)] at bound
      exact Or.inr (Or.inr ⟨p,lower,by omega,seen,raw⟩)

#print axioms SemanticPartsLabel36s
#print axioms semantic_layout_points36s

theorem native_semantic_layout36s {P : Type} (H : Hash) (d : AttemptData) (x : AspisRR.Public)
    (ready : Ready) (q : PreludeSource35 H d x ready) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (R : List (Bytes × State))
    (k : Nat) (site : P → Nat × Site33) (addr : P → Bytes)
    (lift : ∀ v ∈ (eval H (semanticProgram35 H d x ready helper padding enc mask)).1, v ∈ R)
    (first : ∀ i e, (eval H (rowsCode3 x (fun _ => (0,[])) 0 2 (H (sourceSemanticRoot35 H d x ready q)))).1[i]? = some e →
      ∃ p, site p = (k,.semantic (i/3) (i%3)) ∧ addr p = e.1)
    (second : ∀ hs, (∀ v ∈ (eval H (c2At36s x (nonceId d.coins.1) ready hs enc)).1, v ∈ R) →
      ∀ i e, (eval H (c2At36s x (nonceId d.coins.1) ready hs enc)).1[i]? = some e →
        ∃ p, site p = (k,treeSite33 1 i) ∧ addr p = e.1)
    (later : ∀ messages : Nat → Fin 256 × Bytes,
      (∀ i, i < 15 → (messages i).2.length = semanticPayloadWidth35 i) →
      (∀ v ∈ (eval H (rowsCode3 x messages 0 15 (H (sourceSemanticRoot35 H d x ready q)))).1, v ∈ R) →
      ∀ i e, (eval H (rowsCode3 x messages 2 13 (railBefore35 H (sourceSemanticRoot35 H d x ready q) (semanticRail35 messages) 2))).1[i]? = some e →
        ∃ p, site p = (k,.semantic (2+i/3) (i%3)) ∧ addr p = e.1)
    (i : Nat) (e : Bytes × State)
    (slot : (eval H (semanticProgram35 H d x ready helper padding enc mask)).1[i]? = some e) :
    SemanticPartsLabel36s k site addr i e := by
  delta semanticProgram35 at lift slot
  have state := native_semantic_state35 H d x ready q
  generalize preludeCodeEq : preludeProgram14m d x = preludeCode at lift slot
  generalize treeCodeEq : treeCode x (input (nonceId d.coins.1) ready) 18 = treeCode at lift slot state
  dsimp only at lift slot
  rw [state] at lift slot
  exact semantic_layout_points36s H x (nonceId d.coins.1) d.coins (eval H preludeCode).2.store ready
    (sourceSemanticRoot35 H d x ready q)
    ((eval H preludeCode).2.trace.map EEvent.read ++
      (eval H treeCode).2.events.map (fun event => .structured (relocate (eval H preludeCode).2.trace.length event)))
    helper (Semantic.applyPadding padding) enc mask R k site addr lift first second later i e slot

#print axioms native_semantic_layout36s

theorem source_c2_data_slot_point36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (ready : Ready) (q : PreludeSource35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data k target) s.publicInput ready) (hs : List Semantic.Q)
    (included : ∀ v ∈ (eval (sourceHash35 s store cut u sigma)
      (c2At36s s.publicInput (nonceId (attemptData7 (backbone21 s).data k target).coins.1) ready hs (backbone21 s).encodeC2)).1,
      v ∈ (eval (sourceHash35 s store cut u sigma) (honestCallGuarded21 s store)).1)
    (i : Nat) (e : Bytes × State) (slot : (eval (sourceHash35 s store cut u sigma)
      (c2At36s s.publicInput (nonceId (attemptData7 (backbone21 s).data k target).coins.1) ready hs (backbone21 s).encodeC2)).1[i]? = some e) :
    ∃ p : PrefixPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma),
      prefixPointSite36s p = (k,treeSite33 1 i) ∧ prefixPointAddress36s p = e.1 := by
  let H := sourceHash35 s store cut u sigma
  let d := attemptData7 (backbone21 s).data k target
  have counter : nonceId d.coins.1 = nonceId (s.data k).coins.1 := rfl
  have codes := congrArg (fun n => c2At36s s.publicInput n ready hs (backbone21 s).encodeC2) counter
  have inc : ∀ v ∈ (eval H (c2At36s s.publicInput (nonceId (s.data k).coins.1) ready hs (backbone21 s).encodeC2)).1,
      v ∈ (eval H (honestCallGuarded21 s store)).1 := by
    intro v member
    apply included v
    rw [codes]
    exact member
  have seen : (eval H (c2At36s s.publicInput (nonceId (s.data k).coins.1) ready hs (backbone21 s).encodeC2)).1[i]? = some e :=
    (congrArg (fun program : Program Bytes State (State × List SEvent) => (eval H program).1[i]?) codes).symm.trans slot
  exact source_c2_slot_point36s s store cut u sigma guard precheck c2width k target reached ready q hs inc i e seen

#print axioms source_c2_data_slot_point36s

def openedOfScan36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (p : ScannedAttempt36s H s store) : OpenedAttempt36s H s store :=
  ⟨p.attempt,p.target,p.reached,p.material,p.context,p.seed,p.semanticState,p.opened⟩

def openedOfWeighted36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (p : WeightedAttempt36s H s store) : OpenedAttempt36s H s store :=
  ⟨p.attempt,p.target,p.reached,p.material,p.context,p.seed,p.semanticState,p.opened⟩

def sourceOpeningFirstRail36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State) (precheck : publicPrecheck21 s = true)
    (p : OpenedAttempt36s (sourceHash35 s store cut u sigma) s store) :
    OpeningRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma) :=
  ⟨p,openingMessages35 (sourceHash35 s store cut u sigma) (backbone21 s).arith5 p.material s.variant p.semanticState,
    2,(by omega),opening_messages_width35 _ _ _ _ _,
    source_opening_first_domain35 s store cut u sigma precheck p.attempt p.target p.reached
      p.material p.context p.seed p.semanticState p.opened⟩

def sourceOpeningWeightedRail36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State) (precheck : publicPrecheck21 s = true)
    (p : WeightedAttempt36s (sourceHash35 s store cut u sigma) s store) :
    OpeningRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma) := by
  let H := sourceHash35 s store cut u sigma
  refine ⟨openedOfWeighted36s H s store p,
    openingFourMessages36s H (backbone21 s).arith5 p.material s.publicInput s.variant p.semanticState
      (nonceId (s.data p.attempt).coins.1) p.context p.seed p.weights (fun _ _ => 0),3,(by omega),?_,
    source_weighted_rail_domain36s s store cut u sigma precheck p⟩
  intro i ib
  exact opening_four_messages_width36s H _ _ _ _ _ _ _ _ _ _ i (by omega)

def sourceOpeningFullRail36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State) (precheck : publicPrecheck21 s = true)
    (p : ScannedAttempt36s (sourceHash35 s store cut u sigma) s store) :
    OpeningRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma) :=
  ⟨openedOfScan36s _ s store p,
    openingFourMessages36s (sourceHash35 s store cut u sigma) (backbone21 s).arith5 p.material s.publicInput s.variant p.semanticState
      (nonceId (s.data p.attempt).coins.1) p.context p.seed p.weights p.word,4,(by omega),
    opening_four_messages_width36s _ _ _ _ _ _ _ _ _ _ _,
    source_scanner_rail_domain36s s store cut u sigma precheck p⟩

#print axioms sourceOpeningFirstRail36s
#print axioms sourceOpeningWeightedRail36s
#print axioms sourceOpeningFullRail36s

theorem source_rho_raw_keys36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (p q : ScannedAttempt36s (sourceHash35 s store cut u sigma) s store)
    (positionsP positionsQ : List Nat) (stateP stateQ : State)
    (acceptedP : (scannerReceipt36s (sourceHash35 s store cut u sigma) s store p).outcome = .accepted positionsP stateP)
    (acceptedQ : (scannerReceipt36s (sourceHash35 s store cut u sigma) s store q).outcome = .accepted positionsQ stateQ)
    (a b : Fin 3) (equal : rawPhase36s (sourceHash35 s store cut u sigma) (OpeningFrame5.absorb stateP 32 []).address a =
      rawPhase36s (sourceHash35 s store cut u sigma) (OpeningFrame5.absorb stateQ 32 []).address b) :
    p.attempt = q.attempt ∧ a = b := by
  have wp : 34 ≤ (OpeningFrame5.absorb stateP 32 []).address.length := by rw [source_opening_length35]; simp
  have wq : 34 ≤ (OpeningFrame5.absorb stateQ 32 []).address.length := by rw [source_opening_length35]; simp
  have states := raw_phase_keys36s _ _ _ wp wq a b equal
  have keys := source_rho_phase_keys36s s store cut u sigma guard precheck safe p q positionsP positionsQ stateP stateQ
    acceptedP acceptedQ false false (congrArg (fun st => phaseInput35 st false) states.1)
  exact ⟨keys.1,states.2⟩

theorem source_rho_opening_raw_ne36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (p : ScannedAttempt36s (sourceHash35 s store cut u sigma) s store)
    (q : OpeningRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (positions : List Nat) (state : State)
    (accepted : (scannerReceipt36s (sourceHash35 s store cut u sigma) s store p).outcome = .accepted positions state)
    (i : Nat) (ib : i < q.cap) (a b : Fin 3) :
    rawPhase36s (sourceHash35 s store cut u sigma) (OpeningFrame5.absorb state 32 []).address a ≠
      rawPhase36s (sourceHash35 s store cut u sigma) (openingAbsorb36s q i) b := by
  apply raw_phase_inputs_ne36s _ _ (source_injective35 s store cut u sigma guard safe) _ _
    (source_rho_absorb_domain36s s store cut u sigma precheck p positions state accepted) (q.reads.2 i ib).1
  · rw [source_opening_length35]; simp
  · simp only [openingAbsorb36s,openingRail35,source_opening_length35]; omega
  · intro equal
    have row := opening_row35 _ _ 32 (27+i) [] (q.messages i) (by omega) (by have := q.capBound; omega) equal
    have := q.capBound
    omega

theorem source_rho_semantic_raw_ne36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (p : ScannedAttempt36s (sourceHash35 s store cut u sigma) s store)
    (q : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (positions : List Nat) (state : State)
    (accepted : (scannerReceipt36s (sourceHash35 s store cut u sigma) s store p).outcome = .accepted positions state)
    (i : Nat) (ib : i < q.cap) (a b : Fin 3) :
    rawPhase36s (sourceHash35 s store cut u sigma) (semanticAbsorb36s q i) a ≠
      rawPhase36s (sourceHash35 s store cut u sigma) (OpeningFrame5.absorb state 32 []).address b := by
  apply raw_phase_inputs_ne36s _ _ (source_injective35 s store cut u sigma guard safe) _ _
    (q.reads.2 i ib).1 (source_rho_absorb_domain36s s store cut u sigma precheck p positions state accepted)
  · simp only [semanticAbsorb36s,semanticRail35,semantic_length35]; omega
  · rw [source_opening_length35]; simp
  · exact semantic_opening_absorb_ne36s _ _ i 32 _ _ [] (by have := q.capBound; omega) (by omega) (by omega)

theorem source_scanner_other_raw_ne36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (p : ScannedAttempt36s (sourceHash35 s store cut u sigma) s store)
    (other : Bytes) (member : other ∈ sourceWhole35 s store cut u sigma)
    (kind : Kind35) (shape : Shape35 s.publicInput.pubBytes.length kind other) (different : kind ≠ .open31)
    (width : 34 ≤ other.length) (i : Nat) (ib : i ≤ 8) (a : Bool) (b : Fin 3) :
    phaseInput35 (advanceOrbit35 (sourceHash35 s store cut u sigma)
      (sourceHash35 s store cut u sigma (scannerRoot36s (sourceHash35 s store cut u sigma) s store p)) i) a ≠
      rawPhase36s (sourceHash35 s store cut u sigma) other b := by
  by_cases zero : b.val = 0
  · rw [rawPhase36s,if_pos zero]
    intro equal
    have lengths := congrArg List.length equal
    rw [phase_length36s] at lengths
    omega
  · rw [rawPhase36s,if_neg zero]
    exact source_scanner_other_phase36s s store cut u sigma guard precheck safe p other member kind shape different
      (by omega) i ib a (decide (b.val = 2))

#print axioms source_rho_raw_keys36s
#print axioms source_rho_opening_raw_ne36s
#print axioms source_rho_semantic_raw_ne36s
#print axioms source_scanner_other_raw_ne36s

theorem source_semantic_methods36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (ready : Ready) (q : PreludeSource35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data k target) s.publicInput ready)
    (accepted : (eval (sourceHash35 s store cut u sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).2.outcome = .Accepted ready)
 :
    let H := sourceHash35 s store cut u sigma
    let root := sourceSemanticRoot35 H (attemptData7 (backbone21 s).data k target) s.publicInput ready q
    let R := (eval H (honestCallGuarded21 s store)).1
    let P := PrefixPoint36s H s store (sourceWhole35 s store cut u sigma)
    (∀ i e, (eval H (rowsCode3 s.publicInput (fun _ => (0,[])) 0 2 (H root))).1[i]? = some e →
      ∃ p : P, prefixPointSite36s p = (k,.semantic (i/3) (i%3)) ∧ prefixPointAddress36s p = e.1) ∧
    (∀ hs, (∀ v ∈ (eval H (c2At36s s.publicInput (nonceId (attemptData7 (backbone21 s).data k target).coins.1)
      ready hs (backbone21 s).encodeC2)).1, v ∈ R) →
      ∀ i e, (eval H (c2At36s s.publicInput (nonceId (attemptData7 (backbone21 s).data k target).coins.1)
        ready hs (backbone21 s).encodeC2)).1[i]? = some e →
        ∃ p : P, prefixPointSite36s p = (k,treeSite33 1 i) ∧ prefixPointAddress36s p = e.1) ∧
    (∀ messages : Nat → Fin 256 × Bytes,
      (∀ i, i < 15 → (messages i).2.length = semanticPayloadWidth35 i) →
      (∀ v ∈ (eval H (rowsCode3 s.publicInput messages 0 15 (H root))).1, v ∈ R) →
      ∀ i e, (eval H (rowsCode3 s.publicInput messages 2 13 (railBefore35 H root (semanticRail35 messages) 2))).1[i]? = some e →
        ∃ p : P, prefixPointSite36s p = (k,.semantic (2+i/3) (i%3)) ∧ prefixPointAddress36s p = e.1) := by
  exact ⟨source_first_slot_point36s s store cut u sigma precheck k target reached ready q accepted,
    source_c2_data_slot_point36s s store cut u sigma guard precheck c2width k target reached ready q,
    source_later_slot_point36s s store cut u sigma precheck k target reached ready q accepted⟩

#print axioms source_semantic_methods36s

theorem source_semantic_layout36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (ready : Ready) (q : PreludeSource35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data k target) s.publicInput ready)
    (accepted : (eval (sourceHash35 s store cut u sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).2.outcome = .Accepted ready)

    (localStore : Store) (prior : List EEvent) (pad : Semantic.Pad) (coins : Coins)
    (lift : ∀ v ∈ (eval (sourceHash35 s store cut u sigma)
      (semanticCode s.publicInput (nonceId (attemptData7 (backbone21 s).data k target).coins.1) coins localStore ready
        (sourceHash35 s store cut u sigma (sourceSemanticRoot35 (sourceHash35 s store cut u sigma)
          (attemptData7 (backbone21 s).data k target) s.publicInput ready q)) prior s.helper pad
        (backbone21 s).encodeC2 (backbone21 s).maskSum)).1,
      v ∈ (eval (sourceHash35 s store cut u sigma) (honestCallGuarded21 s store)).1) :
    ∀ (i : Nat) (e : Bytes × State),
      (eval (sourceHash35 s store cut u sigma)
        (semanticCode s.publicInput (nonceId (attemptData7 (backbone21 s).data k target).coins.1) coins localStore ready
          (sourceHash35 s store cut u sigma (sourceSemanticRoot35 (sourceHash35 s store cut u sigma)
            (attemptData7 (backbone21 s).data k target) s.publicInput ready q)) prior s.helper pad
          (backbone21 s).encodeC2 (backbone21 s).maskSum)).1[i]? = some e →
      SemanticPartsLabel36s (P := PrefixPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
        k prefixPointSite36s prefixPointAddress36s i e := by
  have methods := source_semantic_methods36s s store cut u sigma guard precheck c2width k target reached ready q accepted
  exact semantic_layout_points36s (P := PrefixPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (sourceHash35 s store cut u sigma) s.publicInput (nonceId (attemptData7 (backbone21 s).data k target).coins.1) coins
    localStore ready (sourceSemanticRoot35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data k target) s.publicInput ready q) prior s.helper pad
    (backbone21 s).encodeC2 (backbone21 s).maskSum (eval (sourceHash35 s store cut u sigma) (honestCallGuarded21 s store)).1
    k prefixPointSite36s prefixPointAddress36s lift methods.1 methods.2.1 methods.2.2

#print axioms source_semantic_layout36s

theorem source_semantic_classify36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (ready : Ready) (q : PreludeSource35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data k target) s.publicInput ready)
    (accepted : (eval (sourceHash35 s store cut u sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).2.outcome = .Accepted ready)
    (i : Nat) (e : Bytes × State)
    (slot : (eval (sourceHash35 s store cut u sigma) (semanticProgram35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data k target) s.publicInput ready s.helper
      (paddingAt14m (sourceHash35 s store cut u sigma) (backbone21 s) (padding21 s)
        (attemptData7 (backbone21 s).data k target)) (backbone21 s).encodeC2 (backbone21 s).maskSum)).1[i]? = some e) :
    SemanticPartsLabel36s (P := PrefixPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
      k prefixPointSite36s prefixPointAddress36s i e := by
  have methods := source_semantic_methods36s s store cut u sigma guard precheck c2width k target reached ready q accepted
  exact native_semantic_layout36s (P := PrefixPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data k target) s.publicInput ready q s.helper
    (paddingAt14m (sourceHash35 s store cut u sigma) (backbone21 s) (padding21 s)
      (attemptData7 (backbone21 s).data k target)) (backbone21 s).encodeC2 (backbone21 s).maskSum
    (eval (sourceHash35 s store cut u sigma) (honestCallGuarded21 s store)).1 k prefixPointSite36s prefixPointAddress36s
    (semantic_reached_reads36s (sourceHash35 s store cut u sigma) s store k target precheck reached ready accepted)
    methods.1 methods.2.1 methods.2.2 i e slot

#print axioms source_semantic_classify36s

attribute [local irreducible] afterAlpha06 afterTree6 finishQuery6 queryCode5

def openingFront36s {C : Type} (H : Hash) (a : Arith5 C) (m : Material5) (variant : Fin 256) (state : State) : List (Bytes × State) :=
  let root := (OpeningFrame5.start variant state).address
  (root,H root)::(eval H (openingRowsCode35 (openingMessages35 H a m variant state) 0 2 (H root))).1

theorem opening_front_count36s {C : Type} (H : Hash) (a : Arith5 C) (m : Material5) (variant : Fin 256) (state : State) :
    (openingFront36s H a m variant state).length = 7 := by
  rw [openingFront36s,List.length_cons]
  have reads := opening_chain_reads36s H (OpeningFrame5.start variant state).address (openingMessages35 H a m variant state) 0 2
  simp only [railBefore35] at reads
  rw [reads]
  rw [chain_reads_count36s _ 3 (opening_chunk_count36s H _ _)]

theorem opening_front_trace36s {C : Type} (H : Hash) (a : Arith5 C) (m : Material5) (x : AspisRR.Public)
    (variant : Fin 256) (state : State) (attempt : Nat) (ctx : Context) (seed : State) (supported : variant = 2) :
    (eval H (openingCode a m x variant state attempt ctx seed)).1 =
      openingFront36s H a m variant state ++
      (match a.weights (restrictMaterial5 m) (ordinarySample5 (openingStem35 H a m variant state).2.1.squeezed) with
       | none => []
       | some w => (openingB035 H a m variant state w).reads ++
          (eval H (afterAlpha06 a (restrictMaterial5 m) x attempt ctx seed
            (openingStem35 H a m variant state).1 w (openingStem35 H a m variant state).2.2
            (openingB035 H a m variant state w))).1) := by
  simp only [openingCode,show ¬ variant ≠ 2 by simpa using supported,ite_false,eval,eval_bind,
    blockCode5_eval,openingFront36s,openingRowsCode35,openingMessages35,openingStem35,openingB035,
    show (0 : Nat) = 0 from rfl,show (1 : Nat) ≠ 0 by omega,ite_true,List.append_nil,List.cons_append,List.nil_append]
  split <;> rename_i hcase <;> simp only [hcase,eval,eval_bind,blockCode5_eval,List.append_nil,List.append_assoc,Nat.add_zero,Nat.reduceAdd]

theorem record_two_reads36s {A B O : Type} (H : Hash) (p : Program Bytes State A)
    (q : A → Program Bytes State B) (f : (List (Bytes × State) × A) → B → Program Bytes State O) :
    (eval H (bind (record p) (fun r => bind (q r.2) (f r)))).1 =
      (eval H p).1 ++ (eval H (q (eval H p).2)).1 ++
        (eval H (f ((eval H p).1,(eval H p).2) (eval H (q (eval H p).2)).2)).1 := by
  simp only [eval_bind,record_eval,List.append_assoc]

#print axioms record_two_reads36s

theorem opening_native_closed_reads36s {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (variant : Fin 256) (state : State) (attempt : Nat) (ctx : Context) (seed : State) :
    (eval H (openingCode a m x variant state attempt ctx seed)).1 =
      (closedOpening6 a m x H variant state attempt ctx seed).reads x := by
  exact congrArg Prod.fst (openingCode_eval a m x H variant state attempt ctx seed)

#print axioms opening_native_closed_reads36s

theorem opening_tree_trace36s {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (q w : Vector5 256) (x : AspisRR.Public) (b0 : Block5) (o : OpeningResult6) (tree : State × List SEvent) :
    (eval H (afterTree6 a m q w x b0 o tree)).1 =
      let b1 := blockAnswers5 H b0.advanced 30 (bytes tree.1 ++ (a.encode (a.round q w)).1)
      let fm := a.fold q (ordinarySample5 b1.squeezed) false
      let newer := {o with tree := tree.2,second := some b1,finalMessage := some fm}
      b1.reads ++ (queryAnswers5 H b1.advanced (a.encode fm).1).reads ++
        (eval H (finishQuery6 newer (queryAnswers5 H b1.advanced (a.encode fm).1))).1 := by
  simp only [afterTree6,eval_bind,blockCode5_eval,queryCode5_eval,List.append_assoc]

theorem opening_finish_trace36s (H : Hash) (o : OpeningResult6) (q : QueryReceipt5) :
    (eval H (finishQuery6 o q)).1 = match q.outcome with
      | .exhausted _ => []
      | .accepted _ state => (blockAnswers5 H state 32 []).reads := by
  simp only [finishQuery6]
  split <;> rename_i hcase <;> simp only [hcase,eval,eval_bind,blockCode5_eval,List.append_nil]

theorem query_native_count36s (H : Hash) (state : State) (payload : Bytes) :
    (eval H (queryCode5 state payload)).1.length = 17 := by
  simp only [queryCode5_eval,queryAnswers5,QueryReceipt5.reads,List.length_cons]
  rw [flatmap_fixed_count36s _ 2 (fun p : Pair5 => by rfl),pairsAnswers5_length]


theorem opening_all_slots36s (H : Hash) (root : Bytes)
    (messages : Nat → Bytes) (row n index : Nat) (e : Bytes × State)
    (slot : (eval H (openingRowsCode35 messages row n (railBefore35 H root (openingRail35 messages) row))).1[index]? = some e) :
    index/3 < n ∧ e = (openingRowAddress36s H root messages (row+index/3) ⟨index%3,by omega⟩,
      H (openingRowAddress36s H root messages (row+index/3) ⟨index%3,by omega⟩)) := by
  have bound := slot_bound36s _ index e slot
  rw [opening_chain_reads36s,chain_reads_count36s _ 3 (opening_chunk_count36s H root messages)] at bound
  have ib : index/3 < n := by omega
  have native := opening_chain_slot36s H root messages row n (index/3) ib ⟨index%3,by omega⟩
  rw [show 3*(index/3)+(⟨index%3,by omega⟩ : Fin 3).val = index by change 3*(index/3)+index%3=index; omega] at native
  exact ⟨ib,Option.some.inj (slot.symm.trans native)⟩

#print axioms opening_all_slots36s

structure OpeningRowPoint36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) (domain : Set Bytes) where
  rail : OpeningRail36s H s store domain
  row : Nat
  bound : row < rail.cap
  phase : Fin 3

def openingRowSite36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : OpeningRowPoint36s H s store domain) : Nat × Site33 :=
  (p.rail.source.attempt,.opening (27+p.row) p.phase.val)

def openingPointAddress36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : OpeningRowPoint36s H s store domain) : Bytes := rawPhase36s H (openingAbsorb36s p.rail p.row) p.phase

theorem opening_rail_slot_point36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) (domain : Set Bytes)
    (p : OpeningRail36s H s store domain) (row n index : Nat) (within : row+n ≤ p.cap) (e : Bytes × State)
    (slot : (eval H (openingRowsCode35 p.messages row n
      (railBefore35 H (OpeningFrame5.start s.variant p.source.semanticState).address (openingRail35 p.messages) row))).1[index]? = some e) :
    ∃ q : OpeningRowPoint36s H s store domain,
      openingRowSite36s q = (p.source.attempt,.opening (27+(row+index/3)) (index%3)) ∧ openingPointAddress36s q = e.1 := by
  have seen := opening_all_slots36s H (OpeningFrame5.start s.variant p.source.semanticState).address p.messages row n index e slot
  refine ⟨⟨p,row+index/3,by omega,⟨index%3,by omega⟩⟩,rfl,?_⟩
  simpa only [openingPointAddress36s,openingAbsorb36s,openingRowAddress36s,rawPhase36s]
    using (congrArg Prod.fst seen.2).symm

theorem source_opening_point_keys36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (p q : OpeningRowPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (equal : openingPointAddress36s p = openingPointAddress36s q) : openingRowSite36s p = openingRowSite36s q := by
  obtain ⟨attempt,row,phase⟩ := source_opening_raw_keys36s s store cut u sigma guard precheck safe
    p.rail q.rail p.row q.row p.bound q.bound p.phase q.phase equal
  exact Prod.ext attempt (congrArg₂ (fun i (j : Fin 3) => Site33.opening (27+i) j.val) row phase)

#print axioms opening_rail_slot_point36s
#print axioms source_opening_point_keys36s

theorem query_all_slots36s (H : Hash) (state : State) (payload : Bytes) (i : Nat) (e : Bytes × State)
    (slot : (eval H (queryCode5 state payload)).1[i]? = some e) :
    (i = 0 ∧ e.1 = (OpeningFrame5.absorb state 31 payload).address) ∨
    (∃ j advance, j < 8 ∧ i = 1+2*j+(if advance then 1 else 0) ∧
      e.1 = phaseInput35 (advanceOrbit35 H (H (OpeningFrame5.absorb state 31 payload).address) j) advance) := by
  have bound := slot_bound36s _ i e slot
  rw [query_native_count36s] at bound
  by_cases zero : i = 0
  · subst i
    have same := Option.some.inj (slot.symm.trans (query_root_slot36s H state payload))
    exact Or.inl ⟨rfl,congrArg Prod.fst same⟩
  · let j := (i-1)/2
    let advance := decide ((i-1)%2=1)
    have jb : j < 8 := by dsimp only [j]; omega
    have ordinal : i = 1+2*j+(if advance then 1 else 0) := by
      dsimp only [j,advance]
      split_ifs with h
      · have remainder : (i-1)%2=1 := of_decide_eq_true h
        omega
      · have remainder : (i-1)%2≠1 := of_decide_eq_false (Bool.eq_false_iff.mpr h)
        omega
    have native := query_pair_slot36s H state payload j jb advance
    rw [← ordinal] at native
    exact Or.inr ⟨j,advance,jb,ordinal,congrArg Prod.fst (Option.some.inj (slot.symm.trans native))⟩

inductive QueryPoint36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) where
  | root (p : ScannedAttempt36s H s store)
  | pair (p : ScannedAttempt36s H s store) (index : Nat) (bound : index < 8) (advance : Bool)

def queryPointSite36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} : QueryPoint36s H s store → Nat × Site33
  | .root p => (p.attempt,.queryAbsorb)
  | .pair p i _ phase => (p.attempt,.queryPair i (if phase then 1 else 0))

def queryPointAddress36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} : QueryPoint36s H s store → Bytes
  | .root p => scannerRoot36s H s store p
  | .pair p i _ phase => phaseInput35 (advanceOrbit35 H (H (scannerRoot36s H s store p)) i) phase

theorem source_query_point_keys36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (p q : QueryPoint36s (sourceHash35 s store cut u sigma) s store)
    (equal : queryPointAddress36s p = queryPointAddress36s q) : queryPointSite36s p = queryPointSite36s q := by
  have width (r : ScannedAttempt36s (sourceHash35 s store cut u sigma) s store) :
      (scannerRoot36s (sourceHash35 s store cut u sigma) s store r).length = 2086 := by
    rw [scannerRoot36s,source_opening_length35]
    simp only [scannerQuery36s,sourceQuery35,opening_query_width35]
  cases p with
  | root p =>
    cases q with
    | root q => exact Prod.ext (source_scanner_root_key36s s store cut u sigma guard precheck safe p q equal) rfl
    | pair q j jb b =>
      have lengths := congrArg List.length equal
      change (scannerRoot36s _ s store p).length = (phaseInput35 _ b).length at lengths
      rw [width,phase_length36s] at lengths
      omega
  | pair p i ib a =>
    cases q with
    | root q =>
      have lengths := congrArg List.length equal
      change (phaseInput35 _ a).length = (scannerRoot36s _ s store q).length at lengths
      rw [width,phase_length36s] at lengths
      omega
    | pair q j jb b =>
      obtain ⟨attempt,index,phase⟩ := source_scanner_pairs_key36s s store cut u sigma guard precheck safe
        p q i j (by omega) (by omega) a b equal
      exact Prod.ext attempt (congrArg₂ (fun n (b : Bool) => Site33.queryPair n (if b then 1 else 0)) index phase)

#print axioms query_all_slots36s
#print axioms source_query_point_keys36s

theorem scanner_slot_point36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (p : ScannedAttempt36s H s store) (i : Nat) (e : Bytes × State)
    (slot : (eval H (queryCode5 (scannerQuery36s H s store p).1 (scannerQuery36s H s store p).2)).1[i]? = some e) :
    ∃ q : QueryPoint36s H s store,
      queryPointSite36s q = (p.attempt,site33 .opening (12+4*2^18+i)) ∧ queryPointAddress36s q = e.1 := by
  rcases query_all_slots36s H _ _ i e slot with ⟨zero,raw⟩ | ⟨j,phase,bound,ordinal,raw⟩
  · subst i
    refine ⟨.root p,?_,raw.symm⟩
    exact congrArg (fun st => (p.attempt,st)) (by simpa only [Nat.add_zero] using opening_query_site36s.symm)
  · refine ⟨.pair p j bound phase,?_,raw.symm⟩
    have codec := (opening_pair_site36s j bound phase).symm
    have offset : 13+4*2^18+2*j+(if phase then 1 else 0) = 12+4*2^18+i := by omega
    exact congrArg (fun st => (p.attempt,st)) (codec.trans (congrArg (site33 .opening) offset))

#print axioms scanner_slot_point36s

theorem block_phase_slot36s (H : Hash) (state : State) (row : Nat) (payload : Bytes) (phase : Fin 3) :
    (eval H (blockCode5 state row payload)).1[phase.val]? =
      some (rawPhase36s H (OpeningFrame5.absorb state row payload).address phase,
        H (rawPhase36s H (OpeningFrame5.absorb state row payload).address phase)) := by
  rw [blockCode5_eval]
  fin_cases phase <;> rfl

theorem block_all_slots36s (H : Hash) (state : State) (row : Nat) (payload : Bytes) (i : Nat) (e : Bytes × State)
    (slot : (eval H (blockCode5 state row payload)).1[i]? = some e) :
    ∃ phase : Fin 3, phase.val = i ∧ e.1 = rawPhase36s H (OpeningFrame5.absorb state row payload).address phase := by
  have bound := slot_bound36s _ i e slot
  have count : (eval H (blockCode5 state row payload)).1.length = 3 := by rw [blockCode5_eval]; rfl
  rw [count] at bound
  let phase : Fin 3 := ⟨i,bound⟩
  have native := block_phase_slot36s H state row payload phase
  exact ⟨phase,rfl,congrArg Prod.fst (Option.some.inj (slot.symm.trans native))⟩

structure RhoPoint36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) where
  source : ScannedAttempt36s H s store
  positions : List Nat
  state : State
  accepted : (scannerReceipt36s H s store source).outcome = .accepted positions state
  phase : Fin 3

def rhoPointSite36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (p : RhoPoint36s H s store) : Nat × Site33 := (p.source.attempt,.opening 32 p.phase.val)

def rhoPointAddress36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (p : RhoPoint36s H s store) : Bytes := rawPhase36s H (OpeningFrame5.absorb p.state 32 []).address p.phase

theorem rho_slot_point36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (p : ScannedAttempt36s H s store) (positions : List Nat) (state : State)
    (accepted : (scannerReceipt36s H s store p).outcome = .accepted positions state) (i : Nat) (e : Bytes × State)
    (slot : (eval H (blockCode5 state 32 [])).1[i]? = some e) :
    ∃ q : RhoPoint36s H s store,
      rhoPointSite36s q = (p.attempt,site33 .opening (29+4*2^18+i)) ∧ rhoPointAddress36s q = e.1 := by
  obtain ⟨phase,ordinal,raw⟩ := block_all_slots36s H state 32 [] i e slot
  refine ⟨⟨p,positions,state,accepted,phase⟩,?_,raw.symm⟩
  exact congrArg (fun st => (p.attempt,st)) ((opening_rho_site36s phase).symm.trans
    (congrArg (fun n => site33 .opening (29+4*2^18+n)) ordinal))

theorem source_rho_point_keys36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (p q : RhoPoint36s (sourceHash35 s store cut u sigma) s store)
    (equal : rhoPointAddress36s p = rhoPointAddress36s q) : rhoPointSite36s p = rhoPointSite36s q := by
  obtain ⟨attempt,phase⟩ := source_rho_raw_keys36s s store cut u sigma guard precheck safe p.source q.source
    p.positions q.positions p.state q.state p.accepted q.accepted p.phase q.phase equal
  exact Prod.ext attempt (congrArg (fun phase : Fin 3 => Site33.opening 32 phase.val) phase)

#print axioms block_all_slots36s
#print axioms rho_slot_point36s
#print axioms source_rho_point_keys36s

def queryPointKind36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} : QueryPoint36s H s store → Kind35
  | .root _ => .open31
  | .pair _ _ _ phase => if phase then .advance else .squeeze

theorem scanner_root_shape36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (p : ScannedAttempt36s H s store) : Shape35 s.publicInput.pubBytes.length .open31 (scannerRoot36s H s store p) := by
  apply source_opening_shape35 _ _ 31 _ (by omega) (by omega)
  exact opening_query_width35 H (backbone21 s).arith5 p.material s.publicInput s.variant p.semanticState
    (nonceId (s.data p.attempt).coins.1) p.context p.seed p.weights p.word

theorem query_point_shape36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (p : QueryPoint36s H s store) : Shape35 s.publicInput.pubBytes.length (queryPointKind36s p) (queryPointAddress36s p) := by
  cases p with
  | root p => exact scanner_root_shape36s H s store p
  | pair p i ib phase => cases phase <;> first | exact squeeze_shape35 _ _ | exact advance_shape35 _ _

def openingPointKind36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : OpeningRowPoint36s H s store domain) : Kind35 := rawPhaseKind36s (openingKind35 (27+p.row)) p.phase

theorem opening_point_shape36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) (domain : Set Bytes)
    (p : OpeningRowPoint36s H s store domain) : Shape35 s.publicInput.pubBytes.length (openingPointKind36s p) (openingPointAddress36s p) := by
  apply raw_phase_shape36s
  apply source_opening_shape35 _ _ _ _ (by omega) (by have := p.rail.capBound; have := p.bound; omega)
  exact p.rail.payloadWidth p.row p.bound

theorem rho_point_shape36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (p : RhoPoint36s H s store) : Shape35 s.publicInput.pubBytes.length (rawPhaseKind36s .open32 p.phase) (rhoPointAddress36s p) := by
  apply raw_phase_shape36s
  exact source_opening_shape35 _ _ 32 [] (by omega) (by omega) rfl

theorem source_query_rho_ne36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (p : QueryPoint36s (sourceHash35 s store cut u sigma) s store)
    (q : RhoPoint36s (sourceHash35 s store cut u sigma) s store) : queryPointAddress36s p ≠ rhoPointAddress36s q := by
  cases p with
  | root p =>
    apply different_kinds35 _ (public_guard35 s.publicInput guard).1 _ _ _ _
      (scanner_root_shape36s _ s store p) (rho_point_shape36s _ s store q)
    unfold rawPhaseKind36s
    split_ifs <;> decide
  | pair p i ib phase =>
    exact source_scanner_other_raw_ne36s s store cut u sigma guard precheck safe p
      (OpeningFrame5.absorb q.state 32 []).address
      (source_rho_absorb_domain36s s store cut u sigma precheck q.source q.positions q.state q.accepted)
      .open32 (source_opening_shape35 _ _ 32 [] (by omega) (by omega) rfl) (by decide)
      (by rw [source_opening_length35]; simp) i (by omega) phase q.phase

theorem source_opening_rho_ne36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (p : OpeningRowPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : RhoPoint36s (sourceHash35 s store cut u sigma) s store) : openingPointAddress36s p ≠ rhoPointAddress36s q := by
  exact (source_rho_opening_raw_ne36s s store cut u sigma guard precheck safe q.source p.rail q.positions q.state
    q.accepted p.row p.bound q.phase p.phase).symm

#print axioms query_point_shape36s
#print axioms opening_point_shape36s
#print axioms rho_point_shape36s
#print axioms source_query_rho_ne36s
#print axioms source_opening_rho_ne36s

theorem opening_row_kind_not_query36s (i : Nat) (bound : i < 4) : openingKind35 (27+i) ≠ .open31 := by
  unfold openingKind35
  split_ifs <;> try decide
  omega

theorem source_opening_query_ne36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (p : OpeningRowPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : QueryPoint36s (sourceHash35 s store cut u sigma) s store) : openingPointAddress36s p ≠ queryPointAddress36s q := by
  have rowBound : p.row < 4 := lt_of_lt_of_le p.bound p.rail.capBound
  cases q with
  | root q =>
    apply different_kinds35 _ (public_guard35 s.publicInput guard).1 _ _ _ _
      (opening_point_shape36s _ s store _ p) (scanner_root_shape36s _ s store q)
    unfold openingPointKind36s rawPhaseKind36s
    split_ifs
    · exact opening_row_kind_not_query36s p.row rowBound
    · decide
    · decide
  | pair q i ib phase =>
    exact (source_scanner_other_raw_ne36s s store cut u sigma guard precheck safe q (openingAbsorb36s p.rail p.row)
      (p.rail.reads.2 p.row p.bound).1 (openingKind35 (27+p.row))
      (source_opening_shape35 _ _ _ _ (by omega) (by omega) (p.rail.payloadWidth p.row p.bound))
      (opening_row_kind_not_query36s p.row rowBound)
      (by simp only [openingAbsorb36s,openingRail35,source_opening_length35]; omega) i (by omega) phase p.phase).symm

inductive OpeningTailPoint36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) (domain : Set Bytes) where
  | row (p : OpeningRowPoint36s H s store domain)
  | query (p : QueryPoint36s H s store)
  | rho (p : RhoPoint36s H s store)

def openingTailSite36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes} :
    OpeningTailPoint36s H s store domain → Nat × Site33
  | .row p => openingRowSite36s p
  | .query p => queryPointSite36s p
  | .rho p => rhoPointSite36s p

def openingTailAddress36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes} :
    OpeningTailPoint36s H s store domain → Bytes
  | .row p => openingPointAddress36s p
  | .query p => queryPointAddress36s p
  | .rho p => rhoPointAddress36s p

theorem source_opening_tail_keys36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (p q : OpeningTailPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (equal : openingTailAddress36s p = openingTailAddress36s q) : openingTailSite36s p = openingTailSite36s q := by
  cases p with
  | row p =>
    cases q with
    | row q => exact source_opening_point_keys36s s store cut u sigma guard precheck safe p q equal
    | query q => exact False.elim (source_opening_query_ne36s s store cut u sigma guard precheck safe p q equal)
    | rho q => exact False.elim (source_opening_rho_ne36s s store cut u sigma guard precheck safe p q equal)
  | query p =>
    cases q with
    | row q => exact False.elim (source_opening_query_ne36s s store cut u sigma guard precheck safe q p equal.symm)
    | query q => exact source_query_point_keys36s s store cut u sigma guard precheck safe p q equal
    | rho q => exact False.elim (source_query_rho_ne36s s store cut u sigma guard precheck safe p q equal)
  | rho p =>
    cases q with
    | row q => exact False.elim (source_opening_rho_ne36s s store cut u sigma guard precheck safe q p equal.symm)
    | query q => exact False.elim (source_query_rho_ne36s s store cut u sigma guard precheck safe q p equal.symm)
    | rho q => exact source_rho_point_keys36s s store cut u sigma guard precheck safe p q equal

#print axioms source_opening_query_ne36s
#print axioms source_opening_tail_keys36s

theorem semantic_parts_site36s {P : Type} (k : Nat) (site : P → Nat × Site33) (addr : P → Bytes)
    (i : Nat) (e : Bytes × State) (parts : SemanticPartsLabel36s k site addr i e) :
    ∃ p, site p = (k,site33 .prefixTranscript (2*2^18+i)) ∧ addr p = e.1 := by
  rcases parts with ⟨p,bound,seen,raw⟩ | ⟨p,lower,bound,seen,raw⟩ | ⟨p,lower,bound,seen,raw⟩
  · exact ⟨p,seen.trans (congrArg (fun st => (k,st)) (first_semantic_ordinal36s i bound)),raw⟩
  · have codec := (prefix_c2_site36s (i-6) bound).symm
    have ordinal : 2*2^18+6+(i-6) = 2*2^18+i := by omega
    have st : treeSite33 1 (i-6) = site33 .prefixTranscript (2*2^18+i) :=
      codec.trans (congrArg (site33 .prefixTranscript) ordinal)
    exact ⟨p,seen.trans (congrArg (fun st => (k,st)) st),raw⟩
  · have codec := later_semantic_ordinal36s (i-(6+PModel.offset 18 19)) bound
    have count := height18_count36s
    have ordinal : 4*2^18+5+(i-(6+PModel.offset 18 19)) = 2*2^18+i := by omega
    have st := codec.trans (congrArg (site33 .prefixTranscript) ordinal)
    exact ⟨p,seen.trans (congrArg (fun st => (k,st)) st),raw⟩

#print axioms semantic_parts_site36s

theorem source_semantic_slot_point36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (ready : Ready) (q : PreludeSource35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data k target) s.publicInput ready)
    (accepted : (eval (sourceHash35 s store cut u sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).2.outcome = .Accepted ready)
    (i : Nat) (e : Bytes × State)
    (slot : (eval (sourceHash35 s store cut u sigma) (semanticProgram35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data k target) s.publicInput ready s.helper
      (paddingAt14m (sourceHash35 s store cut u sigma) (backbone21 s) (padding21 s)
        (attemptData7 (backbone21 s).data k target)) (backbone21 s).encodeC2 (backbone21 s).maskSum)).1[i]? = some e) :
    ∃ p : PrefixPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma),
      prefixPointSite36s p = (k,site33 .prefixTranscript (2*2^18+i)) ∧ prefixPointAddress36s p = e.1 := by
  exact semantic_parts_site36s k prefixPointSite36s prefixPointAddress36s i e
    (source_semantic_classify36s s store cut u sigma guard precheck c2width k target reached ready q accepted i e slot)

#print axioms source_semantic_slot_point36s

theorem source_prefix_slot_point36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (i : Nat) (e : Bytes × State)
    (slot : (sourceTranscript36s (sourceHash35 s store cut u sigma) s k target).1[i]? = some e) :
    ∃ p : PrefixPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma),
      prefixPointSite36s p = (k,site33 .prefixTranscript i) ∧ prefixPointAddress36s p = e.1 := by
  let H := sourceHash35 s store cut u sigma
  let d := attemptData7 (backbone21 s).data k target
  let r := eval H (preludeProgram14m d s.publicInput)
  let pad := paddingAt14m H (backbone21 s) (padding21 s) d
  change (afterPrefixResult36s H d s.publicInput s.history s.helper pad (backbone21 s).encodeC2
    (backbone21 s).maskSum r).1[i]? = some e at slot
  cases outcome : r.2.outcome with
  | Rejected why =>
    have noReads := prefix_rejected_reads36s H d s.publicInput s.history s.helper pad
      (backbone21 s).encodeC2 (backbone21 s).maskSum r why outcome
    rw [noReads] at slot
    simp at slot
  | Accepted ready =>
    obtain ⟨q⟩ := prelude_source35 H d s.publicInput ready outcome
    rcases prefix_tree_or_semantic36s H d s.publicInput s.history s.helper pad
      (backbone21 s).encodeC2 (backbone21 s).maskSum r ready outcome i e slot with body | ⟨index,read⟩ | ⟨lower,sem⟩
    · let f := sourceC1Forest36s s store cut u sigma guard precheck k target reached ready q outcome
      have fields := source_c1_forest_fields36s s store cut u sigma guard precheck k target reached ready q outcome
      have fi : f.input = input (nonceId d.coins.1) ready := fields.1
      have ft : f.tree = .c1 := fields.2.1
      have fa : f.source.attempt = k := fields.2.2
      have native : (eval H (nativeTreeCode36s s.publicInput f.input 18 f.tree)).1[i]? = some e := by
        rw [fi,ft]
        exact body
      obtain ⟨p,site,addr⟩ := native_forest_slot36s H s store _ f i e native
      have bound := slot_bound36s _ i e body
      rw [body_tree_count36s] at bound
      have trees : treeNumber36s f.tree = 0 := congrArg treeNumber36s ft
      have labelled : (f.source.attempt,treeSite33 (treeNumber36s f.tree) i) = (k,treeSite33 0 i) :=
        Prod.ext fa (congrArg (fun tr => treeSite33 tr i) trees)
      have codec : treeSite33 0 i = site33 .prefixTranscript i := (prefix_c1_site36s i bound).symm
      exact ⟨.forest p,(site.trans labelled).trans (congrArg (fun st => (k,st)) codec),addr⟩
    · let f := sourceFirstRail36s s store cut u sigma precheck k target reached ready q outcome
      have fields := source_first_rail_fields36s s store cut u sigma precheck k target reached ready q outcome
      have fa : f.attempt = k := fields.1
      have fr : semanticRoot36s f = sourceSemanticRoot35 H d s.publicInput ready q := fields.2
      have ordinal : PModel.offset 18 19 = i := by have := height18_count36s; omega
      have codec : Site33.semanticStart = site33 .prefixTranscript i :=
        prefix_start_site36s.symm.trans (congrArg (site33 .prefixTranscript) ordinal)
      have labelled : (f.attempt,Site33.semanticStart) = (k,site33 .prefixTranscript i) :=
        Prod.ext fa codec
      have raw : sourceSemanticRoot35 H d s.publicInput ready q =
          AspisRR.Repaired.frameAddress s.publicInput (.start (PModel.foldRow s.publicInput H (input (nonceId d.coins.1) ready) 18 0)) := by
        unfold sourceSemanticRoot35
        exact congrArg (semanticStartAddress s.publicInput) (native_c1_root35 H d s.publicInput ready q).symm
      exact ⟨.start f,labelled,fr.trans (raw.trans (congrArg Prod.fst read).symm)⟩
    · have seen : (eval H (semanticProgram35 H d s.publicInput ready s.helper pad
          (backbone21 s).encodeC2 (backbone21 s).maskSum)).1[i-2*2^18]? = some e := by
        simpa only [semanticProgram35,prefixSemantic36s] using sem
      obtain ⟨p,site,addr⟩ := source_semantic_slot_point36s s store cut u sigma guard precheck c2width
        k target reached ready q outcome (i-2*2^18) e seen
      have ordinal : 2*2^18+(i-2*2^18) = i := by omega
      have labelled : (k,site33 .prefixTranscript (2*2^18+(i-2*2^18))) = (k,site33 .prefixTranscript i) :=
        congrArg (fun j => (k,site33 .prefixTranscript j)) ordinal
      exact ⟨p,site.trans labelled,addr⟩

#print axioms source_prefix_slot_point36s

theorem source_prefix_hit36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (safe : ¬ sourceBad35 s store cut u sigma) (a b : Nat) (sa sb : Store)
    (ra : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a sa)
    (rb : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store b sb)
    (i j : Nat) (x y : Bytes × State)
    (sx : (sourceTranscript36s (sourceHash35 s store cut u sigma) s a sa).1[i]? = some x)
    (sy : (sourceTranscript36s (sourceHash35 s store cut u sigma) s b sb).1[j]? = some y)
    (equal : x.1 = y.1) : (a,site33 .prefixTranscript i) = (b,site33 .prefixTranscript j) := by
  obtain ⟨p,ps,pa⟩ := source_prefix_slot_point36s s store cut u sigma guard precheck c2width a sa ra i x sx
  obtain ⟨q,qs,qa⟩ := source_prefix_slot_point36s s store cut u sigma guard precheck c2width b sb rb j y sy
  exact ps.symm.trans ((source_prefix_point_keys36s s store cut u sigma guard precheck safe p q
    (pa.trans (equal.trans qa.symm))).trans qs)

theorem labelled_after_prefix_ordinal36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (target : Store)
    (e : (Occurrence33 × Bytes) × State)
    (member : e ∈ (eval (nativeLabelHash36s H) (labelledAfter36s H s k target)).1)
    (block : e.1.1.2.1 = .prefixTranscript) :
    ∃ i, e.1.1 = (k,.prefixTranscript,i) ∧ (sourceTranscript36s H s k target).1[i]? = some (e.1.2,e.2) := by
  rw [labelled_after_native_program36s] at member
  let b := backbone21 s
  let d := attemptData7 b.data k target
  let pad := paddingAt14m H b (padding21 s) d
  let r := eval H (preludeProgram14m d s.publicInput)
  obtain ⟨i,bound,equal⟩ := labelled_after_slot36s H k d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5 r e member
  have role : e.1.1 = (k,.prefixTranscript,i) :=
    (congrArg (fun v => v.1.1) equal).trans (congrArg (fun tag => (k,tag,i)) block)
  have value : (e.1.2,e.2) = ((afterBlockReads36s H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum
      b.arith4 b.arith5 r e.1.1.2.1)[i]'bound) := congrArg (fun v => (v.1.2,v.2)) equal
  have lists : afterBlockReads36s H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum
      b.arith4 b.arith5 r e.1.1.2.1 = (sourceTranscript36s H s k target).1 := by
    rw [block]
    rfl
  have native := (congrArg (fun reads : List (Bytes × State) => reads[i]?) lists).symm.trans
    (List.getElem?_eq_getElem bound)
  exact ⟨i,role,native.trans (congrArg some value.symm)⟩

theorem source_opening_closed_reads36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (target : Store) :
    (sourceOpening36s H s k target).1 =
      match sourceOpeningMaterial35 H s k target with
      | none => []
      | some (m,ctx,seed,state) =>
        (closedOpening6 (backbone21 s).arith5 m s.publicInput H s.variant state
          (nonceId (s.data k).coins.1) ctx seed).reads s.publicInput := by
  unfold sourceOpening36s
  rw [afterPrefix6_eval]
  simp only [closedAfter6,sourceOpeningMaterial35]
  split <;> rename_i hcase <;> simp only [hcase] <;> rfl

#print axioms source_prefix_hit36s
#print axioms labelled_after_prefix_ordinal36s
#print axioms source_opening_closed_reads36s

def nativeAfterBlock36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (target : Store) : Block33 → List (Bytes × State)
  | .prefixTranscript => (sourceTranscript36s H s k target).1
  | .arithmetic => (sourceArithmetic36s H s k target).1
  | .opening => (sourceOpening36s H s k target).1
  | _ => []

theorem native_after_block_reads36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (target : Store) (block : Block33) :
    nativeAfterBlock36s H s k target block =
      afterBlockReads36s H (attemptData7 (backbone21 s).data k target) s.publicInput s.history s.helper
        (paddingAt14m H (backbone21 s) (padding21 s) (attemptData7 (backbone21 s).data k target))
        (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4 (backbone21 s).arith5
        (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)) block := by
  cases block with
  | arithmetic => exact congrArg Prod.fst (source_arithmetic_native36s H s k target)
  | opening => exact congrArg Prod.fst (source_opening_native36s H s k target)
  | prefixTranscript => rfl
  | statement | precommit | maskSeed | maskStream | sourceBinding | dSeed | dStream | c1Salts | c2Salts => rfl

theorem labelled_after_native_ordinal36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (target : Store)
    (e : (Occurrence33 × Bytes) × State)
    (member : e ∈ (eval (nativeLabelHash36s H) (labelledAfter36s H s k target)).1) :
    ∃ i, e.1.1 = (k,e.1.1.2.1,i) ∧ (nativeAfterBlock36s H s k target e.1.1.2.1)[i]? = some (e.1.2,e.2) := by
  rw [labelled_after_native_program36s] at member
  let b := backbone21 s
  let d := attemptData7 b.data k target
  let pad := paddingAt14m H b (padding21 s) d
  let r := eval H (preludeProgram14m d s.publicInput)
  obtain ⟨i,bound,equal⟩ := labelled_after_slot36s H k d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5 r e member
  have value : (e.1.2,e.2) = ((afterBlockReads36s H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum
      b.arith4 b.arith5 r e.1.1.2.1)[i]'bound) := congrArg (fun v => (v.1.2,v.2)) equal
  have native := (congrArg (fun reads : List (Bytes × State) => reads[i]?)
    (native_after_block_reads36s H s k target e.1.1.2.1)).trans (List.getElem?_eq_getElem bound)
  exact ⟨i,congrArg (fun v => v.1.1) equal,native.trans (congrArg some value.symm)⟩

theorem source_labelled_prefix_hit36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (safe : ¬ sourceBad35 s store cut u sigma) (a b : Nat) (sa sb : Store)
    (ra : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a sa)
    (rb : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store b sb)
    (x y : (Occurrence33 × Bytes) × State)
    (hx : x ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (labelledAfter36s (sourceHash35 s store cut u sigma) s a sa)).1)
    (hy : y ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (labelledAfter36s (sourceHash35 s store cut u sigma) s b sb)).1)
    (bx : x.1.1.2.1 = .prefixTranscript) (byy : y.1.1.2.1 = .prefixTranscript)
    (equal : x.1.2 = y.1.2) : Intended36s s x.1.1 y.1.1 := by
  obtain ⟨i,rx,sx⟩ := labelled_after_prefix_ordinal36s _ s a sa x hx bx
  obtain ⟨j,ry,sy⟩ := labelled_after_prefix_ordinal36s _ s b sb y hy byy
  have sites := source_prefix_hit36s s store cut u sigma guard precheck c2width safe a b sa sb ra rb i j
    (x.1.2,x.2) (y.1.2,y.2) sx sy equal
  apply Or.inl
  simpa only [callSite36s,rx,ry] using sites

#print axioms native_after_block_reads36s
#print axioms labelled_after_native_ordinal36s
#print axioms source_labelled_prefix_hit36s

theorem source_opening_context36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (p : OpenedAttempt36s (sourceHash35 s store cut u sigma) s store) :
    ∃ e : SourceEntry36s (sourceHash35 s store cut u sigma) s store,
      e.attempt = p.attempt ∧ p.context = entryContext35 (sourceHash35 s store cut u sigma)
        (sourceEntryData36s (sourceHash35 s store cut u sigma) s store e) s.publicInput e.entry ∧ p.seed = e.entry.sec.saltSeed := by
  let H := sourceHash35 s store cut u sigma
  let d := attemptData7 (backbone21 s).data p.attempt p.target
  let pad := paddingAt14m H (backbone21 s) (padding21 s) d
  let pref := sourcePrefix435 H s p.attempt p.target
  let code := honestCode4 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
    (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4
  obtain ⟨arith,_,_⟩ := opening_arithmetic_state35 H s p.attempt p.target p.material p.context p.seed p.semanticState p.opened
  obtain ⟨ready,sem,accepted,_,_⟩ := arithmetic_material_data35 H s p.attempt p.target arith
  obtain ⟨q⟩ := prelude_source35 H d s.publicInput ready accepted
  let e := sourceReadyEntry36s H s store p.attempt p.target p.reached ready q
  have opened : openingMaterial6 d s.publicInput pref.1 s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum
      pref.2 = some (p.material,p.context,p.seed,p.semanticState) := p.opened
  have shape := opening_context_shape36s d s.publicInput pref.1 s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum
    pref.2 p.material p.context p.seed p.semanticState q.sec q.secrets opened
  have headers := prelude_header_native36s H d s.publicInput q.sec q.secrets
  have first := prelude_four_prefix_reads36s H s p.attempt p.target _ headers.1
  have second := prelude_four_prefix_reads36s H s p.attempt p.target _ headers.2
  have digest : received pref.1 s.publicInput.pubBytes = H s.publicInput.pubBytes :=
    received_answer8 H code _ first
  have binding : received pref.1 (ExtraFrame.precommit s.publicInput.pubBytes d.variant (H s.publicInput.pubBytes) q.sec.nonce).address =
      H (ExtraFrame.precommit s.publicInput.pubBytes d.variant (H s.publicInput.pubBytes) q.sec.nonce).address :=
    received_answer8 H code _ second
  have left : (⟨received pref.1 s.publicInput.pubBytes,
      received pref.1 (ExtraFrame.precommit s.publicInput.pubBytes d.variant (received pref.1 s.publicInput.pubBytes) q.sec.nonce).address,
      q.sec.nonce⟩ : Context) = ⟨H s.publicInput.pubBytes,
      received pref.1 (ExtraFrame.precommit s.publicInput.pubBytes d.variant (H s.publicInput.pubBytes) q.sec.nonce).address,q.sec.nonce⟩ :=
    congrArg (fun value => (⟨value,received pref.1 (ExtraFrame.precommit s.publicInput.pubBytes d.variant value q.sec.nonce).address,q.sec.nonce⟩ : Context)) digest
  have right : (⟨H s.publicInput.pubBytes,
      received pref.1 (ExtraFrame.precommit s.publicInput.pubBytes d.variant (H s.publicInput.pubBytes) q.sec.nonce).address,q.sec.nonce⟩ : Context) =
      ⟨H s.publicInput.pubBytes,H (ExtraFrame.precommit s.publicInput.pubBytes d.variant (H s.publicInput.pubBytes) q.sec.nonce).address,q.sec.nonce⟩ :=
    congrArg (fun value => (⟨H s.publicInput.pubBytes,value,q.sec.nonce⟩ : Context)) binding
  have entry : entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry =
      ⟨H s.publicInput.pubBytes,H (ExtraFrame.precommit s.publicInput.pubBytes d.variant (H s.publicInput.pubBytes) q.sec.nonce).address,q.sec.nonce⟩ := by
    exact entry_context_values36s H (sourceEntryData36s H s store e) s.publicInput e.entry
  exact ⟨e,rfl,(shape.1.trans (left.trans right)).trans entry.symm,shape.2⟩

#print axioms source_opening_context36s

theorem source_opening_salt_slot36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (p : OpenedAttempt36s (sourceHash35 s store cut u sigma) s store) (i : Nat)
    (bound : i < (eval (sourceHash35 s store cut u sigma)
      (saltsCode p.context p.seed 0x72 (List.range (2^18)))).1.length) :
    ∃ q : PreludePoint36s (sourceHash35 s store cut u sigma) s store,
      preludePointSite36s q = (p.attempt,saltSite33 2 i) ∧ (preludePointFrame36s q).address =
        ((eval (sourceHash35 s store cut u sigma) (saltsCode p.context p.seed 0x72 (List.range (2^18)))).1[i]'bound).1 := by
  let H := sourceHash35 s store cut u sigma
  obtain ⟨e,attempt,context,seed⟩ := source_opening_context36s s store cut u sigma p
  have operands : (p.context,p.seed) = (entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry,e.entry.sec.saltSeed) :=
    Prod.ext context seed
  have same := congrArg (fun pair : Context × State => (eval H (saltsCode pair.1 pair.2 0x72 (List.range (2^18)))).1) operands
  have sizes := congrArg List.length same
  have nativeBound : i < (eval H (saltsCode (entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry)
      e.entry.sec.saltSeed 0x72 (List.range (2^18)))).1.length := by rw [← sizes]; exact bound
  obtain ⟨q,site,addr⟩ := salts_point36s H s store e .folded i nativeBound
  have targetSite : (e.attempt,saltSite33 (treeNumber36s .folded) i) = (p.attempt,saltSite33 2 i) := Prod.ext attempt rfl
  refine ⟨q,site.trans targetSite,?_⟩
  exact addr.trans (list_get_address36s _ _ same i bound nativeBound).symm

#print axioms source_opening_salt_slot36s

theorem prelude_prefix_kinds36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : PreludePoint36s H s store) (q : PrefixPoint36s H s store domain) :
    preludePointKind36s p ≠ prefixPointKind36s q := by
  cases q with
  | forest f => exact prelude_forest_kinds36s p f
  | start _ => cases p <;> simp [preludePointKind36s,prefixPointKind36s]
  | row _ i _ phase =>
    cases p <;> simp only [preludePointKind36s,prefixPointKind36s] <;>
      unfold rawPhaseKind36s semanticKind35 <;> split_ifs <;> decide

theorem source_prelude_prefix_ne36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true)
    (p : PreludePoint36s (sourceHash35 s store cut u sigma) s store)
    (q : PrefixPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma)) :
    (preludePointFrame36s p).address ≠ prefixPointAddress36s q := by
  exact different_kinds35 _ (public_guard35 s.publicInput guard).1 _ _ _ _
    (prelude_point_shape36s _ s store guard p) (prefix_point_shape36s _ s store _ q) (prelude_prefix_kinds36s p q)

#print axioms source_prelude_prefix_ne36s
#print axioms semantic_two_rail36s
#print axioms fifteen_in_three_segments36s
#print axioms source_semantic_root_reads36s
#print axioms semantic_slot_parts36s
#print axioms semantic_reached_reads36s
#print axioms source_prefix_point_keys36s
#print axioms sourceSemanticRail36s
#print axioms semantic_all_slots36s
#print axioms prefix_point_shape36s
#print axioms source_semantic_arithmetic_raw_ne36s
#print axioms source_semantic_opening_raw_ne36s
#print axioms source_arithmetic_opening_raw_ne36s
#print axioms sourceC2Forest36s
#print axioms sourceFoldedForest36s
#print axioms forest_point_shape36s
#print axioms source_prelude_forest_ne36s
#print axioms source_forest_point_keys36s
#print axioms native_forest_slot36s
#print axioms sourceC1Forest36s
#print axioms source_semantic_raw_keys36s
#print axioms source_arithmetic_slots_hit36s
#print axioms source_opening_raw_keys36s
#print axioms source_arithmetic_raw_keys36s
#print axioms source_arithmetic_slot36s
#print axioms source_arithmetic_rows36s
#print axioms source_opening_native36s
#print axioms prefix_tree_or_semantic36s
#print axioms source_arithmetic_factor36s
#print axioms prefix_accepted_reads36s
#print axioms source_semantic_cuts_keys36s
#print axioms material_block_point36s
#print axioms labelled_material_point36s
#print axioms labelled_prelude_point36s
#print axioms source_prelude_hit36s
#print axioms material_salts_point36s
#print axioms material_d_stream_point36s
#print axioms source_d_entry_of_enabled36s
#print axioms material_d_seed_point36s
#print axioms material_mask_gate36s
#print axioms material_source_binding_point36s
#print axioms salts_point36s
#print axioms material_mask_seed_point36s
#print axioms material_mask_stream_point36s
#print axioms labelled_prelude_record_native36s
#print axioms labelled_after_native_program36s
#print axioms source_prefix_factor36s
#print axioms prelude_point_keys36s
#print axioms get_secrets_nonce36s
#print axioms tree_tag_injective36s
#print axioms prelude_point_operands36s
#print axioms source_entry_key36s
#print axioms opening_first_site36s
#print axioms opening_salts_site36s
#print axioms opening_tree_site36s
#print axioms opening_thirty_site36s
#print axioms opening_query_site36s
#print axioms opening_pair_site36s
#print axioms opening_rho_site36s
#print axioms query_pair_slot36s
#print axioms prefix_c1_site36s
#print axioms prefix_start_site36s
#print axioms prefix_first_site36s
#print axioms prefix_c2_site36s
#print axioms prefix_later_site36s
#print axioms arithmetic_site36s
#print axioms salts_site36s
#print axioms c1_full_count36s
#print axioms semantic_trace_cases36s
#print axioms opening_chain_slot36s
#print axioms flatmap_fixed_slot36s
#print axioms row_chain_slots36s
#print axioms chain_reads_slot36s
#print axioms semantic_chain_slot36s
#print axioms pairs_answers_slot36s
#print axioms pairs_read_slots36s
#print axioms semantic_phase_rows36s
#print axioms opening_phase_rows36s
#print axioms semantic_opening_phase_ne36s
#print axioms native_tree_fold36s
#print axioms native_tree_address36s
#print axioms native_forest_raw_keys36s
#print axioms native_tree_ordinal36s
#print axioms native_tree_count36s
#print axioms native_tree_member36s
#print axioms entry_accepted36s
#print axioms body_ordinal_slot36s

#print axioms salts_native_slot36s
#print axioms salts_native_length36s
#print axioms forest_ordinal_key36s
#print axioms forest_ordinal_inverse36s
#print axioms forest_tree_site36s
#print axioms labelled_after_reads36s
#print axioms labelled_after_slot36s
#print axioms filter_material_shape36s
#print axioms material_filter36s
#print axioms labelled_material_slot36s
#print axioms mark_reads_role36s
#print axioms filter_mark36s
#print axioms eval_askAll_done36s
#print axioms labelled_material_reads36s
#print axioms labelled_prelude_reads36s
#print axioms labelled_prelude_paths36s
#print axioms labelled_attempt_reads36s
#print axioms labelled_attempt_prefix36s
#print axioms labelled_call_read_attempt36s
#print axioms labelled_guarded_read_attempt36s
#print axioms labelled_source_read36s
#print axioms erase_eval36s
#print axioms eval_record33_36s
#print axioms mark_eval36s
#print axioms mark_reads_get36s
#print axioms mark_reads_member36s
#print axioms labelled_guarded_native36s
#print axioms labelled_attempt_native36s
#print axioms labelled_call_native36s
#print axioms source_weighted_rail_domain36s
#print axioms source_weighted_phase_keys36s
#print axioms source_weighted_scanned_phase_keys36s
#print axioms source_weighted_absorb_keys36s
#print axioms opening_three_block_reads36s
#print axioms opening_three_read_domain36s
#print axioms source_opening_three_domain36s
#print axioms source_opening_four_phase_keys36s
#print axioms source_scanner_other_phase36s
#print axioms query_selected_orbit36s
#print axioms source_rho_absorb_domain36s
#print axioms source_rho_phase_keys36s
#print axioms source_scanner_root_key36s
#print axioms source_scanner_pairs_key36s
#print axioms orbit_nonadvance36s
#print axioms scanner_selected_orbit36s
#print axioms opening_four_block_reads36s
#print axioms opening_four_read_domain36s
#print axioms opening_four_messages_width36s
#print axioms source_opening_four_domain36s
#print axioms entered_nonce_key36s
#print axioms source_seed_keys36s
#print axioms pool_binding_keys36s
#print axioms precommit_entered_keys36s
#print axioms mask_stream_keys36s
#print axioms d_stream_keys36s
#print axioms retry_hash_values36s
#print axioms prelude_first36s
#print axioms prelude_second36s
theorem salts_tree_trace36s {O : Type} (H : Hash) (x : AspisRR.Public) (attempt : Nat) (payload : Nat → Bytes)
    (p : Program Bytes State (List State × Trace))
    (tail : (List (Bytes × State) × (List State × Trace)) → (State × List SEvent) → Program Bytes State O) :
    (eval H (bind (record p) fun salts =>
      bind (foldedTreeCode6 x ⟨attempt,payload,answerAt salts.2.1⟩ 18) (tail salts))).1 =
      (eval H p).1 ++ (eval H (foldedTreeCode6 x ⟨attempt,payload,answerAt (eval H p).2.1⟩ 18)).1 ++
        (eval H (tail ((eval H p).1,(eval H p).2)
          (eval H (foldedTreeCode6 x ⟨attempt,payload,answerAt (eval H p).2.1⟩ 18)).2)).1 := by
  simp only [eval_bind,record_eval,List.append_assoc]

#print axioms salts_tree_trace36s

theorem salts_tree_core36s {O : Type} (H : Hash) (x : AspisRR.Public) (attempt : Nat) (pl : Nat → Bytes)
    (p : Program Bytes State (List State × Trace)) (S : List (Bytes × State) → OpeningResult6)
    (AT : OpeningResult6 → (State × List SEvent) → Program Bytes State O) :
    (eval H (bind (record p) fun salts =>
      bind (foldedTreeCode6 x ⟨attempt,pl,answerAt salts.2.1⟩ 18) (AT (S salts.1)))).1 =
      (eval H p).1 ++ (eval H (foldedTreeCode6 x ⟨attempt,pl,answerAt (eval H p).2.1⟩ 18)).1 ++
        (eval H (AT (S (eval H p).1) (eval H (foldedTreeCode6 x ⟨attempt,pl,answerAt (eval H p).2.1⟩ 18)).2)).1 := by
  simp only [eval_bind,record_eval,List.append_assoc]

#print axioms salts_tree_core36s

theorem opening_alpha_trace36s {C : Type} (H : Hash) (a : Arith5 C) (m : Material5) (x : AspisRR.Public)
    (attempt : Nat) (ctx : Context) (seed : State) (q w : Vector5 1024) (o : OpeningResult6) (b0 : Block5) :
    (eval H (afterAlpha06 a m x attempt ctx seed q w o b0)).1 =
      match a.evaluate (a.fold q (ordinarySample5 b0.squeezed) false) with
      | none => []
      | some word =>
        let saltRun := eval H (saltsCode ctx seed 0x72 (List.range (2^18)))
        let ti := foldedInput35 H ctx seed attempt (fun i => (foldedPayload5 a word i).1)
        let treeRun := eval H (foldedTreeCode6 x ti 18)
        saltRun.1 ++ treeRun.1 ++
          (eval H (afterTree6 a m (a.fold q (ordinarySample5 b0.squeezed) false)
            (a.fold w (ordinarySample5 b0.squeezed) true) x b0
            {{o with first := o.first ++ [b0],q1 := some (a.fold q (ordinarySample5 b0.squeezed) false)} with
              saltReads := saltRun.1} treeRun.2)).1 := by
  unfold afterAlpha06 foldedInput35
  simp only []
  generalize List.range (2^18) = rng
  generalize (0x72 : Fin 256) = tag
  generalize hev : a.evaluate (a.fold q (ordinarySample5 b0.squeezed) false) = ev
  cases ev with
  | none => simp only [eval]
  | some word =>
    simp only []
    generalize afterTree6 a m (a.fold q (ordinarySample5 b0.squeezed) false)
      (a.fold w (ordinarySample5 b0.squeezed) true) x b0 = AT
    generalize (fun i => (foldedPayload5 a word i).1) = pl
    exact salts_tree_core36s H x attempt pl (saltsCode ctx seed tag rng)
      (fun rs => ({
          start := o.start, first := o.first ++ [b0], saltReads := rs, tree := o.tree,
          second := o.second,
          queries := o.queries, rho := o.rho, q1 := some (a.fold q (ordinarySample5 b0.squeezed) false),
          finalMessage := o.finalMessage, cut := o.cut } : OpeningResult6)) AT

#print axioms opening_alpha_trace36s

def OpeningSlots36s (Q : Nat → Bytes → Prop) (base : Nat) (L : List (Bytes × State)) : Prop :=
  ∀ j e, L[j]? = some e → Q (base+j) e.1

theorem opening_slots_append36s (Q : Nat → Bytes → Prop) (base : Nat) (xs ys : List (Bytes × State))
    (hx : OpeningSlots36s Q base xs) (hy : OpeningSlots36s Q (base+xs.length) ys) :
    OpeningSlots36s Q base (xs ++ ys) := by
  intro j e slot
  rcases append_slot_cases36s xs ys j e slot with ⟨_,xs_slot⟩ | ⟨ge,ys_slot⟩
  · exact hx j e xs_slot
  · have h := hy (j-xs.length) e ys_slot
    rwa [show base+xs.length+(j-xs.length) = base+j by omega] at h

theorem opening_slots_nil36s (Q : Nat → Bytes → Prop) (base : Nat) : OpeningSlots36s Q base [] := by
  intro j e slot
  simp at slot

theorem query_reads_length36s (H : Hash) (state : State) (payload : Bytes) :
    (queryAnswers5 H state payload).reads.length = 17 := by
  have h := query_native_count36s H state payload
  simpa only [queryCode5_eval] using h

theorem block_reads_length36s (b : Block5) : b.reads.length = 3 := rfl

#print axioms opening_slots_append36s
#print axioms query_reads_length36s

theorem opening_tail_defs36s {C : Type} (H : Hash) (a : Arith5 C) (m : Material5) (x : AspisRR.Public)
    (variant : Fin 256) (state : State) (attempt : Nat) (ctx : Context) (seed : State)
    (w : Vector5 1024) (word : Vector5 (2^18)) (o : OpeningResult6) :
    (eval H (afterTree6 a (restrictMaterial5 m)
      (a.fold (openingStem35 H a m variant state).1 (ordinarySample5 (openingB035 H a m variant state w).squeezed) false)
      (a.fold w (ordinarySample5 (openingB035 H a m variant state w).squeezed) true) x
      (openingB035 H a m variant state w) o
      (eval H (foldedTreeCode6 x (foldedInput35 H ctx seed attempt (fun i => (foldedPayload5 a word i).1)) 18)).2)).1 =
    (openingB136s H a m x variant state attempt ctx seed w word).reads ++
    (queryAnswers5 H (openingQuery35 H a m x variant state attempt ctx seed w word).1
      (openingQuery35 H a m x variant state attempt ctx seed w word).2).reads ++
    (match (queryAnswers5 H (openingQuery35 H a m x variant state attempt ctx seed w word).1
      (openingQuery35 H a m x variant state attempt ctx seed w word).2).outcome with
     | .exhausted _ => []
     | .accepted _ st => (blockAnswers5 H st 32 []).reads) := by
  rw [opening_tree_trace36s]
  dsimp only
  rw [opening_finish_trace36s]
  rfl

#print axioms opening_tail_defs36s

theorem folded_tree_count36s (x : AspisRR.Public) (H : Hash) (d : PModel.Input) :
    (eval H (foldedTreeCode6 x d 18)).1.length = PModel.offset 18 19 :=
  native_tree_count36s x H d .folded 18

theorem opening_layout36s {C : Type} (H : Hash) (a : Arith5 C) (m : Material5) (x : AspisRR.Public)
    (variant : Fin 256) (state : State) (attempt : Nat) (ctx : Context) (seed : State)
    (supported : variant = 2) (Q : Nat → Bytes → Prop)
    (front : OpeningSlots36s Q 0 (openingFront36s H a m variant state))
    (b0r : ∀ w, a.weights (restrictMaterial5 m)
      (ordinarySample5 (openingStem35 H a m variant state).2.1.squeezed) = some w →
      OpeningSlots36s Q 7 (openingB035 H a m variant state w).reads)
    (salts : ∀ w, a.weights (restrictMaterial5 m)
      (ordinarySample5 (openingStem35 H a m variant state).2.1.squeezed) = some w →
      ∀ word, a.evaluate (a.fold (openingStem35 H a m variant state).1
        (ordinarySample5 (openingB035 H a m variant state w).squeezed) false) = some word →
      OpeningSlots36s Q 10 (eval H (saltsCode ctx seed 0x72 (List.range (2^18)))).1)
    (tree : ∀ w, a.weights (restrictMaterial5 m)
      (ordinarySample5 (openingStem35 H a m variant state).2.1.squeezed) = some w →
      ∀ word, a.evaluate (a.fold (openingStem35 H a m variant state).1
        (ordinarySample5 (openingB035 H a m variant state w).squeezed) false) = some word →
      OpeningSlots36s Q (10+2*2^18)
        (eval H (foldedTreeCode6 x (foldedInput35 H ctx seed attempt (fun i => (foldedPayload5 a word i).1)) 18)).1)
    (row30 : ∀ w, a.weights (restrictMaterial5 m)
      (ordinarySample5 (openingStem35 H a m variant state).2.1.squeezed) = some w →
      ∀ word, a.evaluate (a.fold (openingStem35 H a m variant state).1
        (ordinarySample5 (openingB035 H a m variant state w).squeezed) false) = some word →
      OpeningSlots36s Q (9+4*2^18) (openingB136s H a m x variant state attempt ctx seed w word).reads)
    (query : ∀ w, a.weights (restrictMaterial5 m)
      (ordinarySample5 (openingStem35 H a m variant state).2.1.squeezed) = some w →
      ∀ word, a.evaluate (a.fold (openingStem35 H a m variant state).1
        (ordinarySample5 (openingB035 H a m variant state w).squeezed) false) = some word →
      OpeningSlots36s Q (12+4*2^18) (queryAnswers5 H (openingQuery35 H a m x variant state attempt ctx seed w word).1
        (openingQuery35 H a m x variant state attempt ctx seed w word).2).reads)
    (rho : ∀ w, a.weights (restrictMaterial5 m)
      (ordinarySample5 (openingStem35 H a m variant state).2.1.squeezed) = some w →
      ∀ word, a.evaluate (a.fold (openingStem35 H a m variant state).1
        (ordinarySample5 (openingB035 H a m variant state w).squeezed) false) = some word →
      ∀ positions st, (queryAnswers5 H (openingQuery35 H a m x variant state attempt ctx seed w word).1
        (openingQuery35 H a m x variant state attempt ctx seed w word).2).outcome = .accepted positions st →
      OpeningSlots36s Q (29+4*2^18) (blockAnswers5 H st 32 []).reads) :
    OpeningSlots36s Q 0 (eval H (openingCode a m x variant state attempt ctx seed)).1 := by
  intro i e slot
  rw [Nat.zero_add]
  rw [opening_front_trace36s H a m x variant state attempt ctx seed supported] at slot
  have count := opening_front_count36s H a m variant state
  rcases append_slot_cases36s _ _ i e slot with ⟨_,fs⟩ | ⟨ge,rest⟩
  · simpa only [Nat.zero_add] using front i e fs
  · rw [count] at ge rest
    split at rest
    · simp at rest
    · rename_i w hw
      rcases append_slot_cases36s _ _ (i-7) e rest with ⟨_,bs⟩ | ⟨ge2,rest2⟩
      · have h := b0r w hw (i-7) e bs
        rwa [show 7+(i-7) = i by omega] at h
      · rw [block_reads_length36s] at ge2 rest2
        rw [opening_alpha_trace36s] at rest2
        split at rest2
        · simp at rest2
        · rename_i word hword
          dsimp only at rest2
          rw [opening_tail_defs36s H a m x variant state attempt ctx seed w word] at rest2
          rcases append_slot_cases36s _ _ (i-7-3) e rest2 with ⟨_,st⟩ | ⟨ge3,rest3⟩
          · rcases append_slot_cases36s _ _ (i-7-3) e st with ⟨_,ss⟩ | ⟨ge4,ts⟩
            · have h := salts w hw word hword (i-7-3) e ss
              rwa [show 10+(i-7-3) = i by omega] at h
            · rw [salts_native_length36s] at ge4 ts
              have h := tree w hw word hword (i-7-3-2*2^18) e ts
              rwa [show 10+2*2^18+(i-7-3-2*2^18) = i by omega] at h
          · rw [List.length_append,salts_native_length36s,folded_tree_count36s] at ge3 rest3
            have count18 := height18_count36s
            rcases append_slot_cases36s _ _ (i-7-3-(2*2^18+PModel.offset 18 19)) e rest3 with ⟨_,bq⟩ | ⟨ge5,rest4⟩
            · rcases append_slot_cases36s _ _ (i-7-3-(2*2^18+PModel.offset 18 19)) e bq with ⟨_,b1⟩ | ⟨ge6,q1⟩
              · have h := row30 w hw word hword _ e b1
                rwa [show 9+4*2^18+(i-7-3-(2*2^18+PModel.offset 18 19)) = i by omega] at h
              · rw [block_reads_length36s] at ge6 q1
                have h := query w hw word hword _ e q1
                rwa [show 12+4*2^18+(i-7-3-(2*2^18+PModel.offset 18 19)-3) = i by omega] at h
            · rw [List.length_append,block_reads_length36s,query_reads_length36s] at ge5 rest4
              split at rest4
              · simp at rest4
              · rename_i positions st accepted
                have h := rho w hw word hword positions st accepted _ e rest4
                rwa [show 29+4*2^18+(i-7-3-(2*2^18+PModel.offset 18 19)-(3+17)) = i by omega] at h

#print axioms opening_layout36s

inductive OpeningSlotPoint36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) (domain : Set Bytes) where
  | start (p : OpenedAttempt36s H s store)
  | salt (p : PreludePoint36s H s store)
  | tree (p : ForestPoint36s H s store domain)
  | tail (p : OpeningTailPoint36s H s store domain)

def openingSlotSite36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes} :
    OpeningSlotPoint36s H s store domain → Nat × Site33
  | .start p => (p.attempt,.openingStart)
  | .salt p => preludePointSite36s p
  | .tree p => forestPointSite36s p
  | .tail p => openingTailSite36s p

def openingSlotAddress36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes} :
    OpeningSlotPoint36s H s store domain → Bytes
  | .start p => (OpeningFrame5.start s.variant p.semanticState).address
  | .salt p => (preludePointFrame36s p).address
  | .tree p => forestPointAddress36s p
  | .tail p => openingTailAddress36s p

def OpeningQ36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) (domain : Set Bytes) (k : Nat) :
    Nat → Bytes → Prop :=
  fun n addr => ∃ p : OpeningSlotPoint36s H s store domain,
    openingSlotSite36s p = (k,site33 .opening n) ∧ openingSlotAddress36s p = addr

theorem block_row_point36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) (domain : Set Bytes)
    (p : OpeningRail36s H s store domain) (r : Nat) (rb : r < p.cap) (j : Nat) (e : Bytes × State)
    (slot : (blockAnswers5 H (railBefore35 H (OpeningFrame5.start s.variant p.source.semanticState).address
      (openingRail35 p.messages) r) (27+r) (p.messages r)).reads[j]? = some e) :
    ∃ q : OpeningRowPoint36s H s store domain,
      openingRowSite36s q = (p.source.attempt,.opening (27+r) j) ∧ openingPointAddress36s q = e.1 := by
  have native : (eval H (blockCode5 (railBefore35 H (OpeningFrame5.start s.variant p.source.semanticState).address
      (openingRail35 p.messages) r) (27+r) (p.messages r))).1[j]? = some e := by
    rw [blockCode5_eval]
    exact slot
  obtain ⟨phase,ordinal,raw⟩ := block_all_slots36s H _ _ _ j e native
  refine ⟨⟨p,r,rb,phase⟩,?_,?_⟩
  · simp only [openingRowSite36s,ordinal]
  · exact raw.symm

theorem opening_front_points36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (precheck : publicPrecheck21 s = true) (p : OpenedAttempt36s (sourceHash35 s store cut u sigma) s store) :
    OpeningSlots36s (OpeningQ36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma) p.attempt) 0
      (openingFront36s (sourceHash35 s store cut u sigma) (backbone21 s).arith5 p.material s.variant p.semanticState) := by
  intro j e slot
  cases j with
  | zero =>
    have same : e = ((OpeningFrame5.start s.variant p.semanticState).address,
        (sourceHash35 s store cut u sigma) (OpeningFrame5.start s.variant p.semanticState).address) := by
      simp only [openingFront36s,List.getElem?_cons_zero,Option.some.injEq] at slot
      exact slot.symm
    refine ⟨.start p,?_,?_⟩
    · simp only [openingSlotSite36s,Nat.add_zero,opening_start_site36s]
    · simp only [openingSlotAddress36s,same]
  | succ j' =>
    have rows : (eval (sourceHash35 s store cut u sigma) (openingRowsCode35
        (openingMessages35 (sourceHash35 s store cut u sigma) (backbone21 s).arith5 p.material s.variant p.semanticState)
        0 2 (railBefore35 (sourceHash35 s store cut u sigma)
          (OpeningFrame5.start s.variant p.semanticState).address
          (openingRail35 (openingMessages35 (sourceHash35 s store cut u sigma) (backbone21 s).arith5 p.material
            s.variant p.semanticState)) 0))).1[j']? = some e := by
      simp only [openingFront36s,List.getElem?_cons_succ] at slot
      exact slot
    have within := opening_all_slots36s (sourceHash35 s store cut u sigma) _ _ 0 2 j' e rows
    obtain ⟨q,site,addr⟩ := opening_rail_slot_point36s (sourceHash35 s store cut u sigma) s store
      (sourceWhole35 s store cut u sigma) (sourceOpeningFirstRail36s s store cut u sigma precheck p) 0 2 j'
      (by simp only [sourceOpeningFirstRail36s]; omega) e rows
    refine ⟨.tail (.row q),?_,?_⟩
    · have codec := opening_first_site36s (j'/3) (by omega) ⟨j'%3,by omega⟩
      simp only [openingSlotSite36s,openingTailSite36s]
      rw [site,show 0+(j'+1) = 1+3*(j'/3)+j'%3 by omega,codec]
      simp only [Nat.zero_add]
      rfl
    · exact addr

#print axioms block_row_point36s
#print axioms opening_front_points36s

theorem opening_b0_points36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (precheck : publicPrecheck21 s = true) (p : WeightedAttempt36s (sourceHash35 s store cut u sigma) s store) :
    OpeningSlots36s (OpeningQ36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma) p.attempt) 7
      (openingB035 (sourceHash35 s store cut u sigma) (backbone21 s).arith5 p.material s.variant p.semanticState p.weights).reads := by
  intro j e slot
  have hj : j < 3 := by
    have := slot_bound36s _ j e slot
    rwa [block_reads_length36s] at this
  let rail := sourceOpeningWeightedRail36s s store cut u sigma precheck p
  have slot' : (blockAnswers5 (sourceHash35 s store cut u sigma)
      (railBefore35 (sourceHash35 s store cut u sigma) (OpeningFrame5.start s.variant p.semanticState).address
        (openingRail35 rail.messages) 2) (27+2) (rail.messages 2)).reads[j]? = some e := slot
  obtain ⟨q,site,addr⟩ := block_row_point36s (sourceHash35 s store cut u sigma) s store
    (sourceWhole35 s store cut u sigma) rail 2 (by show 2 < 3; omega) j e slot'
  refine ⟨.tail (.row q),?_,addr⟩
  have codec : site33 .opening (7+j) = .opening (27+2) j := opening_first_site36s 2 (by omega) ⟨j,hj⟩
  simp only [openingSlotSite36s,openingTailSite36s]
  rw [site,codec]
  rfl

theorem opening_row30_points36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (precheck : publicPrecheck21 s = true) (p : ScannedAttempt36s (sourceHash35 s store cut u sigma) s store) :
    OpeningSlots36s (OpeningQ36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma) p.attempt)
      (9+4*2^18)
      (openingB136s (sourceHash35 s store cut u sigma) (backbone21 s).arith5 p.material s.publicInput s.variant
        p.semanticState (nonceId (s.data p.attempt).coins.1) p.context p.seed p.weights p.word).reads := by
  intro j e slot
  have hj : j < 3 := by
    have := slot_bound36s _ j e slot
    rwa [block_reads_length36s] at this
  let rail := sourceOpeningFullRail36s s store cut u sigma precheck p
  have slot' : (blockAnswers5 (sourceHash35 s store cut u sigma)
      (railBefore35 (sourceHash35 s store cut u sigma) (OpeningFrame5.start s.variant p.semanticState).address
        (openingRail35 rail.messages) 3) (27+3) (rail.messages 3)).reads[j]? = some e := slot
  obtain ⟨q,site,addr⟩ := block_row_point36s (sourceHash35 s store cut u sigma) s store
    (sourceWhole35 s store cut u sigma) rail 3 (by show 3 < 4; omega) j e slot'
  refine ⟨.tail (.row q),?_,addr⟩
  have codec : site33 .opening (9+4*2^18+j) = .opening 30 j := opening_thirty_site36s ⟨j,hj⟩
  simp only [openingSlotSite36s,openingTailSite36s]
  rw [site,codec]
  rfl

theorem opening_salts_points36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (p : OpenedAttempt36s (sourceHash35 s store cut u sigma) s store) :
    OpeningSlots36s (OpeningQ36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma) p.attempt) 10
      (eval (sourceHash35 s store cut u sigma) (saltsCode p.context p.seed 0x72 (List.range (2^18)))).1 := by
  intro j e slot
  have bound := slot_bound36s _ j e slot
  obtain ⟨q,site,addr⟩ := source_opening_salt_slot36s s store cut u sigma p j bound
  refine ⟨.salt q,?_,?_⟩
  · have ib : j < 2*2^18 := by simpa only [salts_native_length36s] using bound
    simp only [openingSlotSite36s]
    rw [site,opening_salts_site36s j ib]
  · have same : (eval (sourceHash35 s store cut u sigma) (saltsCode p.context p.seed 0x72 (List.range (2^18)))).1[j]'bound = e :=
      Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans slot)
    simp only [openingSlotAddress36s]
    rw [addr,same]

theorem opening_tree_points36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (p : ScannedAttempt36s (sourceHash35 s store cut u sigma) s store) :
    OpeningSlots36s (OpeningQ36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma) p.attempt)
      (10+2*2^18)
      (eval (sourceHash35 s store cut u sigma) (foldedTreeCode6 s.publicInput
        (foldedInput35 (sourceHash35 s store cut u sigma) p.context p.seed (nonceId (s.data p.attempt).coins.1)
          (fun i => (foldedPayload5 (backbone21 s).arith5 p.word i).1)) 18)).1 := by
  intro j e slot
  obtain ⟨f,fi,ft,fa⟩ := sourceFoldedForest36s s store cut u sigma guard precheck p
  have native : (eval (sourceHash35 s store cut u sigma) (nativeTreeCode36s s.publicInput f.input 18 f.tree)).1[j]? = some e := by
    rw [fi,ft]
    exact slot
  have bound : j < PModel.offset 18 19 := by
    have := slot_bound36s _ j e slot
    rwa [folded_tree_count36s] at this
  obtain ⟨q,site,addr⟩ := native_forest_slot36s (sourceHash35 s store cut u sigma) s store _ f j e native
  refine ⟨.tree q,?_,addr⟩
  have trees : treeNumber36s f.tree = 2 := congrArg treeNumber36s ft
  simp only [openingSlotSite36s]
  rw [site,fa,trees,opening_tree_site36s j bound]

theorem opening_query_points36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (p : ScannedAttempt36s (sourceHash35 s store cut u sigma) s store) :
    OpeningSlots36s (OpeningQ36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma) p.attempt)
      (12+4*2^18)
      (queryAnswers5 (sourceHash35 s store cut u sigma)
        (openingQuery35 (sourceHash35 s store cut u sigma) (backbone21 s).arith5 p.material s.publicInput s.variant
          p.semanticState (nonceId (s.data p.attempt).coins.1) p.context p.seed p.weights p.word).1
        (openingQuery35 (sourceHash35 s store cut u sigma) (backbone21 s).arith5 p.material s.publicInput s.variant
          p.semanticState (nonceId (s.data p.attempt).coins.1) p.context p.seed p.weights p.word).2).reads := by
  intro j e slot
  have native : (eval (sourceHash35 s store cut u sigma) (queryCode5 (scannerQuery36s (sourceHash35 s store cut u sigma) s store p).1
      (scannerQuery36s (sourceHash35 s store cut u sigma) s store p).2)).1[j]? = some e := by
    rw [queryCode5_eval]
    exact slot
  obtain ⟨q,site,addr⟩ := scanner_slot_point36s (sourceHash35 s store cut u sigma) s store p j e native
  exact ⟨.tail (.query q),site,addr⟩

theorem opening_rho_points36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (p : ScannedAttempt36s (sourceHash35 s store cut u sigma) s store) (positions : List Nat) (st : State)
    (accepted : (queryAnswers5 (sourceHash35 s store cut u sigma)
        (openingQuery35 (sourceHash35 s store cut u sigma) (backbone21 s).arith5 p.material s.publicInput s.variant
          p.semanticState (nonceId (s.data p.attempt).coins.1) p.context p.seed p.weights p.word).1
        (openingQuery35 (sourceHash35 s store cut u sigma) (backbone21 s).arith5 p.material s.publicInput s.variant
          p.semanticState (nonceId (s.data p.attempt).coins.1) p.context p.seed p.weights p.word).2).outcome =
        .accepted positions st) :
    OpeningSlots36s (OpeningQ36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma) p.attempt)
      (29+4*2^18) (blockAnswers5 (sourceHash35 s store cut u sigma) st 32 []).reads := by
  intro j e slot
  have native : (eval (sourceHash35 s store cut u sigma) (blockCode5 st 32 [])).1[j]? = some e := by
    rw [blockCode5_eval]
    exact slot
  obtain ⟨q,site,addr⟩ := rho_slot_point36s (sourceHash35 s store cut u sigma) s store p positions st accepted j e native
  exact ⟨.tail (.rho q),site,addr⟩

#print axioms opening_b0_points36s
#print axioms opening_row30_points36s
#print axioms opening_salts_points36s
#print axioms opening_tree_points36s
#print axioms opening_query_points36s
#print axioms opening_rho_points36s

theorem source_opening_slot_point36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (i : Nat) (e : Bytes × State)
    (slot : (sourceOpening36s (sourceHash35 s store cut u sigma) s k target).1[i]? = some e) :
    ∃ p : OpeningSlotPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma),
      openingSlotSite36s p = (k,site33 .opening i) ∧ openingSlotAddress36s p = e.1 := by
  have supported : s.variant = 2 := of_decide_eq_true (Bool.and_eq_true_iff.mp precheck).1
  rw [source_opening_closed_reads36s] at slot
  generalize hmat : sourceOpeningMaterial35 (sourceHash35 s store cut u sigma) s k target = mat at slot
  rcases mat with _ | ⟨m,ctx,seed,state⟩
  · simp at slot
  · dsimp only at slot
    rw [← opening_native_closed_reads36s] at slot
    have key := opening_layout36s (sourceHash35 s store cut u sigma) (backbone21 s).arith5 m s.publicInput s.variant state
      (nonceId (s.data k).coins.1) ctx seed supported
      (OpeningQ36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma) k)
      (opening_front_points36s s store cut u sigma precheck ⟨k,target,reached,m,ctx,seed,state,hmat⟩)
      (fun w hw => opening_b0_points36s s store cut u sigma precheck ⟨k,target,reached,m,ctx,seed,state,hmat,w,hw⟩)
      (fun w hw word hword => opening_salts_points36s s store cut u sigma ⟨k,target,reached,m,ctx,seed,state,hmat⟩)
      (fun w hw word hword => opening_tree_points36s s store cut u sigma guard precheck
        ⟨k,target,reached,m,ctx,seed,state,hmat,w,word,hw,hword⟩)
      (fun w hw word hword => opening_row30_points36s s store cut u sigma precheck
        ⟨k,target,reached,m,ctx,seed,state,hmat,w,word,hw,hword⟩)
      (fun w hw word hword => opening_query_points36s s store cut u sigma
        ⟨k,target,reached,m,ctx,seed,state,hmat,w,word,hw,hword⟩)
      (fun w hw word hword positions st acc => opening_rho_points36s s store cut u sigma
        ⟨k,target,reached,m,ctx,seed,state,hmat,w,word,hw,hword⟩ positions st acc)
    have found := key i e slot
    simpa only [OpeningQ36s,Nat.zero_add] using found

#print axioms source_opening_slot_point36s

def classOf36s : Kind35 → Nat
  | .statement | .precommit | .maskSeed | .sourceSeed | .binding | .dSeed | .maskStream | .dStream | .salt => 0
  | .c1 | .c2 | .folded | .parent => 1
  | .openingStart => 2
  | .open27 | .open28 | .open29 | .open30 | .open31 | .open32 | .squeeze | .advance | .finalAbsorb => 3
  | .semanticStart | .semEmpty | .semRoot | .sem14 | .semRound | .semClaims | .semEndpoint => 4

def openingTailKind36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes} :
    OpeningTailPoint36s H s store domain → Kind35
  | .row p => openingPointKind36s p
  | .query p => queryPointKind36s p
  | .rho p => rawPhaseKind36s .open32 p.phase

theorem opening_tail_shape36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) (domain : Set Bytes)
    (p : OpeningTailPoint36s H s store domain) :
    Shape35 s.publicInput.pubBytes.length (openingTailKind36s p) (openingTailAddress36s p) := by
  cases p with
  | row p => exact opening_point_shape36s H s store domain p
  | query p => exact query_point_shape36s H s store p
  | rho p => exact rho_point_shape36s H s store p

def openingSlotKind36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes} :
    OpeningSlotPoint36s H s store domain → Kind35
  | .start _ => .openingStart
  | .salt p => preludePointKind36s p
  | .tree p => forestPointKind36s p
  | .tail p => openingTailKind36s p

def slotCtorClass36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes} :
    OpeningSlotPoint36s H s store domain → Nat
  | .salt _ => 0
  | .tree _ => 1
  | .start _ => 2
  | .tail _ => 3

theorem opening_slot_shape36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) (domain : Set Bytes)
    (guard : sourcePublicCheck s.publicInput = true) (p : OpeningSlotPoint36s H s store domain) :
    Shape35 s.publicInput.pubBytes.length (openingSlotKind36s p) (openingSlotAddress36s p) := by
  cases p with
  | start p => exact opening_start_shape35 _ _ _
  | salt p => exact prelude_point_shape36s H s store guard p
  | tree p => exact forest_point_shape36s H s store domain p
  | tail p => exact opening_tail_shape36s H s store domain p

theorem opening_slot_class36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : OpeningSlotPoint36s H s store domain) : classOf36s (openingSlotKind36s p) = slotCtorClass36s p := by
  cases p with
  | start _ => rfl
  | salt p => cases p <;> rfl
  | tree p =>
    simp only [openingSlotKind36s,slotCtorClass36s,forestPointKind36s]
    split_ifs
    · cases p.source.tree <;> rfl
    · rfl
  | tail p =>
    cases p with
    | row p =>
      simp only [openingSlotKind36s,slotCtorClass36s,openingTailKind36s,openingPointKind36s,rawPhaseKind36s,openingKind35]
      split_ifs <;> rfl
    | query p =>
      cases p with
      | root _ => rfl
      | pair _ _ _ phase => cases phase <;> rfl
    | rho p =>
      simp only [openingSlotKind36s,slotCtorClass36s,openingTailKind36s,rawPhaseKind36s]
      split_ifs <;> rfl

theorem source_opening_slot_keys36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (p q : OpeningSlotPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (equal : openingSlotAddress36s p = openingSlotAddress36s q) :
    IntendedSite36s s (openingSlotSite36s p) (openingSlotSite36s q) := by
  by_cases same : slotCtorClass36s p = slotCtorClass36s q
  · cases p with
    | start p =>
      cases q with
      | start q =>
        refine Or.inl ?_
        have attempts := source_opening_start_key35 s store cut u sigma guard precheck safe p.attempt q.attempt
          p.target q.target p.reached q.reached p.material q.material p.context q.context p.seed q.seed
          p.semanticState q.semanticState p.opened q.opened (congrArg (sourceHash35 s store cut u sigma) equal)
        exact congrArg (fun a => (a,Site33.openingStart)) attempts
      | salt q => simp [slotCtorClass36s] at same
      | tree q => simp [slotCtorClass36s] at same
      | tail q => simp [slotCtorClass36s] at same
    | salt p =>
      cases q with
      | salt q => exact prelude_point_keys36s s store cut u sigma guard precheck safe p q equal
      | start q => simp [slotCtorClass36s] at same
      | tree q => simp [slotCtorClass36s] at same
      | tail q => simp [slotCtorClass36s] at same
    | tree p =>
      cases q with
      | tree q => exact Or.inl (source_forest_point_keys36s s store cut u sigma guard safe p q equal)
      | start q => simp [slotCtorClass36s] at same
      | salt q => simp [slotCtorClass36s] at same
      | tail q => simp [slotCtorClass36s] at same
    | tail p =>
      cases q with
      | tail q => exact Or.inl (source_opening_tail_keys36s s store cut u sigma guard precheck safe p q equal)
      | start q => simp [slotCtorClass36s] at same
      | salt q => simp [slotCtorClass36s] at same
      | tree q => simp [slotCtorClass36s] at same
  · exfalso
    have kinds : openingSlotKind36s p ≠ openingSlotKind36s q := by
      intro h
      apply same
      rw [← opening_slot_class36s p,← opening_slot_class36s q,h]
    exact different_kinds35 _ (public_guard35 s.publicInput guard).1 _ _ _ _
      (opening_slot_shape36s _ s store _ guard p) (opening_slot_shape36s _ s store _ guard q) kinds equal

#print axioms opening_slot_shape36s
#print axioms opening_slot_class36s
#print axioms source_opening_slot_keys36s

theorem labelled_after_opening_point36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (x : (Occurrence33 × Bytes) × State)
    (hx : x ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (labelledAfter36s (sourceHash35 s store cut u sigma) s k target)).1)
    (bx : x.1.1.2.1 = .opening) :
    ∃ p : OpeningSlotPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma),
      openingSlotSite36s p = callSite36s x.1.1 ∧ openingSlotAddress36s p = x.1.2 := by
  obtain ⟨i,rx,sx⟩ := labelled_after_native_ordinal36s _ s k target x hx
  have role : x.1.1 = (k,Block33.opening,i) := rx.trans (congrArg (fun tag => (k,tag,i)) bx)
  have slot : (sourceOpening36s (sourceHash35 s store cut u sigma) s k target).1[i]? = some (x.1.2,x.2) := by
    have h := sx
    rw [bx] at h
    exact h
  obtain ⟨p,site,addr⟩ := source_opening_slot_point36s s store cut u sigma guard precheck k target reached i _ slot
  refine ⟨p,?_,addr⟩
  rw [site,role]
  rfl

theorem source_labelled_opening_hit36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma) (a b : Nat) (sa sb : Store)
    (ra : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a sa)
    (rb : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store b sb)
    (x y : (Occurrence33 × Bytes) × State)
    (hx : x ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (labelledAfter36s (sourceHash35 s store cut u sigma) s a sa)).1)
    (hy : y ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (labelledAfter36s (sourceHash35 s store cut u sigma) s b sb)).1)
    (bx : x.1.1.2.1 = .opening) (byy : y.1.1.2.1 = .opening)
    (equal : x.1.2 = y.1.2) : Intended36s s x.1.1 y.1.1 := by
  obtain ⟨p,ps,pa⟩ := labelled_after_opening_point36s s store cut u sigma guard precheck a sa ra x hx bx
  obtain ⟨q,qs,qa⟩ := labelled_after_opening_point36s s store cut u sigma guard precheck b sb rb y hy byy
  have keys := source_opening_slot_keys36s s store cut u sigma guard precheck safe p q (pa.trans (equal.trans qa.symm))
  simpa only [Intended36s,ps,qs] using keys

theorem source_prelude_opening_hit36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma) (a b : Nat) (sa sb : Store)
    (ra : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a sa)
    (rb : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store b sb)
    (x y : (Occurrence33 × Bytes) × State)
    (hx : x ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (labelledPrelude36s s a sa)).1)
    (hy : y ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (labelledAfter36s (sourceHash35 s store cut u sigma) s b sb)).1)
    (byy : y.1.1.2.1 = .opening)
    (equal : x.1.2 = y.1.2) : Intended36s s x.1.1 y.1.1 := by
  obtain ⟨p,ps,pa⟩ := labelled_prelude_point36s _ s store a sa ra x hx
  obtain ⟨q,qs,qa⟩ := labelled_after_opening_point36s s store cut u sigma guard precheck b sb rb y hy byy
  cases q with
  | salt q =>
    have keys := prelude_point_keys36s s store cut u sigma guard precheck safe p q
      (pa.trans (equal.trans qa.symm))
    have qs' : preludePointSite36s q = callSite36s y.1.1 := qs
    simpa only [Intended36s,ps,qs'] using keys
  | start q =>
    exfalso
    exact different_kinds35 _ (public_guard35 s.publicInput guard).1 _ _ _ _
      (prelude_point_shape36s _ s store guard p) (opening_start_shape35 _ _ _)
      (by cases p <;> simp [preludePointKind36s]) (pa.trans (equal.trans qa.symm))
  | tree q =>
    exfalso
    exact source_prelude_forest_ne36s s store cut u sigma guard p q (pa.trans (equal.trans qa.symm))
  | tail q =>
    exfalso
    exact different_kinds35 _ (public_guard35 s.publicInput guard).1 _ _ _ _
      (prelude_point_shape36s _ s store guard p) (opening_tail_shape36s _ s store _ q)
      (by
        intro h
        have c := opening_slot_class36s (.tail q : OpeningSlotPoint36s (sourceHash35 s store cut u sigma) s store
          (sourceWhole35 s store cut u sigma))
        have d : classOf36s (preludePointKind36s p) = 0 := by cases p <;> rfl
        simp only [openingSlotKind36s,slotCtorClass36s] at c
        rw [← h,d] at c
        exact absurd c (by decide))
      (pa.trans (equal.trans qa.symm))

#print axioms labelled_after_opening_point36s
#print axioms source_labelled_opening_hit36s
#print axioms source_prelude_opening_hit36s

theorem labelled_after_prefix_point36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (x : (Occurrence33 × Bytes) × State)
    (hx : x ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (labelledAfter36s (sourceHash35 s store cut u sigma) s k target)).1)
    (bx : x.1.1.2.1 = .prefixTranscript) :
    ∃ p : PrefixPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma),
      prefixPointSite36s p = callSite36s x.1.1 ∧ prefixPointAddress36s p = x.1.2 := by
  obtain ⟨i,rx,sx⟩ := labelled_after_prefix_ordinal36s _ s k target x hx bx
  obtain ⟨p,site,addr⟩ := source_prefix_slot_point36s s store cut u sigma guard precheck c2width k target reached i _ sx
  refine ⟨p,?_,addr⟩
  rw [site]
  simp only [callSite36s,rx]

theorem prefix_row_class36s (i : Nat) (phase : Fin 3) :
    classOf36s (rawPhaseKind36s (semanticKind35 i) phase) = 3 ∨ classOf36s (rawPhaseKind36s (semanticKind35 i) phase) = 4 := by
  unfold rawPhaseKind36s semanticKind35
  split_ifs <;> simp [classOf36s]

theorem forest_class36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (f : ForestPoint36s H s store domain) : classOf36s (forestPointKind36s f) = 1 := by
  unfold forestPointKind36s
  split_ifs
  · cases f.source.tree <;> rfl
  · rfl

theorem prefix_opening_kind_ne36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) (domain : Set Bytes)
    (guard : sourcePublicCheck s.publicInput = true)
    (p : PrefixPoint36s H s store domain) (q : OpeningSlotPoint36s H s store domain)
    (different : classOf36s (prefixPointKind36s p) ≠ classOf36s (openingSlotKind36s q)) :
    prefixPointAddress36s p ≠ openingSlotAddress36s q :=
  different_kinds35 _ (public_guard35 s.publicInput guard).1 _ _ _ _
    (prefix_point_shape36s H s store domain p) (opening_slot_shape36s H s store domain guard q)
    (fun h => different (congrArg classOf36s h))

theorem source_prefix_opening_hit36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (safe : ¬ sourceBad35 s store cut u sigma) (a b : Nat) (sa sb : Store)
    (ra : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a sa)
    (rb : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store b sb)
    (x y : (Occurrence33 × Bytes) × State)
    (hx : x ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (labelledAfter36s (sourceHash35 s store cut u sigma) s a sa)).1)
    (hy : y ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (labelledAfter36s (sourceHash35 s store cut u sigma) s b sb)).1)
    (bx : x.1.1.2.1 = .prefixTranscript) (byy : y.1.1.2.1 = .opening)
    (equal : x.1.2 = y.1.2) : Intended36s s x.1.1 y.1.1 := by
  obtain ⟨p,ps,pa⟩ := labelled_after_prefix_point36s s store cut u sigma guard precheck c2width a sa ra x hx bx
  obtain ⟨q,qs,qa⟩ := labelled_after_opening_point36s s store cut u sigma guard precheck b sb rb y hy byy
  have same : prefixPointAddress36s p = openingSlotAddress36s q := pa.trans (equal.trans qa.symm)
  have clsq := opening_slot_class36s q
  cases p with
  | forest f =>
    have cf : classOf36s (prefixPointKind36s (.forest f)) = 1 := forest_class36s f
    cases q with
    | tree g =>
      have keys := source_forest_point_keys36s s store cut u sigma guard safe f g same
      have ps' : forestPointSite36s f = callSite36s x.1.1 := ps
      have qs' : forestPointSite36s g = callSite36s y.1.1 := qs
      exact Or.inl (ps'.symm.trans (keys.trans qs'))
    | salt g => exact (source_prelude_forest_ne36s s store cut u sigma guard g f same.symm).elim
    | start g =>
      exact (prefix_opening_kind_ne36s _ s store _ guard _ _ (by rw [cf,clsq]; simp [slotCtorClass36s]) same).elim
    | tail g =>
      exact (prefix_opening_kind_ne36s _ s store _ guard _ _ (by rw [cf,clsq]; simp [slotCtorClass36s]) same).elim
  | start r =>
    have cf : classOf36s (prefixPointKind36s (.start r)) = 4 := rfl
    cases q with
    | tree g => exact (prefix_opening_kind_ne36s _ s store _ guard _ _ (by rw [cf,clsq]; simp [slotCtorClass36s]) same).elim
    | salt g => exact (prefix_opening_kind_ne36s _ s store _ guard _ _ (by rw [cf,clsq]; simp [slotCtorClass36s]) same).elim
    | start g => exact (prefix_opening_kind_ne36s _ s store _ guard _ _ (by rw [cf,clsq]; simp [slotCtorClass36s]) same).elim
    | tail g => exact (prefix_opening_kind_ne36s _ s store _ guard _ _ (by rw [cf,clsq]; simp [slotCtorClass36s]) same).elim
  | row r i ib phase =>
    have cf := prefix_row_class36s i phase
    have cf' : classOf36s (prefixPointKind36s (.row r i ib phase)) = 3 ∨
        classOf36s (prefixPointKind36s (.row r i ib phase)) = 4 := cf
    cases q with
    | tree g =>
      exact (prefix_opening_kind_ne36s _ s store _ guard _ _ (by rcases cf' with h | h <;> rw [h,clsq] <;> simp [slotCtorClass36s]) same).elim
    | salt g =>
      exact (prefix_opening_kind_ne36s _ s store _ guard _ _ (by rcases cf' with h | h <;> rw [h,clsq] <;> simp [slotCtorClass36s]) same).elim
    | start g =>
      exact (prefix_opening_kind_ne36s _ s store _ guard _ _ (by rcases cf' with h | h <;> rw [h,clsq] <;> simp [slotCtorClass36s]) same).elim
    | tail g =>
      cases g with
      | row g =>
        exact (source_semantic_opening_raw_ne36s s store cut u sigma guard safe r g.rail i g.row ib g.bound phase g.phase same).elim
      | rho g =>
        exact (source_rho_semantic_raw_ne36s s store cut u sigma guard precheck safe g.source r g.positions g.state
          g.accepted i ib phase g.phase same).elim
      | query g =>
        cases g with
        | root g =>
          exact (different_kinds35 _ (public_guard35 s.publicInput guard).1 _ _ _ _
            (prefix_point_shape36s _ s store _ (.row r i ib phase)) (scanner_root_shape36s _ s store g)
            (by
              show rawPhaseKind36s (semanticKind35 i) phase ≠ .open31
              unfold rawPhaseKind36s semanticKind35
              split_ifs <;> decide) same).elim
        | pair g j jb advance =>
          have other := source_scanner_other_raw_ne36s s store cut u sigma guard precheck safe g
            (semanticAbsorb36s r i) (r.reads.2 i ib).1 (semanticKind35 i)
            (semantic_shape35 _ _ i _ _ (by have := r.capBound; omega) (r.payloadWidth i ib))
            (by unfold semanticKind35; split_ifs <;> decide)
            (by simp only [semanticAbsorb36s,semanticRail35,semantic_length35]; omega) j (by omega) advance phase
          exact (other same.symm).elim

#print axioms labelled_after_prefix_point36s
#print axioms source_prefix_opening_hit36s
theorem tree_site_not_semantic36s (tree n r ph : Nat) : treeSite33 tree n ≠ Site33.semantic r ph := by
  unfold treeSite33
  split_ifs <;> intro h <;> cases h

theorem semantic_parts_site_lt15_36s {P : Type} (k : Nat) (site : P → Nat × Site33) (addr : P → Bytes)
    (i : Nat) (e : Bytes × State) (parts : SemanticPartsLabel36s k site addr i e) :
    ∃ p, site p = (k,site33 .prefixTranscript (2*2^18+i)) ∧ addr p = e.1 ∧
      ∀ r ph, (site p).2 = .semantic r ph → r < 15 := by
  rcases parts with ⟨p,bound,seen,raw⟩ | ⟨p,lower,bound,seen,raw⟩ | ⟨p,lower,bound,seen,raw⟩
  · refine ⟨p,seen.trans (congrArg (fun st => (k,st)) (first_semantic_ordinal36s i bound)),raw,?_⟩
    intro r ph h
    rw [seen] at h
    simp only [Site33.semantic.injEq] at h
    omega
  · have codec := (prefix_c2_site36s (i-6) bound).symm
    have ordinal : 2*2^18+6+(i-6) = 2*2^18+i := by omega
    have st : treeSite33 1 (i-6) = site33 .prefixTranscript (2*2^18+i) :=
      codec.trans (congrArg (site33 .prefixTranscript) ordinal)
    refine ⟨p,seen.trans (congrArg (fun st => (k,st)) st),raw,?_⟩
    intro r ph h
    rw [seen] at h
    exact (tree_site_not_semantic36s 1 (i-6) r ph h).elim
  · have codec := later_semantic_ordinal36s (i-(6+PModel.offset 18 19)) bound
    have count := height18_count36s
    have ordinal : 4*2^18+5+(i-(6+PModel.offset 18 19)) = 2*2^18+i := by omega
    have st := codec.trans (congrArg (site33 .prefixTranscript) ordinal)
    refine ⟨p,seen.trans (congrArg (fun st => (k,st)) st),raw,?_⟩
    intro r ph h
    rw [seen] at h
    simp only [Site33.semantic.injEq] at h
    omega

theorem source_semantic_slot_point_lt15_36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (ready : Ready) (q : PreludeSource35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data k target) s.publicInput ready)
    (accepted : (eval (sourceHash35 s store cut u sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).2.outcome = .Accepted ready)
    (i : Nat) (e : Bytes × State)
    (slot : (eval (sourceHash35 s store cut u sigma) (semanticProgram35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data k target) s.publicInput ready s.helper
      (paddingAt14m (sourceHash35 s store cut u sigma) (backbone21 s) (padding21 s)
        (attemptData7 (backbone21 s).data k target)) (backbone21 s).encodeC2 (backbone21 s).maskSum)).1[i]? = some e) :
    ∃ p : PrefixPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma),
      prefixPointSite36s p = (k,site33 .prefixTranscript (2*2^18+i)) ∧ prefixPointAddress36s p = e.1 ∧
      ∀ r ph, (prefixPointSite36s p).2 = .semantic r ph → r < 15 := by
  exact semantic_parts_site_lt15_36s k prefixPointSite36s prefixPointAddress36s i e
    (source_semantic_classify36s s store cut u sigma guard precheck c2width k target reached ready q accepted i e slot)

theorem source_prefix_slot_point_lt15_36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (i : Nat) (e : Bytes × State)
    (slot : (sourceTranscript36s (sourceHash35 s store cut u sigma) s k target).1[i]? = some e) :
    ∃ p : PrefixPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma),
      prefixPointSite36s p = (k,site33 .prefixTranscript i) ∧ prefixPointAddress36s p = e.1 ∧
      ∀ r ph, (prefixPointSite36s p).2 = .semantic r ph → r < 15 := by
  let H := sourceHash35 s store cut u sigma
  let d := attemptData7 (backbone21 s).data k target
  let r := eval H (preludeProgram14m d s.publicInput)
  let pad := paddingAt14m H (backbone21 s) (padding21 s) d
  change (afterPrefixResult36s H d s.publicInput s.history s.helper pad (backbone21 s).encodeC2
    (backbone21 s).maskSum r).1[i]? = some e at slot
  cases outcome : r.2.outcome with
  | Rejected why =>
    have noReads := prefix_rejected_reads36s H d s.publicInput s.history s.helper pad
      (backbone21 s).encodeC2 (backbone21 s).maskSum r why outcome
    rw [noReads] at slot
    simp at slot
  | Accepted ready =>
    obtain ⟨q⟩ := prelude_source35 H d s.publicInput ready outcome
    rcases prefix_tree_or_semantic36s H d s.publicInput s.history s.helper pad
      (backbone21 s).encodeC2 (backbone21 s).maskSum r ready outcome i e slot with body | ⟨index,read⟩ | ⟨lower,sem⟩
    · let f := sourceC1Forest36s s store cut u sigma guard precheck k target reached ready q outcome
      have fields := source_c1_forest_fields36s s store cut u sigma guard precheck k target reached ready q outcome
      have fi : f.input = input (nonceId d.coins.1) ready := fields.1
      have ft : f.tree = .c1 := fields.2.1
      have fa : f.source.attempt = k := fields.2.2
      have native : (eval H (nativeTreeCode36s s.publicInput f.input 18 f.tree)).1[i]? = some e := by
        rw [fi,ft]
        exact body
      obtain ⟨p,site,addr⟩ := native_forest_slot36s H s store _ f i e native
      have bound := slot_bound36s _ i e body
      rw [body_tree_count36s] at bound
      have trees : treeNumber36s f.tree = 0 := congrArg treeNumber36s ft
      have labelled : (f.source.attempt,treeSite33 (treeNumber36s f.tree) i) = (k,treeSite33 0 i) :=
        Prod.ext fa (congrArg (fun tr => treeSite33 tr i) trees)
      have codec : treeSite33 0 i = site33 .prefixTranscript i := (prefix_c1_site36s i bound).symm
      exact ⟨.forest p,(site.trans labelled).trans (congrArg (fun st => (k,st)) codec),addr,
        fun r ph h => (tree_site_not_semantic36s _ _ r ph h).elim⟩
    · let f := sourceFirstRail36s s store cut u sigma precheck k target reached ready q outcome
      have fields := source_first_rail_fields36s s store cut u sigma precheck k target reached ready q outcome
      have fa : f.attempt = k := fields.1
      have fr : semanticRoot36s f = sourceSemanticRoot35 H d s.publicInput ready q := fields.2
      have ordinal : PModel.offset 18 19 = i := by have := height18_count36s; omega
      have codec : Site33.semanticStart = site33 .prefixTranscript i :=
        prefix_start_site36s.symm.trans (congrArg (site33 .prefixTranscript) ordinal)
      have labelled : (f.attempt,Site33.semanticStart) = (k,site33 .prefixTranscript i) :=
        Prod.ext fa codec
      have raw : sourceSemanticRoot35 H d s.publicInput ready q =
          AspisRR.Repaired.frameAddress s.publicInput (.start (PModel.foldRow s.publicInput H (input (nonceId d.coins.1) ready) 18 0)) := by
        unfold sourceSemanticRoot35
        exact congrArg (semanticStartAddress s.publicInput) (native_c1_root35 H d s.publicInput ready q).symm
      exact ⟨.start f,labelled,fr.trans (raw.trans (congrArg Prod.fst read).symm),
        fun r ph h => by cases h⟩
    · have seen : (eval H (semanticProgram35 H d s.publicInput ready s.helper pad
          (backbone21 s).encodeC2 (backbone21 s).maskSum)).1[i-2*2^18]? = some e := by
        simpa only [semanticProgram35,prefixSemantic36s] using sem
      obtain ⟨p,site,addr,lt⟩ := source_semantic_slot_point_lt15_36s s store cut u sigma guard precheck c2width
        k target reached ready q outcome (i-2*2^18) e seen
      have ordinal : 2*2^18+(i-2*2^18) = i := by omega
      have labelled : (k,site33 .prefixTranscript (2*2^18+(i-2*2^18))) = (k,site33 .prefixTranscript i) :=
        congrArg (fun j => (k,site33 .prefixTranscript j)) ordinal
      exact ⟨p,site.trans labelled,addr,lt⟩

#print axioms source_prefix_slot_point_lt15_36s

theorem source_prelude_prefix_hit36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (a b : Nat) (sa sb : Store)
    (ra : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a sa)
    (rb : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store b sb)
    (x y : (Occurrence33 × Bytes) × State)
    (hx : x ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (labelledPrelude36s s a sa)).1)
    (hy : y ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (labelledAfter36s (sourceHash35 s store cut u sigma) s b sb)).1)
    (byy : y.1.1.2.1 = .prefixTranscript)
    (equal : x.1.2 = y.1.2) : Intended36s s x.1.1 y.1.1 := by
  obtain ⟨p,ps,pa⟩ := labelled_prelude_point36s _ s store a sa ra x hx
  obtain ⟨q,qs,qa⟩ := labelled_after_prefix_point36s s store cut u sigma guard precheck c2width b sb rb y hy byy
  exact (source_prelude_prefix_ne36s s store cut u sigma guard p q (pa.trans (equal.trans qa.symm))).elim

theorem arithmetic_rows_width36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (q : ArithmeticPrefix35 H s k store) :
    ∀ z ∈ arithmeticRows35 H s k store q, z.payload.length = semanticPayloadWidth35 z.row := by
  have sums := sumcheck_row_shapes35 _ _ _ _ _ _ _ _ _ q.path
  have sumWidth : ∀ z ∈ q.result.rows, z.payload.length = semanticPayloadWidth35 z.row := by
    intro z hz
    have sh := sums z hz
    rw [sh.2.2.2]
    simp only [semanticPayloadWidth35,if_neg (by omega : z.row ≠ 2),
      if_neg (by omega : ¬ z.row < 14),if_neg (by omega : z.row ≠ 14),if_pos (by omega : z.row < 25)]
  cases complete : q.result.cut with
  | some why => simpa only [arithmeticRows35,complete] using sumWidth
  | none =>
    intro z hz
    simp only [arithmeticRows35,complete,List.mem_append] at hz
    rcases hz with sum | circle
    · exact sumWidth z sum
    · have sh := circle_row_shapes35 _ _ _ H q.result.cursor z circle
      rcases sh with ⟨eq,len⟩ | ⟨eq,len⟩
      · simpa [eq,semanticPayloadWidth35] using len
      · simpa [eq,semanticPayloadWidth35] using len

structure ArithPoint36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) where
  attempt : Nat
  target : Store
  reached : Reached35 H s 8 0 store attempt target
  pre : ArithmeticPrefix35 H s attempt target
  row : Nat
  z : Row4
  seen : (arithmeticRows35 H s attempt target pre)[row]? = some z
  phase : Fin 3

def arithPointSite36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (p : ArithPoint36s H s store) : Nat × Site33 := (p.attempt,.semantic (15+p.row) p.phase.val)

def arithPointAddress36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (p : ArithPoint36s H s store) : Bytes := (rowSlotRead36s s.publicInput p.z p.phase).1

def arithPointKind36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (p : ArithPoint36s H s store) : Kind35 := rawPhaseKind36s (semanticKind35 p.z.row) p.phase

theorem arith_point_shape36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (p : ArithPoint36s H s store) :
    Shape35 s.publicInput.pubBytes.length (arithPointKind36s p) (arithPointAddress36s p) := by
  have mem := List.mem_of_getElem? p.seen
  have az := (row_chain_answers35 s.publicInput H 15 _ _ (arithmetic_rows_chain35 H s p.attempt p.target p.pre)
    p.z mem).1
  have bounds := arithmetic_rows_bounds35 H s p.attempt p.target p.pre p.z mem
  have width := arithmetic_rows_width36s H s p.attempt p.target p.pre p.z mem
  unfold arithPointAddress36s arithPointKind36s
  rw [row_slot_address36s _ H p.z az]
  exact raw_phase_shape36s _ H _ _ (semantic_shape35 _ _ _ _ _ bounds.2 width) p.phase

theorem source_arith_point_keys36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (p q : ArithPoint36s (sourceHash35 s store cut u sigma) s store)
    (equal : arithPointAddress36s p = arithPointAddress36s q) : arithPointSite36s p = arithPointSite36s q := by
  obtain ⟨ha,hi,hp⟩ := source_arithmetic_raw_keys36s s store cut u sigma guard precheck safe p.attempt q.attempt
    p.target q.target p.reached q.reached p.pre q.pre p.row q.row p.z q.z p.seen q.seen p.phase q.phase equal
  simp only [arithPointSite36s,ha,hi,hp]

theorem labelled_after_arith_point36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (x : (Occurrence33 × Bytes) × State)
    (hx : x ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (labelledAfter36s (sourceHash35 s store cut u sigma) s k target)).1)
    (bx : x.1.1.2.1 = .arithmetic) :
    ∃ p : ArithPoint36s (sourceHash35 s store cut u sigma) s store,
      arithPointSite36s p = callSite36s x.1.1 ∧ arithPointAddress36s p = x.1.2 := by
  obtain ⟨i,rx,sx⟩ := labelled_after_native_ordinal36s _ s k target x hx
  have role : x.1.1 = (k,Block33.arithmetic,i) := rx.trans (congrArg (fun tag => (k,tag,i)) bx)
  have slot : (sourceArithmetic36s (sourceHash35 s store cut u sigma) s k target).1[i]? = some (x.1.2,x.2) := by
    have h := sx
    rw [bx] at h
    exact h
  obtain ⟨q,z,seen,zrow,eq⟩ := source_arithmetic_slot36s _ s k target i _ slot
  refine ⟨⟨k,target,reached,q,i/3,z,seen,⟨i%3,by omega⟩⟩,?_,?_⟩
  · rw [role]
    rfl
  · exact congrArg Prod.fst eq.symm

theorem source_labelled_arith_hit36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma) (a b : Nat) (sa sb : Store)
    (ra : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a sa)
    (rb : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store b sb)
    (x y : (Occurrence33 × Bytes) × State)
    (hx : x ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (labelledAfter36s (sourceHash35 s store cut u sigma) s a sa)).1)
    (hy : y ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (labelledAfter36s (sourceHash35 s store cut u sigma) s b sb)).1)
    (bx : x.1.1.2.1 = .arithmetic) (byy : y.1.1.2.1 = .arithmetic)
    (equal : x.1.2 = y.1.2) : Intended36s s x.1.1 y.1.1 := by
  obtain ⟨p,ps,pa⟩ := labelled_after_arith_point36s s store cut u sigma a sa ra x hx bx
  obtain ⟨q,qs,qa⟩ := labelled_after_arith_point36s s store cut u sigma b sb rb y hy byy
  have keys := source_arith_point_keys36s s store cut u sigma guard precheck safe p q (pa.trans (equal.trans qa.symm))
  exact Or.inl (ps.symm.trans (keys.trans qs))

theorem arith_class36s {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} (p : ArithPoint36s H s store) :
    classOf36s (arithPointKind36s p) = 3 ∨ classOf36s (arithPointKind36s p) = 4 :=
  prefix_row_class36s p.z.row p.phase

theorem source_prelude_arith_hit36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true)
    (a b : Nat) (sa sb : Store)
    (ra : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a sa)
    (rb : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store b sb)
    (x y : (Occurrence33 × Bytes) × State)
    (hx : x ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (labelledPrelude36s s a sa)).1)
    (hy : y ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (labelledAfter36s (sourceHash35 s store cut u sigma) s b sb)).1)
    (byy : y.1.1.2.1 = .arithmetic)
    (equal : x.1.2 = y.1.2) : Intended36s s x.1.1 y.1.1 := by
  obtain ⟨p,ps,pa⟩ := labelled_prelude_point36s _ s store a sa ra x hx
  obtain ⟨q,qs,qa⟩ := labelled_after_arith_point36s s store cut u sigma b sb rb y hy byy
  have d : classOf36s (preludePointKind36s p) = 0 := by cases p <;> rfl
  exact (different_kinds35 _ (public_guard35 s.publicInput guard).1 _ _ _ _
    (prelude_point_shape36s _ s store guard p) (arith_point_shape36s _ s store q)
    (fun h => by
      have := arith_class36s q
      rw [← h,d] at this
      omega) (pa.trans (equal.trans qa.symm))).elim

#print axioms source_prelude_prefix_hit36s
#print axioms arithmetic_rows_width36s
#print axioms arith_point_shape36s
#print axioms source_labelled_arith_hit36s
#print axioms source_prelude_arith_hit36s

theorem source_semantic_arithmetic_raw_ne_lt15_36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (p : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (k : Nat) (target : Store)
    (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (q : ArithmeticPrefix35 (sourceHash35 s store cut u sigma) s k target)
    (i j : Nat) (ib : i < p.cap) (ilt : i < 15) (z : Row4) (slot : (arithmeticRows35 (sourceHash35 s store cut u sigma) s k target q)[j]? = some z)
    (a b : Fin 3) : rawPhase36s (sourceHash35 s store cut u sigma) (semanticAbsorb36s p i) a ≠
      (rowSlotRead36s s.publicInput z b).1 := by
  let H := sourceHash35 s store cut u sigma
  have az := (row_chain_answers35 s.publicInput H 15 _ _ (arithmetic_rows_chain35 H s k target q)
    z (List.mem_of_getElem? slot)).1
  rw [row_slot_address36s _ H z az]
  have zd := (source_arithmetic_rows_domain35 s store cut u sigma precheck k target reached q) z (List.mem_of_getElem? slot)
  have zb := arithmetic_rows_bounds35 H s k target q z (List.mem_of_getElem? slot)
  simp only [AspisRR.Repaired.frameAddress] at zd
  apply raw_phase_inputs_ne36s H _ (source_injective35 s store cut u sigma guard safe) _ _ (p.reads.2 i ib).1 zd.1
  · simp only [semanticAbsorb36s,semanticRail35,semantic_length35]; omega
  · rw [semantic_length35]; omega
  · intro equal
    have rows := semantic_row35 _ _ i z.row (p.messages i).1 z.tag (p.messages i).2 z.payload
      (by have := p.capBound; omega) zb.2 equal
    omega

theorem labelled_after_prefix_point_lt15_36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (x : (Occurrence33 × Bytes) × State)
    (hx : x ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (labelledAfter36s (sourceHash35 s store cut u sigma) s k target)).1)
    (bx : x.1.1.2.1 = .prefixTranscript) :
    ∃ p : PrefixPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma),
      prefixPointSite36s p = callSite36s x.1.1 ∧ prefixPointAddress36s p = x.1.2 ∧
      ∀ r ph, (prefixPointSite36s p).2 = .semantic r ph → r < 15 := by
  obtain ⟨i,rx,sx⟩ := labelled_after_prefix_ordinal36s _ s k target x hx bx
  obtain ⟨p,site,addr,lt⟩ := source_prefix_slot_point_lt15_36s s store cut u sigma guard precheck c2width k target reached i _ sx
  refine ⟨p,?_,addr,lt⟩
  rw [site]
  simp only [callSite36s,rx]

theorem source_rho_arith_raw_ne36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (p : ScannedAttempt36s (sourceHash35 s store cut u sigma) s store)
    (positions : List Nat) (state : State)
    (accepted : (scannerReceipt36s (sourceHash35 s store cut u sigma) s store p).outcome = .accepted positions state)
    (q : ArithPoint36s (sourceHash35 s store cut u sigma) s store) (a : Fin 3) :
    rawPhase36s (sourceHash35 s store cut u sigma) (OpeningFrame5.absorb state 32 []).address a ≠
      arithPointAddress36s q := by
  have mem := List.mem_of_getElem? q.seen
  have az := (row_chain_answers35 s.publicInput (sourceHash35 s store cut u sigma) 15 _ _
    (arithmetic_rows_chain35 (sourceHash35 s store cut u sigma) s q.attempt q.target q.pre) q.z mem).1
  have zd := (source_arithmetic_rows_domain35 s store cut u sigma precheck q.attempt q.target q.reached q.pre) q.z mem
  have zb := arithmetic_rows_bounds35 (sourceHash35 s store cut u sigma) s q.attempt q.target q.pre q.z mem
  simp only [AspisRR.Repaired.frameAddress] at zd
  unfold arithPointAddress36s
  rw [row_slot_address36s _ (sourceHash35 s store cut u sigma) q.z az]
  apply raw_phase_inputs_ne36s _ _ (source_injective35 s store cut u sigma guard safe) _ _
    (source_rho_absorb_domain36s s store cut u sigma precheck p positions state accepted) zd.1
  · rw [source_opening_length35]; simp
  · rw [semantic_length35]; omega
  · exact (semantic_opening_absorb_ne36s _ _ q.z.row 32 _ _ [] zb.2 (by omega) (by omega)).symm

theorem source_prefix_arith_hit36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (safe : ¬ sourceBad35 s store cut u sigma) (a b : Nat) (sa sb : Store)
    (ra : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a sa)
    (rb : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store b sb)
    (x y : (Occurrence33 × Bytes) × State)
    (hx : x ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (labelledAfter36s (sourceHash35 s store cut u sigma) s a sa)).1)
    (hy : y ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (labelledAfter36s (sourceHash35 s store cut u sigma) s b sb)).1)
    (bx : x.1.1.2.1 = .prefixTranscript) (byy : y.1.1.2.1 = .arithmetic)
    (equal : x.1.2 = y.1.2) : Intended36s s x.1.1 y.1.1 := by
  obtain ⟨p,ps,pa,lt⟩ := labelled_after_prefix_point_lt15_36s s store cut u sigma guard precheck c2width a sa ra x hx bx
  obtain ⟨q,qs,qa⟩ := labelled_after_arith_point36s s store cut u sigma b sb rb y hy byy
  have same : prefixPointAddress36s p = arithPointAddress36s q := pa.trans (equal.trans qa.symm)
  have cq := arith_class36s q
  have kinds : prefixPointKind36s p ≠ arithPointKind36s q → False := fun hne =>
    different_kinds35 _ (public_guard35 s.publicInput guard).1 _ _ _ _
      (prefix_point_shape36s _ s store _ p) (arith_point_shape36s _ s store q) hne same
  cases p with
  | forest f =>
    have cf : classOf36s (prefixPointKind36s (.forest f)) = 1 := forest_class36s f
    exact (kinds (fun h => by rw [h] at cf; omega)).elim
  | start r =>
    exact (kinds (by
      show Kind35.semanticStart ≠ rawPhaseKind36s (semanticKind35 q.z.row) q.phase
      unfold rawPhaseKind36s semanticKind35
      split_ifs <;> decide)).elim
  | row r i ib phase =>
    have ilt := lt i phase.val rfl
    exact (source_semantic_arithmetic_raw_ne_lt15_36s s store cut u sigma guard precheck safe r q.attempt q.target
      q.reached q.pre i q.row ib ilt q.z q.seen phase q.phase same).elim

theorem source_arith_opening_hit36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma) (a b : Nat) (sa sb : Store)
    (ra : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a sa)
    (rb : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store b sb)
    (x y : (Occurrence33 × Bytes) × State)
    (hx : x ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (labelledAfter36s (sourceHash35 s store cut u sigma) s a sa)).1)
    (hy : y ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (labelledAfter36s (sourceHash35 s store cut u sigma) s b sb)).1)
    (bx : x.1.1.2.1 = .arithmetic) (byy : y.1.1.2.1 = .opening)
    (equal : x.1.2 = y.1.2) : Intended36s s x.1.1 y.1.1 := by
  obtain ⟨p,ps,pa⟩ := labelled_after_arith_point36s s store cut u sigma a sa ra x hx bx
  obtain ⟨q,qs,qa⟩ := labelled_after_opening_point36s s store cut u sigma guard precheck b sb rb y hy byy
  have same : arithPointAddress36s p = openingSlotAddress36s q := pa.trans (equal.trans qa.symm)
  have cp := arith_class36s p
  have clsq := opening_slot_class36s q
  have byKind : arithPointKind36s p ≠ openingSlotKind36s q → False := fun hne =>
    different_kinds35 _ (public_guard35 s.publicInput guard).1 _ _ _ _
      (arith_point_shape36s _ s store p) (opening_slot_shape36s _ s store _ guard q) hne same
  have mem := List.mem_of_getElem? p.seen
  have az := (row_chain_answers35 s.publicInput (sourceHash35 s store cut u sigma) 15 _ _
    (arithmetic_rows_chain35 (sourceHash35 s store cut u sigma) s p.attempt p.target p.pre) p.z mem).1
  have zd := (source_arithmetic_rows_domain35 s store cut u sigma precheck p.attempt p.target p.reached p.pre) p.z mem
  have zb := arithmetic_rows_bounds35 (sourceHash35 s store cut u sigma) s p.attempt p.target p.pre p.z mem
  have zw := arithmetic_rows_width36s (sourceHash35 s store cut u sigma) s p.attempt p.target p.pre p.z mem
  simp only [AspisRR.Repaired.frameAddress] at zd
  have e : arithPointAddress36s p = rawPhase36s (sourceHash35 s store cut u sigma)
      (semanticAbsorbAddress p.z.before p.z.row p.z.tag p.z.payload) p.phase := by
    unfold arithPointAddress36s
    exact row_slot_address36s _ (sourceHash35 s store cut u sigma) p.z az p.phase
  cases q with
  | start g =>
    exact (byKind (fun h => by rw [h] at cp; rw [clsq] at cp; simp [slotCtorClass36s] at cp)).elim
  | salt g =>
    exact (byKind (fun h => by rw [h] at cp; rw [clsq] at cp; simp [slotCtorClass36s] at cp)).elim
  | tree g =>
    exact (byKind (fun h => by rw [h] at cp; rw [clsq] at cp; simp [slotCtorClass36s] at cp)).elim
  | tail g =>
    cases g with
    | row g =>
      exact (source_arithmetic_opening_raw_ne36s s store cut u sigma guard precheck safe g.rail p.attempt p.target
        p.reached p.pre g.row p.row g.bound p.z p.seen p.phase g.phase same).elim
    | rho g =>
      exact (source_rho_arith_raw_ne36s s store cut u sigma guard precheck safe g.source g.positions g.state
        g.accepted p g.phase same.symm).elim
    | query g =>
      cases g with
      | root g =>
        exact (byKind (by
          show arithPointKind36s p ≠ Kind35.open31
          unfold arithPointKind36s rawPhaseKind36s semanticKind35
          split_ifs <;> decide)).elim
      | pair g j jb advance =>
        have other := source_scanner_other_raw_ne36s s store cut u sigma guard precheck safe g
          (semanticAbsorbAddress p.z.before p.z.row p.z.tag p.z.payload) zd.1 (semanticKind35 p.z.row)
          (semantic_shape35 _ _ _ _ _ zb.2 zw)
          (by unfold semanticKind35; split_ifs <;> decide)
          (by rw [semantic_length35]; omega) j (by omega) advance p.phase
        exact (other (same.symm.trans e)).elim

#print axioms source_prefix_arith_hit36s
#print axioms source_arith_opening_hit36s

theorem intended_symm36s {C D : Type} (s : CallInputs21 C D) (a b : Occurrence33)
    (h : Intended36s s a b) : Intended36s s b a := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
  · exact Or.inr (Or.inr ⟨h.2.1,h.1,h.2.2.symm⟩)

theorem labelled_after_block36s {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (target : Store)
    (e : (Occurrence33 × Bytes) × State)
    (member : e ∈ (eval (nativeLabelHash36s H) (labelledAfter36s H s k target)).1) :
    e.1.1.2.1 = .prefixTranscript ∨ e.1.1.2.1 = .arithmetic ∨ e.1.1.2.1 = .opening := by
  obtain ⟨i,_,sx⟩ := labelled_after_native_ordinal36s H s k target e member
  cases hb : e.1.1.2.1 <;> first
    | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
    | (exfalso; rw [hb] at sx; simp [nativeAfterBlock36s] at sx)

theorem source_after_after_hit36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (safe : ¬ sourceBad35 s store cut u sigma) (a b : Nat) (sa sb : Store)
    (ra : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a sa)
    (rb : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store b sb)
    (x y : (Occurrence33 × Bytes) × State)
    (hx : x ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (labelledAfter36s (sourceHash35 s store cut u sigma) s a sa)).1)
    (hy : y ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (labelledAfter36s (sourceHash35 s store cut u sigma) s b sb)).1)
    (equal : x.1.2 = y.1.2) : Intended36s s x.1.1 y.1.1 := by
  rcases labelled_after_block36s _ s a sa x hx with bx | bx | bx <;>
  rcases labelled_after_block36s _ s b sb y hy with byy | byy | byy
  · exact source_labelled_prefix_hit36s s store cut u sigma guard precheck c2width safe a b sa sb ra rb x y hx hy bx byy equal
  · exact source_prefix_arith_hit36s s store cut u sigma guard precheck c2width safe a b sa sb ra rb x y hx hy bx byy equal
  · exact source_prefix_opening_hit36s s store cut u sigma guard precheck c2width safe a b sa sb ra rb x y hx hy bx byy equal
  · exact intended_symm36s s _ _ (source_prefix_arith_hit36s s store cut u sigma guard precheck c2width safe b a sb sa rb ra y x hy hx byy bx equal.symm)
  · exact source_labelled_arith_hit36s s store cut u sigma guard precheck safe a b sa sb ra rb x y hx hy bx byy equal
  · exact source_arith_opening_hit36s s store cut u sigma guard precheck safe a b sa sb ra rb x y hx hy bx byy equal
  · exact intended_symm36s s _ _ (source_prefix_opening_hit36s s store cut u sigma guard precheck c2width safe b a sb sa rb ra y x hy hx byy bx equal.symm)
  · exact intended_symm36s s _ _ (source_arith_opening_hit36s s store cut u sigma guard precheck safe b a sb sa rb ra y x hy hx byy bx equal.symm)
  · exact source_labelled_opening_hit36s s store cut u sigma guard precheck safe a b sa sb ra rb x y hx hy bx byy equal

theorem source_prelude_after_hit36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (safe : ¬ sourceBad35 s store cut u sigma) (a b : Nat) (sa sb : Store)
    (ra : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a sa)
    (rb : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store b sb)
    (x y : (Occurrence33 × Bytes) × State)
    (hx : x ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (labelledPrelude36s s a sa)).1)
    (hy : y ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (labelledAfter36s (sourceHash35 s store cut u sigma) s b sb)).1)
    (equal : x.1.2 = y.1.2) : Intended36s s x.1.1 y.1.1 := by
  rcases labelled_after_block36s _ s b sb y hy with byy | byy | byy
  · exact source_prelude_prefix_hit36s s store cut u sigma guard precheck c2width a b sa sb ra rb x y hx hy byy equal
  · exact source_prelude_arith_hit36s s store cut u sigma guard a b sa sb ra rb x y hx hy byy equal
  · exact source_prelude_opening_hit36s s store cut u sigma guard precheck safe a b sa sb ra rb x y hx hy byy equal

theorem source_whole_history_hit36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (x y : (Occurrence33 × Bytes) × State)
    (hx : x ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (guarded33 s store)).1)
    (hy : y ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (guarded33 s store)).1)
    (equal : x.1.2 = y.1.2) : Intended36s s x.1.1 y.1.1 := by
  have call : guarded33 s store = call33 s 8 0 store := by
    unfold guarded33
    rw [if_pos precheck]
  rw [call] at hx hy
  obtain ⟨a,sa,ra,hxa⟩ := labelled_call_read_attempt36s _ s 8 0 store x hx
  obtain ⟨b,sb,rb,hyb⟩ := labelled_call_read_attempt36s _ s 8 0 store y hy
  rw [labelled_attempt_reads36s,List.mem_append] at hxa hyb
  rcases hxa with hxa | hxa <;> rcases hyb with hyb | hyb
  · exact source_prelude_hit36s s store cut u sigma guard precheck safe a b sa sb ra rb x y hxa hyb equal
  · exact source_prelude_after_hit36s s store cut u sigma guard precheck c2width safe a b sa sb ra rb x y hxa hyb equal
  · exact intended_symm36s s _ _ (source_prelude_after_hit36s s store cut u sigma guard precheck c2width safe b a sb sa rb ra y x hyb hxa equal.symm)
  · exact source_after_after_hit36s s store cut u sigma guard precheck c2width safe a b sa sb ra rb x y hxa hyb equal

#print axioms source_after_after_hit36s
#print axioms source_prelude_after_hit36s
#print axioms source_whole_history_hit36s

/-- Whole-call off-collision statement. A byte-address hit between two reads of the
labelled guarded call whose (attempt, site) labels are not one of the intended
rereads (same site, repeated statement, or repeated precommit of the same nonce)
forces the AnswerCollision30 event of the actual observation tree. It holds for
every cut, tape u and shared-answer table sigma, with no success premise. -/
theorem unintended_hit_implies_collision36s {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (x y : (Occurrence33 × Bytes) × State)
    (hx : x ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (guarded33 s store)).1)
    (hy : y ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (guarded33 s store)).1)
    (equal : x.1.2 = y.1.2) (unintended : ¬ Intended36s s x.1.1 y.1.1) :
    AnswerCollision30 (sourceShared35 s store)
      (observationTree29 (ComposeP.recode (sourceAddresses35 s store) (sourceAnchor35 s store))
        id cut 28427056 (honestCallGuarded21 s store)) sigma
      (wholeClassifier35 s.publicInput.pubBytes.length Subtype.val (sourceShared35 s store)
        (observationTree29 (ComposeP.recode (sourceAddresses35 s store) (sourceAnchor35 s store))
          id cut 28427056 (honestCallGuarded21 s store)) sigma) u := by
  by_contra safe
  exact unintended (source_whole_history_hit36s s store cut u sigma guard precheck c2width safe x y hx hy equal)

#print axioms unintended_hit_implies_collision36s

end PTOP.ComposeSeparation36sP
end
