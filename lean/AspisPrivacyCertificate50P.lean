import AspisPrivacyCertificate49P
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate50.lean (sha256 ecd3ff3b44811605): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 6 (suffix 50).

PART A (item 2): the private-coin type as a product of State-valued coordinates, by definition and
equivalence (not a premise).  Per attempt a < 8 the prelude model's coins are
`Coins = State x (Fin 16 -> State x State)`: one nonce, sixteen (root, salt seed) fills.  So the
coordinates of one call are `Fin 8 x CoinField50` with 1 + 16 + 16 = 33 fields per attempt.
-/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate50P
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyInstance48P PTOP.ComposeFactor39P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate49P
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open PTOP.LateRows hiding Endpoints Full Late Originals RepeatEquations Tail URecord aProject bProject balance_a balance_b baseOriginalBatch basePreparedParts baseSevenPrepared batch_functional batch_functional_lift batched batchedLift chartP circleL coefficient columnDot columnDotLift columnRecord column_complete complete_record earlyP endpoints equation_pack extraCoefficients extractU extract_full extract_inject fibreL fibre_lift foldResidual foldResidual_apply fullE fullL fullM fullN fullOffset fullRecord fullRhs fullU fullVP full_complete full_end_count full_end_support full_split functional_expansion functionals hom_two inactiveP injectLane injectU lateMap liftVec lineBasis_lift opened_compensation original_batch originals own_u_zero preparedParts queryOriginals queryOriginals_repeated rawVector raw_mle repeatV repeat_record restV restrict_inject row28_lift row28_zero seven_prepared slotsMap sourceColumns source_u source_value specified_slots transport_equation
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PVSim.Round23 PVSim.Round23.Provenance
open PrivacyGame PrivacyGame.Chain CausalWitness20P T1AssemblyPivot CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- The fields of one attempt's coins. -/
inductive CoinField50 where
  | nonce
  | root (i : Fin 16)
  | saltSeed (i : Fin 16)
  deriving DecidableEq

def CoinField50.toSum : CoinField50 → Unit ⊕ (Fin 16 ⊕ Fin 16)
  | .nonce => .inl ()
  | .root i => .inr (.inl i)
  | .saltSeed i => .inr (.inr i)

def CoinField50.ofSum : Unit ⊕ (Fin 16 ⊕ Fin 16) → CoinField50
  | .inl _ => .nonce
  | .inr (.inl i) => .root i
  | .inr (.inr i) => .saltSeed i

def coinFieldEquiv50 : _root_.Equiv CoinField50 (Unit ⊕ (Fin 16 ⊕ Fin 16)) where
  toFun := CoinField50.toSum
  invFun := CoinField50.ofSum
  left_inv := fun f => by cases f <;> rfl
  right_inv := fun f => by rcases f with ⟨⟩ | ⟨i | i⟩ <;> rfl

instance : Fintype CoinField50 := Fintype.ofEquiv (Unit ⊕ (Fin 16 ⊕ Fin 16)) coinFieldEquiv50.symm

theorem coinField_card50 : Fintype.card CoinField50 = 33 := by
  rw [Fintype.card_congr coinFieldEquiv50]
  simp

/-- The coordinates of the private coins of one call (eight attempts). -/
abbrev CoinCoord50 := Fin 8 × CoinField50

/-- The private-coin type: one State per coordinate. -/
abbrev PC50 := CoinCoord50 → State

theorem coinCoord_card50 : Fintype.card CoinCoord50 = 264 := by
  rw [Fintype.card_prod, coinField_card50]; rfl

/-- The coins of attempt `a` read off the coordinates. -/
def coinsOf50 (pc : PC50) (a : Fin 8) : Coins :=
  (pc (a, .nonce), fun i => (pc (a, .root i), pc (a, .saltSeed i)))

def pcOf50 (c : Fin 8 → Coins) : PC50 := fun j =>
  match j.2 with
  | .nonce => (c j.1).1
  | .root i => ((c j.1).2 i).1
  | .saltSeed i => ((c j.1).2 i).2

def pcEquiv50 : _root_.Equiv PC50 (Fin 8 → Coins) where
  toFun pc := fun a => coinsOf50 pc a
  invFun := pcOf50
  left_inv := fun pc => by
    funext ⟨a, f⟩
    cases f <;> rfl
  right_inv := fun c => by
    funext a
    rfl

theorem pc_card50 : Fintype.card PC50 = (2 ^ 256) ^ 264 := by
  rw [Fintype.card_fun, coinCoord_card50, state_bits49]

/-- The call inputs with the private coins of the first eight attempts replaced by the
coordinates of `pc`; every other field is untouched. -/
def withCoins50 {C D : Type} (s : CallInputs21 C D) (pc : PC50) : CallInputs21 C D :=
  { s with data := fun k => if h : k < 8 then { s.data k with coins := coinsOf50 pc ⟨k, h⟩ } else s.data k }

theorem withCoins_coins50 {C D : Type} (s : CallInputs21 C D) (pc : PC50) (a : Fin 8) :
    ((withCoins50 s pc).data a).coins = coinsOf50 pc a := by
  simp [withCoins50, a.2]

theorem withCoins_public50 {C D : Type} (s : CallInputs21 C D) (pc : PC50) :
    (withCoins50 s pc).publicInput = s.publicInput ∧ (withCoins50 s pc).variant = s.variant := ⟨rfl, rfl⟩

/-- `getSecrets` selects the nonce and one fill: root and salt seed are coordinates of the SAME
fill index. -/
theorem entropy_fields50 (nonce : State) (t : PrivateTape) (available : Fin 16 → Bool) (sec : Secrets) :
    ∀ is : List (Fin 16), entropy nonce t available is = .ok sec →
      sec.nonce = nonce ∧ ∃ i, sec.root = (t i).1 ∧ sec.saltSeed = (t i).2
  | [] => fun h => by simp [entropy] at h
  | i :: is => fun h => by
    simp only [entropy] at h
    split at h
    · simp at h
    · split at h
      · have := Except.ok.inj h
        subst this
        exact ⟨rfl, i, rfl, rfl⟩
      · exact entropy_fields50 nonce t available sec is h

theorem get_secrets_fields50 (c : Coins) (available : Fin 16 → Bool) (sec : Secrets)
    (h : getSecrets c available = .ok sec) :
    sec.nonce = c.1 ∧ ∃ i, sec.root = (c.2 i).1 ∧ sec.saltSeed = (c.2 i).2 := by
  unfold getSecrets at h
  split at h
  · exact entropy_fields50 c.1 c.2 available sec _ h
  · simp at h

/-! ### PART B (item 1): operand provenance of the prelude frames

The prelude model (HonestPrelude) builds every address from an `ExtraFrame` constructor whose State
arguments are explicit.  `designated50` names, per constructor, the ONE State operand that the
Hit/PreAny census charges (the secret one where there is one): precommit and attempt binding carry
only the nonce as a non-answer operand. -/

def designated50 : ExtraFrame → Option State
  | .statement _ => none
  | .precommit _ _ _ n => some n
  | .maskSeed _ _ _ r => some r
  | .sourceSeed _ _ _ r => some r
  | .attemptBinding _ _ n => some n
  | .dSeed _ s => some s
  | .expand _ seed _ => some seed
  | .salt _ _ _ _ seed => some seed

theorem next_trace50 (H : Hash) (source : Bool) (seed : State) (s : Cursor) :
    ∀ f ∈ (PVSim.Prelude.next H source seed s).2.2, ∃ c, f = ExtraFrame.expand source seed c := by
  intro f hf
  unfold PVSim.Prelude.next at hf
  split at hf
  · simp only [List.mem_singleton] at hf
    exact ⟨_, hf⟩
  · simp at hf

theorem sample_trace50 (H : Hash) (source : Bool) (seed : State) :
    ∀ (k : Nat) (s : Cursor), ∀ f ∈ (PVSim.Prelude.sample H source seed k s).trace,
      ∃ c, f = ExtraFrame.expand source seed c
  | 0, s => fun f hf => by simp [PVSim.Prelude.sample] at hf
  | k+1, s => fun f hf => by
    rcases hn : PVSim.Prelude.next H source seed s with ⟨v, t, es⟩
    have hes : ∀ f ∈ es, ∃ c, f = ExtraFrame.expand source seed c := by
      have := next_trace50 H source seed s
      rw [hn] at this
      exact this
    simp only [PVSim.Prelude.sample, hn] at hf
    split at hf
    · exact hes f hf
    · simp only [List.mem_append] at hf
      rcases hf with hf | hf
      · exact hes f hf
      · exact sample_trace50 H source seed k t f hf

theorem stream_trace50 (H : Hash) (source : Bool) (seed : State) :
    ∀ (n : Nat) (s : Cursor), ∀ f ∈ (PVSim.Prelude.stream H source seed n s).trace,
      ∃ c, f = ExtraFrame.expand source seed c
  | 0, s => fun f hf => by simp [PVSim.Prelude.stream] at hf
  | n+1, s => fun f hf => by
    simp only [PVSim.Prelude.stream] at hf
    cases hv : (PVSim.Prelude.sample H source seed 16 s).value with
    | none =>
      simp only [hv] at hf
      exact sample_trace50 H source seed 16 s f hf
    | some v =>
      simp only [hv, List.mem_append] at hf
      rcases hf with hf | hf
      · exact sample_trace50 H source seed 16 s f hf
      · exact stream_trace50 H source seed n _ f hf

theorem saltTrace_mem50 (H : Hash) (c : Context) (s : State) (tag : PVSim.Prelude.Byte) (f : ExtraFrame)
    (h : f ∈ saltTrace H c s tag) : f = bindingFrame c ∨ ∃ i, f = saltFrame H c s tag i := by
  unfold saltTrace at h
  rw [List.mem_flatMap] at h
  obtain ⟨i, _, hi⟩ := h
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨i, rfl⟩

/-- The origin of the designated operand of a prelude frame, by constructor.  Coin origins are
fields of the SELECTED secrets (nonce, root, salt seed of the first valid fill); answer origins name
the producer frame (which must lie in the same trace) and its constructor kind. -/
def ProvOK50 (H : Hash) (sec : Secrets) (tr : Trace) : ExtraFrame → Prop
  | .statement _ => True
  | .precommit _ _ _ n => n = sec.nonce
  | .maskSeed _ _ _ r => r = sec.root
  | .sourceSeed _ _ _ r => r = sec.root
  | .attemptBinding _ _ n => n = sec.nonce
  | .dSeed _ s => ∃ f' ∈ tr, extraKind35 f' = .sourceSeed ∧ s = answer H f'
  | .expand false seed _ => ∃ f' ∈ tr, extraKind35 f' = .maskSeed ∧ seed = answer H f'
  | .expand true seed _ => ∃ f' ∈ tr, extraKind35 f' = .dSeed ∧ seed = answer H f'
  | .salt _ _ _ _ seed => seed = sec.saltSeed

theorem provOK_mono50 (H : Hash) (sec : Secrets) (tr tr' : Trace) (sub : ∀ x ∈ tr, x ∈ tr')
    (f : ExtraFrame) (h : ProvOK50 H sec tr f) : ProvOK50 H sec tr' f := by
  cases f with
  | dSeed b s => obtain ⟨f', m, k, e⟩ := h; exact ⟨f', sub _ m, k, e⟩
  | expand src seed c =>
    cases src
    · obtain ⟨f', m, k, e⟩ := h; exact ⟨f', sub _ m, k, e⟩
    · obtain ⟨f', m, k, e⟩ := h; exact ⟨f', sub _ m, k, e⟩
  | _ => exact h

def NonPublic50 : ExtraFrame → Prop
  | .statement _ => False
  | .precommit _ _ _ _ => False
  | _ => True

theorem nonpublic_ops50 (x : AspisRR.Public) (f : ExtraFrame) (h : NonPublic50 f) : PublicOperands35 x f := by
  cases f <;> first | exact h.elim | trivial

theorem material_prov50 (H : Hash) (enc : Encoder) (w : Witness) (ctx : Context) (sec : Secrets)
    (store : Store) (hn : ctx.nonce = sec.nonce) :
    ∀ f ∈ (material H enc w ctx sec store).trace,
      ProvOK50 H sec (material H enc w ctx sec store).trace f ∧ NonPublic50 f := by
  intro f hf
  have hev := material_events H enc w ctx sec store
  rw [hev] at hf ⊢
  dsimp only at hf ⊢
  cases hm : (stream H false (answer H (maskFrame ctx sec.root)) 21375 initial).value with
  | none =>
    simp only [hm, List.append_nil, List.mem_cons] at hf ⊢
    rcases hf with rfl | hf
    · exact ⟨rfl, trivial⟩
    · obtain ⟨c, rfl⟩ := stream_trace50 H false _ 21375 initial f hf
      exact ⟨⟨maskFrame ctx sec.root, by simp, rfl, rfl⟩, trivial⟩
  | some ms =>
    cases hd : (stream H true (answer H (ExtraFrame.dSeed (answer H (bindingFrame ctx))
        (answer H (sourceFrame ctx sec.root)))) 4096 initial).value with
    | none =>
      simp only [hm, hd, List.append_nil, List.mem_cons, List.mem_append, List.cons_append,
        List.nil_append] at hf ⊢
      rcases hf with rfl | hf | rfl | rfl | rfl | hf
      · exact ⟨rfl, trivial⟩
      · obtain ⟨c, rfl⟩ := stream_trace50 H false _ 21375 initial f hf
        exact ⟨⟨maskFrame ctx sec.root, by simp, rfl, rfl⟩, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨hn, trivial⟩
      · exact ⟨⟨sourceFrame ctx sec.root, by simp, rfl, rfl⟩, trivial⟩
      · obtain ⟨c, rfl⟩ := stream_trace50 H true _ 4096 initial f hf
        exact ⟨⟨ExtraFrame.dSeed (answer H (bindingFrame ctx)) (answer H (sourceFrame ctx sec.root)),
          by simp, rfl, rfl⟩, trivial⟩
    | some ds =>
      simp only [hm, hd, List.mem_cons, List.mem_append, List.cons_append, List.nil_append] at hf ⊢
      rcases hf with rfl | hf | rfl | rfl | rfl | hf | hf | hf
      · exact ⟨rfl, trivial⟩
      · obtain ⟨c, rfl⟩ := stream_trace50 H false _ 21375 initial f hf
        exact ⟨⟨maskFrame ctx sec.root, by simp, rfl, rfl⟩, trivial⟩
      · exact ⟨rfl, trivial⟩
      · exact ⟨hn, trivial⟩
      · exact ⟨⟨sourceFrame ctx sec.root, by simp, rfl, rfl⟩, trivial⟩
      · obtain ⟨c, rfl⟩ := stream_trace50 H true _ 4096 initial f hf
        exact ⟨⟨ExtraFrame.dSeed (answer H (bindingFrame ctx)) (answer H (sourceFrame ctx sec.root)),
          by simp, rfl, rfl⟩, trivial⟩
      · obtain h | ⟨i, rfl⟩ := saltTrace_mem50 H ctx sec.saltSeed 0x71 f hf
        · subst h; exact ⟨hn, trivial⟩
        · exact ⟨by simp only [saltFrame, ProvOK50], trivial⟩
      · obtain h | ⟨i, rfl⟩ := saltTrace_mem50 H ctx sec.saltSeed 0xf1 f hf
        · subst h; exact ⟨hn, trivial⟩
        · exact ⟨by simp only [saltFrame, ProvOK50], trivial⟩

theorem prelude_prov50 (st : Statement) (w : Witness) (c : Coins) (H : Hash) (enc : Encoder)
    (av : Fin 16 → Bool) (store : Store) (sec : Secrets) (hs : getSecrets c av = .ok sec) :
    ∀ f ∈ (prelude st w c H enc av store).trace,
      ProvOK50 H sec (prelude st w c H enc av store).trace f := by
  intro f hf
  unfold prelude at hf ⊢
  rw [hs] at hf ⊢
  dsimp only at hf ⊢
  cases hr : reserve (answer H (ExtraFrame.statement st.pub.pubBytes)) sec.nonce store with
  | none =>
    simp only [hr, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with rfl | rfl
    · trivial
    · rfl
  | some ns =>
    simp only [hr] at hf ⊢
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with (rfl | rfl) | hf
    · trivial
    · rfl
    · have key := material_prov50 H enc w
        ⟨answer H (ExtraFrame.statement st.pub.pubBytes),
          answer H (ExtraFrame.precommit st.pub.pubBytes st.variant
            (answer H (ExtraFrame.statement st.pub.pubBytes)) sec.nonce), sec.nonce⟩ sec ns rfl f hf
      exact provOK_mono50 H sec _ _ (fun x hx => by simp [hx]) f key.1

/-! Operand equality inside one kind: the designated operand is a function of the address. -/

theorem mask_root50 (b d n r b' d' n' r' : State)
    (eq : (ExtraFrame.maskSeed b d n r).address = (ExtraFrame.maskSeed b' d' n' r').address) : r = r' := by
  have tail := (prefix_state35 (ascii "aspis:state-only:private-mask-seed:v1") b b'
    (contextBytes d n ++ bytes r) (contextBytes d' n' ++ bytes r')
    (by simpa only [ExtraFrame.address,List.append_assoc] using eq)).2
  have contexts := split_fixed35 (contextBytes d n) (bytes r) (contextBytes d' n') (bytes r')
    (by simp only [contextBytes_length]) tail
  exact AspisRR.ReadScope.bytes_injective contexts.2

theorem source_root50 (b d n r b' d' n' r' : State)
    (eq : (ExtraFrame.sourceSeed b d n r).address = (ExtraFrame.sourceSeed b' d' n' r').address) : r = r' := by
  have tail := (prefix_state35 (ascii "aspis:state-only:pool-v1:source-seed:v1") b b'
    (contextBytes d n ++ bytes r) (contextBytes d' n' ++ bytes r')
    (by simpa only [ExtraFrame.address,List.append_assoc] using eq)).2
  have contexts := split_fixed35 (contextBytes d n) (bytes r) (contextBytes d' n') (bytes r')
    (by simp only [contextBytes_length]) tail
  exact AspisRR.ReadScope.bytes_injective contexts.2

theorem expand_seed50 (src : Bool) (s t : State) (i j : Nat)
    (eq : (ExtraFrame.expand src s i).address = (ExtraFrame.expand src t j).address) : s = t :=
  (prefix_state35 (ascii (if src then "aspis:state-only:profile21:source-expand:v1"
      else "aspis:state-only:private-mask-expand:v1")) s t (le i 8) (le j 8)
    (by simpa only [ExtraFrame.address,List.append_assoc] using eq)).1

theorem salt_seed50 (b n seed b' n' seed' : State) (tag tag' : Fin 256) (i j : Nat)
    (eq : (ExtraFrame.salt b n tag i seed).address = (ExtraFrame.salt b' n' tag' j seed').address) :
    seed = seed' := by
  have h0 := prefix_state35 (ascii "aspis:state-only:private-leaf-salt:v1") b b'
    (bytes n ++ [tag] ++ le i 4 ++ bytes seed) (bytes n' ++ [tag'] ++ le j 4 ++ bytes seed')
    (by simpa only [ExtraFrame.address,List.append_assoc] using eq)
  have h1 := (state_split35 n n' ([tag] ++ le i 4 ++ bytes seed) ([tag'] ++ le j 4 ++ bytes seed')).mp
    (by simpa only [List.append_assoc] using h0.2)
  have ht := List.cons.inj h1.2
  have h2 := split_fixed35 (le i 4) (bytes seed) (le j 4) (bytes seed') (by simp [le]) ht.2
  exact AspisRR.ReadScope.bytes_injective h2.2

theorem designated_unique50 (x : AspisRR.Public) (guard : sourcePublicCheck x = true)
    (f f' : ExtraFrame) (hf : PublicOperands35 x f) (hf' : PublicOperands35 x f')
    (eq : f.address = f'.address) : designated50 f = designated50 f' := by
  have hk : extraKind35 f = extraKind35 f' := by
    by_contra hne
    exact different_kinds35 x.pubBytes.length (public_guard35 x guard).1 _ _ _ _
      (extra_shape35 x guard f hf) (extra_shape35 x guard f' hf') hne eq
  cases f with
  | statement p =>
    cases f' with
    | statement p' => rfl
    | expand src' sd' c' => cases src' <;> exact absurd hk (by simp [extraKind35])
    | _ => exact absurd hk (by simp [extraKind35])
  | precommit p v d n =>
    cases f' with
    | precommit p' v' d' n' =>
      simp only [PublicOperands35] at hf hf'
      subst hf; subst hf'
      simp only [designated50, Option.some.injEq]
      exact ((precommit_inputs35 _ _ _ _ _ _ _).mp eq).2.2
    | expand src' sd' c' => cases src' <;> exact absurd hk (by simp [extraKind35])
    | _ => exact absurd hk (by simp [extraKind35])
  | maskSeed b d n r =>
    cases f' with
    | maskSeed b' d' n' r' => simp only [designated50, Option.some.injEq]; exact mask_root50 _ _ _ _ _ _ _ _ eq
    | expand src' sd' c' => cases src' <;> exact absurd hk (by simp [extraKind35])
    | _ => exact absurd hk (by simp [extraKind35])
  | sourceSeed b d n r =>
    cases f' with
    | sourceSeed b' d' n' r' => simp only [designated50, Option.some.injEq]; exact source_root50 _ _ _ _ _ _ _ _ eq
    | expand src' sd' c' => cases src' <;> exact absurd hk (by simp [extraKind35])
    | _ => exact absurd hk (by simp [extraKind35])
  | attemptBinding b d n =>
    cases f' with
    | attemptBinding b' d' n' =>
      simp only [designated50, Option.some.injEq]
      exact binding_nonce35 _ _ _ _ _ _ eq
    | expand src' sd' c' => cases src' <;> exact absurd hk (by simp [extraKind35])
    | _ => exact absurd hk (by simp [extraKind35])
  | dSeed a s =>
    cases f' with
    | dSeed a' s' => simp only [designated50, Option.some.injEq]; exact (dseed_operands35 _ _ _ _ eq).2
    | expand src' sd' c' => cases src' <;> exact absurd hk (by simp [extraKind35])
    | _ => exact absurd hk (by simp [extraKind35])
  | expand src sd c =>
    cases f' with
    | expand src' sd' c' =>
      cases src <;> cases src' <;> first
        | (simp only [designated50, Option.some.injEq]; exact expand_seed50 _ _ _ _ _ eq)
        | exact absurd hk (by simp [extraKind35])
    | _ => cases src <;> exact absurd hk (by simp [extraKind35])
  | salt b n tag i sd =>
    cases f' with
    | salt b' n' tag' i' sd' =>
      simp only [designated50, Option.some.injEq]
      exact salt_seed50 _ _ _ _ _ _ _ _ _ _ eq
    | expand src' sd' c' => cases src' <;> exact absurd hk (by simp [extraKind35])
    | _ => exact absurd hk (by simp [extraKind35])

/-- The window of an address, for the public input `x`: the designated operand of any frame with
public operands `x` and that address (a function of the address by `designated_unique50`); empty when no
such frame exists or its designated operand is none. -/
def windows50 (x : AspisRR.Public) (a : Bytes) : List State :=
  if h : ∃ f : ExtraFrame, f.address = a ∧ PublicOperands35 x f then
    (designated50 (Classical.choose h)).toList else []

theorem windows_length50 (x : AspisRR.Public) (a : Bytes) : (windows50 x a).length ≤ 1 := by
  unfold windows50
  split
  · cases designated50 (Classical.choose ‹_›) <;> simp
  · simp

/-- Every window element is the designated operand of THE frame with that address. -/
theorem windows_elim50 (x : AspisRR.Public) (guard : sourcePublicCheck x = true) (f : ExtraFrame)
    (hf : PublicOperands35 x f) (w : State) (hw : w ∈ windows50 x f.address) : designated50 f = some w := by
  have h : ∃ g : ExtraFrame, g.address = f.address ∧ PublicOperands35 x g := ⟨f, rfl, hf⟩
  unfold windows50 at hw
  rw [dif_pos h] at hw
  have spec := Classical.choose_spec h
  have := designated_unique50 x guard (Classical.choose h) f spec.2 hf spec.1
  rw [this] at hw
  cases hd : designated50 f with
  | none => simp [hd] at hw
  | some v => simp [hd] at hw; rw [hw]

theorem windows_intro50 (x : AspisRR.Public) (guard : sourcePublicCheck x = true) (f : ExtraFrame)
    (hf : PublicOperands35 x f) (v : State) (hv : designated50 f = some v) : v ∈ windows50 x f.address := by
  have h : ∃ g : ExtraFrame, g.address = f.address ∧ PublicOperands35 x g := ⟨f, rfl, hf⟩
  unfold windows50
  rw [dif_pos h]
  have spec := Classical.choose_spec h
  have := designated_unique50 x guard (Classical.choose h) f spec.2 hf spec.1
  rw [this, hv]
  simp

/-! ### Tape coordinates of cached whole answers -/

theorem whole_coordinate50 {O : Type} (x : AspisRR.Public) (guard : sourcePublicCheck x = true)
    (AD : Finset Bytes) [Fintype (↥AD)] (anchor : ↥AD) (statement : x.pubBytes ∈ AD)
    (S : Finset (↥AD)) (sharedSet : S = {ComposeP.recode AD anchor x.pubBytes})
    (n : Nat) (p : Program Bytes State O) (cut : O) (u : Fin n → State) (sigma : ↥S → State)
    (b : Bytes) (hb : b ∈ wholeDomain35 x.pubBytes.length AD anchor S n p cut u sigma) :
    ∃ i : Fin n, u i = firstTouchHash29 S (ComposeP.recode AD anchor) n p cut u sigma
      (ComposeP.recode AD anchor b) := by
  obtain ⟨aa, rfl, va, ka, wa, ha, sa, ca⟩ := hb
  have ea : ComposeP.recode AD anchor aa.val = aa := by
    apply Subtype.ext
    simp only [ComposeP.recode, dite_eq_left aa.property]
  have pa : aa ∉ S := by
    rw [sharedSet]
    exact whole_nonshared35 x guard AD anchor statement aa ka wa sa ca
  have ha' := ha
  rw [← toTree_fresh29] at ha'
  obtain ⟨i, ti, vi⟩ := cache_origin35 S (observationTree29 (ComposeP.recode AD anchor) id cut n p)
    (memo_tree35 (ComposeP.recode AD anchor) id cut n p) (fun _ => none) u sigma
    (by intro a ha v hv; cases hv) aa va pa rfl ha'
  refine ⟨i, ?_⟩
  simp only [ea, firstTouchHash29, PrivacyGame.Chain.complete, ha, Option.getD_some]
  exact vi

theorem source_whole_coordinate50 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (b : Bytes)
    (hb : b ∈ sourceWhole35 s store cut u sigma) :
    ∃ i : Fin 28427056, u i = sourceHash35 s store cut u sigma b := by
  have member : s.publicInput.pubBytes ∈ sourceAddresses35 s store := Finset.mem_insert_self _ _
  have sharedSet : sourceShared35 s store =
      {ComposeP.recode (sourceAddresses35 s store) (sourceAnchor35 s store) s.publicInput.pubBytes} := by
    simp only [sourceShared35, ComposeP.recode, dite_eq_left member]
    rfl
  exact whole_coordinate50 s.publicInput guard (sourceAddresses35 s store) (sourceAnchor35 s store) member
    (sourceShared35 s store) sharedSet 28427056 (honestCallGuarded21 s store) cut u sigma b hb

/-! ### The prelude trace is the prelude read log -/

theorem prelude_log_mem50 (H : Hash) (d : AttemptData) (x : AspisRR.Public) (a : Bytes) (v : State)
    (hr : (a, v) ∈ (eval H (preludeProgram14m d x)).1) :
    ∃ f ∈ (prelude ⟨x, d.variant⟩ d.witness d.coins H (eraseEncoder d.encoder) d.available d.store).trace,
      f.address = a ∧ answer H f = v := by
  rw [preludeProgram14m, preludeCode_eval] at hr
  obtain ⟨f, hf, hfe⟩ := List.mem_map.mp hr
  exact ⟨f, hf, congrArg Prod.fst hfe, congrArg Prod.snd hfe⟩

theorem prelude_trace_read50 (H : Hash) (d : AttemptData) (x : AspisRR.Public) (f : ExtraFrame)
    (hf : f ∈ (prelude ⟨x, d.variant⟩ d.witness d.coins H (eraseEncoder d.encoder) d.available d.store).trace) :
    (f.address, answer H f) ∈ (eval H (preludeProgram14m d x)).1 := by
  rw [preludeProgram14m, preludeCode_eval]
  exact List.mem_map.mpr ⟨f, hf, rfl⟩

theorem prelude_trace_public50 (st : Statement) (w : Witness) (c : Coins) (H : Hash) (enc : Encoder)
    (av : Fin 16 → Bool) (store : Store) :
    ∀ f ∈ (prelude st w c H enc av store).trace, PublicOperands35 st.pub f := by
  intro f hf
  unfold prelude at hf
  cases hs : getSecrets c av with
  | error os => simp [hs] at hf
  | ok sec =>
    simp only [hs] at hf
    cases hr : reserve (answer H (ExtraFrame.statement st.pub.pubBytes)) sec.nonce store with
    | none =>
      simp only [hr, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> rfl
    | some ns =>
      simp only [hr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with (rfl | rfl) | hf
      · rfl
      · rfl
      · -- material frames carry no public bytes
        exact nonpublic_ops50 st.pub f (material_prov50 H enc w
          ⟨answer H (ExtraFrame.statement st.pub.pubBytes),
            answer H (ExtraFrame.precommit st.pub.pubBytes st.variant
              (answer H (ExtraFrame.statement st.pub.pubBytes)) sec.nonce), sec.nonce⟩ sec ns rfl f hf).2

theorem reached_range50 {C D : Type} (H : Hash) (s : CallInputs21 C D) (n k : Nat) (store : Store)
    (j : Nat) (target : Store) (h : Reached35 H s n k store j target) : k ≤ j ∧ j < k + n := by
  induction h with
  | here n k store => exact ⟨le_refl _, by omega⟩
  | next n k store why j target refused tail ih => exact ⟨by omega, by omega⟩

/-- PART B result (prelude half of the whole-call provenance).  For every read of the prelude of a reached
attempt `k` of the real guarded call, and every element `w` of the window of its address (the
designated operand), `w` is a coin of attempt `k` (nonce, root or salt seed of the selected secrets)
or an answer of an earlier read of the same call, and in the second case it is a coordinate `u i` of the
tape.  Hypotheses are the call's own (public check, precheck, reached attempt); nothing is added. -/
theorem prelude_cover50 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (k : Nat) (target : Store)
    (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (a : Bytes) (v : State)
    (hr : (a, v) ∈ (eval (sourceHash35 s store cut u sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).1)
    (w : State) (hw : w ∈ windows50 s.publicInput a) :
    (∃ sec, getSecrets (s.data k).coins (s.data k).available = .ok sec ∧
        (w = sec.nonce ∨ w = sec.root ∨ w = sec.saltSeed)) ∨
      ∃ i : Fin 28427056, u i = w := by
  obtain ⟨f, hfT, hfa, _⟩ := prelude_log_mem50 (sourceHash35 s store cut u sigma)
    (attemptData7 (backbone21 s).data k target) s.publicInput a v hr
  have hpub : PublicOperands35 s.publicInput f :=
    prelude_trace_public50 ⟨s.publicInput, (attemptData7 (backbone21 s).data k target).variant⟩ _ _ _ _ _ _ f hfT
  subst hfa
  have hdes := windows_elim50 s.publicInput guard f hpub w hw
  cases hs : getSecrets (s.data k).coins (s.data k).available with
  | error os =>
    exfalso
    have hs' : getSecrets (attemptData7 (backbone21 s).data k target).coins
        (attemptData7 (backbone21 s).data k target).available = Except.error os := hs
    simp only [prelude, hs'] at hfT
    simp at hfT
  | ok sec =>
    have prov := prelude_prov50 ⟨s.publicInput, (attemptData7 (backbone21 s).data k target).variant⟩ _ _
      (sourceHash35 s store cut u sigma) _ _ _ sec hs f hfT
    cases f with
    | statement p => simp [designated50] at hdes
    | precommit p v' dg n =>
      simp only [designated50, Option.some.injEq] at hdes
      simp only [ProvOK50] at prov
      exact Or.inl ⟨sec, rfl, Or.inl (hdes.symm.trans prov)⟩
    | maskSeed b dg n r =>
      simp only [designated50, Option.some.injEq] at hdes
      simp only [ProvOK50] at prov
      exact Or.inl ⟨sec, rfl, Or.inr (Or.inl (hdes.symm.trans prov))⟩
    | sourceSeed b dg n r =>
      simp only [designated50, Option.some.injEq] at hdes
      simp only [ProvOK50] at prov
      exact Or.inl ⟨sec, rfl, Or.inr (Or.inl (hdes.symm.trans prov))⟩
    | attemptBinding b dg n =>
      simp only [designated50, Option.some.injEq] at hdes
      simp only [ProvOK50] at prov
      exact Or.inl ⟨sec, rfl, Or.inl (hdes.symm.trans prov)⟩
    | salt b n tag i sd =>
      simp only [designated50, Option.some.injEq] at hdes
      simp only [ProvOK50] at prov
      exact Or.inl ⟨sec, rfl, Or.inr (Or.inr (hdes.symm.trans prov))⟩
    | dSeed b sd =>
      simp only [designated50, Option.some.injEq] at hdes
      simp only [ProvOK50] at prov
      obtain ⟨f', hf'T, hk, he⟩ := prov
      have hread := prelude_trace_read50 (sourceHash35 s store cut u sigma)
        (attemptData7 (backbone21 s).data k target) s.publicInput f' hf'T
      have hpub' := prelude_trace_public50 ⟨s.publicInput, (attemptData7 (backbone21 s).data k target).variant⟩
        _ _ _ _ _ _ f' hf'T
      have dom := source_prelude_whole35 s store cut u sigma guard precheck k target reached f' hpub' .seed
        (by rw [hk]; rfl) hread
      obtain ⟨i, hi⟩ := source_whole_coordinate50 s store cut u sigma guard f'.address dom
      exact Or.inr ⟨i, by rw [hi, ← hdes, he]; rfl⟩
    | expand src sd c =>
      simp only [designated50, Option.some.injEq] at hdes
      cases src
      · simp only [ProvOK50] at prov
        obtain ⟨f', hf'T, hk, he⟩ := prov
        have hread := prelude_trace_read50 (sourceHash35 s store cut u sigma)
          (attemptData7 (backbone21 s).data k target) s.publicInput f' hf'T
        have hpub' := prelude_trace_public50 ⟨s.publicInput, (attemptData7 (backbone21 s).data k target).variant⟩
          _ _ _ _ _ _ f' hf'T
        have dom := source_prelude_whole35 s store cut u sigma guard precheck k target reached f' hpub' .seed
          (by rw [hk]; rfl) hread
        obtain ⟨i, hi⟩ := source_whole_coordinate50 s store cut u sigma guard f'.address dom
        exact Or.inr ⟨i, by rw [hi, ← hdes, he]; rfl⟩
      · simp only [ProvOK50] at prov
        obtain ⟨f', hf'T, hk, he⟩ := prov
        have hread := prelude_trace_read50 (sourceHash35 s store cut u sigma)
          (attemptData7 (backbone21 s).data k target) s.publicInput f' hf'T
        have hpub' := prelude_trace_public50 ⟨s.publicInput, (attemptData7 (backbone21 s).data k target).variant⟩
          _ _ _ _ _ _ f' hf'T
        have dom := source_prelude_whole35 s store cut u sigma guard precheck k target reached f' hpub' .seed
          (by rw [hk]; rfl) hread
        obtain ⟨i, hi⟩ := source_whole_coordinate50 s store cut u sigma guard f'.address dom
        exact Or.inr ⟨i, by rw [hi, ← hdes, he]; rfl⟩

/-! ### PART C (item 4): the PreAny charge from per-read operand covers

The game's PreAny event (PrivacyGame5 line 430) is `exists a in reads of the fresh run, a in firstSet
of the first phase`.  A read whose designated operand (its window) is a tape coordinate `u i` or a
coin coordinate can lie in the first-phase set only if that coordinate equals the matching operand of
one of the at most Q1 first-phase addresses, which are functions of the oracle table alone.
So the charge is one cell per (first-phase position, coordinate): no class factor. -/

theorem coordinate_indicator50 {I B : Type} [Fintype I] [Fintype B] [Nonempty B] (i : I) (t : B) :
    average (fun v : I → B => if v i = t then (1:ℚ) else 0) = 1 / Fintype.card B := by
  have h := average_read i (fun b (_ : I → B) => if b = t then (1:ℚ) else 0) (by intros; rfl)
  refine h.trans ?_
  simp only [average_const]
  simp [average]

section PreAnyGame50
variable {A B C Pi R Cn : Type} [Fintype A] [Fintype B] [Nonempty B] [Fintype C]
  [Nonempty C] [Fintype Pi] [Fintype Cn]

theorem preany_cells50 {N Q1 Q2 : Nat} (S : Finset A) (p : C → Tree A B Pi N)
    (d : TwoPhase A B Pi R Q1 Q2) (ec : _root_.Equiv C (Cn → B)) (tgt : (A → B) → Fin Q1 → B)
    (cover : ∀ x : Space A B C N, PreAny S p d x →
      ∃ q : Fin Q1, (∃ i : Fin N, x.2.2 i = tgt x.1 q) ∨ ∃ cn : Cn, ec x.2.1 cn = tgt x.1 q) :
    mass (weight : Space A B C N → ℚ) (PreAny S p d) ≤
      (Q1 : ℚ) * ((N : ℚ) + Fintype.card Cn) / Fintype.card B := by
  let cell : Fin Q1 × (Fin N ⊕ Cn) → Space A B C N → Prop := fun z x =>
    match z.2 with
    | .inl i => x.2.2 i = tgt x.1 z.1
    | .inr cn => ec x.2.1 cn = tgt x.1 z.1
  have hc : ∀ x, PreAny S p d x → ∃ z, cell z x := by
    intro x hx
    obtain ⟨q, h | h⟩ := cover x hx
    · obtain ⟨i, hi⟩ := h
      exact ⟨(q, .inl i), hi⟩
    · obtain ⟨cn, hcn⟩ := h
      exact ⟨(q, .inr cn), hcn⟩
  have cellMass : ∀ z, mass (weight : Space A B C N → ℚ) (cell z) = 1 / Fintype.card B := by
    rintro ⟨q, j | cn⟩
    · simp only [cell]
      rw [mass_space49 (A := A) (B := B) (C := C) (N := N), average_prod]
      have inner : ∀ (h : A → B), mass (uniform : (Fin N → B) → ℚ)
          (fun u => u j = tgt h q) = 1 / Fintype.card B := by
        intro h
        rw [mass_uniform_average]
        convert coordinate_indicator50 j (tgt h q) using 2
      simp only [inner, average_const]
    · simp only [cell]
      rw [mass_space49 (A := A) (B := B) (C := C) (N := N), average_prod]
      have inner : ∀ (h : A → B) (c : C), mass (uniform : (Fin N → B) → ℚ)
          (fun _ => ec c cn = tgt h q) = if ec c cn = tgt h q then (1:ℚ) else 0 := by
        intro h c
        rw [mass_uniform_average]
        simp [average_const]
      have e2 : ∀ h : A → B, average (fun c : C => if ec c cn = tgt h q then (1:ℚ) else 0) =
          1 / Fintype.card B := by
        intro h
        have := average_equiv ec (fun v : Cn → B => if v cn = tgt h q then (1:ℚ) else 0)
        rw [this]
        convert coordinate_indicator50 cn (tgt h q) using 2
      simp only [inner, e2, average_const]
  calc mass (weight : Space A B C N → ℚ) (PreAny S p d)
      ≤ mass (weight : Space A B C N → ℚ) (fun x => ∃ z, cell z x) := mass_mono weight weight_nonneg hc
    _ ≤ ∑ z, mass (weight : Space A B C N → ℚ) (cell z) := mass_exists_le weight weight_nonneg cell
    _ = ∑ _z : Fin Q1 × (Fin N ⊕ Cn), (1:ℚ) / Fintype.card B := Finset.sum_congr rfl (fun z _ => cellMass z)
    _ = (Q1 : ℚ) * ((N : ℚ) + Fintype.card Cn) / Fintype.card B := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Nat.cast_mul, Nat.cast_add]
      ring

/-- PreAny from a per-read window cover: `win a` is the window of address `a` (at most one element); the
cover says every non-shared read of the fresh run has a window element that is a tape coordinate or a
coin coordinate.  The first-phase set has at most Q1 addresses, hence at most Q1 targets. -/
theorem preany_reads50 {N Q1 Q2 : Nat} (S : Finset A) (p : C → Tree A B Pi N)
    (d : TwoPhase A B Pi R Q1 Q2) (ec : _root_.Equiv C (Cn → B)) (win : A → List B)
    (winLen : ∀ a, (win a).length ≤ 1)
    (cover : ∀ x : Space A B C N, ∀ a ∈ (freshRun S p x).reads, ∃ w ∈ win a,
      (∃ i : Fin N, x.2.2 i = w) ∨ ∃ cn : Cn, ec x.2.1 cn = w) :
    mass (weight : Space A B C N → ℚ) (PreAny S p d) ≤
      (Q1 : ℚ) * ((N : ℚ) + Fintype.card Cn) / Fintype.card B := by
  let T : (A → B) → List B := fun h => (firstSet d.before h).toList.flatMap win
  have Tlen : ∀ h, (T h).length ≤ Q1 := by
    intro h
    have h1 : (T h).length ≤ (firstSet d.before h).toList.length * 1 :=
      flatMap_le_length48 (firstSet d.before h).toList win 1 winLen
    rw [Finset.length_toList] at h1
    have h2 := firstSet_card d.before h
    omega
  let tgt : (A → B) → Fin Q1 → B := fun h q => (T h).getD q.val (Classical.arbitrary B)
  apply preany_cells50 S p d ec tgt
  rintro x ⟨a, ha, hq⟩
  obtain ⟨w, hw, hc⟩ := cover x a ha
  have hmem : w ∈ T x.1 := by
    simp only [T, List.mem_flatMap, Finset.mem_toList]
    exact ⟨a, hq, hw⟩
  obtain ⟨k, hk, hkw⟩ := List.mem_iff_getElem.mp hmem
  have kq : k < Q1 := lt_of_lt_of_le hk (Tlen x.1)
  refine ⟨⟨k, kq⟩, ?_⟩
  have e : tgt x.1 ⟨k, kq⟩ = w := by
    simp only [tgt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hkw]
  rw [e]
  exact hc

end PreAnyGame50

/-- Coordinates of the private coins: `withCoins50` coins are read off the product coordinates. -/
theorem withCoins_coins_nat50 {C D : Type} (s : CallInputs21 C D) (pc : PC50) (k : Nat) (h : k < 8) :
    ((withCoins50 s pc).data k).coins = coinsOf50 pc ⟨k, h⟩ := by
  simp [withCoins50, h]

/-- PART B with the coordinates of item (2): for the call whose private coins are the coordinates of
`pc`, every window element of a prelude read of a reached attempt is a coordinate of the product
`Fin 28427056 ⊕ CoinCoord50`: a tape cell `u i` (the answer of an earlier read) or a coin field of `pc`. -/
theorem prelude_cover_pc50 {C D : Type} (s0 : CallInputs21 C D) (pc : PC50) (store : Store)
    (cut : CallResult21) (u : Fin 28427056 → State)
    (sigma : ↥(sourceShared35 (withCoins50 s0 pc) store) → State)
    (guard : sourcePublicCheck s0.publicInput = true)
    (precheck : publicPrecheck21 (withCoins50 s0 pc) = true)
    (k : Nat) (target : Store)
    (reached : Reached35 (sourceHash35 (withCoins50 s0 pc) store cut u sigma) (withCoins50 s0 pc) 8 0 store k target)
    (a : Bytes) (v : State)
    (hr : (a, v) ∈ (eval (sourceHash35 (withCoins50 s0 pc) store cut u sigma)
      (preludeProgram14m (attemptData7 (backbone21 (withCoins50 s0 pc)).data k target)
        (withCoins50 s0 pc).publicInput)).1)
    (w : State) (hw : w ∈ windows50 s0.publicInput a) :
    ∃ j : Fin 28427056 ⊕ CoinCoord50, Sum.elim u pc j = w := by
  have hk8 : k < 8 := by
    have := reached_range50 _ _ 8 0 store k target reached
    omega
  rcases prelude_cover50 (withCoins50 s0 pc) store cut u sigma guard precheck k target reached a v hr w hw with
    ⟨sec, hs, hw'⟩ | ⟨i, hi⟩
  · rw [withCoins_coins_nat50 s0 pc k hk8] at hs
    obtain ⟨hn, i, hr', hsd⟩ := get_secrets_fields50 _ _ sec hs
    rcases hw' with h | h | h
    · exact ⟨.inr (⟨k, hk8⟩, .nonce), by simpa [coinsOf50, h, hn]⟩
    · exact ⟨.inr (⟨k, hk8⟩, .root i), by simpa [coinsOf50, h, hr']⟩
    · exact ⟨.inr (⟨k, hk8⟩, .saltSeed i), by simpa [coinsOf50, h, hsd]⟩
  · exact ⟨.inl i, hi⟩

/-- The blocks of the labelled call that belong to the prelude of an attempt. -/
def PreludeBlock50 (b : Block33) : Prop := ¬ (b = .prefixTranscript ∨ b = .arithmetic ∨ b = .opening)

/-- WHOLE-CALL statement, prelude half.  Every read `e` of the labelled whole call
(`guarded33`, every attempt, refused or not) whose block is a prelude block, and every element `w` of
the window of its address, is a coordinate of the product `Fin 28427056 ⊕ CoinCoord50`: either a tape
cell (the answer of an earlier read of the call) or a coin field of `pc`.  Nothing is assumed except
the public check of the call's own statement. -/
theorem wholeCall_prelude_cover50 {C D : Type} (s0 : CallInputs21 C D) (pc : PC50) (store : Store)
    (cut : CallResult21) (u : Fin 28427056 → State)
    (sigma : ↥(sourceShared35 (withCoins50 s0 pc) store) → State)
    (guard : sourcePublicCheck s0.publicInput = true)
    (e : (Occurrence33 × Bytes) × State)
    (member : e ∈ (eval (nativeLabelHash36s (sourceHash35 (withCoins50 s0 pc) store cut u sigma))
      (guarded33 (withCoins50 s0 pc) store)).1)
    (hb : PreludeBlock50 e.1.1.2.1) (w : State) (hw : w ∈ windows50 s0.publicInput e.1.2) :
    ∃ j : Fin 28427056 ⊕ CoinCoord50, Sum.elim u pc j = w := by
  obtain ⟨precheck, target, reached, seen⟩ := labelled_guarded_read_attempt36s _ (withCoins50 s0 pc) store e member
  rw [labelled_attempt_reads36s, List.mem_append] at seen
  rcases seen with pre | aft
  · apply prelude_cover_pc50 s0 pc store cut u sigma guard precheck e.1.1.1 target reached e.1.2 e.2 _ w hw
    have native := erase_eval36s (sourceHash35 (withCoins50 s0 pc) store cut u sigma)
      (labelledPrelude36s (withCoins50 s0 pc) e.1.1.1 target)
    have h := congrArg Prod.fst native
    simp only at h
    have erase : erase33 (labelledPrelude36s (withCoins50 s0 pc) e.1.1.1 target) =
        preludeProgram14m (attemptData7 (backbone21 (withCoins50 s0 pc)).data e.1.1.1 target)
          (withCoins50 s0 pc).publicInput := by
      simp only [labelledPrelude36s, preludeProgram14m, erase_prelude33]
    rw [erase] at h
    rw [h]
    exact List.mem_map.mpr ⟨e, pre, rfl⟩
  · exfalso
    exact hb (labelled_after_block36s _ (withCoins50 s0 pc) e.1.1.1 target e aft)

/-- Non-shared prelude reads have a (non-empty) window: the statement read is the only frame without a
designated operand, and it is the shared address. -/
theorem prelude_window_nonempty50 (H : Hash) (d : AttemptData) (x : AspisRR.Public)
    (guard : sourcePublicCheck x = true) (a : Bytes) (v : State)
    (hr : (a, v) ∈ (eval H (preludeProgram14m d x)).1) (hne : a ≠ x.pubBytes) :
    ∃ w, w ∈ windows50 x a := by
  obtain ⟨f, hfT, hfa, _⟩ := prelude_log_mem50 H d x a v hr
  have hpub : PublicOperands35 x f :=
    prelude_trace_public50 ⟨x, d.variant⟩ _ _ _ _ _ _ f hfT
  subst hfa
  cases f with
  | statement p =>
    exfalso
    simp only [PublicOperands35] at hpub
    exact hne (by simp [ExtraFrame.address, hpub])
  | precommit p v' dg n => exact ⟨n, windows_intro50 x guard _ hpub n rfl⟩
  | maskSeed b dg n r => exact ⟨r, windows_intro50 x guard _ hpub r rfl⟩
  | sourceSeed b dg n r => exact ⟨r, windows_intro50 x guard _ hpub r rfl⟩
  | attemptBinding b dg n => exact ⟨n, windows_intro50 x guard _ hpub n rfl⟩
  | dSeed b sd => exact ⟨sd, windows_intro50 x guard _ hpub sd rfl⟩
  | expand src sd c => exact ⟨sd, windows_intro50 x guard _ hpub sd rfl⟩
  | salt b n tag i sd => exact ⟨sd, windows_intro50 x guard _ hpub sd rfl⟩

/-- Existential form used by the PreAny charge: a non-shared prelude read of the whole call has a window
element that is a coordinate of the product. -/
theorem wholeCall_prelude_exists50 {C D : Type} (s0 : CallInputs21 C D) (pc : PC50) (store : Store)
    (cut : CallResult21) (u : Fin 28427056 → State)
    (sigma : ↥(sourceShared35 (withCoins50 s0 pc) store) → State)
    (guard : sourcePublicCheck s0.publicInput = true)
    (e : (Occurrence33 × Bytes) × State)
    (member : e ∈ (eval (nativeLabelHash36s (sourceHash35 (withCoins50 s0 pc) store cut u sigma))
      (guarded33 (withCoins50 s0 pc) store)).1)
    (hb : PreludeBlock50 e.1.1.2.1) (hne : e.1.2 ≠ s0.publicInput.pubBytes) :
    ∃ w ∈ windows50 s0.publicInput e.1.2, ∃ j : Fin 28427056 ⊕ CoinCoord50, Sum.elim u pc j = w := by
  obtain ⟨precheck, target, reached, seen⟩ := labelled_guarded_read_attempt36s _ (withCoins50 s0 pc) store e member
  rw [labelled_attempt_reads36s, List.mem_append] at seen
  rcases seen with pre | aft
  · have hlog : (e.1.2, e.2) ∈ (eval (sourceHash35 (withCoins50 s0 pc) store cut u sigma)
        (preludeProgram14m (attemptData7 (backbone21 (withCoins50 s0 pc)).data e.1.1.1 target)
          (withCoins50 s0 pc).publicInput)).1 := by
      have native := erase_eval36s (sourceHash35 (withCoins50 s0 pc) store cut u sigma)
        (labelledPrelude36s (withCoins50 s0 pc) e.1.1.1 target)
      have h := congrArg Prod.fst native
      simp only at h
      have erase : erase33 (labelledPrelude36s (withCoins50 s0 pc) e.1.1.1 target) =
          preludeProgram14m (attemptData7 (backbone21 (withCoins50 s0 pc)).data e.1.1.1 target)
            (withCoins50 s0 pc).publicInput := by
        simp only [labelledPrelude36s, preludeProgram14m, erase_prelude33]
      rw [erase] at h
      rw [h]
      exact List.mem_map.mpr ⟨e, pre, rfl⟩
    obtain ⟨w, hw⟩ := prelude_window_nonempty50 _ (attemptData7 (backbone21 (withCoins50 s0 pc)).data e.1.1.1 target)
      s0.publicInput guard e.1.2 e.2 hlog hne
    exact ⟨w, hw, prelude_cover_pc50 s0 pc store cut u sigma guard precheck e.1.1.1 target reached e.1.2 e.2 hlog w hw⟩
  · exfalso
    exact hb (labelled_after_block36s _ (withCoins50 s0 pc) e.1.1.1 target e aft)

/-- The class table of the proved prelude half: which operand is charged, its origin, its width. -/
inductive Origin50 where
  | coinNonce | coinRoot | coinSaltSeed
  | answerOf (k : Kind35)
  deriving DecidableEq

def classOrigin50 : Kind35 → Option Origin50
  | .precommit => some .coinNonce
  | .binding => some .coinNonce
  | .maskSeed => some .coinRoot
  | .sourceSeed => some .coinRoot
  | .salt => some .coinSaltSeed
  | .maskStream => some (.answerOf .maskSeed)
  | .dSeed => some (.answerOf .sourceSeed)
  | .dStream => some (.answerOf .dSeed)
  | _ => none

/-- Every charged operand is a whole State: 256 bits, alphabet 2^256. -/
theorem class_width50 : Fintype.card State = 2 ^ 256 := state_bits49

/-- With windows of at most one element per address (windows_length50) the per-address window count is
F = 1 for every kind in `classOrigin50`; the Round151 consumer constant is V = 2 * 156044361 * 1. -/
theorem hit_numbers50 (Q : Nat) :
    (Q : ℚ) * ((28427056 : Nat) + (264 : Nat) : Nat) * (2 * 156044361 * 1) / (2 ^ 256 : ℚ) =
      (Q : ℚ) * 28427320 * 312088722 / 2 ^ 256 := by
  norm_num

/-- The exact numbers for the real call: tape coordinates N_call = 28,427,056, coin coordinates 264,
answer/coin alphabet 2^256 (State). -/
theorem preany_numbers50 (Q1 : Nat) :
    (Q1 : ℚ) * (((28427056 : Nat) : ℚ) + (264 : Nat)) / (2 ^ 256 : ℚ) =
      (Q1 : ℚ) * 28427320 / 2 ^ 256 := by
  norm_num

end PTOP.AspisPrivacyCertificate50P

#print axioms PTOP.AspisPrivacyCertificate50P.pcEquiv50
#print axioms PTOP.AspisPrivacyCertificate50P.pc_card50
#print axioms PTOP.AspisPrivacyCertificate50P.withCoins_coins50
#print axioms PTOP.AspisPrivacyCertificate50P.get_secrets_fields50
#print axioms PTOP.AspisPrivacyCertificate50P.prelude_cover50
#print axioms PTOP.AspisPrivacyCertificate50P.designated_unique50
#print axioms PTOP.AspisPrivacyCertificate50P.windows_length50
#print axioms PTOP.AspisPrivacyCertificate50P.source_whole_coordinate50
#print axioms PTOP.AspisPrivacyCertificate50P.preany_cells50
#print axioms PTOP.AspisPrivacyCertificate50P.preany_reads50
#print axioms PTOP.AspisPrivacyCertificate50P.preany_numbers50
#print axioms PTOP.AspisPrivacyCertificate50P.prelude_cover_pc50
#print axioms PTOP.AspisPrivacyCertificate50P.hit_numbers50
#print axioms PTOP.AspisPrivacyCertificate50P.class_width50
#print axioms PTOP.AspisPrivacyCertificate50P.wholeCall_prelude_cover50
#print axioms PTOP.AspisPrivacyCertificate50P.wholeCall_prelude_exists50
#print axioms PTOP.AspisPrivacyCertificate50P.prelude_window_nonempty50
