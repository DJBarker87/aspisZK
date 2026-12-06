import CoverSelectedPrelude

/-! Salt-overriding prelude oracle: overrides only the 138-byte salt frames
with an arbitrary salt while keeping expansion streams and seed frames intact. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open V1Close PTOP PTOP.ComposeArithmetic17P PTOP.ComposeArithmetic18P
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ComposeFactor33P
open PTOP.ComposeInstance42P PTOP.ComposeInstance44P PTOP.ComposeWidths35P
open PTOP.LinkModelPivot
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
attribute [local irreducible] preludeCode treeCode semanticCode stream
  publicJoint jointOf23 List.ofFn

/-- Override only the 138-byte salt frames with an arbitrary salt while keeping
both expansion streams and all seed/prelude answers identical to pairedTapeHash. -/
def pairedSaltHash (nm nd : Nat) (u : ReceivedTape18 nm nd) (salt : State) : Hash := fun b =>
  if b.length = 138 then salt else pairedTapeHash nm nd u b

theorem pairedSaltHash_answers (nm nd : Nat) (u : ReceivedTape18 nm nd) (salt : State)
    (bm : nm ≤ 2^64) (bd : nd ≤ 2^64) :
    Answers17 (pairedSaltHash nm nd u salt) false zero nm u.1 ∧
    Answers17 (pairedSaltHash nm nd u salt) true zero nd u.2 := by
  have base := pairedTapeHash_answers nm nd u bm bd
  have widths (seed : State) (i : Nat) :=
    (extra_lengths35 [] 0 0 zero zero zero zero zero seed i).2.2.2.2.2.2
  constructor
  · intro j
    have h := base.1 j
    simpa only [block17, answer, pairedSaltHash, (widths zero _).1,
      show ¬ (79 : Nat) = 138 by omega, ite_false] using h
  · intro j
    have h := base.2 j
    simpa only [block17, answer, pairedSaltHash, (widths zero _).2.1,
      show ¬ (83 : Nat) = 138 by omega, ite_false] using h

theorem pairedSaltHash_zero (nm nd : Nat) (u : ReceivedTape18 nm nd) (salt : State) (b : Bytes)
    (hm : b.length ≠ 79) (hd : b.length ≠ 83) (hs : b.length ≠ 138) :
    pairedSaltHash nm nd u salt b = zero := by
  unfold pairedSaltHash
  rw [if_neg hs]
  exact pairedTapeHash_zero nm nd u b hm hd

theorem pairedSaltHash_salt (nm nd : Nat) (u : ReceivedTape18 nm nd) (salt : State)
    (a n : State) (tag : Fin 256) (i : Nat) (s : State) :
    answer (pairedSaltHash nm nd u salt) (.salt a n tag i s) = salt := by
  have hw := (extra_lengths35 [] 0 tag zero zero n zero a s i).2.2.2.2.2.2.2.2
  simp only [answer, pairedSaltHash, hw, ite_true]

theorem finiteReady_payload (r : Prelude.Ready) : (finiteReady r).payload = r.payload := by
  cases r; rfl

theorem finiteReady_maskWords (r : Prelude.Ready) : (finiteReady r).maskWords = r.maskWords := by
  cases r; rfl

theorem finiteReady_dWords (r : Prelude.Ready) : (finiteReady r).dWords = r.dWords := by
  cases r; rfl

theorem material_of_streams_salts (H : Hash) (enc : Encoder) (w : Witness)
    (ctx : Context) (sec : Secrets) (store : Store) (ms ds : List Nat)
    (hm : (stream H false (answer H (maskFrame ctx sec.root)) 21345 initial).value = some ms)
    (hd : (stream H true (dSeedOf17 H ctx sec) 4096 initial).value = some ds) :
    ∃ ready : Prelude.Ready,
      (material H enc w ctx sec store).outcome = .Accepted ready ∧
      ready.maskWords = ms ∧ ready.dWords = ds ∧
      ready.payload = enc w ⟨ready.maskWords⟩ ready.dWords ∧
      ready.c1Salt = (fun i => answer H (saltFrame H ctx sec.saltSeed 0x71 i)) ∧
      ready.c2Salt = (fun i => answer H (saltFrame H ctx sec.saltSeed 0xf1 i)) := by
  unfold material
  dsimp only
  rw [hm]
  dsimp only
  unfold dSeedOf17 at hd
  rw [hd]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pairedSaltHash_material (u : ReceivedTape18 42690 8192) (raw : RawWords18) (salt : State)
    (success : receivedPair18 zero zero 42690 8192 u = some raw)
    (enc : Encoder) (w : Witness) (ctx : Context) (sec : Secrets) (store : Store) :
    ∃ ready : Prelude.Ready,
      (material (pairedSaltHash 42690 8192 u salt) enc w ctx sec store).outcome = .Accepted ready ∧
      ready.maskWords = List.ofFn (fun i => (raw.1 i).val) ∧
      ready.dWords = List.ofFn (fun i => (raw.2 i).val) ∧
      ready.payload = enc w ⟨ready.maskWords⟩ ready.dWords ∧
      (∀ i, ready.c1Salt i = salt) ∧ (∀ i, ready.c2Salt i = salt) := by
  let H := pairedSaltHash 42690 8192 u salt
  have tapes := pairedSaltHash_answers 42690 8192 u salt (by norm_num) (by norm_num)
  have pair := success
  rw [receivedPair_eq18 zero zero 42690 8192 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)] at pair
  obtain ⟨hms, hds⟩ := (SerialSampler.pair_some _ _ _ _).mp pair
  have hm := received_fixed17 H false zero 21345 42690 u.1 (by norm_num) tapes.1
  have hd := received_fixed17 H true zero 4096 8192 u.2 (by norm_num) tapes.2
  rw [ComposeArithmetic15P.receivedSampler_eval15, hms] at hm
  rw [ComposeArithmetic15P.receivedSampler_eval15, hds] at hd
  have maskSeed : answer H (maskFrame ctx sec.root) = zero := by
    apply pairedSaltHash_zero
    all_goals
      have width := (extra_lengths35 [] 0 0 ctx.binding ctx.digest ctx.nonce sec.root zero zero 0).2.2.1
      change (maskFrame ctx sec.root).address.length ≠ _
      change (ExtraFrame.maskSeed _ _ _ _).address.length = 182 at width
      simp only [maskFrame] at *
      omega
  have dSeed : ∀ a b, answer H (.dSeed a b) = zero := by
    intro a b
    apply pairedSaltHash_zero
    all_goals
      have width := (extra_lengths35 [] 0 0 zero zero zero zero a b 0).2.2.2.2.2.1
      change (ExtraFrame.dSeed a b).address.length ≠ _
      omega
  have hm' : (stream H false zero 21345 initial).value =
      some (List.ofFn (fun i => (raw.1 i).val)) := hm
  have hd' : (stream H true zero 4096 initial).value =
      some (List.ofFn (fun i => (raw.2 i).val)) := hd
  obtain ⟨ready, hout, hmw, hdw, hpay, hc1, hc2⟩ :=
    material_of_streams_salts H enc w ctx sec store _ _
      (by rw [maskSeed]; exact hm') (by unfold dSeedOf17; rw [dSeed]; exact hd')
  refine ⟨ready, hout, hmw, hdw, hpay, ?_, ?_⟩
  · intro i; rw [hc1]; exact pairedSaltHash_salt 42690 8192 u salt _ ctx.nonce 0x71 i sec.saltSeed
  · intro i; rw [hc2]; exact pairedSaltHash_salt 42690 8192 u salt _ ctx.nonce 0xf1 i sec.saltSeed

theorem material_prelude_words_salts (d : AttemptData) (x : AspisRR.Public) (H : Hash)
    (sec : Secrets) (ms ds : List Nat) (salt : State)
    (hsec : getSecrets d.coins d.available = .ok sec)
    (fresh : ¬ ∃ old ∈ d.store, old.2 = sec.nonce)
    (material_success : ∀ ctx ns, ∃ ready : Prelude.Ready,
      (material H (eraseEncoder d.encoder) d.witness ctx sec ns).outcome = .Accepted ready ∧
      ready.maskWords = ms ∧ ready.dWords = ds ∧
      ready.payload = eraseEncoder d.encoder d.witness ⟨ready.maskWords⟩ ready.dWords ∧
      (∀ i, ready.c1Salt i = salt) ∧ (∀ i, ready.c2Salt i = salt)) :
    ∃ ready : Prelude.Ready,
      (eval H (preludeProgram14m d x)).2.outcome = .Accepted (finiteReady ready) ∧
      ready.maskWords = ms ∧ ready.dWords = ds ∧
      ready.payload = eraseEncoder d.encoder d.witness ⟨ready.maskWords⟩ ready.dWords ∧
      (∀ i, i < 2^18 → (finiteReady ready).c1Salt i = salt) ∧
      (∀ i, i < 2^18 → (finiteReady ready).c2Salt i = salt) := by
  let digest := answer H (.statement x.pubBytes)
  let ctx : Context := ⟨digest, answer H (.precommit x.pubBytes d.variant digest sec.nonce), sec.nonce⟩
  let ns := d.store ++ [(digest, sec.nonce)]
  obtain ⟨ready, hm, hms, hds, hpay, hc1, hc2⟩ := material_success ctx ns
  have accepted : (prelude ⟨x, d.variant⟩ d.witness d.coins H
      (eraseEncoder d.encoder) d.available d.store).outcome = .Accepted ready := by
    apply prelude_of_material H ⟨x, d.variant⟩ d.witness d.coins
      (eraseEncoder d.encoder) d.available d.store sec ready hsec fresh
    dsimp only
    dsimp only [ctx, ns, digest] at hm
    exact hm
  refine ⟨ready, eval_prelude_accepted d x H ready accepted, hms, hds, hpay, ?_, ?_⟩
  · intro i hi; exact (finiteSalts_lookup ready.c1Salt (2^18) i hi).trans (hc1 i)
  · intro i hi; exact (finiteSalts_lookup ready.c2Salt (2^18) i hi).trans (hc2 i)

theorem selected_words_prelude_salts (d : AttemptData) (x : AspisRR.Public)
    (sec : Secrets) (hsec : getSecrets d.coins d.available = .ok sec)
    (fresh : ¬ ∃ old ∈ d.store, old.2 = sec.nonce)
    (u : ReceivedTape18 42690 8192) (raw : RawWords18) (salt : State)
    (success : receivedPair18 zero zero 42690 8192 u = some raw) :
    ∃ (H : Hash) (ready : Prelude.Ready),
      (eval H (preludeProgram14m d x)).2.outcome = .Accepted (finiteReady ready) ∧
      ready.maskWords = List.ofFn (fun i => (raw.1 i).val) ∧
      ready.dWords = List.ofFn (fun i => (raw.2 i).val) ∧
      ready.payload = eraseEncoder d.encoder d.witness ⟨ready.maskWords⟩ ready.dWords ∧
      (∀ i, i < 2^18 → (finiteReady ready).c1Salt i = salt) ∧
      (∀ i, i < 2^18 → (finiteReady ready).c2Salt i = salt) := by
  let H := pairedSaltHash 42690 8192 u salt
  refine ⟨H, material_prelude_words_salts d x H sec _ _ salt hsec fresh ?_⟩
  intro ctx ns
  exact pairedSaltHash_material u raw salt success (eraseEncoder d.encoder) d.witness ctx sec ns

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}

theorem selected_masks_prelude_salts {C D : Type}
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : LinkModel.TowerBasis base) (s : CallInputs21 C D) (store : Store)
    (hpre : publicPrecheck21 s = true) (entry : EntersMaterial44 s store)
    (u : ReceivedTape18 42690 8192)
    (success : publicJoint pivot g base words layout tower u ≠ none)
    (masks : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g))
    (salt : State) :
    let d := attemptData7 (backbone21 s).data 0 store
    ∃ (H : Hash) (ready : Prelude.Ready),
      (eval H (preludeProgram14m d s.publicInput)).2.outcome = .Accepted ready ∧
      readySources23 pivot g base layout words tower (restrictReady21 ready) = some masks ∧
      ready.payload = eraseEncoder d.encoder d.witness ⟨ready.maskWords⟩ ready.dWords ∧
      (∀ i, i < 2^18 → ready.c1Salt i = salt) ∧
      (∀ i, i < 2^18 → ready.c2Salt i = salt) := by
  intro d
  obtain ⟨j, hj⟩ := native_joint_of_public_success pivot g base words layout tower
    s store hpre entry u success masks
  let u' := jTape42 s store j
  have joint := hj
  unfold joint42 jointOf23 SerialSampler.forget at joint
  obtain ⟨raw, hr, masks_eq⟩ := Option.map_eq_some_iff.mp joint
  have hz : receivedPair18 zero zero 42690 8192 u' = some raw := by
    rw [receivedPair_eq18 zero zero 42690 8192 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    rw [receivedPair_eq18 0 0 42690 8192 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)] at hr
    exact hr
  obtain ⟨sec, hsec, hfresh⟩ := env_none44 _ _ _ entry
  obtain ⟨H, ready, ha, hmw, hdw, hpay, hc1, hc2⟩ :=
    selected_words_prelude_salts d s.publicInput sec hsec hfresh u' raw salt hz
  refine ⟨H, finiteReady ready, ha, ?_, ?_, hc1, hc2⟩
  · rw [finiteReady_restrict21]
    have r : restrictReady21 ready =
        ⟨ready.payload, List.ofFn (fun i => (raw.1 i).val), List.ofFn (fun i => (raw.2 i).val)⟩ := by
      unfold restrictReady21
      rw [hmw, hdw]
    rw [r, ready_words23]
    exact congrArg some masks_eq
  · rw [finiteReady_payload, finiteReady_maskWords, finiteReady_dWords]
    exact hpay

end ManySpend.Cover
end
#print axioms ManySpend.Cover.pairedSaltHash_answers
#print axioms ManySpend.Cover.pairedSaltHash_material
#print axioms ManySpend.Cover.selected_masks_prelude_salts
