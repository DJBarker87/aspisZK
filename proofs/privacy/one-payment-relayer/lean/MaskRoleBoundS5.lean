import ComposeInstance43P

/-! Isolated source-role upper bound. The retained 42750 answer envelope
cannot also be used as an exact lower cardinality after the word count changes.
The symbolic depth proof is carried from ComposeInstance44P; this module does
not import it, and no failed declaration or sorryAx is used. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.MaskRoleBoundS5
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PTOP.SpecAttempt (Public)
open PVSim.Round23 PVSim.Round23.Provenance
open PrivacyGame PrivacyGame.Chain CausalWitness20P T1AssemblyPivot CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

local infix:25 " ≃ₑ " => _root_.Equiv

section ExactMaskRoleBound

/-- Every answer path of the program has at most L asks, and every result satisfies Q. -/
def PDP {I A O : Type} : Program I A O → Nat → (O → Prop) → Prop
  | .done o, _, Q => Q o
  | .ask _ _, 0, _ => False
  | .ask _ k, L+1, Q => ∀ v, PDP (k v) L Q

theorem PDP_mono {I A O : Type} (p : Program I A O) (Q : O → Prop) {L L' : Nat} (h : L ≤ L') :
    PDP p L Q → PDP p L' Q := by
  induction p generalizing L L' with
  | done o => intro hp; exact hp
  | ask i k ih =>
    cases L with
    | zero => intro hp; exact absurd hp (by simp [PDP])
    | succ L =>
      cases L' with
      | zero => omega
      | succ L' => intro hp v; exact ih v (by omega) (hp v)

theorem PDP_bind {I A O R : Type} (p : Program I A O) (f : O → Program I A R) {L1 L2 : Nat}
    {Q : O → Prop} {Q' : R → Prop} (hp : PDP p L1 Q) (hf : ∀ o, Q o → PDP (f o) L2 Q') :
    PDP (bind p f) (L1 + L2) Q' := by
  induction p generalizing L1 with
  | done o => exact PDP_mono _ _ (by omega) (hf o hp)
  | ask i k ih =>
    cases L1 with
    | zero => exact absurd hp (by simp [PDP])
    | succ L1 =>
      have e : L1 + 1 + L2 = (L1 + L2) + 1 := by omega
      rw [e]
      show ∀ v, PDP (bind (k v) f) (L1 + L2) Q'
      intro v
      exact ih v (hp v)

theorem PDP_ask_all_one {O : Type} (addr : Bytes) (g : List State → Program Bytes State O) (Q : O → Prop)
    (hg : ∀ v, PDP (g [v]) 0 Q) : PDP (askAll [addr] g) 1 Q := by
  intro v
  exact hg v

def CursorOK44 (c : Cursor) : Prop := 1 ≤ c.word ∧ c.word ≤ 8

theorem next_depth44 (source : Bool) (seed : State) (s : Cursor) (h1 : 1 ≤ s.word) (h8 : s.word ≤ 8) :
    PDP (nextCode source seed s) (if s.word = 8 then 1 else 0)
      (fun z => z.2.1.word = if s.word = 8 then 1 else s.word + 1) := by
  unfold nextCode
  by_cases hw : s.word = 8
  · simp only [hw, if_true]
    exact PDP_ask_all_one _ _ _ (fun v => rfl)
  · simp only [hw, if_false]
    exact rfl

theorem sample_depth44 (source : Bool) (seed : State) : ∀ (k : Nat) (s : Cursor), 1 ≤ s.word → s.word ≤ 8 →
    PDP (sampleCode source seed k s) ((k + s.word - 1) / 8) (fun r => CursorOK44 r.cursor) := by
  intro k
  induction k with
  | zero =>
    intro s h1 h8
    show CursorOK44 s
    exact ⟨h1, h8⟩
  | succ k ih =>
    intro s h1 h8
    unfold sampleCode
    have hn := next_depth44 source seed s h1 h8
    have key := PDP_bind (R := Sample) (Q' := fun r => CursorOK44 r.cursor) (nextCode source seed s)
      (fun z => if z.1 < modulus then .done ⟨some z.1, z.2.1, z.2.2⟩ else
        bind (sampleCode source seed k z.2.1) fun r => .done ⟨r.value, r.cursor, z.2.2 ++ r.trace⟩)
      (L2 := (k + (if s.word = 8 then 1 else s.word + 1) - 1) / 8) hn (by
        intro z hz
        have hz' : z.2.1.word = if s.word = 8 then 1 else s.word + 1 := hz
        by_cases hlt : z.1 < modulus
        · simp only [hlt, if_true]
          show CursorOK44 z.2.1
          unfold CursorOK44
          rw [hz']
          split_ifs <;> omega
        · simp only [hlt, if_false]
          have ih' := ih z.2.1 (by rw [hz']; split_ifs <;> omega) (by rw [hz']; split_ifs <;> omega)
          rw [hz'] at ih'
          have := PDP_bind (R := Sample) (sampleCode source seed k z.2.1)
            (fun r => (.done ⟨r.value, r.cursor, z.2.2 ++ r.trace⟩ : Program Bytes State Sample))
            (L2 := 0) (Q' := fun r => CursorOK44 r.cursor) ih' (fun r hr => hr)
          simpa using this)
    have e : (if s.word = 8 then 1 else 0) + (k + (if s.word = 8 then 1 else s.word + 1) - 1) / 8 =
        (k + 1 + s.word - 1) / 8 := by
      split_ifs <;> omega
    rw [e] at key
    exact key

theorem stream_depth44 (source : Bool) (seed : State) : ∀ (n : Nat) (s : Cursor), 1 ≤ s.word → s.word ≤ 8 →
    PDP (streamCode source seed n s) (2 * n) (fun _ => True) := by
  intro n
  induction n with
  | zero => intro s _ _; exact trivial
  | succ n ih =>
    intro s h1 h8
    unfold streamCode
    have hs := sample_depth44 source seed 16 s h1 h8
    have key := PDP_bind (R := StreamResult) (sampleCode source seed 16 s)
      (fun a => match a.value with
        | none => .done ⟨none, a.cursor, a.trace⟩
        | some v => bind (streamCode source seed n a.cursor) fun r =>
            .done ⟨r.value.map (v :: ·), r.cursor, a.trace ++ r.trace⟩)
      (L2 := 2 * n) (Q' := fun _ => True) hs (by
        intro a ha
        cases hv : a.value with
        | none => simp only [hv]; exact trivial
        | some v =>
          simp only [hv]
          have := PDP_bind (R := StreamResult) (streamCode source seed n a.cursor)
            (fun r => (.done ⟨r.value.map (v :: ·), r.cursor, a.trace ++ r.trace⟩ : Program Bytes State StreamResult))
            (L2 := 0) (Q' := fun _ => True) (ih a.cursor ha.1 ha.2) (fun _ _ => trivial)
          simpa using this)
    refine PDP_mono _ _ ?_ key
    omega

theorem mark_bound44 {O : Type} (a : Nat) (b : Block33) :
    ∀ (p : Program Bytes State O) (L j : Nat), PDP p L (fun _ => True) →
      AllRoles33 (fun r => r.1 = a ∧ r.2.1 = b ∧ j ≤ r.2.2 ∧ r.2.2 < j + L) (mark33 a b p j) := by
  intro p
  induction p with
  | done o => intro L j _; trivial
  | ask addr k ih =>
    intro L j h
    cases L with
    | zero => exact absurd h (by simp [PDP])
    | succ L =>
      exact ⟨⟨rfl, rfl, le_rfl, Nat.lt_add_of_pos_right (Nat.succ_pos L)⟩, fun v => all_mono33 _ (ih v L (j+1) (h v))
        (fun r hr => ⟨hr.1, hr.2.1, by omega, by omega⟩)⟩

/-- The stream-length bound on every role of the call. -/
def P44 (r : Occurrence33) : Prop :=
  (r.2.1 = Block33.maskStream → r.2.2 < 42690) ∧ (r.2.1 = Block33.dStream → r.2.2 < 8192)

theorem mark_P44 {O : Type} (a : Nat) (b : Block33) (hm : b ≠ .maskStream) (hd : b ≠ .dStream)
    (p : Program Bytes State O) : AllRoles33 P44 (mark33 a b p 0) :=
  all_mono33 _ (mark_all33 a b p 0) (fun r h => ⟨fun e => absurd (h.2.1.symm.trans e) hm,
    fun e => absurd (h.2.1.symm.trans e) hd⟩)

set_option maxRecDepth 100000 in
theorem material_P44 (a : Nat) (enc : Encoder480) (w : Witness) (c : Context) (s : Secrets) (store : Store) :
    AllRoles33 P44 (material33 a enc w c s store) := by
  have cur : CursorOK44 initial := ⟨by simp [initial], by simp [initial]⟩
  unfold material33
  apply all_bind33 _ _ _ (mark_P44 a .maskSeed (by decide) (by decide) _)
  intro mv
  apply all_bind33 _ _ _ (all_mono33 _ (mark_bound44 a .maskStream _ (2 * 21345) 0
    (stream_depth44 false _ 21345 initial cur.1 cur.2)) (fun r h => ⟨fun _ => by have := h.2.2.2; omega,
      fun e => absurd (h.2.1.symm.trans e) (by decide)⟩))
  intro m
  cases m.value with
  | none => trivial
  | some ms =>
    apply all_bind33 _ _ _ (mark_P44 a .sourceBinding (by decide) (by decide) _)
    intro sv
    apply all_bind33 _ _ _ (mark_P44 a .dSeed (by decide) (by decide) _)
    intro dv
    apply all_bind33 _ _ _ (all_mono33 _ (mark_bound44 a .dStream _ (2 * 4096) 0
      (stream_depth44 true _ 4096 initial cur.1 cur.2)) (fun r h => ⟨fun e => absurd (h.2.1.symm.trans e) (by decide),
        fun _ => by have := h.2.2.2; omega⟩))
    intro d
    cases d.value with
    | none => trivial
    | some ds =>
      generalize saltsCode c s.saltSeed 0x71 (List.range (2^18)) = sc1
      generalize saltsCode c s.saltSeed 0xf1 (List.range (2^18)) = sc2
      apply all_bind33 _ _ _ (mark_P44 a .c1Salts (by decide) (by decide) _)
      intro c1
      apply all_bind33 _ _ _ (mark_P44 a .c2Salts (by decide) (by decide) _)
      intro c2
      trivial

theorem prelude_P44 (a : Nat) (st : Statement) (w : Witness) (coins : Coins)
    (enc : Encoder480) (available : Fin 16 → Bool) (store : Store) :
    AllRoles33 P44 (prelude33 a st w coins enc available store) := by
  unfold prelude33
  cases getSecrets coins available with
  | error os => trivial
  | ok sec =>
    apply all_bind33 _ _ _ (mark_P44 a .statement (by decide) (by decide) _)
    intro pv
    apply all_bind33 _ _ _ (mark_P44 a .precommit (by decide) (by decide) _)
    intro bv
    split
    · trivial
    · apply all_bind33 _ _ _ (material_P44 _ _ _ _ _ _)
      intro r
      trivial

theorem afterPrelude_P44 {C D : Type} (a : Nat) (d : AttemptData) (x : AspisRR.Public)
    (h : AspisRR.History) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D)
    (r : List (Bytes × State) × Prelude.Result) :
    AllRoles33 P44 (afterPrelude33 a d x h helper padding enc mask a4 a5 r) := by
  unfold afterPrelude33
  apply all_bind33 _ _ _ (all_record33 _ _ (mark_P44 a .prefixTranscript (by decide) (by decide) _))
  intro q3
  apply all_bind33 _ _ _ (all_record33 _ _ (mark_P44 a .arithmetic (by decide) (by decide) _))
  intro q4
  exact mark_P44 a .opening (by decide) (by decide) _

theorem attempt_P44 {C D : Type} (s : CallInputs21 C D) (k : Nat) (store : Store) :
    AllRoles33 P44 (attempt33 s k store) := by
  unfold attempt33
  apply all_bind33 _ _ _ (all_record33 _ _ (prelude_P44 _ _ _ _ _ _ _))
  intro r
  apply all_bind33 _ _ _ (all_record33 _ _ (afterPrelude_P44 _ _ _ _ _ _ _ _ _ _ _))
  intro q
  trivial

theorem call_P44 {C D : Type} (s : CallInputs21 C D) (fuel k : Nat) (store : Store) :
    AllRoles33 P44 (call33 s fuel k store) := by
  induction fuel generalizing k store with
  | zero => trivial
  | succ fuel ih =>
    unfold call33
    apply all_bind33 _ _ _ (all_record33 _ _ (attempt_P44 _ _ _))
    intro r
    cases r.2.outcome with
    | refused why =>
      exact all_bind33 _ _ _ (ih (k+1) r.2.store) (fun _ => trivial)
    | terminal why => trivial
    | published pub => trivial

theorem guarded_P44 {C D : Type} (s : CallInputs21 C D) (store : Store) :
    AllRoles33 P44 (guarded33 s store) := by
  unfold guarded33
  split
  · exact call_P44 s 8 0 store
  · trivial


theorem exact_mask_expansion_count : 2 * 21345 = 42690 := by norm_num

/-- Every role of the actual material code is below the new mask limit. -/
theorem material_mask_roles_lt (a : Nat) (enc : Encoder480) (w : Witness)
    (c : Context) (sec : Secrets) (store : Store) (i : Nat)
    (hr : (a, Block33.maskStream, i) ∈ roleSet33 (material33 a enc w c sec store)) : i < 42690 := by
  have hp := roles_property33 _ _ (material_P44 a enc w c sec store)
    (a, Block33.maskStream, i) ((mem_roles33 _ _).mpr hr)
  exact hp.1 rfl

/-- The old lower-cover conclusion is impossible, independently of all witness
and encoder values. This is about material33's role set, not an executed payment. -/
theorem old_mask_lower_impossible (a : Nat) (enc : Encoder480) (w : Witness)
    (c : Context) (sec : Secrets) (store : Store) :
    ¬ (∀ i, i < 42750 →
      (a, Block33.maskStream, i) ∈ roleSet33 (material33 a enc w c sec store)) := by
  intro h
  have hi := material_mask_roles_lt a enc w c sec store 42690 (h 42690 (by norm_num))
  exact (Nat.lt_irrefl 42690) hi

#print axioms stream_depth44
#print axioms material_P44
#print axioms exact_mask_expansion_count
#print axioms material_mask_roles_lt
#print axioms old_mask_lower_impossible
end ExactMaskRoleBound
end PTOP.MaskRoleBoundS5
end
