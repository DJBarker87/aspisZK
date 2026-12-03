import SimFreshCover

/-! simConsistent, part 1: byte, kind and index facts (no probability).

Every replay entry other than the precommit head is classified by a frame kind
(`Shape35` at the REAL public length P, without the public-width guard), carries
at the kind's window offset a KEY value, and its answer is the value of
`ansOf kind key`. Then two entries with one address have one kind (the census
`different_kinds35` at P = 0 for the P-free kinds; semanticStart separately), one
window value, and either one key (so one answer) or two distinct keys with equal
values. The precommit head can share an address only with a state-first frame,
whose first 32 bytes are then the precommit's first 32 bytes (`incons_split`).

Index facts: the 115 transcript coordinates are distinct (`tcx_inj`); a tree
parent's slot is `base + 2^18 + leftLocal/2` (`parent_step`); every decoded query
position is below 2^18 (`positions_lt`). -/
noncomputable section
open Classical
namespace ManySpend.SimCons
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.ComposeFactor33P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate62 PTOP.ComposeWidths35P
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRR.Repaired AspisRR.Fixed
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! ### Kind census without the public-width guard -/

/-- Replay kinds: everything except the public statement and the precommit. -/
def Good (k : Kind35) : Prop := k ≠ .statement ∧ k ≠ .precommit

theorem shape_zero (P : Nat) (k : Kind35) (a : Bytes)
    (n1 : k ≠ .statement) (n2 : k ≠ .precommit) (n3 : k ≠ .semanticStart)
    (h : Shape35 P k a) : Shape35 0 k a := by
  rcases h with ⟨hl, h0, h1, h32, h33, _⟩
  refine ⟨?_, h0, h1, h32, h33, fun e => absurd e n1⟩
  rw [hl]
  cases k <;> first | rfl | exact absurd rfl n1 | exact absurd rfl n2 | exact absurd rfl n3

/-- The semantic start differs from every other non-public kind by its first
byte, its byte 32, or (opening start) its length, for EVERY public length. -/
theorem start_sep (P : Nat) (l : Kind35) (a : Bytes)
    (n1 : l ≠ .statement) (n2 : l ≠ .precommit) (n3 : l ≠ .semanticStart)
    (ha : Shape35 P .semanticStart a) (hb : Shape35 0 l a) : False := by
  rcases ha with ⟨la, h0a, h1a, h32a, h33a, pa⟩
  rcases hb with ⟨lb, h0b, h1b, h32b, h33b, pb⟩
  have len := la.symm.trans lb
  cases l <;> simp_all [length35, head35, second35, marker35, rowMarker35, test35] <;> omega

theorem kind_unique (P : Nat) (k l : Kind35) (a : Bytes) (hk : Good k) (hl : Good l)
    (ha : Shape35 P k a) (hb : Shape35 P l a) : k = l := by
  by_cases sk : k = .semanticStart
  · subst sk
    by_contra ne
    exact start_sep P l a hl.1 hl.2 (Ne.symm ne) ha (shape_zero P l a hl.1 hl.2 (Ne.symm ne) hb)
  · by_cases sl : l = .semanticStart
    · subst sl
      exact (start_sep P k a hk.1 hk.2 sk hb (shape_zero P k a hk.1 hk.2 sk ha)).elim
    · by_contra ne
      exact different_kinds35 0 (by norm_num) k l a a (shape_zero P k a hk.1 hk.2 sk ha)
        (shape_zero P l a hl.1 hl.2 sl hb) ne rfl

/-- State-first kinds: the address begins with a whole State (marker at byte 32). -/
def StateFirst (k : Kind35) : Prop :=
  marker35 k = some 0 ∨ marker35 k = some 1 ∨ marker35 k = some 2

theorem pre_len (p : Bytes) (v : Fin 256) (d n : State) :
    (ExtraFrame.precommit p v d n).address.length = 112 + p.length :=
  (extra_lengths35 p v 0 d d n d d d 0).2.1

theorem pre_head (p : Bytes) (v : Fin 256) (d n : State) :
    (ExtraFrame.precommit p v d n).address[0]? = some 85 := by
  simp [ExtraFrame.address, ascii0_35]

/-- A precommit address can have the shape of another replay kind only if that
kind is state-first. -/
theorem pre_sep (P : Nat) (l : Kind35) (A : Bytes) (len : A.length = 112 + P)
    (h0 : A[0]? = some 85) (hl : Good l) (hb : Shape35 P l A) : StateFirst l := by
  rcases hb with ⟨lb, h0b, h1b, h32b, h33b, pb⟩
  have n1 := hl.1
  have n2 := hl.2
  unfold StateFirst
  cases l <;> simp_all [length35, head35, second35, marker35, rowMarker35, test35] <;> omega

theorem binding_shape (P : Nat) (b d n : State) :
    Shape35 P .binding (ExtraFrame.attemptBinding b d n).address := by
  simp [Shape35, length35, head35, second35, marker35, rowMarker35, test35,
    ExtraFrame.address, contextBytes_length, bytes_length, le, descriptor,
    ascii3_35, ascii8_35, List.head?_eq_getElem?] <;> omega

theorem binding_pre_read (b d n : State) :
    stateAt56 (ExtraFrame.attemptBinding b d n).address 51 = b := by
  have e : (ExtraFrame.attemptBinding b d n).address =
      ascii "aspis:state-only:pool-v1:private-attempt-binding:v1" ++ bytes b ++
        (contextBytes d n ++ descriptor) := by
    simp [ExtraFrame.address, List.append_assoc]
  have o : (51 : Nat) = (ascii "aspis:state-only:pool-v1:private-attempt-binding:v1").length := by
    rw [ascii3_35]; rfl
  rw [e, o]
  exact stateAt_embed56 _ _ _

theorem osq_shape (P : Nat) (s : State) : Shape35 P .squeeze (OpeningFrame5.squeeze s).address := by
  have marker := after_state35 s [1]
  simp_all [Shape35, length35, head35, second35, marker35, rowMarker35, test35,
    OpeningFrame5.address, bytes_length]

theorem oadv_shape (P : Nat) (s : State) : Shape35 P .advance (OpeningFrame5.advance s).address := by
  have marker := after_state35 s [2]
  simp_all [Shape35, length35, head35, second35, marker35, rowMarker35, test35,
    OpeningFrame5.address, bytes_length]

/-! ### Window offsets and the answer rule -/

def wnd (P : Nat) : Kind35 → Nat
  | .semanticStart => semanticRootOff56 P
  | .openingStart => openingStateOff56
  | .c1 => c1SaltOff56
  | .c2 => c2SaltOff56
  | .folded => foldedSaltOff56
  | .parent => parentLeftOff56
  | .binding => 51
  | _ => 0

theorem wnd_stateFirst (P : Nat) (k : Kind35) (h : StateFirst k) : wnd P k = 0 := by
  unfold StateFirst at h
  cases k <;> simp_all [marker35, wnd]

/-- Keys and answers: a transcript answer index, or a tree slot. -/
abbrev Key := Nat ⊕ (Block33 × Nat)

/-- Tree base of a slot (three trees: prefix C1 at 0, prefix C2 at 2^19+6,
folded at 10+2^19). -/
def treeBase (b : Block33) (n : Nat) : Nat :=
  match b with
  | .prefixTranscript => if n < 524288 then 0 else 524294
  | .opening => 524298
  | _ => 0

def parentIdx (b : Block33) (n : Nat) : Nat := treeBase b n + 262144 + (n - treeBase b n) / 2

def ansOf : Kind35 → Key → Key
  | .semanticStart, _ => .inl 0
  | .open32, _ => .inl 112
  | .binding, _ => .inr (.sourceBinding, 1)
  | .advance, .inl i => .inl (i+2)
  | .parent, .inr s => .inr (s.1, parentIdx s.1 s.2)
  | .c1, .inr s => .inr (.prefixTranscript, (s.2-1)/2)
  | .c2, .inr s => .inr (.prefixTranscript, 524294+(s.2-1)/2)
  | .folded, .inr s => .inr (.opening, 524298+(s.2-11)/2)
  | _, .inl i => .inl (i+1)
  | _, .inr s => .inr s

def valOf (tc : Reader40) (tree : Block33 → Nat → State) : Key → State
  | .inl i => tc (transcriptCoordinateX i).1 (transcriptCoordinateX i).2
  | .inr s => tree s.1 s.2

/-- An annotated entry: kind, shape, window = key value, answer = rule value. -/
def Ann (P : Nat) (val : Key → State) (ok : Key → Prop) (z : Bytes × State) : Prop :=
  ∃ (k : Kind35) (key : Key), Good k ∧ Shape35 P k z.1 ∧ stateAt56 z.1 (wnd P k) = val key ∧
    z.2 = val (ansOf k key) ∧ ok key

/-- The premise's inconsistency event, with the body of `ManySpend.ProgBad.Incons`
(definitionally equal to it; that module is outside this file's import cone). -/
def Incons (l : List (Bytes × State)) : Prop := ∃ e ∈ l, ∃ f ∈ l, e.1 = f.1 ∧ e.2 ≠ f.2

/-- ABSTRACT CONSISTENCY: an inconsistent list of annotated entries (plus one
precommit entry) has two distinct keys with equal values, or a key whose value is
the first 32 bytes of the precommit address. -/
theorem incons_split (P : Nat) (val : Key → State) (ok : Key → Prop) (A : Bytes) (pa : State)
    (hA0 : A[0]? = some 85) (hAl : A.length = 112 + P) (L : List (Bytes × State))
    (hL : ∀ z ∈ L, z = (A, pa) ∨ Ann P val ok z) (h : Incons L) :
    (∃ key key', ok key ∧ ok key' ∧ key ≠ key' ∧ val key = val key') ∨
      (∃ key, ok key ∧ val key = stateAt56 A 0) := by
  obtain ⟨e, he, f, hf, haddr, hans⟩ := h
  rcases hL e he with ee | ⟨k, key, gk, sk, wk, ak, ok1⟩ <;>
    rcases hL f hf with ff | ⟨k', key', gk', sk', wk', ak', ok2⟩
  · subst ee; subst ff; exact absurd rfl hans
  · subst ee
    have hA : A = f.1 := haddr
    rw [← hA] at sk' wk'
    have sf := pre_sep P k' A hAl hA0 gk' sk'
    right
    refine ⟨key', ok2, ?_⟩
    rw [← wk', wnd_stateFirst P k' sf]
  · subst ff
    have hA : e.1 = A := haddr
    rw [hA] at sk wk
    have sf := pre_sep P k A hAl hA0 gk sk
    right
    refine ⟨key, ok1, ?_⟩
    rw [← wk, wnd_stateFirst P k sf]
  · have hk : k = k' := kind_unique P k k' e.1 gk gk' sk (haddr ▸ sk')
    subst hk
    have hv : val key = val key' := by rw [← wk, ← wk', haddr]
    by_cases hkey : key = key'
    · subst hkey
      exact absurd (ak.trans ak'.symm) hans
    · left
      exact ⟨key, key', ok1, ok2, hkey, hv⟩

/-! ### Index facts -/

theorem tcx_inj (i j : Nat) (hi : i < 115) (hj : j < 115)
    (h : transcriptCoordinateX i = transcriptCoordinateX j) : i = j := by
  simp only [transcriptCoordinateX, posPrefix40, A40_eq, B40_eq] at h
  split_ifs at h <;>
    simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false, eq_self_iff_true, true_and,
      and_true] at h <;> omega

theorem off_closed : ∀ l, l ≤ 18 → PModel.offset 18 l + 2 * 2^(18-l) = 524288 := by
  intro l
  induction l with
  | zero => intro _; simp [PModel.offset]
  | succ l ih =>
    intro hl
    have h := ih (by omega)
    have e1 : PModel.offset 18 (l+1) = PModel.offset 18 l + 2^(18-l) := rfl
    have e2 : 2^(18-l) = 2 * 2^(18-(l+1)) := by
      rw [show 18 - l = (18 - (l+1)) + 1 by omega, pow_succ]; ring
    rw [e1]
    generalize 2^(18-(l+1)) = B at e2 ⊢
    generalize 2^(18-l) = A at h e2 ⊢
    omega

/-- The parent slot of a left child at local index `O + 2*(pos/2)` (level l) is
`2^18 + (O + 2*(pos/2))/2 = offset (l+1) + pos/2`, and the child is below 2^19. -/
theorem parent_step (l pos : Nat) (hl : l < 18) (hp : pos < 2^(18-l)) :
    262144 + (PModel.offset 18 l + 2*(pos/2))/2 = PModel.offset 18 (l+1) + pos/2 ∧
    PModel.offset 18 l + 2*(pos/2) < 524288 := by
  have h := off_closed l (by omega)
  have e : PModel.offset 18 (l+1) = PModel.offset 18 l + 2^(18-l) := rfl
  rw [e]
  generalize 2^(18-l) = W at h hp ⊢
  generalize PModel.offset 18 l = O at h ⊢
  constructor <;> omega

theorem pos_lt (q l : Nat) (hq : q < 2^18) (hl : l ≤ 18) : q / 2^l < 2^(18-l) := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hl]
  exact hq

theorem div_succ (q l : Nat) : q / 2^l / 2 = q / 2^(l+1) := by
  rw [Nat.div_div_eq_div_mul, pow_succ]

theorem parentIdx_c1 (m : Nat) (hm : m < 524288) :
    parentIdx .prefixTranscript (0 + m) = 0 + 262144 + m/2 := by
  simp [parentIdx, treeBase, hm]

theorem parentIdx_c2 (m : Nat) (hm : m < 524288) :
    parentIdx .prefixTranscript (2*2^18+6 + m) = 2*2^18+6 + 262144 + m/2 := by
  have h : ¬ (2*2^18+6 + m < 524288) := by norm_num; omega
  simp only [parentIdx, treeBase, h, if_false]
  norm_num

theorem parentIdx_fold (m : Nat) (hm : m < 524288) :
    parentIdx .opening (10+2*2^18 + m) = 10+2*2^18 + 262144 + m/2 := by
  simp only [parentIdx, treeBase]
  norm_num

/-! ### Decoded query positions are below 2^18 -/

theorem queryWords_lt (s : State) : ∀ w ∈ queryWords5 s, w < 2^18 := by
  intro w hw
  simp only [queryWords5, List.mem_map] at hw
  obtain ⟨i, _, rfl⟩ := hw
  exact Nat.mod_lt _ (by positivity)

theorem scanWords_lt : ∀ (ws qs : List Nat), (∀ w ∈ ws, w < 2^18) → (∀ q ∈ qs, q < 2^18) →
    ∀ q ∈ (scanWords5 ws qs).1, q < 2^18 := by
  intro ws
  induction ws with
  | nil => intro qs _ hq q h; exact hq q h
  | cons w ws ih =>
    intro qs hw hq q h
    have hw' : ∀ x ∈ ws, x < 2^18 := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have hq' : ∀ x ∈ (if w ∈ qs then qs else qs ++ [w]), x < 2^18 := by
      intro x hx
      by_cases h2 : w ∈ qs
      · rw [if_pos h2] at hx; exact hq x hx
      · rw [if_neg h2] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hq x hx
        · rw [List.mem_singleton] at hx; subst hx; exact hw _ List.mem_cons_self
    by_cases h1 : qs.length = 22
    · simp only [scanWords5, h1, ↓reduceIte] at h; exact hq q h
    · simp only [scanWords5, h1, ↓reduceIte] at h; exact ih _ hw' hq' q h

theorem scanPairs_lt : ∀ (ps : List Pair5) (qs : List Nat) (last : State), (∀ q ∈ qs, q < 2^18) →
    ∀ q ∈ (scanPairs5 ps qs last).positions, q < 2^18 := by
  intro ps
  induction ps with
  | nil =>
    intro qs last hq q h
    simp only [scanPairs5] at h
    split_ifs at h <;> simp only [QueryOutcome5.positions] at h <;> exact hq q h
  | cons p ps ih =>
    intro qs last hq q h
    have hv := scanWords_lt (queryWords5 p.squeezed) qs (queryWords_lt _) hq
    simp only [scanPairs5] at h
    split_ifs at h
    · simp only [QueryOutcome5.positions] at h; exact hv q h
    · exact ih _ _ hv q h

theorem positions_lt (tc : Reader40) : ∀ q ∈ (decodePublic40 tc).queries, q < 2^18 := by
  intro q hq
  have h : (decodePublic40 tc).queries = positions40 tc := rfl
  rw [h, positions40_eq] at hq
  unfold queryOut40 at hq
  exact scanPairs_lt _ _ _ (by simp) q hq

theorem getD_lt (tc : Reader40) (i : Nat) : (decodePublic40 tc).queries.getD i 0 < 2^18 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (decodePublic40 tc).queries[i]? with
  | none => simp
  | some x =>
    simp only [Option.getD_some]
    exact positions_lt tc x (List.mem_iff_getElem?.mpr ⟨i, h⟩)

/-! ### Leaf payload widths of the public publication -/

theorem c1_width {F E : Type} [Field F] [Field E] (rep : _root_.Equiv Q4 F)
    (D : Full F E 10 64 22) (i : Fin 22) : (c1fromOrig50 rep D.2.2.2.1 i).length = 480 := by
  simp [c1fromOrig50, List.length_flatMap, rawQ_width35, le]

theorem c2_width {F E : Type} [Field F] [Field E] (rep : _root_.Equiv Q4 F)
    (D : Full F E 10 64 22) (i : Fin 22) : (c2fromOrig50 rep D.2.2.2.1 i).length = 128 := by
  simp [c2fromOrig50, List.length_flatMap, rawQ_width35, le]

end ManySpend.SimCons
end

#print axioms ManySpend.SimCons.start_sep
#print axioms ManySpend.SimCons.kind_unique
#print axioms ManySpend.SimCons.pre_sep
#print axioms ManySpend.SimCons.binding_shape
#print axioms ManySpend.SimCons.binding_pre_read
#print axioms ManySpend.SimCons.osq_shape
#print axioms ManySpend.SimCons.oadv_shape
#print axioms ManySpend.SimCons.incons_split
#print axioms ManySpend.SimCons.tcx_inj
#print axioms ManySpend.SimCons.parent_step
#print axioms ManySpend.SimCons.positions_lt
#print axioms ManySpend.SimCons.getD_lt
#print axioms ManySpend.SimCons.c1_width
#print axioms ManySpend.SimCons.c2_width
