import AspisRR77ChainBinding

/-! Round 220, item 1 (byte level): the link from `binaryCollision` to `Coll`, and the byte
grammar of the producing inputs across phases.

`producing_cross` classifies when two producing inputs of DIFFERENT phases can be the same byte
string.  Only three shapes occur: both are advance frames with the same state; or one is the
reseed frame (phase 55) and the other an absorb or row-zero frame, in which case the leading
32 bytes of the reseed frame are the state of the other phase.  No collision hypothesis is used:
this is the grammar fact on which a cross-phase statement rests, and the third shape is not
excluded by the grammar. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round220
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 AspisRR.Round77

/-- `binaryCollision` is `Coll` at the selected parameters' initial state. -/
theorem binaryCollision_coll (Q : Nat) (run : RawCutProverCompiler.RunView)
    (h : RecordedBinaryExperimentBin.binaryCollision Q run) :
    BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv Q run := h

theorem coll_binaryCollision (Q : Nat) (run : RawCutProverCompiler.RunView)
    (h : BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv Q run) :
    RecordedBinaryExperimentBin.binaryCollision Q run := h

/-- Phases whose producing input is an advance frame. -/
def IsAdv (n : Nat) : Prop :=
  n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 55 ∧ ¬ (n ≤ 54 ∧ n % 2 = 1) ∧ ¬ (56 ≤ n ∧ n ≤ 64 ∧ n % 2 = 0) ∧
    ¬ (73 ≤ n ∧ n % 2 = 1)

theorem producing_adv (x : Public) (c1 : State) (p : Nat → Bytes) (n : Nat) (s : State)
    (h : IsAdv n) : producingInput x c1 p n s = Fixed.advanceInput s := by
  obtain ⟨h0, h1, h55, h2, h3, h4⟩ := h
  unfold producingInput
  rw [if_neg h0, if_neg h1, if_neg h55]
  by_cases hle : n ≤ 54
  · rw [if_pos hle, if_neg (fun hh => h2 ⟨hle, hh⟩)]
  · rw [if_neg hle]
    by_cases h64 : n ≤ 64
    · rw [if_pos h64, if_neg (fun hh => h3 ⟨by omega, h64, hh⟩)]
    · rw [if_neg h64, if_neg h4]

theorem advance_length (s : State) : (Fixed.advanceInput s).length = 33 := by
  simp [Fixed.advanceInput, bytes_length]

/-- Phases whose producing input is an absorb frame, and the row they absorb. -/
def IsAbs (n : Nat) : Prop :=
  n ≠ 1 ∧ ((n ≤ 54 ∧ n % 2 = 1) ∨ (56 ≤ n ∧ n ≤ 64 ∧ n % 2 = 0) ∨ (73 ≤ n ∧ n % 2 = 1))

def rowOf (n : Nat) : Nat :=
  if n ≤ 54 then (n-1)/2 else if n ≤ 64 then (n-56)/2+27 else (n-73)/2+32

theorem producing_abs (x : Public) (c1 : State) (p : Nat → Bytes) (n : Nat) (s : State)
    (h : IsAbs n) (h0 : n ≠ 0) :
    producingInput x c1 p n s = RawTranscriptFrameBytes.absorb s (rowOf n) (p (rowOf n)) := by
  obtain ⟨h1, h⟩ := h
  have h55 : n ≠ 55 := by omega
  unfold producingInput rowOf
  rw [if_neg h0, if_neg h1, if_neg h55]
  by_cases hle : n ≤ 54
  · rw [if_pos hle, if_pos (by omega), if_pos hle]
  · rw [if_neg hle]
    by_cases h64 : n ≤ 64
    · rw [if_pos h64, if_pos (by omega), if_neg hle, if_pos h64]
    · rw [if_neg h64, if_pos (by omega), if_neg hle, if_neg h64]

theorem producing_one (x : Public) (c1 : State) (p : Nat → Bytes) (s : State) :
    producingInput x c1 p 1 s = RawTranscriptFrameBytes.rowZero s := by
  simp [producingInput]

theorem producing_reseed (x : Public) (c1 : State) (p : Nat → Bytes) (s : State) :
    producingInput x c1 p 55 s = RawTranscriptFrameBytes.reseed x.tag s := by
  simp [producingInput]

theorem phase_kind (n : Nat) (h1 : 1 ≤ n) : n = 1 ∨ n = 55 ∨ IsAbs n ∨ IsAdv n := by
  unfold IsAbs IsAdv
  omega

theorem take32 (s : State) (tail : Bytes) : (bytes s ++ tail).take 32 = bytes s :=
  List.take_left' (bytes_length s)

theorem absorb_take32 (s : State) (r : Nat) (pay : Bytes) :
    (RawTranscriptFrameBytes.absorb s r pay).take 32 = bytes s := by
  simp only [RawTranscriptFrameBytes.absorb, List.append_assoc]
  exact take32 s _

theorem rowZero_take32 (s : State) :
    (RawTranscriptFrameBytes.rowZero s).take 32 = bytes s := by
  simp only [RawTranscriptFrameBytes.rowZero, List.append_assoc]
  exact take32 s _

theorem absorb_label (s : State) (r : Nat) (pay : Bytes) :
    (RawTranscriptFrameBytes.absorb s r pay)[33]? = some (RawTranscriptFrameBytes.label r) := by
  simp [RawTranscriptFrameBytes.absorb, List.append_assoc, List.getElem?_append_right,
    bytes_length]

theorem rowZero_label (s : State) :
    (RawTranscriptFrameBytes.rowZero s)[33]? = some (RawTranscriptFrameBytes.label 0) := by
  simp [RawTranscriptFrameBytes.rowZero, List.append_assoc, List.getElem?_append_right,
    bytes_length]
  rfl

theorem absorb_length (s : State) (r : Nat) (pay : Bytes) :
    (RawTranscriptFrameBytes.absorb s r pay).length = 34 + pay.length := by
  simp [RawTranscriptFrameBytes.absorb, bytes_length]; omega

theorem rowZero_length (s : State) : (RawTranscriptFrameBytes.rowZero s).length = 39 := by
  simp [RawTranscriptFrameBytes.rowZero, bytes_length]

theorem reseed_length (tag : AspisV8R19.DuplexFrames.Byte) (s : State) :
    (RawTranscriptFrameBytes.reseed tag s).length = 62 := by
  simp [RawTranscriptFrameBytes.reseed, RawTranscriptFrameBytes.openingDomain, bytes_length]

theorem label_inj (r r' : Nat) (h : r < 96) (h' : r' < 96)
    (e : RawTranscriptFrameBytes.label r = RawTranscriptFrameBytes.label r') : r = r' := by
  simp only [RawTranscriptFrameBytes.label, Fin.mk.injEq] at e
  omega

theorem rowOf_pos (n : Nat) (h : IsAbs n) : 1 ≤ rowOf n := by
  obtain ⟨h1, h⟩ := h
  unfold rowOf
  split_ifs <;> omega

theorem rowOf_lt (n : Nat) (h : n ≤ 88) : rowOf n < 96 := by
  unfold rowOf
  split_ifs <;> omega

theorem rowOf_inj (n m : Nat) (hn : IsAbs n) (hm : IsAbs m) (e : rowOf n = rowOf m) : n = m := by
  obtain ⟨h1, hn⟩ := hn
  obtain ⟨h2, hm⟩ := hm
  unfold rowOf at e
  split_ifs at e <;> omega

theorem advance_state (s t : State) (eq : Fixed.advanceInput s = Fixed.advanceInput t) : s = t := by
  have h (u : State) : BinRawByteCollisionTargets.fixed 0 (Fixed.advanceInput u) = some u := by
    simpa [Fixed.advanceInput] using BinRawByteCollisionTargets.fixed_frame 0 [] u [2] rfl
  have := (h s).symm.trans ((congrArg (BinRawByteCollisionTargets.fixed 0) eq).trans (h t))
  exact Option.some.inj this

/-- Equal producing inputs at different phases. Apart from the equal-phase case only two shapes
remain: two advance frames with the same state, and the reseed frame (phase 55) against an
absorb frame, where the reseed frame's leading 32 bytes are the absorb frame's state `bytes`. -/
theorem producing_cross (x y : Public) (c1 c2 s t : State) (p q : Nat → Bytes) (n m : Nat)
    (hn : 1 ≤ n) (hn' : n ≤ 88) (hm : 1 ≤ m) (hm' : m ≤ 88)
    (eq : producingInput x c1 p n s = producingInput y c2 q m t) :
    n = m ∨ (IsAdv n ∧ IsAdv m ∧ s = t) ∨
      (n = 55 ∧ IsAbs m ∧ (producingInput x c1 p 55 s).take 32 = bytes t) ∨
      (m = 55 ∧ IsAbs n ∧ (producingInput y c2 q 55 t).take 32 = bytes s) := by
  have len := congrArg List.length eq
  rcases phase_kind n hn with rfl | rfl | hA | hD <;> rcases phase_kind m hm with rfl | rfl | hA' | hD'
  · exact Or.inl rfl
  · rw [producing_one, producing_reseed, rowZero_length, reseed_length] at len; omega
  · exfalso
    rw [producing_one, producing_abs y c2 q m t hA' (by omega)] at eq
    have e := congrArg (fun a : Bytes => a[33]?) eq
    simp only [rowZero_label, absorb_label, Option.some.injEq] at e
    have := label_inj 0 (rowOf m) (by omega) (rowOf_lt m hm') e
    have := rowOf_pos m hA'
    omega
  · rw [producing_one, producing_adv y c2 q m t hD', rowZero_length, advance_length] at len; omega
  · rw [producing_one, producing_reseed, rowZero_length, reseed_length] at len; omega
  · exact Or.inl rfl
  · right; right; left
    refine ⟨rfl, hA', ?_⟩
    rw [producing_reseed, producing_abs y c2 q m t hA' (by omega)] at eq
    rw [producing_reseed, eq, absorb_take32]
  · rw [producing_reseed, producing_adv y c2 q m t hD', reseed_length, advance_length] at len; omega
  · exfalso
    rw [producing_one, producing_abs x c1 p n s hA (by omega)] at eq
    have e := congrArg (fun a : Bytes => a[33]?) eq
    simp only [rowZero_label, absorb_label, Option.some.injEq] at e
    have := label_inj 0 (rowOf n) (by omega) (rowOf_lt n hn') e.symm
    have := rowOf_pos n hA
    omega
  · right; right; right
    refine ⟨rfl, hA, ?_⟩
    rw [producing_reseed, producing_abs x c1 p n s hA (by omega)] at eq
    rw [producing_reseed, ← eq, absorb_take32]
  · left
    rw [producing_abs x c1 p n s hA (by omega), producing_abs y c2 q m t hA' (by omega)] at eq
    have e := congrArg (fun a : Bytes => a[33]?) eq
    simp only [absorb_label, Option.some.injEq] at e
    exact rowOf_inj n m hA hA' (label_inj _ _ (rowOf_lt n hn') (rowOf_lt m hm') e)
  · rw [producing_abs x c1 p n s hA (by omega), producing_adv y c2 q m t hD', absorb_length,
      advance_length] at len
    omega
  · rw [producing_adv x c1 p n s hD, producing_one, rowZero_length, advance_length] at len; omega
  · rw [producing_adv x c1 p n s hD, producing_reseed, reseed_length, advance_length] at len; omega
  · rw [producing_adv x c1 p n s hD, producing_abs y c2 q m t hA' (by omega), absorb_length,
      advance_length] at len
    omega
  · right; left
    rw [producing_adv x c1 p n s hD, producing_adv y c2 q m t hD'] at eq
    exact ⟨hD, hD', advance_state s t eq⟩

/-- The first 27 bytes shared by both domain separators. -/
def domainPrefix : Bytes := RawTranscriptFrameBytes.semanticDomain.take 27

/-- A state whose leading bytes are the shared domain prefix. -/
def DomainState (u : State) : Prop := (bytes u).take 27 = domainPrefix

/-- Some oracle answer in the log is a domain-prefixed state.  This event concerns answers only. -/
def DomainPrefixAnswer (log : List (Bytes × State)) : Prop :=
  ∃ (i : Nat) (a : Bytes) (u : State), log[i]? = some (a, u) ∧ DomainState u

theorem reseed_domain (tag : AspisV8R19.DuplexFrames.Byte) (s u : State)
    (h : (RawTranscriptFrameBytes.reseed tag s).take 32 = bytes u) : DomainState u := by
  unfold DomainState domainPrefix
  rw [← h, List.take_take]
  have : (RawTranscriptFrameBytes.reseed tag s).take 27 =
      RawTranscriptFrameBytes.semanticDomain.take 27 := by
    simp only [RawTranscriptFrameBytes.reseed, RawTranscriptFrameBytes.openingDomain,
      RawTranscriptFrameBytes.semanticDomain, List.append_assoc]
    rfl
  simpa using this

theorem start_length (x : Public) (c : State) :
    75 ≤ (Fixed.semanticStartAddress x c).length := by
  have domain : RawTranscriptFrameBytes.semanticDomain.length = 38 := rfl
  have lb (n : Nat) : (RawTranscriptFrameBytes.lengthBytes n).length = 4 := by
    simp [RawTranscriptFrameBytes.lengthBytes]
  simp only [Fixed.semanticStartAddress, RawTranscriptFrameBytes.publicInit, List.length_append,
    List.length_singleton, bytes_length, domain, lb]
  omega

theorem start_take27 (x : Public) (c : State) :
    (Fixed.semanticStartAddress x c).take 27 = domainPrefix := by
  unfold domainPrefix
  simp only [Fixed.semanticStartAddress, RawTranscriptFrameBytes.publicInit, List.append_assoc]
  exact List.take_append_of_le_length (by
    have domain : RawTranscriptFrameBytes.semanticDomain.length = 38 := rfl
    omega)

/-- The initial frame against a producing input of phase `m ≥ 1`: only an absorb frame whose
state is domain-prefixed can coincide with it. -/
theorem start_cross (x y : Public) (c1 c2 u : State) (q : Nat → Bytes) (m : Nat)
    (hm : 1 ≤ m) (hm' : m ≤ 88)
    (eq : Fixed.semanticStartAddress x c1 = producingInput y c2 q m u) : DomainState u := by
  have len := congrArg List.length eq
  have lb := start_length x c1
  rcases phase_kind m hm with rfl | rfl | hA | hD
  · rw [producing_one, rowZero_length] at len; omega
  · rw [producing_reseed, reseed_length] at len; omega
  · rw [producing_abs y c2 q m u hA (by omega)] at eq
    have e : (Fixed.semanticStartAddress x c1).take 32 = bytes u := by
      rw [eq, absorb_take32]
    unfold DomainState
    rw [← e, List.take_take]
    simpa using start_take27 x c1
  · rw [producing_adv y c2 q m u hD, advance_length] at len; omega

#print axioms binaryCollision_coll
#print axioms coll_binaryCollision
#print axioms producing_adv
#print axioms advance_length
#print axioms producing_abs
#print axioms producing_cross
#print axioms reseed_domain
#print axioms start_cross
end AspisRR.Round220
end
