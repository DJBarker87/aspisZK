import ComposeWidths35P
import ComposeSeparation34P
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate56a.lean (sha256 f82ec22f77c4c9ee): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 9, part a (suffix 56): BYTE-LAYOUT SHAPE LEMMAS.

For every address kind that carries a whole State operand, the position of each operand inside the
address bytes, as a function of the bytes.  Two directions are proved for each kind:
  (read)  the constructor's operand is read back from the named byte position of its address;
  (eta)   a byte string of the kind's shape IS the constructor applied to the operands read from
          those positions (so a window can be computed from the address bytes alone, with no frame
          at hand).
Every offset is a NAMED constant.  The parent width is `parentWidth56`; a protocol change that moves a
parent from 65 to 66 bytes (tag, left, 0xFF, right) is absorbed by changing `parentWidth56`,
`parentLeftOff56`, `parentRightOff56` and `nodeAddress`; the statements below mention only those
names.  Nothing here is a probability statement and no oracle is mentioned. -/
noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate56aP
variable (pivot : Fin 10 → Bool)
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot CausalWitness20P LinkModel LinkModelPivot SpecAttemptPivot
open PTOP.LateRows hiding Endpoints Full Late Originals RepeatEquations Tail URecord aProject bProject balance_a balance_b baseOriginalBatch basePreparedParts baseSevenPrepared batch_functional batch_functional_lift batched batchedLift chartP circleL coefficient columnDot columnDotLift columnRecord column_complete complete_record earlyP endpoints equation_pack extraCoefficients extractU extract_full extract_inject fibreL fibre_lift foldResidual foldResidual_apply fullE fullL fullM fullN fullOffset fullRecord fullRhs fullU fullVP full_complete full_end_count full_end_support full_split functional_expansion functionals hom_two inactiveP injectLane injectU lateMap liftVec lineBasis_lift opened_compensation original_batch originals own_u_zero preparedParts queryOriginals queryOriginals_repeated rawVector raw_mle repeatV repeat_record restV restrict_inject row28_lift row28_zero seven_prepared slotsMap sourceColumns source_u source_value specified_slots transport_equation
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open PrivacyGame PrivacyGame.Chain
open ComposeSeparation34P ComposeCollision30P ComposeMemo29P ComposeFactor33P
open ComposeWidths35P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! ### The reader -/

/-- The 32 bytes of `a` starting at `off`, as a State (missing bytes read as 0). -/
def stateAt56 (a : Bytes) (off : Nat) : State := fun i => a.getD (off + i.val) 0

theorem stateAt_embed56 (pre post : Bytes) (s : State) :
    stateAt56 (pre ++ bytes s ++ post) pre.length = s := by
  funext i
  simp only [stateAt56, bytes]
  rw [List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega)]
  have : pre.length + i.val - pre.length = i.val := by omega
  rw [this, List.getElem?_append_left (by simp [List.length_ofFn])]
  rw [List.getElem?_eq_getElem (by simp)]
  simp only [Option.getD_some, List.getElem_ofFn]

theorem bytes_stateAt56 (a : Bytes) (off : Nat) (h : off + 32 ≤ a.length) :
    bytes (stateAt56 a off) = (a.drop off).take 32 := by
  apply List.ext_getElem
  · simp [bytes]
    omega
  · intro n h1 h2
    have hn : n < 32 := by simpa [bytes] using h1
    have hn2 : off + n < a.length := by omega
    simp only [bytes, List.getElem_ofFn, stateAt56, List.getElem_take, List.getElem_drop, Fin.val_mk]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn2]
    rfl

/-- A byte string with `off + 32 <= length` is its prefix, the State read at `off`, and its suffix. -/
theorem split_at56 (a : Bytes) (off : Nat) (h : off + 32 ≤ a.length) :
    a = a.take off ++ bytes (stateAt56 a off) ++ a.drop (off + 32) := by
  rw [bytes_stateAt56 a off h]
  conv_lhs => rw [← List.take_append_drop off a]
  rw [List.append_assoc]
  congr 1
  conv_lhs => rw [← List.take_append_drop 32 (a.drop off)]
  rw [List.drop_drop]

/-- Two byte strings of equal length that agree outside `[off, off+32)` and whose reads at `off` agree
are equal.  (The only use of this lemma is the eta direction below.) -/
theorem stateAt_inj56 (a b : Bytes) (off : Nat) (hl : a.length = b.length) (h : off + 32 ≤ a.length)
    (pre : a.take off = b.take off) (post : a.drop (off + 32) = b.drop (off + 32))
    (mid : stateAt56 a off = stateAt56 b off) : a = b := by
  rw [split_at56 a off h, split_at56 b off (hl ▸ h), pre, post, mid]

/-! ### Leaves (C1: 514 bytes, C2 and folded: 162 bytes) -/

/-- Offset of the payload inside a leaf address: tag 0x10, tree tag. -/
def leafPayloadOff56 : Nat := 2

/-- Offset of the salt slot of a leaf whose payload has `w` bytes. -/
def leafSaltOff56 (w : Nat) : Nat := leafPayloadOff56 + w

def c1Width56 : Nat := 480
def c2Width56 : Nat := 128
def c1SaltOff56 : Nat := leafSaltOff56 c1Width56
def c2SaltOff56 : Nat := leafSaltOff56 c2Width56
def foldedSaltOff56 : Nat := leafSaltOff56 c2Width56

theorem c1SaltOff_val56 : c1SaltOff56 = 482 := rfl
theorem c2SaltOff_val56 : c2SaltOff56 = 130 := rfl
theorem foldedSaltOff_val56 : foldedSaltOff56 = 130 := rfl

theorem leaf_eq56 (tag : Fin 256) (p : Bytes) (salt : State) :
    saltedLeafAddress tag p salt = ([0x10, tag] ++ p) ++ bytes salt ++ [] := by
  simp [saltedLeafAddress, AspisR1.BinMerkle32Leaf.leafInput]

theorem leaf_salt_read56 (tag : Fin 256) (p : Bytes) (salt : State) :
    stateAt56 (saltedLeafAddress tag p salt) (leafSaltOff56 p.length) = salt := by
  have e : leafSaltOff56 p.length = ([0x10, tag] ++ p).length := by
    simp [leafSaltOff56, leafPayloadOff56]
    omega
  rw [leaf_eq56, e]
  exact stateAt_embed56 _ _ _

theorem leaf_payload_read56 (tag : Fin 256) (p : Bytes) (salt : State) :
    ((saltedLeafAddress tag p salt).drop leafPayloadOff56).take p.length = p := by
  rw [leaf_eq56]
  simp [leafPayloadOff56]

theorem c1_salt_read56 (p : Bytes) (salt : State) (hw : p.length = c1Width56) :
    stateAt56 (saltedLeafAddress 0x71 p salt) c1SaltOff56 = salt := by
  have := leaf_salt_read56 0x71 p salt
  rw [hw] at this
  exact this

theorem c2_salt_read56 (p : Bytes) (salt : State) (hw : p.length = c2Width56) :
    stateAt56 (saltedLeafAddress 0xf1 p salt) c2SaltOff56 = salt := by
  have := leaf_salt_read56 0xf1 p salt
  rw [hw] at this
  exact this

theorem folded_salt_read56 (p : Bytes) (salt : State) (hw : p.length = c2Width56) :
    stateAt56 (saltedLeafAddress 0x72 p salt) foldedSaltOff56 = salt := by
  have := leaf_salt_read56 0x72 p salt
  rw [hw] at this
  exact this

/-! ### Parents (tag, left digest, separator, right digest)

`parentWidth56` and the two operand offsets are the ONLY places the parent layout is named.  The owner-approved
change (tag, left, 0xFF, right; 66 bytes) moves `parentWidth56` to 66 and `parentRightOff56` to 34 (and
redefines `nodeAddress`); every statement below is in terms of the names. -/

def parentWidth56 : Nat := 66
def parentLeftOff56 : Nat := 1
def parentRightOff56 : Nat := 34

theorem parent_length56 (l r : State) : (nodeAddress l r).length = parentWidth56 := by
  simp [nodeAddress, parentWidth56, bytes_length]

theorem parent_left_read56 (l r : State) : stateAt56 (nodeAddress l r) parentLeftOff56 = l := by
  have e : nodeAddress l r = ([0x12] ++ bytes l ++ [0xFF]) ++ bytes r ++ [] := by simp [nodeAddress]
  have o : parentLeftOff56 = ([0x12] ++ bytes l).length - 32 := by
    simp [parentLeftOff56, bytes_length]
  have o2 : parentLeftOff56 = ([0x12] : Bytes).length := rfl
  rw [e, o2]
  have := stateAt_embed56 [0x12] ([0xFF] ++ bytes r ++ []) l
  simpa [List.append_assoc] using this

theorem parent_right_read56 (l r : State) : stateAt56 (nodeAddress l r) parentRightOff56 = r := by
  have e : nodeAddress l r = ([0x12] ++ bytes l ++ [0xFF]) ++ bytes r ++ [] := by simp [nodeAddress]
  have o2 : parentRightOff56 = ([0x12] ++ bytes l ++ [0xFF]).length := by
    simp [parentRightOff56, bytes_length]
  rw [e, o2]
  exact stateAt_embed56 _ _ _

/-- The pinned separator byte is at address offset 33. -/
theorem parent_separator56 (l r : State) : (nodeAddress l r)[33]? = some 0xFF := by
  simp [nodeAddress, List.getElem?_append, bytes_length]

/-- Counterexample to retaining right offset 33: even zero children read 0xFF there. -/
theorem parent_old_right_offset_false56 :
    stateAt56 (nodeAddress (fun _ => 0) (fun _ => 0)) 33 (0 : Fin 32) ≠ 0 := by
  decide

theorem parent_operands56 (l r l' r' : State) :
    nodeAddress l r = nodeAddress l' r' ↔
      stateAt56 (nodeAddress l r) parentLeftOff56 = stateAt56 (nodeAddress l' r') parentLeftOff56 ∧
      stateAt56 (nodeAddress l r) parentRightOff56 = stateAt56 (nodeAddress l' r') parentRightOff56 := by
  rw [parent_left_read56, parent_left_read56, parent_right_read56, parent_right_read56]
  exact parent_operands34 l r l' r'

/-! ### The salt-derivation read (138 bytes): binding digest, nonce, tag, index, seed -/

def saltPrefixLen56 : Nat := 37
def saltBindingOff56 : Nat := saltPrefixLen56
def saltNonceOff56 : Nat := saltBindingOff56 + 32
def saltTagOff56 : Nat := saltNonceOff56 + 32
def saltIndexOff56 : Nat := saltTagOff56 + 1
def saltSeedOff56 : Nat := saltIndexOff56 + 4

theorem saltSeedOff_val56 : saltSeedOff56 = 106 := rfl

theorem ascii_salt_len56 : (ascii "aspis:state-only:private-leaf-salt:v1").length = saltPrefixLen56 := by
  rw [ascii7_35]; rfl

theorem salt_addr_eq56 (a n : State) (t : Fin 256) (i : Nat) (s : State) :
    (ExtraFrame.salt a n t i s).address =
      (ascii "aspis:state-only:private-leaf-salt:v1") ++ bytes a ++ (bytes n ++ [t] ++ le i 4 ++ bytes s) := by
  simp [ExtraFrame.address, List.append_assoc]

theorem salt_binding_read56 (a n : State) (t : Fin 256) (i : Nat) (s : State) :
    stateAt56 (ExtraFrame.salt a n t i s).address saltBindingOff56 = a := by
  have o : saltBindingOff56 = (ascii "aspis:state-only:private-leaf-salt:v1").length := by
    simp [saltBindingOff56, ascii_salt_len56]
  rw [salt_addr_eq56, o]
  exact stateAt_embed56 _ _ _

theorem salt_nonce_read56 (a n : State) (t : Fin 256) (i : Nat) (s : State) :
    stateAt56 (ExtraFrame.salt a n t i s).address saltNonceOff56 = n := by
  have e : (ExtraFrame.salt a n t i s).address =
      ((ascii "aspis:state-only:private-leaf-salt:v1") ++ bytes a) ++ bytes n ++ ([t] ++ le i 4 ++ bytes s) := by
    simp [ExtraFrame.address, List.append_assoc]
  have o : saltNonceOff56 = ((ascii "aspis:state-only:private-leaf-salt:v1") ++ bytes a).length := by
    simp [saltNonceOff56, saltBindingOff56, ascii_salt_len56, bytes_length]
  rw [e, o]
  exact stateAt_embed56 _ _ _

theorem salt_seed_read56 (a n : State) (t : Fin 256) (i : Nat) (s : State) :
    stateAt56 (ExtraFrame.salt a n t i s).address saltSeedOff56 = s := by
  have e : (ExtraFrame.salt a n t i s).address =
      ((ascii "aspis:state-only:private-leaf-salt:v1") ++ bytes a ++ bytes n ++ [t] ++ le i 4) ++ bytes s ++ [] := by
    simp [ExtraFrame.address, List.append_assoc]
  have o : saltSeedOff56 = ((ascii "aspis:state-only:private-leaf-salt:v1") ++ bytes a ++ bytes n ++ [t] ++ le i 4).length := by
    simp [saltSeedOff56, saltIndexOff56, saltTagOff56, saltNonceOff56, saltBindingOff56,
      ascii_salt_len56, bytes_length, le]
  rw [e, o]
  exact stateAt_embed56 _ _ _

/-! ### Rails: the running state is the first 32 bytes; payload positions -/

def semanticPayloadOff56 : Nat := 39
def openingPayloadOff56 : Nat := 38

theorem state_first56 (s : State) (post : Bytes) : stateAt56 (bytes s ++ post) 0 = s := by
  have := stateAt_embed56 [] post s
  simpa using this

theorem semantic_state_read56 (s : State) (row : Nat) (tag : Fin 256) (p : Bytes) :
    stateAt56 (semanticAbsorbAddress s row tag p) 0 = s := by
  unfold semanticAbsorbAddress AspisR1.RawTranscriptFrameBytes.absorb
  rw [List.append_assoc]
  exact state_first56 _ _

theorem semantic_payload_read56 (s : State) (row : Nat) (tag : Fin 256) (p : Bytes) :
    (semanticAbsorbAddress s row tag p).drop semanticPayloadOff56 = p := by
  have e : semanticAbsorbAddress s row tag p =
      (bytes s ++ [0, AspisR1.RawTranscriptFrameBytes.label row] ++ [tag] ++
        AspisR1.RawTranscriptFrameBytes.lengthBytes p.length) ++ p := by
    simp [semanticAbsorbAddress, AspisR1.RawTranscriptFrameBytes.absorb]
  rw [e]
  apply List.drop_left'
  simp [semanticPayloadOff56, bytes_length, AspisR1.RawTranscriptFrameBytes.lengthBytes]

theorem opening_state_read56 (s : State) (row : Nat) (p : Bytes) :
    stateAt56 (openingAbsorbAddress s row p) 0 = s := by
  unfold openingAbsorbAddress AspisR1.RawTranscriptFrameBytes.absorb
  rw [List.append_assoc]
  exact state_first56 _ _

theorem opening_payload_read56 (s : State) (row : Nat) (p : Bytes) :
    (openingAbsorbAddress s row p).drop openingPayloadOff56 = p := by
  have e : openingAbsorbAddress s row p =
      (bytes s ++ [0, AspisR1.RawTranscriptFrameBytes.label row] ++
        AspisR1.RawTranscriptFrameBytes.lengthBytes p.length) ++ p := by
    simp [openingAbsorbAddress, AspisR1.RawTranscriptFrameBytes.absorb]
  rw [e]
  apply List.drop_left'
  simp [openingPayloadOff56, bytes_length, AspisR1.RawTranscriptFrameBytes.lengthBytes]

theorem source_opening_state_read56 (s : State) (row : Nat) (p : Bytes) :
    stateAt56 (OpeningFrame5.absorb s row p).address 0 = s := by
  have e : (OpeningFrame5.absorb s row p).address =
      bytes s ++ ([0, (⟨(0xa0 + row) % 256, by omega⟩ : Fin 256)] ++ le p.length 4 ++ p) := by
    simp [OpeningFrame5.address]
  rw [e]
  exact state_first56 _ _

theorem source_opening_payload_read56 (s : State) (row : Nat) (p : Bytes) :
    (OpeningFrame5.absorb s row p).address.drop openingPayloadOff56 = p := by
  have e : (OpeningFrame5.absorb s row p).address =
      (bytes s ++ [0, (⟨(0xa0 + row) % 256, by omega⟩ : Fin 256)] ++ le p.length 4) ++ p := by
    simp [OpeningFrame5.address]
  rw [e]
  apply List.drop_left'
  simp [openingPayloadOff56, bytes_length, le]

theorem squeeze_state_read56 (s : State) : stateAt56 (challengeInput s) 0 = s := by
  unfold challengeInput; exact state_first56 _ _

theorem advance_state_read56 (s : State) : stateAt56 (advanceInput s) 0 = s := by
  unfold advanceInput; exact state_first56 _ _

theorem source_squeeze_state_read56 (s : State) : stateAt56 (OpeningFrame5.squeeze s).address 0 = s := by
  exact state_first56 s [1]

theorem source_advance_state_read56 (s : State) : stateAt56 (OpeningFrame5.advance s).address 0 = s := by
  exact state_first56 s [2]

/-! ### Start kinds: the operand is the LAST 32 bytes -/

/-- The semantic start: 38 domain bytes, a zero byte, LE32 public length, the public bytes, the root. -/
def semanticRootOff56 (P : Nat) : Nat := 43 + P

theorem semantic_root_read56 (x : AspisRR.Public) (root : State) :
    stateAt56 (semanticStartAddress x root) (semanticRootOff56 x.pubBytes.length) = root := by
  have e : semanticStartAddress x root =
      (AspisR1.RawTranscriptFrameBytes.semanticDomain ++ [0] ++
        AspisR1.RawTranscriptFrameBytes.lengthBytes x.pubBytes.length ++ x.pubBytes) ++ bytes root ++ [] := by
    simp [semanticStartAddress, AspisR1.RawTranscriptFrameBytes.publicInit]
  have o : semanticRootOff56 x.pubBytes.length =
      (AspisR1.RawTranscriptFrameBytes.semanticDomain ++ [0] ++
        AspisR1.RawTranscriptFrameBytes.lengthBytes x.pubBytes.length ++ x.pubBytes).length := by
    simp [semanticRootOff56, AspisR1.RawTranscriptFrameBytes.semanticDomain,
      AspisR1.RawTranscriptFrameBytes.lengthBytes]
    omega
  rw [e, o]
  exact stateAt_embed56 _ _ _

/-- The opening start: 29 domain bytes, the variant byte, the received semantic state. -/
def openingStateOff56 : Nat := 30

theorem opening_start_read56 (v : Fin 256) (s : State) :
    stateAt56 (OpeningFrame5.start v s).address openingStateOff56 = s := by
  have e : (OpeningFrame5.start v s).address =
      (ascii "UNPROVED:R1:PRIVATE-SALTED:P3" ++ [v]) ++ bytes s ++ [] := by
    simp [OpeningFrame5.address]
  have o : openingStateOff56 = (ascii "UNPROVED:R1:PRIVATE-SALTED:P3" ++ [v]).length := by
    rw [List.length_append, ascii9_35]; rfl
  rw [e, o]
  exact stateAt_embed56 _ _ _

/-! ### The prelude kinds -/

def contextOff56 : Nat := 1
def precommitNonceOff56 (P : Nat) : Nat := 30 + P + 1 + contextOff56 + 32
def maskRootOff56 : Nat := 37 + 32 + 81
def sourceRootOff56 : Nat := 39 + 32 + 81
def bindingNonceOff56 : Nat := 51 + 32 + contextOff56 + 32
def dSeedSourceOff56 : Nat := 46 + 32
def maskExpandSeedOff56 : Nat := 39
def dExpandSeedOff56 : Nat := 43

theorem precommit_nonce_read56 (p : Bytes) (v : Fin 256) (d n : State) :
    stateAt56 (ExtraFrame.precommit p v d n).address (precommitNonceOff56 p.length) = n := by
  have e : (ExtraFrame.precommit p v d n).address =
      (ascii "UNPROVED:R1:P3:PRIVATE-ATTEMPT" ++ p ++ [v] ++ [1] ++ bytes d) ++ bytes n ++
        [0xd1, 0x85, 0x42, 0x4f, 0xd5, 0xf3, 0xda, 0xf9, 0xdb, 0xa4, 0x44, 0xff, 0xed, 0xcd, 0x8b, 0x69] := by
    simp [ExtraFrame.address, contextBytes, List.append_assoc]
  have o : precommitNonceOff56 p.length =
      (ascii "UNPROVED:R1:P3:PRIVATE-ATTEMPT" ++ p ++ [v] ++ [1] ++ bytes d).length := by
    simp [precommitNonceOff56, contextOff56, ascii0_35, bytes_length]
    omega
  rw [e, o]
  exact stateAt_embed56 _ _ _

theorem mask_root_read56 (b d n r : State) :
    stateAt56 (ExtraFrame.maskSeed b d n r).address maskRootOff56 = r := by
  have e : (ExtraFrame.maskSeed b d n r).address =
      (ascii "aspis:state-only:private-mask-seed:v1" ++ bytes b ++ contextBytes d n) ++ bytes r ++ [] := by
    simp [ExtraFrame.address]
  have o : maskRootOff56 =
      (ascii "aspis:state-only:private-mask-seed:v1" ++ bytes b ++ contextBytes d n).length := by
    simp [maskRootOff56, ascii1_35, bytes_length, contextBytes_length]
  rw [e, o]
  exact stateAt_embed56 _ _ _

theorem source_root_read56 (b d n r : State) :
    stateAt56 (ExtraFrame.sourceSeed b d n r).address sourceRootOff56 = r := by
  have e : (ExtraFrame.sourceSeed b d n r).address =
      (ascii "aspis:state-only:pool-v1:source-seed:v1" ++ bytes b ++ contextBytes d n) ++ bytes r ++ [] := by
    simp [ExtraFrame.address]
  have o : sourceRootOff56 =
      (ascii "aspis:state-only:pool-v1:source-seed:v1" ++ bytes b ++ contextBytes d n).length := by
    simp [sourceRootOff56, ascii2_35, bytes_length, contextBytes_length]
  rw [e, o]
  exact stateAt_embed56 _ _ _

theorem binding_nonce_read56 (b d n : State) :
    stateAt56 (ExtraFrame.attemptBinding b d n).address bindingNonceOff56 = n := by
  have e : (ExtraFrame.attemptBinding b d n).address =
      (ascii "aspis:state-only:pool-v1:private-attempt-binding:v1" ++ bytes b ++ [1] ++ bytes d) ++ bytes n ++
        ([0xd1, 0x85, 0x42, 0x4f, 0xd5, 0xf3, 0xda, 0xf9, 0xdb, 0xa4, 0x44, 0xff, 0xed, 0xcd, 0x8b, 0x69] ++
          descriptor) := by
    simp [ExtraFrame.address, contextBytes, List.append_assoc]
  have o : bindingNonceOff56 =
      (ascii "aspis:state-only:pool-v1:private-attempt-binding:v1" ++ bytes b ++ [1] ++ bytes d).length := by
    simp [bindingNonceOff56, contextOff56, ascii3_35, bytes_length]
  rw [e, o]
  exact stateAt_embed56 _ _ _

theorem dseed_source_read56 (a s : State) :
    stateAt56 (ExtraFrame.dSeed a s).address dSeedSourceOff56 = s := by
  have e : (ExtraFrame.dSeed a s).address =
      (ascii "aspis:state-only:pool-v1:zero-factor-d-seed:v1" ++ bytes a) ++ bytes s ++ [] := by
    simp [ExtraFrame.address]
  have o : dSeedSourceOff56 =
      (ascii "aspis:state-only:pool-v1:zero-factor-d-seed:v1" ++ bytes a).length := by
    simp [dSeedSourceOff56, ascii4_35, bytes_length]
  rw [e, o]
  exact stateAt_embed56 _ _ _

theorem mask_expand_seed_read56 (s : State) (c : Nat) :
    stateAt56 (ExtraFrame.expand false s c).address maskExpandSeedOff56 = s := by
  have e : (ExtraFrame.expand false s c).address =
      (ascii "aspis:state-only:private-mask-expand:v1") ++ bytes s ++ le c 8 := by
    simp [ExtraFrame.address]
  have o : maskExpandSeedOff56 = (ascii "aspis:state-only:private-mask-expand:v1").length := by
    simp [maskExpandSeedOff56, ascii5_35]
  rw [e, o]
  exact stateAt_embed56 _ _ _

theorem source_expand_seed_read56 (s : State) (c : Nat) :
    stateAt56 (ExtraFrame.expand true s c).address dExpandSeedOff56 = s := by
  have e : (ExtraFrame.expand true s c).address =
      (ascii "aspis:state-only:profile21:source-expand:v1") ++ bytes s ++ le c 8 := by
    simp [ExtraFrame.address]
  have o : dExpandSeedOff56 = (ascii "aspis:state-only:profile21:source-expand:v1").length := by
    simp [dExpandSeedOff56, ascii6_35]
  rw [e, o]
  exact stateAt_embed56 _ _ _

/-! ### The window of an address: one designated 32-byte operand per kind -/

/-- Offset of the designated operand of an address of kind `k` (public length `P`): the one State operand
that must be guessed to hit the address.  `none`: the statement (public). -/
def winOff56 (P : Nat) : Kind35 → Option Nat
  | .statement => none
  | .precommit => some (precommitNonceOff56 P)
  | .maskSeed => some maskRootOff56
  | .sourceSeed => some sourceRootOff56
  | .binding => some bindingNonceOff56
  | .dSeed => some dSeedSourceOff56
  | .maskStream => some maskExpandSeedOff56
  | .dStream => some dExpandSeedOff56
  | .salt => some saltSeedOff56
  | .c1 => some c1SaltOff56
  | .c2 => some c2SaltOff56
  | .folded => some foldedSaltOff56
  | .parent => some parentLeftOff56
  | .semanticStart => some (semanticRootOff56 P)
  | .openingStart => some openingStateOff56
  | .semEmpty | .semRoot | .sem14 | .semRound | .semClaims | .semEndpoint
  | .open27 | .open28 | .open29 | .open30 | .open31 | .open32
  | .squeeze | .advance | .finalAbsorb => some 0

def windows56 (P : Nat) (a : Bytes) : List State :=
  match winOff56 P (kindOf35 P a) with
  | some o => [stateAt56 a o]
  | none => []

theorem windows_length56 (P : Nat) (a : Bytes) : (windows56 P a).length ≤ 1 := by
  unfold windows56
  cases winOff56 P (kindOf35 P a) <;> simp

/-- A window is read off the address by the kind. -/
theorem windows_of_kind56 (P : Nat) (a : Bytes) (k : Kind35) (pw : P % 4 = 0) (sh : Shape35 P k a) :
    windows56 P a = (winOff56 P k).toList.map (stateAt56 a) := by
  unfold windows56
  rw [kindOf_eq35 P a k pw sh]
  cases winOff56 P k <;> simp

end PTOP.AspisPrivacyCertificate56aP

#print axioms PTOP.AspisPrivacyCertificate56aP.stateAt_embed56
#print axioms PTOP.AspisPrivacyCertificate56aP.leaf_salt_read56
#print axioms PTOP.AspisPrivacyCertificate56aP.parent_left_read56
#print axioms PTOP.AspisPrivacyCertificate56aP.parent_right_read56
#print axioms PTOP.AspisPrivacyCertificate56aP.salt_seed_read56
#print axioms PTOP.AspisPrivacyCertificate56aP.semantic_payload_read56
#print axioms PTOP.AspisPrivacyCertificate56aP.semantic_root_read56
#print axioms PTOP.AspisPrivacyCertificate56aP.opening_start_read56
#print axioms PTOP.AspisPrivacyCertificate56aP.precommit_nonce_read56
#print axioms PTOP.AspisPrivacyCertificate56aP.windows_of_kind56

#print axioms PTOP.AspisPrivacyCertificate56aP.parent_separator56
#print axioms PTOP.AspisPrivacyCertificate56aP.parent_old_right_offset_false56
