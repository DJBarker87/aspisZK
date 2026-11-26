import ComposeSeparation34P
/- Pass 36 pivot port of lean/ComposeWidths35.lean (sha256 73b33d22125ce7a2): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Actual byte widths, at the guarded public input. All lengths below refer
 to concatenated oracle inputs. No domain-leading argument across a state-first
 grammar is used. Final rows33--39 belong to the subsequent packing program;
 their byte grammar is included explicitly, rather than asserted reached by
 honestCallGuarded21, whose native oracle code ends at row32. -/
noncomputable section
open Classical
namespace PTOP.ComposeWidths35P
variable (pivot : Fin 10 → Bool)
local infix:25 " ≃ₑ " => _root_.Equiv
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot CausalWitness20P LinkModel LinkModelPivot SpecAttemptPivot
open PrivacyGame PrivacyGame.Chain
open ComposeSeparation34P ComposeCollision30P ComposeMemo29P ComposeFactor33P
open ComposeArithmetic23P ComposeArithmetic18P ComposeArithmetic22P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Round23.Provenance
open PTOP.SpecAttempt (Public)
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

/- ADDRESS TABLE (P = public_bytes.length; every number is a byte count).
Statement: P. Precommit: 112+P. Mask seed: 182. Source seed: 184.
Pool binding: 280. D seed: 110. Mask stream: 79. D stream: 83.
Salt derivation (all three tags): 138. C1 leaf: 514. C2/folded leaf: 162.
Parent (all trees/levels): 66. Semantic start: 75+P. Opening start: 62.
Semantic absorb rows0,1,3..13: 39; row2: 71; row14: 71;
rows15..24: 935; row25: 3751; row26: 967 (39+payload).
Opening absorb row27: 966; row28: 70; row29: 262; row30: 294;
row31: 2086; row32: 38 (38+payload). Squeeze/advance/query pair: 33.
Packing final absorb rows33..39: 102 (38+64); their squeeze/advance: 33.
-/

/-- Named finite table, not a new oracle address space. -/
inductive Kind35 where
  | statement | precommit | maskSeed | sourceSeed | binding | dSeed
  | maskStream | dStream | salt | c1 | c2 | folded | parent
  | semanticStart | openingStart | semEmpty | semRoot | sem14 | semRound
  | semClaims | semEndpoint | open27 | open28 | open29 | open30 | open31
  | open32 | squeeze | advance | finalAbsorb
  deriving DecidableEq

def length35 (P : Nat) : Kind35 → Nat
  | .statement => P | .precommit => 112+P
  | .maskSeed => 182 | .sourceSeed => 184 | .binding => 280 | .dSeed => 110
  | .maskStream => 79 | .dStream => 83 | .salt => 138
  | .c1 => 514 | .c2 => 162 | .folded => 162 | .parent => 66
  | .semanticStart => 75+P | .openingStart => 62
  | .semEmpty => 39 | .semRoot => 71 | .sem14 => 71 | .semRound => 935
  | .semClaims => 3751 | .semEndpoint => 967
  | .open27 => 966 | .open28 => 70 | .open29 => 262 | .open30 => 294
  | .open31 => 2086 | .open32 => 38 | .squeeze => 33 | .advance => 33
  | .finalAbsorb => 102

theorem ascii0_35 : ascii "UNPROVED:R1:P3:PRIVATE-ATTEMPT" = [85,78,80,82,79,86,69,68,58,82,49,58,80,51,58,80,82,73,86,65,84,69,45,65,84,84,69,77,80,84] := by
  simp [ascii,String.toUTF8,← String.utf8Encode_toList,List.utf8Encode,
    String.utf8EncodeChar,ByteArray.toList,ByteArray.toList.loop,List.toByteArray,List.toByteArray.loop]
  all_goals decide

theorem ascii1_35 : ascii "aspis:state-only:private-mask-seed:v1" = [97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,114,105,118,97,116,101,45,109,97,115,107,45,115,101,101,100,58,118,49] := by
  simp [ascii,String.toUTF8,← String.utf8Encode_toList,List.utf8Encode,
    String.utf8EncodeChar,ByteArray.toList,ByteArray.toList.loop,List.toByteArray,List.toByteArray.loop]
  all_goals decide

theorem ascii2_35 : ascii "aspis:state-only:pool-v1:source-seed:v1" = [97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,111,111,108,45,118,49,58,115,111,117,114,99,101,45,115,101,101,100,58,118,49] := by
  simp [ascii,String.toUTF8,← String.utf8Encode_toList,List.utf8Encode,
    String.utf8EncodeChar,ByteArray.toList,ByteArray.toList.loop,List.toByteArray,List.toByteArray.loop]
  all_goals decide

theorem ascii3_35 : ascii "aspis:state-only:pool-v1:private-attempt-binding:v1" = [97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,111,111,108,45,118,49,58,112,114,105,118,97,116,101,45,97,116,116,101,109,112,116,45,98,105,110,100,105,110,103,58,118,49] := by
  simp [ascii,String.toUTF8,← String.utf8Encode_toList,List.utf8Encode,
    String.utf8EncodeChar,ByteArray.toList,ByteArray.toList.loop,List.toByteArray,List.toByteArray.loop]
  all_goals decide

theorem ascii4_35 : ascii "aspis:state-only:pool-v1:zero-factor-d-seed:v1" = [97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,111,111,108,45,118,49,58,122,101,114,111,45,102,97,99,116,111,114,45,100,45,115,101,101,100,58,118,49] := by
  simp [ascii,String.toUTF8,← String.utf8Encode_toList,List.utf8Encode,
    String.utf8EncodeChar,ByteArray.toList,ByteArray.toList.loop,List.toByteArray,List.toByteArray.loop]
  all_goals decide

theorem ascii5_35 : ascii "aspis:state-only:private-mask-expand:v1" = [97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,114,105,118,97,116,101,45,109,97,115,107,45,101,120,112,97,110,100,58,118,49] := by
  simp [ascii,String.toUTF8,← String.utf8Encode_toList,List.utf8Encode,
    String.utf8EncodeChar,ByteArray.toList,ByteArray.toList.loop,List.toByteArray,List.toByteArray.loop]
  all_goals decide

theorem ascii6_35 : ascii "aspis:state-only:profile21:source-expand:v1" = [97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,114,111,102,105,108,101,50,49,58,115,111,117,114,99,101,45,101,120,112,97,110,100,58,118,49] := by
  simp [ascii,String.toUTF8,← String.utf8Encode_toList,List.utf8Encode,
    String.utf8EncodeChar,ByteArray.toList,ByteArray.toList.loop,List.toByteArray,List.toByteArray.loop]
  all_goals decide

theorem ascii7_35 : ascii "aspis:state-only:private-leaf-salt:v1" = [97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,114,105,118,97,116,101,45,108,101,97,102,45,115,97,108,116,58,118,49] := by
  simp [ascii,String.toUTF8,← String.utf8Encode_toList,List.utf8Encode,
    String.utf8EncodeChar,ByteArray.toList,ByteArray.toList.loop,List.toByteArray,List.toByteArray.loop]
  all_goals decide

theorem byteArray_length35 (bs : ByteArray) : bs.toList.length = bs.size := by
  have loop (i : Nat) (r : List UInt8) :
      (ByteArray.toList.loop bs i r).length = r.length + (bs.size-i) := by
    fun_induction ByteArray.toList.loop bs i r <;>
      simp_all [List.length_reverse] <;> omega
  simpa only [ByteArray.toList,List.length_nil,Nat.zero_add,Nat.sub_zero] using loop 0 []

theorem ascii8_35 : (ascii "profile=pool-v1-tag73;generators=H26,G27,D28;factorD=0;rows=1024;c1=16;selected=28;theta=29;queries=16;first-cap=203").length = 116 := by
  simp only [ascii,List.length_map,byteArray_length35,String.toUTF8,
    ← String.utf8Encode_toList]
  simp [List.utf8Encode,String.utf8EncodeChar]

theorem ascii9_35 : ascii "UNPROVED:R1:PRIVATE-SALTED:P3" = [85,78,80,82,79,86,69,68,58,82,49,58,80,82,73,86,65,84,69,45,83,65,76,84,69,68,58,80,51] := by
  simp [ascii,String.toUTF8,← String.utf8Encode_toList,List.utf8Encode,
    String.utf8EncodeChar,ByteArray.toList,ByteArray.toList.loop,List.toByteArray,List.toByteArray.loop]
  all_goals decide

theorem extra_lengths35 (p : Bytes) (v tag : Fin 256) (b d n r a s : State) (i : Nat) :
    (ExtraFrame.statement p).address.length = p.length ∧
    (ExtraFrame.precommit p v d n).address.length = 112+p.length ∧
    (ExtraFrame.maskSeed b d n r).address.length = 182 ∧
    (ExtraFrame.sourceSeed b d n r).address.length = 184 ∧
    (ExtraFrame.attemptBinding b d n).address.length = 280 ∧
    (ExtraFrame.dSeed a s).address.length = 110 ∧
    (ExtraFrame.expand false s i).address.length = 79 ∧
    (ExtraFrame.expand true s i).address.length = 83 ∧
    (ExtraFrame.salt a n tag i s).address.length = 138 := by
  simp [ExtraFrame.address,contextBytes_length,bytes_length,le,descriptor,ascii0_35,ascii1_35,ascii2_35,ascii3_35,ascii4_35,ascii5_35,ascii6_35,ascii7_35,ascii8_35,ascii9_35] <;> omega

theorem semantic_length35 (s : State) (row : Nat) (tag : Fin 256) (p : Bytes) :
    (semanticAbsorbAddress s row tag p).length = 39+p.length := by
  simp [semanticAbsorbAddress,AspisR1.RawTranscriptFrameBytes.absorb,
    AspisR1.RawTranscriptFrameBytes.lengthBytes,bytes_length] <;> omega

theorem opening_length35 (s : State) (row : Nat) (p : Bytes) :
    (openingAbsorbAddress s row p).length = 38+p.length := by
  simp [openingAbsorbAddress,AspisR1.RawTranscriptFrameBytes.absorb,
    AspisR1.RawTranscriptFrameBytes.lengthBytes,bytes_length] <;> omega

theorem source_opening_length35 (s : State) (row : Nat) (p : Bytes) :
    (OpeningFrame5.absorb s row p).address.length = 38+p.length := by
  simp [OpeningFrame5.address,le,bytes_length] <;> omega

theorem start_lengths35 (x : AspisRR.Public) (root s : State) (v : Fin 256) :
    (semanticStartAddress x root).length = 75+x.pubBytes.length ∧
    (openingStartAddress v s).length = 62 ∧
    (OpeningFrame5.start v s).address.length = 62 := by
  simp [semanticStartAddress,AspisR1.RawTranscriptFrameBytes.publicInit,
    AspisR1.RawTranscriptFrameBytes.lengthBytes,AspisR1.RawTranscriptFrameBytes.semanticDomain,
    openingStartAddress,OpeningFrame5.address,ascii9_35,bytes_length] <;> omega

theorem phase_lengths35 (s : State) :
    (challengeInput s).length = 33 ∧ (advanceInput s).length = 33 ∧
    (OpeningFrame5.squeeze s).address.length = 33 ∧
    (OpeningFrame5.advance s).address.length = 33 := by
  simp [challengeInput,advanceInput,OpeningFrame5.address,bytes_length]

theorem rawQ_width35 (q : Q4) : (rawQ23 q).length = 16 := by
  simp [rawQ23,le,List.length_flatMap]

theorem semantic_wide_width35 (q : Semantic.Q) : (Semantic.wide q).length = 32 := by
  simp [Semantic.wide,le,List.length_flatMap]

/-- FixedBytes is a value plus the exact width, not a callback-name promise. -/
theorem semantic_encoder_width35 {n : Nat} (q : Values4 n) :
    (encodeQ23 q).val.length = 32*n := (encodeQ23 q).property

theorem opening_encoder_width35 {n : Nat} (q : Vector5 n) :
    (encodeE23 q).val.length = 32*n := (encodeE23 q).property

theorem c1_leaf_width35 (q : Payload480) (salt : State) :
    (saltedLeafAddress 0x71 q.val salt).length = 514 := by
  rw [leaf_length34,q.property]

theorem folded_leaf_width35 {C : Type} (a : Arith5 C)
    (q : Vector5 (2^18)) (i : Nat) (salt : State) :
    (saltedLeafAddress 0x72 (foldedPayload5 a q i).val salt).length = 162 := by
  rw [leaf_length34,foldedPayload5_width]

section C2
variable {F E : Type} [Field F] [Field E]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (words : CanonicalWords18 base) (tower : TowerBasis base)
  (rep : Q4 ≃ₑ F) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)

theorem c2_encoder_width35 (domain : Nat → F × F) (r : Ready21)
    (hs : List Semantic.Q) (i : Nat) :
    (encodeC223 pivot g base layout words tower rep pre index variant domain r hs i).length = 128 := by
  simp [encodeC223,rawQ23,le,List.length_flatMap]

theorem c2_leaf_width35 (domain : Nat → F × F) (r : Ready21)
    (hs : List Semantic.Q) (i : Nat) (salt : State) :
    (saltedLeafAddress 0xf1
      (encodeC223 pivot g base layout words tower rep pre index variant domain r hs i) salt).length = 162 := by
  rw [leaf_length34,c2_encoder_width35]
end C2

/-- The native public guard, including refused attempts' prefixes. -/
theorem public_guard35 (x : AspisRR.Public) (h : sourcePublicCheck x = true) :
    x.pubBytes.length % 4 = 0 ∧
      ((x.pubBytes.head?.getD 0).val = 0 ∨ (x.pubBytes.head?.getD 0).val = 1) := by
  simpa only [sourcePublicCheck,decide_eq_true_eq] using h

/-- The guard supplies length separation between every precommit and every
semantic/opening/final absorb. This includes public-dependent precommit sizes. -/
theorem precommit_absorb_separation35 (x : AspisRR.Public)
    (h : sourcePublicCheck x = true) (v : Fin 256) (d n s : State)
    (row : Nat) (tag : Fin 256) (p : Bytes) (w : p.length % 4 = 0) :
    (ExtraFrame.precommit x.pubBytes v d n).address ≠ semanticAbsorbAddress s row tag p ∧
    (ExtraFrame.precommit x.pubBytes v d n).address ≠ openingAbsorbAddress s row p := by
  have hp := (public_guard35 x h).1
  have hl := (extra_lengths35 x.pubBytes v tag d d n s d s row).2.1
  constructor <;> intro eq
  · have he := congrArg List.length eq
    rw [hl,semantic_length35] at he
    omega
  · have he := congrArg List.length eq
    rw [hl,opening_length35] at he
    omega

/-- Fixed bytes used only AFTER the actual length test. None places no
restriction on an answer byte. -/
def head35 : Kind35 → Option (Fin 256)
  | .statement | .semEmpty | .semRoot | .sem14 | .semRound | .semClaims
  | .semEndpoint | .open27 | .open28 | .open29 | .open30 | .open31 | .open32
  | .squeeze | .advance | .finalAbsorb => none
  | .precommit | .semanticStart | .openingStart => some 85
  | .c1 | .c2 | .folded => some 0x10
  | .parent => some 0x12
  | _ => some 97

/-- The 66-byte parent differs from every other fixed input length in length35. -/
theorem parent_fixed_lengths35 :
    66 ∉ ([182,184,280,110,79,83,138,514,162,62,39,71,935,3751,967,
      966,70,262,294,2086,38,33,102] : List Nat) := by decide

/-- ADDED auxiliary premise publicWidth_added is the existing public-width guard;
    the headline different_kinds35 retains its original premise. -/
theorem parent_public_lengths35 (P : Nat) (publicWidth_added : P % 4 = 0) :
    66 ≠ P ∧ 66 ≠ 112 + P ∧ 66 ≠ 75 + P := by omega

/-- Only the parent kind has a fixed head byte 0x12. -/
theorem parent_head_unique35 (k : Kind35) : head35 k = some 0x12 ↔ k = .parent := by
  cases k <;> decide

def second35 : Kind35 → Option (Fin 256)
  | .c1 => some 0x71 | .c2 => some 0xf1 | .folded => some 0x72 | _ => none

def marker35 : Kind35 → Option (Fin 256)
  | .semanticStart => some 84
  | .semEmpty | .semRoot | .sem14 | .semRound | .semClaims | .semEndpoint
  | .open27 | .open28 | .open29 | .open30 | .open31 | .open32 | .finalAbsorb => some 0
  | .squeeze => some 1 | .advance => some 2 | _ => none

def rowMarker35 : Kind35 → Option (Fin 256)
  | .semRoot => some 0xa2 | .sem14 => some 0xae | _ => none

def test35 (a : Bytes) (i : Nat) : Option (Fin 256) → Prop
  | none => True | some b => a[i]? = some b

/-- Finite length/fixed-byte census. Operand provenance is deliberately absent
from this predicate and must be supplied by the source history separately. -/
def Shape35 (P : Nat) (k : Kind35) (a : Bytes) : Prop :=
  a.length = length35 P k ∧ test35 a 0 (head35 k) ∧
  test35 a 1 (second35 k) ∧ test35 a 32 (marker35 k) ∧
  test35 a 33 (rowMarker35 k) ∧
  (k = .statement → (a.head?.getD 0).val ≤ 1)

/-- Exhaustive unordered constructor-pair check, including the public-dependent
start/precommit lengths. Same-kind operand injectivity is a separate result.
No restriction on any unconstrained answer byte is assumed. -/
theorem different_kinds35 (P : Nat) (publicWidth : P % 4 = 0)
    (k l : Kind35) (a b : Bytes) (ha : Shape35 P k a) (hb : Shape35 P l b)
    (different : k ≠ l) : a ≠ b := by
  intro eq
  subst b
  rcases ha with ⟨la,h0a,h1a,h32a,h33a,pa⟩
  rcases hb with ⟨lb,h0b,h1b,h32b,h33b,pb⟩
  have len := la.symm.trans lb
  cases k <;> cases l <;>
    simp_all [length35,head35,second35,marker35,rowMarker35,test35,List.head?_eq_getElem?] <;> omega

def extraKind35 : ExtraFrame → Kind35
  | .statement _ => .statement | .precommit _ _ _ _ => .precommit
  | .maskSeed _ _ _ _ => .maskSeed | .sourceSeed _ _ _ _ => .sourceSeed
  | .attemptBinding _ _ _ => .binding | .dSeed _ _ => .dSeed
  | .expand false _ _ => .maskStream | .expand true _ _ => .dStream
  | .salt _ _ _ _ _ => .salt

def PublicOperands35 (x : AspisRR.Public) : ExtraFrame → Prop
  | .statement p | .precommit p _ _ _ => p = x.pubBytes
  | _ => True

theorem extra_shape35 (x : AspisRR.Public) (guard : sourcePublicCheck x = true)
    (f : ExtraFrame) (operands : PublicOperands35 x f) :
    Shape35 x.pubBytes.length (extraKind35 f) f.address := by
  have gp := public_guard35 x guard
  have gp0 : (x.pubBytes[0]?.getD 0).val ≤ 1 := by
    rw [← List.head?_eq_getElem?]
    omega
  cases f with
  | statement p =>
    simp only [PublicOperands35] at operands
    subst p
    simp [Shape35,extraKind35,length35,head35,second35,marker35,rowMarker35,test35,
      ExtraFrame.address,contextBytes_length,bytes_length,le,descriptor,
      ascii0_35,ascii1_35,ascii2_35,ascii3_35,ascii4_35,ascii5_35,
      ascii6_35,ascii7_35,ascii8_35,List.head?_eq_getElem?] <;> omega
  | precommit p v d n =>
    simp only [PublicOperands35] at operands
    subst p
    simp [Shape35,extraKind35,length35,head35,second35,marker35,rowMarker35,test35,
      ExtraFrame.address,contextBytes_length,bytes_length,le,descriptor,
      ascii0_35,ascii1_35,ascii2_35,ascii3_35,ascii4_35,ascii5_35,
      ascii6_35,ascii7_35,ascii8_35,List.head?_eq_getElem?] <;> omega
  | maskSeed b d n r =>
    simp [Shape35,extraKind35,length35,head35,second35,marker35,rowMarker35,test35,
      ExtraFrame.address,contextBytes_length,bytes_length,le,descriptor,
      ascii0_35,ascii1_35,ascii2_35,ascii3_35,ascii4_35,ascii5_35,
      ascii6_35,ascii7_35,ascii8_35,List.head?_eq_getElem?] <;> omega
  | sourceSeed b d n r =>
    simp [Shape35,extraKind35,length35,head35,second35,marker35,rowMarker35,test35,
      ExtraFrame.address,contextBytes_length,bytes_length,le,descriptor,
      ascii0_35,ascii1_35,ascii2_35,ascii3_35,ascii4_35,ascii5_35,
      ascii6_35,ascii7_35,ascii8_35,List.head?_eq_getElem?] <;> omega
  | attemptBinding b d n =>
    simp [Shape35,extraKind35,length35,head35,second35,marker35,rowMarker35,test35,
      ExtraFrame.address,contextBytes_length,bytes_length,le,descriptor,
      ascii0_35,ascii1_35,ascii2_35,ascii3_35,ascii4_35,ascii5_35,
      ascii6_35,ascii7_35,ascii8_35,List.head?_eq_getElem?] <;> omega
  | dSeed a s =>
    simp [Shape35,extraKind35,length35,head35,second35,marker35,rowMarker35,test35,
      ExtraFrame.address,contextBytes_length,bytes_length,le,descriptor,
      ascii0_35,ascii1_35,ascii2_35,ascii3_35,ascii4_35,ascii5_35,
      ascii6_35,ascii7_35,ascii8_35,List.head?_eq_getElem?] <;> omega
  | salt a n t i s =>
    simp [Shape35,extraKind35,length35,head35,second35,marker35,rowMarker35,test35,
      ExtraFrame.address,contextBytes_length,bytes_length,le,descriptor,
      ascii0_35,ascii1_35,ascii2_35,ascii3_35,ascii4_35,ascii5_35,
      ascii6_35,ascii7_35,ascii8_35,List.head?_eq_getElem?] <;> omega
  | expand source seed counter =>
    cases source <;>
      simp [Shape35,extraKind35,length35,head35,second35,marker35,rowMarker35,test35,
      ExtraFrame.address,contextBytes_length,bytes_length,le,descriptor,
      ascii0_35,ascii1_35,ascii2_35,ascii3_35,ascii4_35,ascii5_35,
      ascii6_35,ascii7_35,ascii8_35,List.head?_eq_getElem?] <;> omega

theorem leaf_shape35 (P : Nat) (k : Kind35) (p : Bytes) (salt : State)
    (kind : k = .c1 ∨ k = .c2 ∨ k = .folded)
    (width : p.length + 34 = length35 P k) :
    Shape35 P k (saltedLeafAddress
      (if k = .c1 then 0x71 else if k = .c2 then 0xf1 else 0x72) p salt) := by
  rcases kind with rfl | rfl | rfl <;>
    simp_all [Shape35,head35,second35,marker35,rowMarker35,test35,
      saltedLeafAddress,AspisR1.BinMerkle32Leaf.leafInput,bytes_length]

theorem parent_shape35 (P : Nat) (l r : State) :
    Shape35 P .parent (nodeAddress l r) := by
  simp [Shape35,length35,head35,second35,marker35,rowMarker35,test35,
    nodeAddress,bytes_length]

theorem semantic_start_shape35 (x : AspisRR.Public) (root : State) :
    Shape35 x.pubBytes.length .semanticStart (semanticStartAddress x root) := by
  constructor
  · exact (start_lengths35 x root root 2).1
  · simp [head35,second35,marker35,rowMarker35,test35,semanticStartAddress,
      AspisR1.RawTranscriptFrameBytes.publicInit,AspisR1.RawTranscriptFrameBytes.semanticDomain]

theorem opening_start_shape35 (P : Nat) (s : State) (v : Fin 256) :
    Shape35 P .openingStart (OpeningFrame5.start v s).address := by
  simp [Shape35,length35,head35,second35,marker35,rowMarker35,test35,
    OpeningFrame5.address,ascii9_35,bytes_length]

theorem after_state35 (s : State) (tail : Bytes) :
    (bytes s ++ tail)[32]? = tail[0]? := by
  rw [List.getElem?_append_right (by rw [bytes_length]),bytes_length]

theorem after_state_index35 (s : State) (tail : Bytes) (i : Nat) :
    (bytes s ++ tail)[32+i]? = tail[i]? := by
  rw [List.getElem?_append_right (by rw [bytes_length]; omega),bytes_length]
  congr 1
  omega

def semanticKind35 (row : Nat) : Kind35 :=
  if row = 2 then .semRoot else if row < 14 then .semEmpty else
  if row = 14 then .sem14 else if row < 25 then .semRound else
  if row = 25 then .semClaims else .semEndpoint

def semanticPayloadWidth35 (row : Nat) : Nat :=
  if row = 2 then 32 else if row < 14 then 0 else
  if row = 14 then 32 else if row < 25 then 896 else
  if row = 25 then 3712 else 928

theorem semantic_marker35 (s : State) (row : Nat) (tag : Fin 256) (p : Bytes) :
    (semanticAbsorbAddress s row tag p)[32]? = some 0 ∧
    (semanticAbsorbAddress s row tag p)[33]? = some (AspisR1.RawTranscriptFrameBytes.label row) := by
  constructor
  · simpa only [semanticAbsorbAddress,AspisR1.RawTranscriptFrameBytes.absorb,
      List.append_assoc,List.cons_append,List.nil_append,List.getElem?_cons_zero]
      using after_state_index35 s
        ([0,AspisR1.RawTranscriptFrameBytes.label row] ++
          ([tag] ++ AspisR1.RawTranscriptFrameBytes.lengthBytes p.length ++ p)) 0
  · simpa only [semanticAbsorbAddress,AspisR1.RawTranscriptFrameBytes.absorb,
      List.append_assoc,List.cons_append,List.nil_append,List.getElem?_cons_zero,
      List.getElem?_cons_succ]
      using after_state_index35 s
        ([0,AspisR1.RawTranscriptFrameBytes.label row] ++
          ([tag] ++ AspisR1.RawTranscriptFrameBytes.lengthBytes p.length ++ p)) 1

theorem semantic_shape35 (P : Nat) (s : State) (row : Nat) (tag : Fin 256) (p : Bytes)
    (bound : row < 27) (width : p.length = semanticPayloadWidth35 row) :
    Shape35 P (semanticKind35 row) (semanticAbsorbAddress s row tag p) := by
  have len := semantic_length35 s row tag p
  have marks := semantic_marker35 s row tag p
  interval_cases row <;>
    simp_all [Shape35,length35,semanticKind35,semanticPayloadWidth35,
      head35,second35,marker35,rowMarker35,test35,AspisR1.RawTranscriptFrameBytes.label]

def openingKind35 (row : Nat) : Kind35 :=
  if row = 27 then .open27 else if row = 28 then .open28 else
  if row = 29 then .open29 else if row = 30 then .open30 else
  if row = 31 then .open31 else if row = 32 then .open32 else .finalAbsorb

def openingPayloadWidth35 (row : Nat) : Nat :=
  if row = 27 then 928 else if row = 28 then 32 else
  if row = 29 then 224 else if row = 30 then 256 else
  if row = 31 then 2048 else if row = 32 then 0 else 64

theorem source_opening_marker35 (s : State) (row : Nat) (p : Bytes) :
    (OpeningFrame5.absorb s row p).address[32]? = some 0 := by
  simp [OpeningFrame5.address,List.append_assoc,after_state35]

theorem source_opening_shape35 (P : Nat) (s : State) (row : Nat) (p : Bytes)
    (lo : 27 ≤ row) (hi : row < 40) (width : p.length = openingPayloadWidth35 row) :
    Shape35 P (openingKind35 row) (OpeningFrame5.absorb s row p).address := by
  have len := source_opening_length35 s row p
  have mark := source_opening_marker35 s row p
  interval_cases row <;>
    simp_all [Shape35,length35,openingKind35,openingPayloadWidth35,
      head35,second35,marker35,rowMarker35,test35]

theorem squeeze_shape35 (P : Nat) (s : State) : Shape35 P .squeeze (challengeInput s) := by
  have marker := after_state35 s [1]
  simp_all [Shape35,length35,head35,second35,marker35,rowMarker35,test35,
    challengeInput,bytes_length]

theorem advance_shape35 (P : Nat) (s : State) : Shape35 P .advance (advanceInput s) := by
  have marker := after_state35 s [2]
  simp_all [Shape35,length35,head35,second35,marker35,rowMarker35,test35,
    advanceInput,bytes_length]

theorem state_operand35 (s t : State) (a b : Bytes)
    (eq : bytes s ++ a = bytes t ++ b) : s = t := by
  have h := congrArg (List.take 32) eq
  have tk (v : State) : (bytes v).take 32 = bytes v := by
    rw [← bytes_length v,List.take_length]
  simp only [List.take_append,bytes_length,Nat.sub_self,List.take_zero,
    List.append_nil,tk] at h
  exact AspisRR.ReadScope.bytes_injective h

theorem semantic_operand35 (s t : State) (r u : Nat) (tag tag' : Fin 256)
    (p q : Bytes) (eq : semanticAbsorbAddress s r tag p = semanticAbsorbAddress t u tag' q) :
    s = t := by
  apply state_operand35 s t
  simpa only [semanticAbsorbAddress,AspisR1.RawTranscriptFrameBytes.absorb,List.append_assoc] using eq

theorem opening_operand35 (s t : State) (r u : Nat) (p q : Bytes)
    (eq : openingAbsorbAddress s r p = openingAbsorbAddress t u q) : s = t := by
  apply state_operand35 s t
  simpa only [openingAbsorbAddress,AspisR1.RawTranscriptFrameBytes.absorb,List.append_assoc] using eq

theorem source_opening_operand35 (s t : State) (r u : Nat) (p q : Bytes)
    (eq : (OpeningFrame5.absorb s r p).address = (OpeningFrame5.absorb t u q).address) : s = t := by
  apply state_operand35 s t
  simpa only [OpeningFrame5.address,List.append_assoc] using eq

theorem phase_operand35 (s t : State) (eq : challengeInput s = challengeInput t) : s = t :=
  state_operand35 s t [1] [1] eq

theorem advance_operand35 (s t : State) (eq : advanceInput s = advanceInput t) : s = t :=
  state_operand35 s t [2] [2] eq

theorem suffix_operand35 (s t : State) (a b : Bytes)
    (eq : a ++ bytes s = b ++ bytes t) : s = t := by
  have h := congrArg (fun v : Bytes => v.reverse.take 32) eq
  have tk (v : State) : (bytes v).reverse.take 32 = (bytes v).reverse := by
    have hl : (bytes v).reverse.length = 32 := by simp [bytes_length]
    rw [← hl,List.take_length]
  simp only [List.reverse_append,List.take_append,List.length_reverse,bytes_length,
    Nat.sub_self,List.take_zero,List.append_nil,tk] at h
  exact AspisRR.ReadScope.bytes_injective (List.reverse_injective h)

theorem leaf_operand35 (tag tag' : Fin 256) (p q : Bytes) (s t : State)
    (eq : saltedLeafAddress tag p s = saltedLeafAddress tag' q t) : s = t := by
  apply suffix_operand35 s t ([0x10,tag] ++ p) ([0x10,tag'] ++ q)
  simpa only [saltedLeafAddress,AspisR1.BinMerkle32Leaf.leafInput,
    List.cons_append,List.nil_append,List.append_assoc] using eq

/-- Exact parent operands, including both children, reused without reducing
any concrete Merkle tree. -/
theorem parent_operands35 (l r l' r' : State) :
    nodeAddress l r = nodeAddress l' r' ↔ l = l' ∧ r = r' := parent_operands34 l r l' r'

/-- Every branch of a native free program, with a return-value predicate.
This checks byte grammar even on received-answer branches ending in refusal. -/
def Hoare35 {O : Type} (P : Nat) (Q : O → Prop) : Program Bytes State O → Prop
  | .done o => Q o
  | .ask a k => (∃ kind, Shape35 P kind a) ∧ ∀ v, Hoare35 P Q (k v)

theorem hoare_bind35 {O Z : Type} (P : Nat) (Q : O → Prop) (R : Z → Prop)
    (p : Program Bytes State O) (f : O → Program Bytes State Z)
    (hp : Hoare35 P Q p) (hf : ∀ o, Q o → Hoare35 P R (f o)) :
    Hoare35 P R (bind p f) := by
  induction p with
  | done o => exact hf o hp
  | ask a k ih => exact ⟨hp.1,fun v => ih v (hp.2 v)⟩

theorem hoare_askAll35 {O : Type} (P : Nat) (Q : O → Prop) (addresses : List Bytes)
    (k : List State → Program Bytes State O)
    (shapes : ∀ a ∈ addresses, ∃ kind, Shape35 P kind a)
    (tail : ∀ vs, Hoare35 P Q (k vs)) : Hoare35 P Q (askAll addresses k) := by
  induction addresses generalizing k with
  | nil => exact tail []
  | cons a addresses ih =>
    exact ⟨shapes a (by simp),fun v => ih _
      (fun b hb => shapes b (by simp [hb])) (fun vs => tail (v::vs))⟩

theorem hoare_record35 {O : Type} (P : Nat) (Q : O → Prop) (p : Program Bytes State O)
    (hp : Hoare35 P Q p) : Hoare35 P (fun r => Q r.2) (record p) := by
  induction p with
  | done o => exact hp
  | ask a k ih =>
    exact ⟨hp.1,fun v => hoare_bind35 P _ _ _ _ (ih v (hp.2 v)) (fun r hr => hr)⟩

theorem hoare_eval35 {O : Type} (P : Nat) (Q : O → Prop) (p : Program Bytes State O)
    (hp : Hoare35 P Q p) (H : Hash) :
    Q (eval H p).2 ∧ ∀ av ∈ (eval H p).1, ∃ kind, Shape35 P kind av.1 := by
  induction p with
  | done o => exact ⟨hp,by simp [eval]⟩
  | ask a k ih =>
    have h := ih (H a) (hp.2 (H a))
    constructor
    · exact h.1
    · intro av mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact hp.1
      · exact h.2 av mem

theorem next_shapes35 (x : AspisRR.Public) (guard : sourcePublicCheck x = true)
    (source : Bool) (seed : State) (c : Cursor) :
    Hoare35 x.pubBytes.length (fun _ => True) (nextCode source seed c) := by
  unfold nextCode
  split
  · apply hoare_askAll35
    · intro a ha
      simp only [List.mem_singleton] at ha
      subst a
      exact ⟨_,extra_shape35 x guard (.expand source seed c.counter) trivial⟩
    · intro vs
      trivial
  · trivial

theorem sample_shapes35 (x : AspisRR.Public) (guard : sourcePublicCheck x = true)
    (source : Bool) (seed : State) (n : Nat) (c : Cursor) :
    Hoare35 x.pubBytes.length (fun _ => True) (sampleCode source seed n c) := by
  induction n generalizing c with
  | zero => trivial
  | succ n ih =>
    apply hoare_bind35 _ _ _ _ _ (next_shapes35 x guard source seed c)
    intro z _
    split
    · trivial
    · exact hoare_bind35 _ _ _ _ _ (ih _) (fun _ _ => trivial)

theorem stream_shapes35 (x : AspisRR.Public) (guard : sourcePublicCheck x = true)
    (source : Bool) (seed : State) (n : Nat) (c : Cursor) :
    Hoare35 x.pubBytes.length (fun _ => True) (streamCode source seed n c) := by
  induction n generalizing c with
  | zero => trivial
  | succ n ih =>
    apply hoare_bind35 _ _ _ _ _ (sample_shapes35 x guard source seed 16 c)
    intro z _
    cases z.value
    · trivial
    · exact hoare_bind35 _ _ _ _ _ (ih _) (fun _ _ => trivial)

theorem salts_shapes35 (x : AspisRR.Public) (guard : sourcePublicCheck x = true)
    (c : Context) (seed : State) (tag : Fin 256) (is : List Nat) :
    Hoare35 x.pubBytes.length (fun _ => True) (saltsCode c seed tag is) := by
  induction is with
  | nil => trivial
  | cons i is ih =>
    apply hoare_askAll35
    · intro a ha
      simp only [List.mem_singleton] at ha
      subst a
      exact ⟨_,extra_shape35 x guard (bindingFrame c) trivial⟩
    · intro vs
      apply hoare_askAll35
      · intro a ha
        simp only [List.mem_singleton] at ha
        subst a
        exact ⟨_,extra_shape35 x guard (.salt (answerAt vs 0) c.nonce tag i seed) trivial⟩
      · intro ws
        exact hoare_bind35 _ _ _ _ _ ih (fun _ _ => trivial)

theorem levels_shapes35 (x : AspisRR.Public) (d : PModel.Input)
    (h l n : Nat) (row : PModel.Row) (events : State → List PVSim.Round23.Provenance.SEvent) :
    Hoare35 x.pubBytes.length (fun _ => True) (levelsCode x d h l n row events) := by
  induction n generalizing l row events with
  | zero =>
    apply hoare_askAll35
    · intro a ha
      simp only [List.mem_singleton] at ha
      subst a
      exact ⟨_,semantic_start_shape35 x (row 0)⟩
    · intros
      trivial
  | succ n ih =>
    apply hoare_askAll35
    · intro a ha
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      exact ⟨_,parent_shape35 _ _ _⟩
    · intro vs
      exact ih _ _ _

theorem c1_shapes35 (x : AspisRR.Public) (d : PModel.Input) (h : Nat)
    (width : ∀ i, i < PModel.width h 0 → (d.payload i).length = 480) :
    Hoare35 x.pubBytes.length (fun _ => True) (treeCode x d h) := by
  apply hoare_askAll35
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact ⟨_,leaf_shape35 _ .c1 (d.payload i) (d.salt i) (Or.inl rfl)
      (by simp only [length35,width i (List.mem_range.mp hi)])⟩
  · intro vs
    exact levels_shapes35 x d h 0 h _ _

theorem readdress_bind35 {O Z : Type} (f : Bytes → Bytes) (p : Program Bytes State O)
    (k : O → Program Bytes State Z) :
    readdress3 f (bind p k) = bind (readdress3 f p) (fun o => readdress3 f (k o)) := by
  induction p with
  | done o => rfl
  | ask a next ih => simp only [AspisV8R19.OracleProgramOps.bind,readdress3,ih]

theorem readdress_askAll35 {O : Type} (f : Bytes → Bytes) (addresses : List Bytes)
    (k : List State → Program Bytes State O) :
    readdress3 f (askAll addresses k) = askAll (addresses.map f) (fun vs => readdress3 f (k vs)) := by
  induction addresses generalizing k with
  | nil => rfl
  | cons a addresses ih => simp only [askAll,readdress3,List.map_cons,ih]

theorem body_levels_shapes35 (P : Nat) (x : AspisRR.Public) (d : PModel.Input)
    (f : Bytes → Bytes) (nodes : ∀ l r, f (nodeAddress l r) = nodeAddress l r)
    (h l n : Nat) (row : PModel.Row) (events : State → List PVSim.Round23.Provenance.SEvent) :
    Hoare35 P (fun _ => True) (readdress3 f (levelsBodyCode3 x d h l n row events)) := by
  induction n generalizing l row events with
  | zero => trivial
  | succ n ih =>
    rw [levelsBodyCode3,readdress_askAll35]
    apply hoare_askAll35
    · intro a ha
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
      simp only [AspisRR.Repaired.frameAddress,nodes]
      exact ⟨_,parent_shape35 P _ _⟩
    · intro vs
      exact ih _ _ _

theorem body_shapes35 (P : Nat) (x : AspisRR.Public) (d : PModel.Input)
    (f : Bytes → Bytes) (nodes : ∀ l r, f (nodeAddress l r) = nodeAddress l r)
    (h : Nat) (leaves : ∀ i, i < PModel.width h 0 →
      ∃ kind, Shape35 P kind (f (saltedLeafAddress 0x71 (d.payload i) (d.salt i)))) :
    Hoare35 P (fun _ => True) (readdress3 f (treeBodyCode3 x d h)) := by
  rw [treeBodyCode3,readdress_askAll35]
  apply hoare_askAll35
  · intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact leaves i (List.mem_range.mp hi)
  · intro vs
    exact body_levels_shapes35 P x d f nodes h 0 h _ _

theorem c2_shapes35 (P : Nat) (x : AspisRR.Public) (d : PModel.Input) (h : Nat)
    (width : ∀ i, i < PModel.width h 0 → (d.payload i).length = 128) :
    Hoare35 P (fun _ => True) (c2Code3 x d h) := by
  unfold c2Code3
  apply hoare_bind35 P (fun _ => True) (fun _ => True)
    (readdress3 Semantic.c2Address (treeBodyCode3 x d h)) _
  · apply body_shapes35 P x d Semantic.c2Address (by intros; rfl) h
    intro i hi
    change ∃ kind, Shape35 P kind (saltedLeafAddress 0xf1 (d.payload i) (d.salt i))
    exact ⟨_,leaf_shape35 P .c2 (d.payload i) (d.salt i) (Or.inr (Or.inl rfl))
      (by simp only [length35,width i hi])⟩
  · intro r _
    trivial

theorem folded_shapes35 (P : Nat) (x : AspisRR.Public) (d : PModel.Input) (h : Nat)
    (width : ∀ i, i < PModel.width h 0 → (d.payload i).length = 128) :
    Hoare35 P (fun _ => True) (foldedTreeCode6 x d h) := by
  unfold foldedTreeCode6
  apply hoare_bind35 P (fun _ => True) (fun _ => True)
    (readdress3 foldedAddress6 (treeBodyCode3 x d h)) _
  · apply body_shapes35 P x d foldedAddress6 (by intros; rfl) h
    intro i hi
    change ∃ kind, Shape35 P kind (saltedLeafAddress 0x72 (d.payload i) (d.salt i))
    exact ⟨_,leaf_shape35 P .folded (d.payload i) (d.salt i) (Or.inr (Or.inr rfl))
      (by simp only [length35,width i hi])⟩
  · intro r _
    trivial

theorem hoare_extra35 {O : Type} (x : AspisRR.Public) (guard : sourcePublicCheck x = true)
    (Q : O → Prop) (f : ExtraFrame) (operands : PublicOperands35 x f)
    (k : State → Program Bytes State O) (tail : ∀ v, Hoare35 x.pubBytes.length Q (k v)) :
    Hoare35 x.pubBytes.length Q (.ask f.address k) :=
  ⟨⟨_,extra_shape35 x guard f operands⟩,tail⟩

def ready_width35 (r : Ready) : Prop := ∀ i, (r.payload i).length = 480

def result_width35 (r : Prelude.Result) : Prop :=
  match r.outcome with
  | .Rejected _ => True | .Accepted ready => ready_width35 ready

attribute [local irreducible] saltsCode streamCode

theorem material_shapes35 (x : AspisRR.Public) (guard : sourcePublicCheck x = true)
    (enc : Encoder480) (w : Witness) (c : Context) (sec : Secrets) (store : Store) :
    Hoare35 x.pubBytes.length result_width35 (materialCode enc w c sec store) := by
  unfold materialCode
  apply hoare_extra35 x guard _ (maskFrame c sec.root) trivial
  intro v
  apply hoare_bind35 _ _ _ _ _ (stream_shapes35 x guard false _ 21375 initial)
  intro m _
  cases hm : m.value with
  | none => trivial
  | some ms =>
    apply hoare_extra35 x guard _ (sourceFrame c sec.root) trivial
    intro sv
    apply hoare_extra35 x guard _ (bindingFrame c) trivial
    intro bv
    apply hoare_extra35 x guard _ (.dSeed _ _) trivial
    intro dv
    apply hoare_bind35 _ _ _ _ _ (stream_shapes35 x guard true _ 4096 initial)
    intro d _
    cases hd : d.value with
    | none => trivial
    | some ds =>
      apply hoare_bind35 _ (fun _ => True) result_width35 _ _ (salts_shapes35 x guard c sec.saltSeed 0x71 _) 
      intro c1 _
      apply hoare_bind35 _ (fun _ => True) result_width35 _ _ (salts_shapes35 x guard c sec.saltSeed 0xf1 _)
      intro c2 _
      exact fun i => (enc w ⟨ms⟩ ds i).property

theorem prelude_shapes35 (x : AspisRR.Public) (guard : sourcePublicCheck x = true)
    (variant : Fin 256) (w : Witness) (coins : Coins) (enc : Encoder480)
    (available : Fin 16 → Bool) (store : Store) :
    Hoare35 x.pubBytes.length result_width35
      (preludeCode ⟨x,variant⟩ w coins enc available store) := by
  unfold preludeCode
  cases hs : getSecrets coins available with
  | error os => trivial
  | ok sec =>
    apply hoare_extra35 x guard _ (.statement x.pubBytes) rfl
    intro pv
    apply hoare_extra35 x guard _ (.precommit x.pubBytes variant _ sec.nonce) rfl
    intro bv
    split
    · trivial
    · apply hoare_bind35 _ _ _ _ _ (material_shapes35 x guard enc w _ sec _)
      intro r hr
      exact hr

theorem step_shapes35 (P : Nat) (x : AspisRR.Public) (s : State) (row : Nat)
    (tag : Fin 256) (p : Bytes) (bound : row < 27)
    (width : p.length = semanticPayloadWidth35 row) :
    Hoare35 P (fun _ => True) (stepCode3 x s row tag p) := by
  exact ⟨⟨_,semantic_shape35 P s row tag p bound width⟩,fun a =>
    ⟨⟨_,squeeze_shape35 P a⟩,fun b => ⟨⟨_,advance_shape35 P a⟩,fun c => trivial⟩⟩⟩

theorem row_shapes35 (P : Nat) (x : AspisRR.Public) (s : State) (row : Nat)
    (tag : Fin 256) (p : Bytes) (bound : row < 27)
    (width : p.length = semanticPayloadWidth35 row) :
    Hoare35 P (fun _ => True) (rowCode4 x s row tag p) := by
  exact ⟨⟨_,semantic_shape35 P s row tag p bound width⟩,fun a =>
    ⟨⟨_,squeeze_shape35 P a⟩,fun b => ⟨⟨_,advance_shape35 P a⟩,fun c => trivial⟩⟩⟩

theorem rows_shapes35 (P : Nat) (x : AspisRR.Public) (payload : Nat → Fin 256 × Bytes)
    (row n : Nat) (s : State) (bound : row+n ≤ 27)
    (widths : ∀ j, row ≤ j → j < row+n → (payload j).2.length = semanticPayloadWidth35 j) :
    Hoare35 P (fun _ => True) (rowsCode3 x payload row n s) := by
  induction n generalizing row s with
  | zero => trivial
  | succ n ih =>
    apply hoare_bind35 P (fun _ => True) (fun _ => True)
      (stepCode3 x s row (payload row).1 (payload row).2) _
    · exact step_shapes35 P x s row _ _ (by omega) (widths row (by omega) (by omega))
    · intro z _
      apply hoare_bind35 P (fun _ => True) (fun _ => True)
        (rowsCode3 x payload (row+1) n z.state) _
      · exact ih (row+1) _ (by omega) (fun j hj hje => widths j (by omega) (by omega))
      · intro r _
        trivial

theorem prefix_payload_width35 (root : State) (mask : Semantic.Q) (row : Nat)
    (lo : 2 ≤ row) (hi : row ≤ 14) :
    (Semantic.payloads root mask row).2.length = semanticPayloadWidth35 row := by
  interval_cases row <;>
    simp [Semantic.payloads,semanticPayloadWidth35,bytes_length,semantic_wide_width35]

attribute [local irreducible] c2Code3 treeCode foldedTreeCode6 rowsCode3

theorem semantic_shapes35 (P : Nat) (x : AspisRR.Public) (a : Nat) (c : Coins)
    (store : Store) (r : Ready) (s : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (width : ∀ ready hs i, (enc ready hs i).length = 128) :
    Hoare35 P (fun _ => True) (semanticCode x a c store r s prior helper pad enc mask) := by
  unfold semanticCode
  apply hoare_bind35 P (fun _ => True) (fun _ => True) (stepCode3 x s 0 0 []) _
  · exact step_shapes35 P x s 0 0 [] (by omega) rfl
  · intro z0 _
    apply hoare_bind35 P (fun _ => True) (fun _ => True) (stepCode3 x z0.state 1 0 []) _
    · exact step_shapes35 P x z0.state 1 0 [] (by omega) rfl
    · intro z1 _
      split
      · trivial
      · split
        · trivial
        · split
          · trivial
          · split
            · trivial
            · apply hoare_bind35 P (fun _ => True) (fun _ => True) (c2Code3 x _ 18) _
              · apply c2_shapes35
                intro i _
                exact width _ _ i
              · intro b _
                apply hoare_bind35 P (fun _ => True) (fun _ => True)
                  (rowsCode3 x (Semantic.payloads b.1 _) 2 13 z1.state) _
                · exact rows_shapes35 P x _ 2 13 _ (by omega)
                    (fun j hj hje => prefix_payload_width35 _ _ j hj (by omega))
                · intro z _
                  trivial

theorem sumcheck_shapes35 {C : Type} (P : Nat) (a : Arith4 C) (columns : C)
    (sem : Semantic.Success) (x : AspisRR.Public) (n row : Nat) (c : Cursor4)
    (bound : row+n ≤ 10) :
    Hoare35 P (fun _ => True) (sumcheckCode a columns sem x n row c) := by
  induction n generalizing row c with
  | zero => trivial
  | succ n ih =>
    rw [sumcheckCode]
    split
    · apply hoare_bind35 P (fun _ => True) (fun _ => True) (rowCode4 x c.state (15+row) 2 _) _
      · apply row_shapes35 P x c.state (15+row) 2 _ (by omega)
        rw [(a.encodeRound _).property]
        have rb : row < 10 := by omega
        interval_cases row <;> rfl
      · intro z _
        split
        · apply hoare_bind35 P (fun _ => True) (fun _ => True)
            (sumcheckCode a columns sem x n (row+1) _) _
          · exact ih _ _ (by omega)
          · intro o _
            trivial
        · trivial
    · trivial

theorem circle_shapes35 {C : Type} (P : Nat) (a : Arith4 C) (columns : C)
    (x : AspisRR.Public) (c : Cursor4) :
    Hoare35 P (fun _ => True) (circleCode a columns x c) := by
  unfold circleCode
  apply hoare_bind35 P (fun _ => True) (fun _ => True) (rowCode4 x c.state 25 4 _) _
  · exact row_shapes35 P x c.state 25 4 _ (by omega) (a.encodeClaims _).property
  · intro u _
    apply hoare_bind35 P (fun _ => True) (fun _ => True) (rowCode4 x u.advanced 26 5 _) _
    · exact row_shapes35 P x u.advanced 26 5 _ (by omega) (a.encodeEndpoint _).property
    · intro v _
      trivial

theorem suffix_shapes35 {C : Type} (P : Nat) (a : Arith4 C) (columns : C)
    (s : Semantic.Success) (x : AspisRR.Public) (p : JointCall SRun) :
    Hoare35 P (fun _ => True) (suffixCode4 a columns s x p) := by
  unfold suffixCode4
  apply hoare_bind35 P (fun _ => True) (fun _ => True)
    (sumcheckCode a columns s x 10 0 _) _
  · exact sumcheck_shapes35 P a columns s x 10 0 _ (by omega)
  · intro o _
    cases o.cut
    · exact hoare_bind35 P (fun _ => True) (fun _ => True) _ _
        (circle_shapes35 P a columns x o.cursor) (fun _ _ => trivial)
    · trivial

theorem block_shapes35 (P : Nat) (s : State) (row : Nat) (p : Bytes)
    (lo : 27 ≤ row) (hi : row < 40) (width : p.length = openingPayloadWidth35 row) :
    Hoare35 P (fun _ => True) (blockCode5 s row p) := by
  exact ⟨⟨_,source_opening_shape35 P s row p lo hi width⟩,fun a =>
    ⟨⟨_,squeeze_shape35 P a⟩,fun b => ⟨⟨_,advance_shape35 P a⟩,fun c => trivial⟩⟩⟩

theorem pairs_shapes35 (P : Nat) (n : Nat) (s : State) :
    Hoare35 P (fun _ => True) (pairsCode5 n s) := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    exact ⟨⟨_,squeeze_shape35 P s⟩,fun a => ⟨⟨_,advance_shape35 P s⟩,fun b =>
      hoare_bind35 P (fun _ => True) (fun _ => True) _ _ (ih b) (fun _ _ => trivial)⟩⟩

theorem query_shapes35 (P : Nat) (s : State) (p : Bytes) (width : p.length = 2048) :
    Hoare35 P (fun _ => True) (queryCode5 s p) := by
  exact ⟨⟨_,source_opening_shape35 P s 31 p (by omega) (by omega) width⟩,fun a =>
    hoare_bind35 P (fun _ => True) (fun _ => True) _ _ (pairs_shapes35 P 8 a) (fun _ _ => trivial)⟩

theorem finish_query_shapes35 (P : Nat) (o : OpeningResult6) (q : QueryReceipt5) :
    Hoare35 P (fun _ => True) (finishQuery6 o q) := by
  unfold finishQuery6
  cases q.outcome
  · exact hoare_bind35 P (fun _ => True) (fun _ => True) _ _
      (block_shapes35 P _ 32 [] (by omega) (by omega) rfl) (fun _ _ => trivial)
  · trivial

theorem after_tree_shapes35 {C : Type} (P : Nat) (a : Arith5 C) (m : Material5)
    (q1 w1 : Vector5 256) (x : AspisRR.Public) (b0 : Block5) (o : OpeningResult6)
    (t : State × List PVSim.Round23.Provenance.SEvent) :
    Hoare35 P (fun _ => True) (afterTree6 a m q1 w1 x b0 o t) := by
  unfold afterTree6
  apply hoare_bind35 P (fun _ => True) (fun _ => True) (blockCode5 b0.advanced 30 _) _
  · apply block_shapes35 P _ 30 _ (by omega) (by omega)
    simp only [List.length_append,bytes_length,(a.encode _).property,openingPayloadWidth35]
    rfl
  · intro b1 _
    apply hoare_bind35 P (fun _ => True) (fun _ => True) (queryCode5 b1.advanced _) _
    · exact query_shapes35 P _ _ (a.encode _).property
    · intro q _
      exact finish_query_shapes35 P _ q

theorem after_alpha_shapes35 {C : Type} (x : AspisRR.Public) (guard : sourcePublicCheck x = true)
    (a : Arith5 C) (m : Material5) (attempt : Nat) (ctx : Context) (seed : State)
    (q w : Vector5 1024) (o : OpeningResult6) (b0 : Block5) :
    Hoare35 x.pubBytes.length (fun _ => True) (afterAlpha06 a m x attempt ctx seed q w o b0) := by
  unfold afterAlpha06
  dsimp only
  split
  · trivial
  · apply hoare_bind35 _ (fun _ => True) (fun _ => True) (record (saltsCode ctx seed 0x72 _)) _
    · exact hoare_record35 _ (fun _ => True) _ (salts_shapes35 x guard ctx seed 0x72 _)
    · intro salts _
      apply hoare_bind35 _ (fun _ => True) (fun _ => True) (foldedTreeCode6 x _ 18) _
      · apply folded_shapes35
        intro i _
        exact foldedPayload5_width a _ i
      · intro t _
        exact after_tree_shapes35 _ a m _ _ x b0 _ t

theorem opening_shapes35 {C : Type} (x : AspisRR.Public) (guard : sourcePublicCheck x = true)
    (a : Arith5 C) (m : Material5) (variant : Fin 256) (s : State)
    (attempt : Nat) (ctx : Context) (seed : State) :
    Hoare35 x.pubBytes.length (fun _ => True) (openingCode a m x variant s attempt ctx seed) := by
  unfold openingCode
  split
  · trivial
  · constructor
    · exact ⟨_,opening_start_shape35 x.pubBytes.length s variant⟩
    · intro start
      apply hoare_bind35 _ (fun _ => True) (fun _ => True) (blockCode5 start 27 _) _
      · exact block_shapes35 _ _ 27 _ (by omega) (by omega) (a.encode _).property
      · intro g _
        apply hoare_bind35 _ (fun _ => True) (fun _ => True) (blockCode5 g.advanced 28 _) _
        · exact block_shapes35 _ _ 28 _ (by omega) (by omega) (a.encode _).property
        · intro k _
          split
          · trivial
          · apply hoare_bind35 _ (fun _ => True) (fun _ => True) (blockCode5 k.advanced 29 _) _
            · exact block_shapes35 _ _ 29 _ (by omega) (by omega) (a.encode _).property
            · intro b0 _
              exact after_alpha_shapes35 x guard a _ attempt ctx seed _ _ _ b0

theorem after_prefix4_shapes35 {C : Type} (P : Nat) (a : Arith4 C) (d : AttemptData)
    (x : AspisRR.Public) (helper : Semantic.Helper) (pad : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (p : List (Bytes × State) × JointCall SRun) :
    Hoare35 P (fun _ => True) (afterPrefix4 a d x helper pad enc mask p) := by
  unfold afterPrefix4
  split
  · trivial
  · exact suffix_shapes35 P a _ _ x p.2

theorem after_prefix6_shapes35 {C : Type} (x : AspisRR.Public) (guard : sourcePublicCheck x = true)
    (a : Arith5 C) (d : AttemptData) (helper : Semantic.Helper) (pad : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (p : List (Bytes × State) × Result4) :
    Hoare35 x.pubBytes.length (fun _ => True) (afterPrefix6 a d x helper pad enc mask p) := by
  unfold afterPrefix6
  cases hm : openingMaterial6 d x p.1 helper pad enc mask p.2 with
  | none => trivial
  | some v =>
    rcases v with ⟨m,ctx,seed,s⟩
    exact hoare_bind35 _ (fun _ => True) (fun _ => True) _ _
      (opening_shapes35 x guard a m d.variant s _ ctx seed) (fun _ _ => trivial)

theorem after_prelude3_shapes35 (x : AspisRR.Public) (d : AttemptData) (history : AspisRR.History)
    (helper : Semantic.Helper) (pad : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (r : List (Bytes × State) × Prelude.Result)
    (rw : result_width35 r.2) (width : ∀ ready hs i, (enc ready hs i).length = 128) :
    Hoare35 x.pubBytes.length (fun _ => True) (afterPrelude314m d x history helper pad enc mask r) := by
  unfold afterPrelude314m
  dsimp only
  cases hr : r.2.outcome with
  | Rejected why => trivial
  | Accepted ready =>
    have widths : ready_width35 ready := by simpa only [result_width35,hr] using rw
    apply hoare_bind35 _ (fun _ => True) (fun _ => True) (treeCode x _ 18) _
    · exact c1_shapes35 x _ 18 (fun i _ => widths i)
    · intro tree _
      exact hoare_bind35 _ (fun _ => True) (fun _ => True) _ _
        (semantic_shapes35 _ x _ _ _ ready _ _ helper _ enc mask width) (fun _ _ => trivial)

theorem after_prelude6_shapes35 {C D : Type} (x : AspisRR.Public) (guard : sourcePublicCheck x = true)
    (d : AttemptData) (history : AspisRR.History) (helper : Semantic.Helper)
    (pad : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (a4 : Arith4 C) (a5 : Arith5 D) (r : List (Bytes × State) × Prelude.Result)
    (rw : result_width35 r.2) (width : ∀ ready hs i, (enc ready hs i).length = 128) :
    Hoare35 x.pubBytes.length (fun _ => True)
      (afterPrelude614m d x history helper pad enc mask a4 a5 r) := by
  unfold afterPrelude614m
  apply hoare_bind35 _ (fun _ => True) (fun _ => True) (record (afterPrelude314m d x history helper pad enc mask r)) _
  · exact hoare_record35 _ (fun _ => True) _ (after_prelude3_shapes35 x d history helper pad enc mask r rw width)
  · intro q3 _
    apply hoare_bind35 _ (fun _ => True) (fun _ => True) (record (afterPrefix4 a4 d x helper pad enc mask _)) _
    · exact hoare_record35 _ (fun _ => True) _ (after_prefix4_shapes35 _ a4 d x helper pad enc mask _)
    · intro q4 _
      exact after_prefix6_shapes35 x guard a5 d helper pad enc mask _

attribute [local irreducible] afterPrelude614m

theorem attempt_shapes35 {C D : Type} (s : CallInputs21 C D)
    (guard : sourcePublicCheck s.publicInput = true)
    (width : ∀ ready hs i, (s.encodeC2 ready hs i).length = 128) (k : Nat) (store : Store) :
    Hoare35 s.publicInput.pubBytes.length (fun _ => True) (attemptCode21 s k store) := by
  unfold attemptCode21
  apply hoare_bind35 _ (fun r => result_width35 r.2) (fun _ => True)
    (record (preludeProgram14m _ s.publicInput)) _
  · apply hoare_record35 _ result_width35 _
    exact prelude_shapes35 s.publicInput guard _ _ _ _ _ _
  · intro r rw
    apply hoare_bind35 _ (fun _ => True) (fun _ => True) (record (afterPrelude614m _ _ _ _ _ _ _ _ _ r)) _
    · apply hoare_record35 _ (fun _ => True) _
      apply after_prelude6_shapes35 s.publicInput guard _ _ _ _ _ _ _ _ r rw
      intro ready hs i
      exact width _ hs i
    · intro q _
      trivial

attribute [local irreducible] attemptCode21

theorem call_shapes35 {C D : Type} (s : CallInputs21 C D)
    (guard : sourcePublicCheck s.publicInput = true)
    (width : ∀ ready hs i, (s.encodeC2 ready hs i).length = 128) (fuel k : Nat) (store : Store) :
    Hoare35 s.publicInput.pubBytes.length (fun _ => True) (callCode21 s fuel k store) := by
  induction fuel generalizing k store with
  | zero => trivial
  | succ n ih =>
    rw [callCode21]
    apply hoare_bind35 _ (fun _ => True) (fun _ => True) (record (attemptCode21 s k store)) _
    · exact hoare_record35 _ (fun _ => True) _ (attempt_shapes35 s guard width k store)
    · intro r _
      cases r.2.outcome with
      | refused why =>
        exact hoare_bind35 _ (fun _ => True) (fun _ => True) _ _ (ih _ _) (fun _ _ => trivial)
      | terminal why => trivial
      | published pub => trivial

/-- Full guarded21 history, including every refusal, terminal and parent read.
The sole non-type width premise is instantiated by c2_encoder_width35.
No arithmetic success or distribution premise occurs. -/
theorem guarded_shapes35 {C D : Type} (s : CallInputs21 C D)
    (width : ∀ ready hs i, (s.encodeC2 ready hs i).length = 128) (store : Store) :
    Hoare35 s.publicInput.pubBytes.length (fun _ => True) (honestCallGuarded21 s store) := by
  unfold honestCallGuarded21
  split
  · rename_i precheck
    have guard : sourcePublicCheck s.publicInput = true := by
      exact (Bool.and_eq_true_iff.mp precheck).2
    exact call_shapes35 s guard width 8 0 store
  · trivial

theorem full_history_table35 {C D : Type} (s : CallInputs21 C D)
    (width : ∀ ready hs i, (s.encodeC2 ready hs i).length = 128) (store : Store)
    (H : Hash) (av : Bytes × State) (read : av ∈ (eval H (honestCallGuarded21 s store)).1) :
    ∃ kind, Shape35 s.publicInput.pubBytes.length kind av.1 :=
  (hoare_eval35 _ _ _ (guarded_shapes35 s width store) H).2 av read

theorem shared_only_statement35 (x : AspisRR.Public) (guard : sourcePublicCheck x = true)
    (kind : Kind35) (a : Bytes) (shape : Shape35 x.pubBytes.length kind a)
    (shared : a = x.pubBytes) : kind = .statement := by
  by_contra different
  exact different_kinds35 x.pubBytes.length (public_guard35 x guard).1 kind .statement a x.pubBytes
    shape (extra_shape35 x guard (.statement x.pubBytes) rfl) different shared

/-- A first touch cannot name an entry already present in its input cache.
This is proved on the actual chronological reader, without a fresh-role law. -/
theorem touch_empty35 {Addr Ans O : Type} [Fintype Addr] (S : Finset Addr) {n : Nat}
    (t : Tree Addr Ans O n) (c : Cache Addr Ans) (u : Fin n → Ans) (sigma : ↥S → Ans)
    (i : Fin n) (a : Addr) (touch : firstTouches30 S t c u sigma i = some a) : c a = none := by
  induction t generalizing c with
  | done o => exact Fin.elim0 i
  | skip t ih =>
    cases i using Fin.cases with
    | zero => simp [firstTouches30] at touch
    | succ i => exact ih c (Fin.tail u) i (by simpa only [firstTouches30,Fin.cons_succ] using touch)
  | ask mode b k ih =>
    let v := if hb : b ∈ S then sigma ⟨b,hb⟩ else (c b).getD (u 0)
    cases i using Fin.cases with
    | zero =>
      simp only [firstTouches30,Fin.cons_zero] at touch
      split_ifs at touch with h
      · cases Option.some.inj touch
        exact h.2
    | succ i =>
      have tail : firstTouches30 S (k v) (Function.update c b (some v)) (Fin.tail u) sigma i = some a := by
        simpa only [firstTouches30,Fin.cons_succ] using touch
      have empty := ih v (Function.update c b (some v)) (Fin.tail u) i tail
      by_cases eq : a = b
      · subst a
        simp at empty
      · simpa [eq] using empty

theorem touch_nonshared35 {Addr Ans O : Type} [Fintype Addr] (S : Finset Addr) {n : Nat}
    (t : Tree Addr Ans O n) (c : Cache Addr Ans) (u : Fin n → Ans) (sigma : ↥S → Ans)
    (i : Fin n) (a : Addr) (touch : firstTouches30 S t c u sigma i = some a) : a ∉ S := by
  induction t generalizing c with
  | done o => exact Fin.elim0 i
  | skip t ih =>
    cases i using Fin.cases with
    | zero => simp [firstTouches30] at touch
    | succ i => exact ih c (Fin.tail u) i (by simpa only [firstTouches30,Fin.cons_succ] using touch)
  | ask mode b k ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [firstTouches30,Fin.cons_zero] at touch
      split_ifs at touch with h
      · cases Option.some.inj touch
        exact h.1
    | succ i => exact ih _ _ _ i (by simpa only [firstTouches30,Fin.cons_succ] using touch)

/-- First-touch provenance includes distinct input addresses, not just
occurrence labels. This is the missing distinction needed for parents. -/
theorem touches_unique35 {Addr Ans O : Type} [Fintype Addr] (S : Finset Addr) {n : Nat}
    (t : Tree Addr Ans O n) (c : Cache Addr Ans) (u : Fin n → Ans) (sigma : ↥S → Ans)
    (i j : Fin n) (a : Addr)
    (ti : firstTouches30 S t c u sigma i = some a)
    (tj : firstTouches30 S t c u sigma j = some a) : i = j := by
  induction t generalizing c with
  | done o => exact Fin.elim0 i
  | skip t ih =>
    cases i using Fin.cases with
    | zero => simp [firstTouches30] at ti
    | succ i =>
      cases j using Fin.cases with
      | zero => simp [firstTouches30] at tj
      | succ j => exact congrArg Fin.succ (ih c (Fin.tail u) i j
          (by simpa only [firstTouches30,Fin.cons_succ] using ti)
          (by simpa only [firstTouches30,Fin.cons_succ] using tj))
  | ask mode b k ih =>
    let v := if hb : b ∈ S then sigma ⟨b,hb⟩ else (c b).getD (u 0)
    have head : firstTouches30 S (.ask mode b k) c u sigma 0 = some a → b = a := by
      intro h
      simp only [firstTouches30,Fin.cons_zero] at h
      split_ifs at h
      · exact Option.some.inj h
    have tail (j : Fin _) (h : firstTouches30 S (.ask mode b k) c u sigma j.succ = some a) :
        firstTouches30 S (k v) (Function.update c b (some v)) (Fin.tail u) sigma j = some a := by
      simpa only [firstTouches30,Fin.cons_succ] using h
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        have empty := touch_empty35 S (k v) (Function.update c b (some v)) (Fin.tail u) sigma j a (tail j tj)
        rw [← head ti] at empty
        simp at empty
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        have empty := touch_empty35 S (k v) (Function.update c b (some v)) (Fin.tail u) sigma i a (tail i ti)
        rw [← head tj] at empty
        simp at empty
      | succ j =>
        exact congrArg Fin.succ (ih v (Function.update c b (some v)) (Fin.tail u) i j (tail i ti) (tail j tj))

/-- Equal whole operands from genuinely different first touches give exactly
AnswerCollision30. No leading event or extra probability charge is substituted. -/
theorem operand_collision35 {Addr Ans O : Type} [Fintype Addr] (S : Finset Addr) {n : Nat}
    (t : Tree Addr Ans O n) (sigma : ↥S → Ans)
    (kind : (Fin n → Ans) → Fin n → Option WholeKind30) (u : Fin n → Ans)
    (i j : Fin n) (a b : Addr) (ki kj : WholeKind30) (different : i ≠ j)
    (ti : firstTouches30 S t (fun _ => none) u sigma i = some a)
    (tj : firstTouches30 S t (fun _ => none) u sigma j = some b)
    (ci : kind u i = some ki) (cj : kind u j = some kj) (same : u i = u j) :
    AnswerCollision30 S t sigma kind u := by
  have ab : a ≠ b := by
    intro eq
    subst b
    exact different (touches_unique35 S t (fun _ => none) u sigma i j a ti tj)
  rcases lt_or_gt_of_ne different with lt | gt
  · exact ⟨i,j,a,b,ki,kj,lt,ab,ti,tj,ci,cj,same⟩
  · exact ⟨j,i,b,a,kj,ki,gt,ab.symm,tj,ti,cj,ci,same.symm⟩

theorem state_split35 (s t : State) (a b : Bytes) :
    bytes s ++ a = bytes t ++ b ↔ s = t ∧ a = b := by
  constructor
  · intro eq
    have same := state_operand35 s t a b eq
    subst t
    exact ⟨rfl,List.append_cancel_left eq⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem prefix_state35 (leading : Bytes) (s t : State) (a b : Bytes)
    (eq : leading ++ bytes s ++ a = leading ++ bytes t ++ b) : s = t ∧ a = b := by
  apply (state_split35 s t a b).mp
  exact List.append_cancel_left (by simpa only [List.append_assoc] using eq)

theorem split_fixed35 (a b c d : Bytes) (width : a.length = c.length)
    (eq : a ++ b = c ++ d) : a = c ∧ b = d := by
  have ht := congrArg (List.take a.length) eq
  have hd := congrArg (List.drop a.length) eq
  have tk : c.take a.length = c := by rw [width,List.take_length]
  have dr : c.drop a.length = [] := by rw [width,List.drop_length]
  simp only [List.take_append,List.take_length,Nat.sub_self,List.take_zero,
    List.append_nil,tk,show a.length-c.length = 0 by omega] at ht
  simp only [List.drop_append,List.drop_length,Nat.sub_self,List.drop_zero,
    List.nil_append,show a.length-c.length = 0 by omega,dr] at hd
  exact ⟨ht,hd⟩

theorem context_inputs35 (d n d' n' : State) :
    contextBytes d n = contextBytes d' n' ↔ d = d' ∧ n = n' := by
  constructor
  · intro eq
    let trailer : Bytes := [0xd1,0x85,0x42,0x4f,0xd5,0xf3,0xda,0xf9,0xdb,0xa4,0x44,0xff,0xed,0xcd,0x8b,0x69]
    have h : bytes d ++ (bytes n ++ trailer) = bytes d' ++ (bytes n' ++ trailer) := by
      exact List.cons.inj (by simpa only [contextBytes,trailer,List.append_assoc,List.cons_append,List.nil_append] using eq) |>.2
    have h0 := (state_split35 d d' _ _).mp h
    have h1 := (state_split35 n n' _ _).mp h0.2
    exact ⟨h0.1,h1.1⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem precommit_inputs35 (p : Bytes) (v v' : Fin 256) (d n d' n' : State) :
    (ExtraFrame.precommit p v d n).address = (ExtraFrame.precommit p v' d' n').address ↔
      v = v' ∧ d = d' ∧ n = n' := by
  constructor
  · intro eq
    have h : [v] ++ contextBytes d n = [v'] ++ contextBytes d' n' := by
      have full : (ascii "UNPROVED:R1:P3:PRIVATE-ATTEMPT" ++ p) ++ ([v] ++ contextBytes d n) =
          (ascii "UNPROVED:R1:P3:PRIVATE-ATTEMPT" ++ p) ++ ([v'] ++ contextBytes d' n') := by
        simpa only [ExtraFrame.address,List.append_assoc] using eq
      exact List.append_cancel_left full
    have hv := List.cons.inj h
    exact ⟨hv.1,(context_inputs35 d n d' n').mp hv.2⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

theorem mask_operand35 (b d n r b' d' n' r' : State)
    (eq : (ExtraFrame.maskSeed b d n r).address = (ExtraFrame.maskSeed b' d' n' r').address) : b = b' :=
  (prefix_state35 (ascii "aspis:state-only:private-mask-seed:v1") b b'
    (contextBytes d n ++ bytes r) (contextBytes d' n' ++ bytes r')
    (by simpa only [ExtraFrame.address,List.append_assoc] using eq)).1

theorem source_operand35 (b d n r b' d' n' r' : State)
    (eq : (ExtraFrame.sourceSeed b d n r).address = (ExtraFrame.sourceSeed b' d' n' r').address) : b = b' :=
  (prefix_state35 (ascii "aspis:state-only:pool-v1:source-seed:v1") b b'
    (contextBytes d n ++ bytes r) (contextBytes d' n' ++ bytes r')
    (by simpa only [ExtraFrame.address,List.append_assoc] using eq)).1

theorem binding_operand35 (b d n b' d' n' : State)
    (eq : (ExtraFrame.attemptBinding b d n).address = (ExtraFrame.attemptBinding b' d' n').address) : b = b' :=
  (prefix_state35 (ascii "aspis:state-only:pool-v1:private-attempt-binding:v1") b b'
    (contextBytes d n ++ descriptor) (contextBytes d' n' ++ descriptor)
    (by simpa only [ExtraFrame.address,List.append_assoc] using eq)).1

theorem dseed_operands35 (b s b' s' : State)
    (eq : (ExtraFrame.dSeed b s).address = (ExtraFrame.dSeed b' s').address) : b = b' ∧ s = s' := by
  have h := prefix_state35 (ascii "aspis:state-only:pool-v1:zero-factor-d-seed:v1")
    b b' (bytes s) (bytes s') (by simpa only [ExtraFrame.address,List.append_assoc] using eq)
  exact ⟨h.1,AspisRR.ReadScope.bytes_injective h.2⟩

theorem expand_inputs35 (source : Bool) (s t : State) (i j : Nat)
    (ib : i < 2^64) (jb : j < 2^64)
    (eq : (ExtraFrame.expand source s i).address = (ExtraFrame.expand source t j).address) : s = t ∧ i = j := by
  have h := prefix_state35 (ascii (if source then "aspis:state-only:profile21:source-expand:v1"
      else "aspis:state-only:private-mask-expand:v1")) s t (le i 8) (le j 8)
    (by simpa only [ExtraFrame.address,List.append_assoc] using eq)
  exact ⟨h.1,ComposeArithmetic17P.le_injective17 8 i j (by convert ib using 1) (by convert jb using 1) h.2⟩

theorem salt_inputs35 (b n seed b' n' seed' : State) (tag tag' : Fin 256) (i j : Nat)
    (ib : i < 2^32) (jb : j < 2^32)
    (eq : (ExtraFrame.salt b n tag i seed).address = (ExtraFrame.salt b' n' tag' j seed').address) :
    b = b' ∧ n = n' ∧ tag = tag' ∧ i = j ∧ seed = seed' := by
  have h0 := prefix_state35 (ascii "aspis:state-only:private-leaf-salt:v1") b b'
    (bytes n ++ [tag] ++ le i 4 ++ bytes seed) (bytes n' ++ [tag'] ++ le j 4 ++ bytes seed')
    (by simpa only [ExtraFrame.address,List.append_assoc] using eq)
  have h1 := (state_split35 n n' ([tag] ++ le i 4 ++ bytes seed) ([tag'] ++ le j 4 ++ bytes seed')).mp
    (by simpa only [List.append_assoc] using h0.2)
  have ht := List.cons.inj h1.2
  have h2 := split_fixed35 (le i 4) (bytes seed) (le j 4) (bytes seed') (by simp [le]) ht.2
  exact ⟨h0.1,h1.1,ht.1,ComposeArithmetic17P.le_injective17 4 i j
    (by convert ib using 1) (by convert jb using 1) h2.1,AspisRR.ReadScope.bytes_injective h2.2⟩

theorem semantic_start_operand35 (x : AspisRR.Public) (s t : State)
    (eq : semanticStartAddress x s = semanticStartAddress x t) : s = t := by
  apply suffix_operand35 s t
    (AspisR1.RawTranscriptFrameBytes.semanticDomain ++ [0] ++
      AspisR1.RawTranscriptFrameBytes.lengthBytes x.pubBytes.length ++ x.pubBytes)
    (AspisR1.RawTranscriptFrameBytes.semanticDomain ++ [0] ++
      AspisR1.RawTranscriptFrameBytes.lengthBytes x.pubBytes.length ++ x.pubBytes)
  simpa only [semanticStartAddress,AspisR1.RawTranscriptFrameBytes.publicInit,List.append_assoc] using eq

theorem opening_start_operand35 (v v' : Fin 256) (s t : State)
    (eq : (OpeningFrame5.start v s).address = (OpeningFrame5.start v' t).address) : s = t := by
  apply suffix_operand35 s t
    (ascii "UNPROVED:R1:PRIVATE-SALTED:P3" ++ [v])
    (ascii "UNPROVED:R1:PRIVATE-SALTED:P3" ++ [v'])
  simpa only [OpeningFrame5.address,List.append_assoc] using eq

/-- Choice selects a kind only inside the finite, disjoint byte census.
No concrete address space or collection of answer functions is enumerated. -/
def kindOf35 (P : Nat) (a : Bytes) : Kind35 :=
  if h : ∃ kind, Shape35 P kind a then h.choose else .statement

theorem kindOf_shape35 (P : Nat) (a : Bytes) (k : Kind35) (h : Shape35 P k a) :
    Shape35 P (kindOf35 P a) a := by
  have ex : ∃ kind, Shape35 P kind a := ⟨k,h⟩
  unfold kindOf35
  rw [dite_eq_left ex]
  exact ex.choose_spec

theorem kindOf_eq35 (P : Nat) (a : Bytes) (k : Kind35)
    (publicWidth : P % 4 = 0) (h : Shape35 P k a) : kindOf35 P a = k := by
  by_contra different
  exact different_kinds35 P publicWidth (kindOf35 P a) k a a
    (kindOf_shape35 P a k h) h different rfl

/-- Whole-operand constructor roles. Squeezes and stream blocks are excluded:
the program decodes their values rather than embedding them unchanged. -/
def wholeKind35 : Kind35 → Option WholeKind30
  | .statement | .maskStream | .dStream | .squeeze => none
  | .precommit | .binding => some .binding
  | .maskSeed | .sourceSeed | .dSeed => some .seed
  | .salt => some .salt
  | .c1 | .c2 | .folded | .parent => some .digest
  | _ => some .transcriptState

/-- Concrete history-dependent whole-kind classifier for the chronological
reader. Shared reads, skips and cache hits have no first-touch cell. -/
def wholeClassifier35 {Addr O : Type} [Fintype Addr] (P : Nat) (byteOf : Addr → Bytes)
    (S : Finset Addr) {n : Nat} (tree : Tree Addr State O n) (sigma : ↥S → State)
    (u : Fin n → State) (i : Fin n) : Option WholeKind30 :=
  (firstTouches30 S tree (fun _ => none) u sigma i).bind
    (fun a => wholeKind35 (kindOf35 P (byteOf a)))

theorem classify_touch35 {Addr O : Type} [Fintype Addr] (P : Nat) (byteOf : Addr → Bytes)
    (S : Finset Addr) {n : Nat} (tree : Tree Addr State O n) (sigma : ↥S → State)
    (u : Fin n → State) (i : Fin n) (a : Addr) (k : Kind35)
    (publicWidth : P % 4 = 0) (shape : Shape35 P k (byteOf a))
    (touch : firstTouches30 S tree (fun _ => none) u sigma i = some a) :
    wholeClassifier35 P byteOf S tree sigma u i = wholeKind35 k := by
  simp only [wholeClassifier35,touch,Option.bind_some,kindOf_eq35 P (byteOf a) k publicWidth shape]

def MemoTree35 {Addr Ans O : Type} : {n : Nat} → Tree Addr Ans O n → Prop
  | _, .done _ => True
  | _, .skip t => MemoTree35 t
  | _, .ask mode _ k => mode = .cache ∧ ∀ v, MemoTree35 (k v)

theorem memo_tree35 {Addr O Z : Type} (encode : Bytes → Addr) (observe : O → Z)
    (cut : Z) (n : Nat) (p : Program Bytes State O) :
    MemoTree35 (observationTree29 encode observe cut n p) := by
  induction n generalizing p with
  | zero => cases p <;> trivial
  | succ n ih =>
    cases p with
    | done o => exact ih (.done o)
    | ask a k => exact ⟨rfl,fun v => ih (k v)⟩

theorem memo_no_alias35 {Addr Ans O : Type} [Fintype Addr] (S : Finset Addr) {n : Nat}
    (t : Tree Addr Ans O n) (memo : MemoTree35 t) (c : Cache Addr Ans)
    (u : Fin n → Ans) (sigma : ↥S → Ans) : (fresh S t c u sigma).aliased = false := by
  induction t generalizing c with
  | done o => rfl
  | skip t ih => exact ih memo c (Fin.tail u)
  | ask mode a k ih =>
    rcases memo with ⟨rfl,hk⟩
    simp only [fresh,show Mode.cache ≠ .renew from (by intro h; cases h),
      decide_false,Bool.and_false,Bool.false_and,Bool.false_or]
    exact ih _ (hk _) _ _

/-- Link a chronological first touch to the answer retained in the FINAL
cache. Intentional cache hits never manufacture a second answer provenance. -/
theorem touch_value35 {Addr Ans O : Type} [Fintype Addr] (S : Finset Addr) {n : Nat}
    (t : Tree Addr Ans O n) (memo : MemoTree35 t) (c : Cache Addr Ans)
    (u : Fin n → Ans) (sigma : ↥S → Ans)
    (hc : ComposeArithmetic25P.SharedCache25 S sigma c)
    (i : Fin n) (a : Addr) (touch : firstTouches30 S t c u sigma i = some a) :
    (fresh S t c u sigma).cache a = some (u i) := by
  induction t generalizing c with
  | done o => exact Fin.elim0 i
  | skip t ih =>
    cases i using Fin.cases with
    | zero => simp [firstTouches30] at touch
    | succ i => exact ih memo c (Fin.tail u) hc i (by simpa only [firstTouches30,Fin.cons_succ] using touch)
  | ask mode b k ih =>
    rcases memo with ⟨rfl,hk⟩
    let v := if hb : b ∈ S then sigma ⟨b,hb⟩ else (c b).getD (u 0)
    let c' := Function.update c b (some v)
    have shared : ComposeArithmetic25P.SharedCache25 S sigma c' :=
      ComposeArithmetic25P.shared_cache_update25 S sigma c hc b v
        (by intro hb; simp [v,hb])
    have tailcache : (fresh S (.ask .cache b k) c u sigma).cache =
        (fresh S (k v) c' (Fin.tail u) sigma).cache := by
      simp only [fresh,show Mode.cache ≠ .renew from (by intro h; cases h),ite_false]
      rfl
    cases i using Fin.cases with
    | zero =>
      have empty := touch_empty35 S (.ask .cache b k) c u sigma 0 a touch
      have priv := touch_nonshared35 S (.ask .cache b k) c u sigma 0 a touch
      have ba : b = a := by
        simp only [firstTouches30,Fin.cons_zero] at touch
        split_ifs at touch
        exact Option.some.inj touch
      subst a
      have vu : v = u 0 := by simp [v,priv,empty]
      rw [tailcache]
      exact ComposeArithmetic25P.fresh_preserves25 S (k v) c' (Fin.tail u) sigma shared
        (memo_no_alias35 S (k v) (hk v) c' (Fin.tail u) sigma) b (u 0) (by simp [c',vu])
    | succ i =>
      rw [tailcache]
      exact ih v (hk v) c' (Fin.tail u) shared i
        (by simpa only [firstTouches30,Fin.cons_succ] using touch)

attribute [local irreducible] Prelude.stream Prelude.sample

theorem prefix_first35 (d : AttemptData) (x : AspisRR.Public) (H : Hash)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    (eval H (prefixExecution9 d x helper padding enc mask)).2.1 =
      (eval H (preludeProgram14m d x)).2 := by
  simp only [prefixExecution9,preludeProgram14m,eval_bind]
  split
  · rfl
  · simp only [eval_bind,eval]

/-- Store provenance for every native attempt, with all refusal/terminal
branches retained. This does not assume a successful semantic prefix. -/
theorem attempt_store35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store) :
    let d := attemptData7 (backbone21 s).data k store
    (eval H (attemptCode21 s k store)).2.store = (eval H (preludeProgram14m d s.publicInput)).2.store := by
  let b := backbone21 s
  let d := attemptData7 b.data k store
  let pad := paddingAt14m H b (padding21 s) d
  let body := eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
    s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5)
  have hb : eval H (attemptCode21 s k store) =
      (body.1,finishAttempt21 s d pad body.1 body.2) := ComposeObligations26P.attempt_body26 H s k store
  dsimp only
  rw [hb]
  change (prefixRun7 d s.publicInput body.1 s.helper pad b.encodeC2 b.maskSum).1.store = _
  rw [prefixRun7_identification9 d s.publicInput s.history H s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5]
  exact congrArg Prelude.Result.store (prefix_first35 d s.publicInput H s.helper pad b.encodeC2 b.maskSum)

theorem material_store35 (H : Hash) (enc : Encoder) (w : Witness) (c : Context)
    (sec : Secrets) (store : Store) : (material H enc w c sec store).store = store := by
  unfold material
  dsimp only
  split
  · rfl
  · split <;> rfl

def nonceStep35 (coins : Coins) (available : Fin 16 → Bool) (nonces : List State) : List State :=
  match getSecrets coins available with
  | .error _ => nonces
  | .ok sec => if sec.nonce ∈ nonces then nonces else nonces ++ [sec.nonce]

theorem nonce_mem35 (store : Store) (nonce : State) :
    (∃ old ∈ store, old.2 = nonce) ↔ nonce ∈ store.map Prod.snd := by
  simp only [List.mem_map]

theorem prelude_nonces35 (d : AttemptData) (x : AspisRR.Public) (H : Hash) :
    (eval H (preludeProgram14m d x)).2.store.map Prod.snd =
      nonceStep35 d.coins d.available (d.store.map Prod.snd) := by
  rw [preludeProgram14m,preludeCode_eval]
  change (prelude ⟨x,d.variant⟩ d.witness d.coins H (eraseEncoder d.encoder) d.available d.store).store.map Prod.snd = _
  unfold prelude nonceStep35
  cases hs : getSecrets d.coins d.available with
  | error os => rfl
  | ok sec =>
    simp only [reserve,nonce_mem35]
    by_cases member : sec.nonce ∈ d.store.map Prod.snd
    · simp only [member,ite_true]
    · simp only [member,ite_false,material_store35,List.map_append,List.map_cons,List.map_nil]

theorem attempt_nonces35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store) :
    (eval H (attemptCode21 s k store)).2.store.map Prod.snd =
      nonceStep35 (s.data k).coins (s.data k).available (store.map Prod.snd) := by
  rw [attempt_store35]
  exact prelude_nonces35 (attemptData7 (backbone21 s).data k store) s.publicInput H

/-- The nonce projection of every threaded store is a public-coin function.
This is bookkeeping for distinct precommit inputs; no environment restriction
or replacement terminal model is added. -/
def nonceHistory35 {C D : Type} (s : CallInputs21 C D) : Nat → List State → Nat → List State
  | _,ns,0 => ns
  | k,ns,n+1 => nonceHistory35 s (k+1) (nonceStep35 (s.data k).coins (s.data k).available ns) n

theorem threaded_nonces35 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (store : Store) (n : Nat) :
    (threadedStore21 H s k store n).map Prod.snd = nonceHistory35 s k (store.map Prod.snd) n := by
  induction n generalizing k store with
  | zero => rfl
  | succ n ih =>
    rw [threadedStore21,ih,nonceHistory35]
    congr 1
    exact attempt_nonces35 H s k store

theorem nonceStep_retains35 (coins : Coins) (available : Fin 16 → Bool) (ns : List State) :
    ns ⊆ nonceStep35 coins available ns := by
  unfold nonceStep35
  cases hs : getSecrets coins available with
  | error os => exact fun _ h => h
  | ok sec =>
    by_cases member : sec.nonce ∈ ns
    · simpa only [member,ite_true] using (show ns ⊆ ns from fun _ h => h)
    · simpa only [member,ite_false] using (List.subset_append_left ns [sec.nonce])

theorem nonceStep_records35 (coins : Coins) (available : Fin 16 → Bool) (ns : List State)
    (sec : Secrets) (ok : getSecrets coins available = .ok sec) :
    sec.nonce ∈ nonceStep35 coins available ns := by
  simp only [nonceStep35,ok]
  split
  · assumption
  · exact List.mem_append_right _ (by simp)

theorem nonceHistory_retains35 {C D : Type} (s : CallInputs21 C D) (k : Nat) (ns : List State) (n : Nat) :
    ns ⊆ nonceHistory35 s k ns n := by
  induction n generalizing k ns with
  | zero => exact fun _ h => h
  | succ n ih => exact List.Subset.trans (nonceStep_retains35 _ _ _) (ih _ _)

theorem nonceHistory_add35 {C D : Type} (s : CallInputs21 C D) (k : Nat) (ns : List State) (a b : Nat) :
    nonceHistory35 s k ns (a+b) = nonceHistory35 s (k+a) (nonceHistory35 s k ns a) b := by
  induction a generalizing k ns with
  | zero => simp only [Nat.zero_add,Nat.add_zero,nonceHistory35]
  | succ a ih =>
    rw [Nat.succ_add,nonceHistory35,ih]
    simpa only [nonceHistory35,Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm 1 a]

/-- Any earlier entered precommit's nonce is already in a later prefix store,
even if the earlier attempt eventually refuses or terminates. -/
theorem earlier_nonce35 {C D : Type} (s : CallInputs21 C D) (ns : List State)
    (i j : Nat) (before : i < j) (sec : Secrets)
    (ok : getSecrets (s.data i).coins (s.data i).available = .ok sec) :
    sec.nonce ∈ nonceHistory35 s 0 ns j := by
  have splitHistory := nonceHistory_add35 s 0 ns (i+1) (j-(i+1))
  have hsum : i+1+(j-(i+1)) = j := by omega
  rw [hsum] at splitHistory
  rw [splitHistory]
  apply nonceHistory_retains35 s _ _ _
  have splitEntry := nonceHistory_add35 s 0 ns i 1
  rw [splitEntry]
  simpa only [nonceHistory35,Nat.zero_add] using
    nonceStep_records35 (s.data i).coins (s.data i).available (nonceHistory35 s 0 ns i) sec ok

theorem active_nonce_distinct35 {C D : Type} (s : CallInputs21 C D) (ns : List State)
    (i j : Nat) (before : i < j) (earlier later : Secrets)
    (old : getSecrets (s.data i).coins (s.data i).available = .ok earlier)
    (fresh : later.nonce ∉ nonceHistory35 s 0 ns j) : earlier.nonce ≠ later.nonce := by
  intro same
  exact fresh (same ▸ earlier_nonce35 s ns i j before earlier old)

theorem active_precommit_distinct35 {C D : Type} (s : CallInputs21 C D) (ns : List State)
    (i j : Nat) (before : i < j) (earlier later : Secrets)
    (old : getSecrets (s.data i).coins (s.data i).available = .ok earlier)
    (fresh : later.nonce ∉ nonceHistory35 s 0 ns j) (digest : State) :
    (ExtraFrame.precommit s.publicInput.pubBytes s.variant digest earlier.nonce).address ≠
      (ExtraFrame.precommit s.publicInput.pubBytes s.variant digest later.nonce).address := by
  intro eq
  exact active_nonce_distinct35 s ns i j before earlier later old fresh
    ((precommit_inputs35 s.publicInput.pubBytes s.variant s.variant digest earlier.nonce digest later.nonce).mp eq).2.2

theorem addresses_done35 {O : Type} (n : Nat) (o : O) :
    ComposeP.addresses n (Program.done o) = ∅ := by
  cases n <;> rfl

theorem address_cover_shapes35 {O : Type} (P : Nat) (Q : O → Prop)
    (n : Nat) (p : Program Bytes State O) (h : Hoare35 P Q p) :
    ∀ a ∈ ComposeP.addresses n p, ∃ kind, Shape35 P kind a := by
  induction n generalizing p with
  | zero => simp [ComposeP.addresses]
  | succ n ih =>
    cases p with
    | done o => simp [ComposeP.addresses]
    | ask a k =>
      intro b hb
      simp only [ComposeP.addresses,Finset.mem_insert,Finset.mem_biUnion,Finset.mem_univ,true_and] at hb
      rcases hb with rfl | ⟨v,hb⟩
      · exact h.1
      · exact ih (k v) (h.2 v) b hb

theorem touch_image35 {Addr O Z : Type} [Fintype Addr] (S : Finset Addr)
    (encode : Bytes → Addr) (observe : O → Z) (cut : Z)
    (n : Nat) (p : Program Bytes State O) (c : Cache Addr State)
    (u : Fin n → State) (sigma : ↥S → State) (i : Fin n) (a : Addr)
    (touch : firstTouches30 S (observationTree29 encode observe cut n p) c u sigma i = some a) :
    ∃ b ∈ ComposeP.addresses n p, encode b = a := by
  induction n generalizing p c with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases p with
    | done o =>
      cases i using Fin.cases with
      | zero => simp [observationTree29,ComposeP.toTree,firstTouches30] at touch
      | succ i =>
        obtain ⟨b,hb,_⟩ := ih (.done o) c (Fin.tail u) i
          (by simpa only [observationTree29,ComposeP.toTree,firstTouches30,Fin.cons_succ] using touch)
        rw [addresses_done35] at hb
        exact (Finset.notMem_empty b hb).elim
    | ask b k =>
      let v := if hb : encode b ∈ S then sigma ⟨encode b,hb⟩ else (c (encode b)).getD (u 0)
      cases i using Fin.cases with
      | zero =>
        have ba : encode b = a := by
          simp only [observationTree29,ComposeP.toTree,firstTouches30,Fin.cons_zero] at touch
          split_ifs at touch
          exact Option.some.inj touch
        refine ⟨b,?_,ba⟩
        simp only [ComposeP.addresses,Finset.mem_insert,eq_self_iff_true,true_or]
      | succ i =>
        obtain ⟨d,hd,deq⟩ := ih (k v) (Function.update c (encode b) (some v)) (Fin.tail u) i
          (by simpa only [observationTree29,ComposeP.toTree,firstTouches30,Fin.cons_succ] using touch)
        refine ⟨d,?_,deq⟩
        simp only [ComposeP.addresses,Finset.mem_insert,Finset.mem_biUnion,Finset.mem_univ,true_and]
        exact Or.inr ⟨v,hd⟩

theorem touch_shape35 {O Z : Type} (P : Nat) (Q : O → Prop) (AD : Finset Bytes)
    [Fintype (↥AD)] (anchor : ↥AD) (S : Finset (↥AD))
    (observe : O → Z) (cut : Z) (n : Nat) (p : Program Bytes State O)
    (h : Hoare35 P Q p) (cover : ComposeP.addresses n p ⊆ AD)
    (u : Fin n → State) (sigma : ↥S → State) (i : Fin n) (a : ↥AD)
    (touch : firstTouches30 S (observationTree29 (ComposeP.recode AD anchor) observe cut n p)
      (fun _ => none) u sigma i = some a) : ∃ kind, Shape35 P kind a.val := by
  obtain ⟨b,hb,eq⟩ := touch_image35 S (ComposeP.recode AD anchor) observe cut n p (fun _ => none) u sigma i a touch
  have bx : (ComposeP.recode AD anchor b).val = b := by
    simp only [ComposeP.recode,dite_eq_left (cover hb)]
  have raw : a.val = b := by rw [← eq,bx]
  rw [raw]
  exact address_cover_shapes35 P Q n p h b hb

section Instance35
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (words : CanonicalWords18 base) (tower : TowerBasis base)
  (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
  (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
  (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
  (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
  (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
  (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)

theorem instance_shapes35 (store : Store) :
    Hoare35 publicInput.pubBytes.length (fun _ => True)
      (honestCallGuarded21 (instance23 pivot g base layout words tower rep ext pre index variant terminal
        data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4
        allocateWeights allocateEvaluation) store) := by
  apply guarded_shapes35 (instance23 pivot g base layout words tower rep ext pre index variant terminal
    data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4
    allocateWeights allocateEvaluation)
  intro ready hs i
  exact c2_encoder_width35 pivot g base layout words tower rep pre index variant domain ready hs i

end Instance35

theorem cache_origin35 {Addr Ans O : Type} [Fintype Addr] (S : Finset Addr) {n : Nat}
    (t : Tree Addr Ans O n) (memo : MemoTree35 t) (c : Cache Addr Ans)
    (u : Fin n → Ans) (sigma : ↥S → Ans)
    (hc : ComposeArithmetic25P.SharedCache25 S sigma c) (a : Addr) (v : Ans)
    (nonshared : a ∉ S) (empty : c a = none) (present : (fresh S t c u sigma).cache a = some v) :
    ∃ i, firstTouches30 S t c u sigma i = some a ∧ u i = v := by
  induction t generalizing c with
  | done o => simp only [fresh,empty,reduceCtorEq] at present
  | skip t ih =>
    obtain ⟨i,hi,hv⟩ := ih memo c (Fin.tail u) hc empty present
    exact ⟨i.succ,by simpa only [firstTouches30,Fin.cons_succ] using hi,hv⟩
  | ask mode b k ih =>
    rcases memo with ⟨rfl,hk⟩
    let w := if hb : b ∈ S then sigma ⟨b,hb⟩ else (c b).getD (u 0)
    let c' := Function.update c b (some w)
    have shared : ComposeArithmetic25P.SharedCache25 S sigma c' :=
      ComposeArithmetic25P.shared_cache_update25 S sigma c hc b w (by intro hb; simp [w,hb])
    have tailcache : (fresh S (.ask .cache b k) c u sigma).cache =
        (fresh S (k w) c' (Fin.tail u) sigma).cache := by
      simp only [fresh,show Mode.cache ≠ .renew from (by intro h; cases h),ite_false]
      rfl
    rw [tailcache] at present
    by_cases same : a = b
    · subst b
      have wv : w = u 0 := by simp [w,nonshared,empty]
      have kept := ComposeArithmetic25P.fresh_preserves25 S (k w) c' (Fin.tail u) sigma shared
        (memo_no_alias35 S (k w) (hk w) c' (Fin.tail u) sigma) a (u 0) (by simp [c',wv])
      refine ⟨0,?_,Option.some.inj (kept.symm.trans present)⟩
      simp only [firstTouches30,Fin.cons_zero]
      rw [if_pos ⟨nonshared,empty⟩]
    · have emp : c' a = none := by simpa [c',same] using empty
      obtain ⟨i,hi,hv⟩ := ih w (hk w) c' (Fin.tail u) shared emp present
      exact ⟨i.succ,by simpa only [firstTouches30,Fin.cons_succ] using hi,hv⟩

theorem touch_hash35 {Addr O : Type} [Fintype Addr] (S : Finset Addr)
    (encode : Bytes → Addr) (n : Nat) (p : Program Bytes State O) (cut : O)
    (u : Fin n → State) (sigma : ↥S → State) (i : Fin n) (a : Addr)
    (touch : firstTouches30 S (observationTree29 encode id cut n p) (fun _ => none) u sigma i = some a) :
    firstTouchHash29 S encode n p cut u sigma a = u i := by
  have value := touch_value35 S (observationTree29 encode id cut n p)
    (memo_tree35 encode id cut n p) (fun _ => none) u sigma (by intro a ha v hv; cases hv) i a touch
  rw [toTree_fresh29] at value
  simp only [firstTouchHash29,PrivacyGame.Chain.complete,value,Option.getD_some]

/-- Collision-free injectivity on the actual cached WHOLE-answer domain.
No global injectivity of Hash (which would be impossible) is assumed. -/
theorem whole_cached_answers35 {Addr O : Type} [Fintype Addr] (P : Nat) (byteOf : Addr → Bytes)
    (S : Finset Addr) {n : Nat} (tree : Tree Addr State O n) (memo : MemoTree35 tree)
    (u : Fin n → State) (sigma : ↥S → State) (publicWidth : P % 4 = 0)
    (a b : Addr) (va vb : State) (ka kb : Kind35) (wa wb : WholeKind30)
    (sa : Shape35 P ka (byteOf a)) (sb : Shape35 P kb (byteOf b))
    (ca : wholeKind35 ka = some wa) (cb : wholeKind35 kb = some wb)
    (pa : a ∉ S) (pb : b ∉ S)
    (ha : (fresh S tree (fun _ => none) u sigma).cache a = some va)
    (hb : (fresh S tree (fun _ => none) u sigma).cache b = some vb)
    (safe : ¬ AnswerCollision30 S tree sigma (wholeClassifier35 P byteOf S tree sigma) u)
    (equal : va = vb) : a = b := by
  obtain ⟨i,ti,vi⟩ := cache_origin35 S tree memo (fun _ => none) u sigma
    (by intro a ha v hv; cases hv) a va pa rfl ha
  obtain ⟨j,tj,vj⟩ := cache_origin35 S tree memo (fun _ => none) u sigma
    (by intro a ha v hv; cases hv) b vb pb rfl hb
  by_contra different
  have ij : i ≠ j := by
    intro eq
    subst j
    exact different (Option.some.inj (ti.symm.trans tj))
  have ci : wholeClassifier35 P byteOf S tree sigma u i = some wa :=
    (classify_touch35 P byteOf S tree sigma u i a ka publicWidth sa ti).trans ca
  have cj : wholeClassifier35 P byteOf S tree sigma u j = some wb :=
    (classify_touch35 P byteOf S tree sigma u j b kb publicWidth sb tj).trans cb
  exact safe (operand_collision35 S tree sigma (wholeClassifier35 P byteOf S tree sigma)
    u i j a b wa wb ij ti tj ci cj (vi.trans (equal.trans vj.symm)))

/-- Data of a reached fixed-tag tree. The salt formula is the source formula;
no salt distinctness or oracle injectivity is a field. -/
structure Forest35 where
  nonce : State
  binding : State
  saltSeed : State
  tag : Fin 256
  payload : Nat → Bytes

def forestSaltAddress35 (f : Forest35) (i : Nat) : Bytes :=
  (ExtraFrame.salt f.binding f.nonce f.tag i f.saltSeed).address

def forestAddress35 (H : Hash) (f : Forest35) : Nat → Nat → Bytes
  | 0,i => saltedLeafAddress f.tag (f.payload i) (H (forestSaltAddress35 f i))
  | l+1,i => nodeAddress (H (forestAddress35 H f l (2*i)))
      (H (forestAddress35 H f l (2*i+1)))

def ForestDomain35 (H : Hash) (D : Set Bytes) (height : Nat) (f : Forest35) : Prop :=
  (∀ i, i < PModel.width height 0 → forestSaltAddress35 f i ∈ D) ∧
  (∀ l, l ≤ height → ∀ i, i < PModel.width height l → forestAddress35 H f l i ∈ D)

theorem width_double35 (h l : Nat) (bound : l < h) :
    PModel.width h l = 2 * PModel.width h (l+1) := by
  have sub : h-l = (h-(l+1))+1 := by omega
  simp only [PModel.width]
  rw [sub,Nat.pow_succ,Nat.mul_comm]

theorem child_bounds35 (h l i : Nat) (bound : l < h) (ib : i < PModel.width h (l+1)) :
    2*i < PModel.width h l ∧ 2*i+1 < PModel.width h l := by
  rw [width_double35 h l bound]
  omega

theorem forest_leaf_key35 (H : Hash) (D : Set Bytes) (height : Nat) (f g : Forest35)
    (hf : ForestDomain35 H D height f) (hg : ForestDomain35 H D height g)
    (injective : Set.InjOn H D) (wordBound : PModel.width height 0 ≤ 2^32)
    (i j : Nat) (ib : i < PModel.width height 0) (jb : j < PModel.width height 0)
    (equal : forestAddress35 H f 0 i = forestAddress35 H g 0 j) :
    f.nonce = g.nonce ∧ f.tag = g.tag ∧ i = j := by
  have salts := leaf_operand35 f.tag g.tag (f.payload i) (g.payload j)
    (H (forestSaltAddress35 f i)) (H (forestSaltAddress35 g j)) equal
  have inputs := injective (hf.1 i ib) (hg.1 j jb) salts
  have h := salt_inputs35 f.binding f.nonce f.saltSeed g.binding g.nonce g.saltSeed f.tag g.tag i j
    (by omega) (by omega) inputs
  exact ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩

/-- Complete forest label injectivity across trees, levels and positions under
injectivity ONLY on the two finite reached forest domains. The premise is
obtained from whole_cached_answers35, not a global Hash assumption. -/
theorem forest_labels35 (H : Hash) (D : Set Bytes) (height : Nat) (f g : Forest35)
    (hf : ForestDomain35 H D height f) (hg : ForestDomain35 H D height g)
    (injective : Set.InjOn H D) (wordBound : PModel.width height 0 ≤ 2^32)
    (l m i j : Nat) (lb : l ≤ height) (mb : m ≤ height)
    (ib : i < PModel.width height l) (jb : j < PModel.width height m)
    (equal : H (forestAddress35 H f l i) = H (forestAddress35 H g m j)) :
    f.nonce = g.nonce ∧ f.tag = g.tag ∧ l = m ∧ i = j := by
  induction l generalizing m i j with
  | zero =>
    have inputs := injective (hf.2 0 lb i ib) (hg.2 m mb j jb) equal
    cases m with
    | zero =>
      have keys := forest_leaf_key35 H D height f g hf hg injective wordBound i j ib jb inputs
      exact ⟨keys.1,keys.2.1,rfl,keys.2.2⟩
    | succ m =>
      have head := congrArg (fun a : Bytes => a[0]?) inputs
      simp only [forestAddress35,saltedLeafAddress,AspisR1.BinMerkle32Leaf.leafInput,
        nodeAddress,List.cons_append,List.nil_append,List.getElem?_cons_zero,Option.some.injEq] at head
      norm_num at head
  | succ l ih =>
    have inputs := injective (hf.2 (l+1) lb i ib) (hg.2 m mb j jb) equal
    cases m with
    | zero =>
      have head := congrArg (fun a : Bytes => a[0]?) inputs
      simp only [forestAddress35,saltedLeafAddress,AspisR1.BinMerkle32Leaf.leafInput,
        nodeAddress,List.cons_append,List.nil_append,List.getElem?_cons_zero,Option.some.injEq] at head
      norm_num at head
    | succ m =>
      have children := (parent_operands35 _ _ _ _).mp inputs
      have li := (child_bounds35 height l i (by omega) ib).1
      have mj := (child_bounds35 height m j (by omega) jb).1
      have keys := ih m (2*i) (2*j) (by omega) (by omega) li mj children.1
      exact ⟨keys.1,keys.2.1,by omega,by omega⟩

/-- A parent input equality already forces equality of both child answers.
Using the left child alone identifies its tree/level/position; both operands
remain exposed in parent_operands35. -/
theorem forest_parent_key35 (H : Hash) (D : Set Bytes) (height : Nat) (f g : Forest35)
    (hf : ForestDomain35 H D height f) (hg : ForestDomain35 H D height g)
    (injective : Set.InjOn H D) (wordBound : PModel.width height 0 ≤ 2^32)
    (l m i j : Nat) (lb : l < height) (mb : m < height)
    (ib : i < PModel.width height (l+1)) (jb : j < PModel.width height (m+1))
    (equal : forestAddress35 H f (l+1) i = forestAddress35 H g (m+1) j) :
    f.nonce = g.nonce ∧ f.tag = g.tag ∧ l = m ∧ i = j := by
  have children := (parent_operands35 _ _ _ _).mp equal
  have keys := forest_labels35 H D height f g hf hg injective wordBound l m (2*i) (2*j)
    (by omega) (by omega) (child_bounds35 height l i lb ib).1 (child_bounds35 height m j mb jb).1 children.1
  exact ⟨keys.1,keys.2.1,keys.2.2.1,by omega⟩

/-- Native-read provenance from agreement with the final cache. The bound is
on this native run; it is not a universal success or fresh-branch hypothesis. -/
theorem native_read_cache35 {Addr O : Type} [Fintype Addr] (S : Finset Addr)
    (encode : Bytes → Addr) (cut : O) (n : Nat) (p : Program Bytes State O)
    (c : Cache Addr State) (u : Fin n → State) (sigma : ↥S → State) (H : Addr → State)
    (hc : ComposeArithmetic25P.SharedCache25 S sigma c)
    (shared : ∀ a (ha : a ∈ S), H a = sigma ⟨a,ha⟩)
    (agrees : ∀ a v, (tapeEval29 S encode id cut n p c u sigma).cache a = some v → H a = v)
    (bound : (eval (fun b => H (encode b)) p).1.length ≤ n) :
    ∀ av ∈ (eval (fun b => H (encode b)) p).1,
      (tapeEval29 S encode id cut n p c u sigma).cache (encode av.1) = some av.2 := by
  induction n generalizing p c with
  | zero =>
    cases p with
    | done o => simp [eval]
    | ask b k => simp only [eval,List.length_cons] at bound; omega
  | succ n ih =>
    cases p with
    | done o => simp [eval]
    | ask b k =>
      let v := if hb : encode b ∈ S then sigma ⟨encode b,hb⟩ else (c (encode b)).getD (u 0)
      let c' := Function.update c (encode b) (some v)
      have shared' : ComposeArithmetic25P.SharedCache25 S sigma c' :=
        ComposeArithmetic25P.shared_cache_update25 S sigma c hc (encode b) v (by intro hb; simp [v,hb])
      have samecache : (tapeEval29 S encode id cut (n+1) (.ask b k) c u sigma).cache =
          (tapeEval29 S encode id cut n (k v) c' (Fin.tail u) sigma).cache := by
        simp only [tapeEval29,ComposeP.tapeEval,mode29,show Mode.cache ≠ .renew from (by intro h; cases h),ite_false]
        rfl
      have present : (tapeEval29 S encode id cut n (k v) c' (Fin.tail u) sigma).cache (encode b) = some v := by
        have h := ComposeArithmetic25P.fresh_preserves25 S (observationTree29 encode id cut n (k v)) c'
          (Fin.tail u) sigma shared' (by rw [toTree_fresh29]; exact never_alias29 _ _ _ _ _ _ _ _ _)
          (encode b) v (by simp [c'])
        simpa only [toTree_fresh29] using h
      have received : H (encode b) = v := agrees (encode b) v (samecache.symm ▸ present)
      have restBound : (eval (fun b => H (encode b)) (k v)).1.length ≤ n := by
        simp only [eval,List.length_cons,received] at bound
        omega
      have tail := ih (k v) c' (Fin.tail u) shared' (by
        intro a w h
        exact agrees a w (samecache.symm ▸ h)) restBound
      intro av read
      simp only [eval,received,List.mem_cons] at read
      rw [samecache]
      rcases read with rfl | read
      · exact present
      · exact tail av read

theorem first_hash_read_cache35 {Addr O : Type} [Fintype Addr] (S : Finset Addr)
    (encode : Bytes → Addr) (cut : O) (n : Nat) (p : Program Bytes State O)
    (u : Fin n → State) (sigma : ↥S → State)
    (bound : (eval (fun b => firstTouchHash29 S encode n p cut u sigma (encode b)) p).1.length ≤ n) :
    ∀ av ∈ (eval (fun b => firstTouchHash29 S encode n p cut u sigma (encode b)) p).1,
      (tapeEval29 S encode id cut n p (fun _ => none) u sigma).cache (encode av.1) = some av.2 := by
  apply native_read_cache35 S encode cut n p (fun _ => none) u sigma
    (firstTouchHash29 S encode n p cut u sigma) (by intro a ha v hv; cases hv) _ _ bound
  · intro a ha
    have hc := ComposeArithmetic25P.fresh_shared_cache25 S (observationTree29 encode id cut n p)
      (fun _ => none) u sigma (by intro a ha v hv; cases hv)
    rw [toTree_fresh29] at hc
    cases cached : (tapeEval29 S encode id cut n p (fun _ => none) u sigma).cache a with
    | none => simp [firstTouchHash29,PrivacyGame.Chain.complete,cached,ha]
    | some v => simpa only [firstTouchHash29,PrivacyGame.Chain.complete,cached,Option.getD_some]
        using hc a ha v cached
  · intro a v h
    simp only [firstTouchHash29,PrivacyGame.Chain.complete,h,Option.getD_some]

theorem eval_address35 {O : Type} (n : Nat) (p : Program Bytes State O) (H : Hash)
    (bound : (eval H p).1.length ≤ n) (av : Bytes × State) (read : av ∈ (eval H p).1) :
    av.1 ∈ ComposeP.addresses n p := by
  induction n generalizing p with
  | zero =>
    have emp : (eval H p).1 = [] := List.length_eq_zero_iff.mp (by omega)
    simp [emp] at read
  | succ n ih =>
    cases p with
    | done o => simp [eval] at read
    | ask b k =>
      simp only [ComposeP.addresses,Finset.mem_insert,Finset.mem_biUnion,Finset.mem_univ,true_and]
      simp only [eval,List.mem_cons] at read
      rcases read with head | read
      · exact Or.inl (congrArg Prod.fst head)
      · have shorter : (eval H (k (H b))).1.length ≤ n := by
          simp only [eval,List.length_cons] at bound
          omega
        exact Or.inr ⟨H b,ih (k (H b)) shorter read⟩

def wholeDomain35 {O : Type} (P : Nat) (AD : Finset Bytes) [Fintype (↥AD)]
    (anchor : ↥AD) (S : Finset (↥AD)) (n : Nat) (p : Program Bytes State O) (cut : O)
    (u : Fin n → State) (sigma : ↥S → State) : Set Bytes :=
  {b | ∃ a : ↥AD, a.val = b ∧ ∃ v k w,
    (tapeEval29 S (ComposeP.recode AD anchor) id cut n p (fun _ => none) u sigma).cache a = some v ∧
    Shape35 P k b ∧ wholeKind35 k = some w}

theorem whole_nonshared35 (x : AspisRR.Public) (guard : sourcePublicCheck x = true)
    (AD : Finset Bytes) (anchor : ↥AD) (statement : x.pubBytes ∈ AD)
    (a : ↥AD) (k : Kind35) (w : WholeKind30)
    (shape : Shape35 x.pubBytes.length k a.val) (whole : wholeKind35 k = some w) :
    a ∉ ({ComposeP.recode AD anchor x.pubBytes} : Finset (↥AD)) := by
  intro shared
  have same := Finset.mem_singleton.mp shared
  have raw : a.val = x.pubBytes := by
    rw [same]
    simp only [ComposeP.recode,dite_eq_left statement]
  have key := shared_only_statement35 x guard k a.val shape raw
  rw [key] at whole
  cases whole

theorem whole_domain_injective35 {O : Type} (x : AspisRR.Public) (guard : sourcePublicCheck x = true)
    (AD : Finset Bytes) [Fintype (↥AD)] (anchor : ↥AD) (statement : x.pubBytes ∈ AD)
    (S : Finset (↥AD)) (sharedSet : S = {ComposeP.recode AD anchor x.pubBytes})
    (n : Nat) (p : Program Bytes State O) (cut : O) (u : Fin n → State) (sigma : ↥S → State)
    (safe : ¬ AnswerCollision30 S (observationTree29 (ComposeP.recode AD anchor) id cut n p)
      sigma (wholeClassifier35 x.pubBytes.length Subtype.val S
        (observationTree29 (ComposeP.recode AD anchor) id cut n p) sigma) u) :
    Set.InjOn (fun b => firstTouchHash29 S (ComposeP.recode AD anchor) n p cut u sigma (ComposeP.recode AD anchor b))
      (wholeDomain35 x.pubBytes.length AD anchor S n p cut u sigma) := by
  rintro a ⟨aa,rfl,va,ka,wa,ha,sa,ca⟩ b ⟨bb,rfl,vb,kb,wb,hb,sb,cb⟩ equal
  have ea : ComposeP.recode AD anchor aa.val = aa := by
    apply Subtype.ext
    simp only [ComposeP.recode,dite_eq_left aa.property]
  have eb : ComposeP.recode AD anchor bb.val = bb := by
    apply Subtype.ext
    simp only [ComposeP.recode,dite_eq_left bb.property]
  have values : va = vb := by
    simpa only [ea,eb,firstTouchHash29,PrivacyGame.Chain.complete,ha,hb,Option.getD_some] using equal
  have pa : aa ∉ S := by
    rw [sharedSet]
    exact whole_nonshared35 x guard AD anchor statement aa ka wa sa ca
  have pb : bb ∉ S := by
    rw [sharedSet]
    exact whole_nonshared35 x guard AD anchor statement bb kb wb sb cb
  have ha' := ha
  have hb' := hb
  rw [← toTree_fresh29] at ha' hb'
  have same := whole_cached_answers35 x.pubBytes.length Subtype.val S
    (observationTree29 (ComposeP.recode AD anchor) id cut n p)
    (memo_tree35 (ComposeP.recode AD anchor) id cut n p) u sigma (public_guard35 x guard).1
    aa bb va vb ka kb wa wb sa sb ca cb pa pb ha' hb' safe values
  exact congrArg Subtype.val same

theorem whole_read_domain35 {O : Type} (P : Nat) (AD : Finset Bytes) [Fintype (↥AD)]
    (anchor : ↥AD) (S : Finset (↥AD)) (n : Nat) (p : Program Bytes State O) (cut : O)
    (u : Fin n → State) (sigma : ↥S → State) (cover : ComposeP.addresses n p ⊆ AD)
    (bound : (eval (fun b => firstTouchHash29 S (ComposeP.recode AD anchor) n p cut u sigma (ComposeP.recode AD anchor b)) p).1.length ≤ n)
    (av : Bytes × State)
    (read : av ∈ (eval (fun b => firstTouchHash29 S (ComposeP.recode AD anchor) n p cut u sigma (ComposeP.recode AD anchor b)) p).1)
    (k : Kind35) (w : WholeKind30) (shape : Shape35 P k av.1) (whole : wholeKind35 k = some w) :
    av.1 ∈ wholeDomain35 P AD anchor S n p cut u sigma := by
  have member := cover (eval_address35 n p _ bound av read)
  have raw : (ComposeP.recode AD anchor av.1).val = av.1 := by simp only [ComposeP.recode,dite_eq_left member]
  refine ⟨ComposeP.recode AD anchor av.1,raw,av.2,k,w,?_,shape,whole⟩
  exact first_hash_read_cache35 S (ComposeP.recode AD anchor) cut n p u sigma bound av read

structure PreludeSource35 (H : Hash) (d : AttemptData) (x : AspisRR.Public) (ready : Ready) where
  sec : Secrets
  nextStore : Store
  raw : Ready
  secrets : getSecrets d.coins d.available = .ok sec
  reservation : reserve (ComposeObligations26P.preludeContext26 H ⟨x,d.variant⟩ sec).digest sec.nonce d.store = some nextStore
  accepted : (material H (eraseEncoder d.encoder) d.witness
    (ComposeObligations26P.preludeContext26 H ⟨x,d.variant⟩ sec) sec nextStore).outcome = .Accepted raw
  retained : finiteReady raw = ready

/-- Full salt functions are retained here; the earlier restrictReady projection
was sufficient for arithmetic but erased the provenance needed by this pass. -/
theorem prelude_source35 (H : Hash) (d : AttemptData) (x : AspisRR.Public) (ready : Ready)
    (accepted : (eval H (preludeProgram14m d x)).2.outcome = .Accepted ready) :
    Nonempty (PreludeSource35 H d x ready) := by
  rw [preludeProgram14m,preludeCode_eval] at accepted
  cases hp : (prelude ⟨x,d.variant⟩ d.witness d.coins H (eraseEncoder d.encoder) d.available d.store).outcome with
  | Rejected why => simp only [finiteResult,finiteOutcome,hp,reduceCtorEq] at accepted
  | Accepted raw =>
    have retained : finiteReady raw = ready := by
      simpa only [finiteResult,finiteOutcome,hp,Outcome.Accepted.injEq] using accepted
    unfold prelude at hp
    cases hs : getSecrets d.coins d.available with
    | error os => simp only [hs] at hp; cases hp
    | ok sec =>
      simp only [hs] at hp
      cases hr : reserve (answer H (.statement x.pubBytes)) sec.nonce d.store with
      | none => simp only [hr,reduceCtorEq] at hp
      | some ns =>
        simp only [hr] at hp
        exact ⟨⟨sec,ns,raw,hs,hr,hp,retained⟩⟩

theorem material_salts35 (H : Hash) (enc : Encoder) (w : Witness) (ctx : Context)
    (sec : Secrets) (store : Store) (raw : Ready)
    (accepted : (material H enc w ctx sec store).outcome = .Accepted raw) :
    (∀ i, raw.c1Salt i = answer H (saltFrame H ctx sec.saltSeed 0x71 i)) ∧
    (∀ i, raw.c2Salt i = answer H (saltFrame H ctx sec.saltSeed 0xf1 i)) := by
  unfold material at accepted
  dsimp only at accepted
  split at accepted
  · contradiction
  · split at accepted
    · contradiction
    · cases accepted
      exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem retained_salts35 (H : Hash) (d : AttemptData) (x : AspisRR.Public) (ready : Ready)
    (q : PreludeSource35 H d x ready) (i : Nat) (bound : i < 2^18) :
    ready.c1Salt i = answer H (saltFrame H (ComposeObligations26P.preludeContext26 H ⟨x,d.variant⟩ q.sec)
      q.sec.saltSeed 0x71 i) ∧
    ready.c2Salt i = answer H (saltFrame H (ComposeObligations26P.preludeContext26 H ⟨x,d.variant⟩ q.sec)
      q.sec.saltSeed 0xf1 i) := by
  have salts := material_salts35 H (eraseEncoder d.encoder) d.witness
    (ComposeObligations26P.preludeContext26 H ⟨x,d.variant⟩ q.sec) q.sec q.nextStore q.raw q.accepted
  have c1 := congrArg (fun r : Ready => r.c1Salt i) q.retained
  have c2 := congrArg (fun r : Ready => r.c2Salt i) q.retained
  simp only [finiteReady,finiteSalts_lookup _ _ _ bound] at c1 c2
  exact ⟨c1.symm.trans (salts.1 i),c2.symm.trans (salts.2 i)⟩

theorem material_salt_frame35 (H : Hash) (enc : Encoder) (w : Witness) (ctx : Context)
    (sec : Secrets) (store : Store) (raw : Ready)
    (accepted : (material H enc w ctx sec store).outcome = .Accepted raw)
    (i : Nat) (bound : i < 2^18) (tag : Fin 256) (tree : tag = 0x71 ∨ tag = 0xf1) :
    saltFrame H ctx sec.saltSeed tag i ∈ (material H enc w ctx sec store).trace := by
  have streams := ComposeArithmetic25P.material_accepted25 H enc w ctx sec store raw accepted
  have hm := streams.1
  have hd := streams.2.1
  simp only [ComposeArithmetic17P.maskSeedOf17] at hm
  simp only [ComposeArithmetic17P.dSeedOf17] at hd
  unfold material
  dsimp only
  rw [hm]
  dsimp only
  rw [hd]
  have saltmem (t : Fin 256) : saltFrame H ctx sec.saltSeed t i ∈ saltTrace H ctx sec.saltSeed t := by
    simp only [saltTrace,List.mem_flatMap,List.mem_range]
    exact ⟨i,bound,by simp⟩
  have suffix : saltFrame H ctx sec.saltSeed tag i ∈
      saltTrace H ctx sec.saltSeed 0x71 ++ saltTrace H ctx sec.saltSeed 0xf1 := by
    rcases tree with rfl | rfl
    · exact List.mem_append_left _ (saltmem 0x71)
    · exact List.mem_append_right _ (saltmem 0xf1)
  dsimp only
  exact List.mem_append_right _ suffix

theorem prelude_salt_read35 (H : Hash) (d : AttemptData) (x : AspisRR.Public) (ready : Ready)
    (q : PreludeSource35 H d x ready) (i : Nat) (bound : i < 2^18)
    (tag : Fin 256) (tree : tag = 0x71 ∨ tag = 0xf1) :
    let frame := saltFrame H (ComposeObligations26P.preludeContext26 H ⟨x,d.variant⟩ q.sec) q.sec.saltSeed tag i
    (frame.address,answer H frame) ∈ (eval H (preludeProgram14m d x)).1 := by
  dsimp only
  rw [preludeProgram14m,preludeCode_eval]
  apply List.mem_map.mpr
  refine ⟨_,?_,rfl⟩
  unfold prelude
  rw [q.secrets]
  dsimp only
  have reservation : reserve (answer H (.statement x.pubBytes)) q.sec.nonce d.store = some q.nextStore := q.reservation
  rw [reservation]
  dsimp only
  exact List.mem_append_right _ (material_salt_frame35 H (eraseEncoder d.encoder) d.witness
    (ComposeObligations26P.preludeContext26 H ⟨x,d.variant⟩ q.sec) q.sec q.nextStore q.raw q.accepted i bound tag tree)

/-- The finite model fold agrees with the byte-addressed forest.  Both
backend equations are address equations, not assumptions about answers. -/
theorem fold_forest35 (x : AspisRR.Public) (H K : Hash) (d : PModel.Input)
    (f : Forest35) (height : Nat)
    (payload : ∀ i, i < PModel.width height 0 → d.payload i = f.payload i)
    (salt : ∀ i, i < PModel.width height 0 → d.salt i = H (forestSaltAddress35 f i))
    (leaf : ∀ p s, K (AspisRR.Repaired.frameAddress x (.leaf 0x71 p s)) = H (saltedLeafAddress f.tag p s))
    (node : ∀ l r, K (AspisRR.Repaired.frameAddress x (.node l r)) = H (nodeAddress l r))
    (l : Nat) (lb : l ≤ height) (i : Nat) (ib : i < PModel.width height l) :
    PModel.foldRow x K d l i = H (forestAddress35 H f l i) := by
  induction l generalizing i with
  | zero =>
    simp only [PModel.foldRow,PModel.leafWord,leaf,payload i ib,salt i ib,forestAddress35]
  | succ l ih =>
    have bounds := child_bounds35 height l i (by omega) ib
    simp only [PModel.foldRow,PModel.parentRow,node,forestAddress35]
    rw [ih (by omega) (2*i) bounds.1,ih (by omega) (2*i+1) bounds.2]

/-- Native C1 interpretation, with no hashing hypothesis. -/
theorem c1_fold_forest35 (x : AspisRR.Public) (H : Hash) (d : PModel.Input)
    (f : Forest35) (height : Nat) (tag : f.tag = 0x71)
    (payload : ∀ i, i < PModel.width height 0 → d.payload i = f.payload i)
    (salt : ∀ i, i < PModel.width height 0 → d.salt i = H (forestSaltAddress35 f i))
    (l : Nat) (lb : l ≤ height) (i : Nat) (ib : i < PModel.width height l) :
    PModel.foldRow x H d l i = H (forestAddress35 H f l i) := by
  apply fold_forest35 x H H d f height payload salt _ _ l lb i ib
  · intro p s
    simp only [AspisRR.Repaired.frameAddress,tag,saltedLeafAddress,AspisR1.BinMerkle32Leaf.leafInput]
  · intro a b
    rfl

theorem c2_fold_forest35 (x : AspisRR.Public) (H : Hash) (d : PModel.Input)
    (f : Forest35) (height : Nat) (tag : f.tag = 0xf1)
    (payload : ∀ i, i < PModel.width height 0 → d.payload i = f.payload i)
    (salt : ∀ i, i < PModel.width height 0 → d.salt i = H (forestSaltAddress35 f i))
    (l : Nat) (lb : l ≤ height) (i : Nat) (ib : i < PModel.width height l) :
    PModel.foldRow x (Semantic.c2Hash H) d l i = H (forestAddress35 H f l i) := by
  apply fold_forest35 x H (Semantic.c2Hash H) d f height payload salt _ _ l lb i ib
  · intro p s
    simp [Semantic.c2Hash,Semantic.c2Address,AspisRR.Repaired.frameAddress,tag,
      saltedLeafAddress,AspisR1.BinMerkle32Leaf.leafInput]
  · intro a b
    simp [Semantic.c2Hash,Semantic.c2Address,AspisRR.Repaired.frameAddress,nodeAddress]

theorem folded_fold_forest35 (x : AspisRR.Public) (H : Hash) (d : PModel.Input)
    (f : Forest35) (height : Nat) (tag : f.tag = 0x72)
    (payload : ∀ i, i < PModel.width height 0 → d.payload i = f.payload i)
    (salt : ∀ i, i < PModel.width height 0 → d.salt i = H (forestSaltAddress35 f i))
    (l : Nat) (lb : l ≤ height) (i : Nat) (ib : i < PModel.width height l) :
    PModel.foldRow x (foldedHash6 H) d l i = H (forestAddress35 H f l i) := by
  apply fold_forest35 x H (foldedHash6 H) d f height payload salt _ _ l lb i ib
  · intro p s
    simp [foldedHash6,foldedAddress6,AspisRR.Repaired.frameAddress,tag,
      saltedLeafAddress,AspisR1.BinMerkle32Leaf.leafInput]
  · intro a b
    simp [foldedHash6,foldedAddress6,AspisRR.Repaired.frameAddress,nodeAddress]


def preludeForest35 (H : Hash) (d : AttemptData) (x : AspisRR.Public)
    (ready : Ready) (q : PreludeSource35 H d x ready) (tag : Fin 256)
    (payload : Nat → Bytes) : Forest35 :=
  ⟨q.sec.nonce,answer H (bindingFrame
      (ComposeObligations26P.preludeContext26 H ⟨x,d.variant⟩ q.sec)),q.sec.saltSeed,tag,payload⟩

theorem prelude_forest_salt35 (H : Hash) (d : AttemptData) (x : AspisRR.Public)
    (ready : Ready) (q : PreludeSource35 H d x ready) (tag : Fin 256)
    (payload : Nat → Bytes) (i : Nat) :
    forestSaltAddress35 (preludeForest35 H d x ready q tag payload) i =
      (saltFrame H (ComposeObligations26P.preludeContext26 H ⟨x,d.variant⟩ q.sec) q.sec.saltSeed tag i).address := by
  rfl

def readDomain35 (trace : List (Bytes × State)) : Set Bytes :=
  {a | ∃ v, (a,v) ∈ trace}

/-- Every node, including every parent, is an actual native C1 read. -/
theorem c1_forest_read35 (H : Hash) (d : AttemptData) (x : AspisRR.Public)
    (ready : Ready) (q : PreludeSource35 H d x ready)
    (l : Nat) (lb : l ≤ 18) (i : Nat) (ib : i < PModel.width 18 l) :
    let f := preludeForest35 H d x ready q 0x71 ready.payload
    (forestAddress35 H f l i,H (forestAddress35 H f l i)) ∈
      (eval H (treeBodyCode3 x (input (nonceId d.coins.1) ready) 18)).1 := by
  dsimp only
  let f := preludeForest35 H d x ready q 0x71 ready.payload
  let ti := input (nonceId d.coins.1) ready
  have salts : ∀ j, j < PModel.width 18 0 → ti.salt j = H (forestSaltAddress35 f j) := by
    intro j jb
    exact (retained_salts35 H d x ready q j (by simpa only [PModel.width,Nat.sub_zero] using jb)).1
  have folds := c1_fold_forest35 x H ti f 18 rfl (fun _ _ => rfl) salts
  cases l with
  | zero =>
    have slot := body_leaf_slot10 x H ti 18 i ib
    have value := folds 0 lb i ib
    have address : AspisRR.Repaired.frameAddress x (.leaf 0x71 (ti.payload i) (ti.salt i)) = forestAddress35 H f 0 i := by
      simp only [forestAddress35,AspisRR.Repaired.frameAddress,salts i ib]
      rfl
    change PModel.leafWord x H ti i = _ at value
    rw [address,value] at slot
    exact List.mem_of_getElem? slot
  | succ l =>
    have bounds := child_bounds35 18 l i (by omega) ib
    have slot := body_node_slot10 x H ti 18 l i (by omega) ib
    rw [folds l (by omega) (2*i) bounds.1,folds l (by omega) (2*i+1) bounds.2,
      folds (l+1) lb i ib] at slot
    change (eval H (treeBodyCode3 x ti 18)).1[_]? =
      some (forestAddress35 H f (l+1) i,H (forestAddress35 H f (l+1) i)) at slot
    exact List.mem_of_getElem? slot

/-- The forest's domain is a finite, actually read source domain. This lemma
includes the native salt reads, not hypothetical distinct salts. -/
theorem c1_source_domain35 (H : Hash) (d : AttemptData) (x : AspisRR.Public)
    (ready : Ready) (q : PreludeSource35 H d x ready) :
    ForestDomain35 H (readDomain35
      ((eval H (preludeProgram14m d x)).1 ++
       (eval H (treeBodyCode3 x (input (nonceId d.coins.1) ready) 18)).1)) 18
      (preludeForest35 H d x ready q 0x71 ready.payload) := by
  constructor
  · intro i ib
    have read := prelude_salt_read35 H d x ready q i
      (by simpa only [PModel.width,Nat.sub_zero] using ib) 0x71 (Or.inl rfl)
    exact ⟨_,List.mem_append_left _ read⟩
  · intro l lb i ib
    exact ⟨_,List.mem_append_right _ (c1_forest_read35 H d x ready q l lb i ib)⟩


/-- Read membership transported through a literal tagged backend. -/
theorem forest_reads35 (x : AspisRR.Public) (H K : Hash) (d : PModel.Input)
    (f : Forest35) (height : Nat) (R : List (Bytes × State))
    (payload : ∀ i, i < PModel.width height 0 → d.payload i = f.payload i)
    (salt : ∀ i, i < PModel.width height 0 → d.salt i = H (forestSaltAddress35 f i))
    (leaf : ∀ p s, K (AspisRR.Repaired.frameAddress x (.leaf 0x71 p s)) = H (saltedLeafAddress f.tag p s))
    (node : ∀ l r, K (AspisRR.Repaired.frameAddress x (.node l r)) = H (nodeAddress l r))
    (leaves : ∀ i, i < PModel.width height 0 →
      (saltedLeafAddress f.tag (d.payload i) (d.salt i),PModel.leafWord x K d i) ∈ R)
    (parents : ∀ l, l < height → ∀ i, i < PModel.width height (l+1) →
      (nodeAddress (PModel.foldRow x K d l (2*i)) (PModel.foldRow x K d l (2*i+1)),
       PModel.foldRow x K d (l+1) i) ∈ R)
    (l : Nat) (lb : l ≤ height) (i : Nat) (ib : i < PModel.width height l) :
    (forestAddress35 H f l i,H (forestAddress35 H f l i)) ∈ R := by
  have folds := fold_forest35 x H K d f height payload salt leaf node
  cases l with
  | zero =>
    have read := leaves i ib
    have value := folds 0 lb i ib
    change PModel.leafWord x K d i = _ at value
    simpa only [value,payload i ib,salt i ib,forestAddress35] using read
  | succ l =>
    have bounds := child_bounds35 height l i (by omega) ib
    have read := parents l (by omega) i ib
    simpa only [folds l (by omega) (2*i) bounds.1,folds l (by omega) (2*i+1) bounds.2,
      folds (l+1) lb i ib,forestAddress35] using read

theorem c2_forest_read35 (H : Hash) (d : AttemptData) (x : AspisRR.Public)
    (ready : Ready) (q : PreludeSource35 H d x ready) (attempt : Nat)
    (hs : List Semantic.Q) (enc : Semantic.EncodeC2)
    (l : Nat) (lb : l ≤ 18) (i : Nat) (ib : i < PModel.width 18 l) :
    let ti := Semantic.c2Input attempt ready hs enc
    let f := preludeForest35 H d x ready q 0xf1 ti.payload
    (forestAddress35 H f l i,H (forestAddress35 H f l i)) ∈
      (eval H (c2Code3 x ti 18)).1 := by
  dsimp only
  let ti := Semantic.c2Input attempt ready hs enc
  let f := preludeForest35 H d x ready q 0xf1 ti.payload
  apply forest_reads35 x H (Semantic.c2Hash H) ti f 18 _ (fun _ _ => rfl) _ _ _ _ _ l lb i ib
  · intro j jb
    exact (retained_salts35 H d x ready q j (by simpa only [PModel.width,Nat.sub_zero] using jb)).2
  · intro p s
    simp [Semantic.c2Hash,Semantic.c2Address,AspisRR.Repaired.frameAddress,
      f,preludeForest35,saltedLeafAddress,AspisR1.BinMerkle32Leaf.leafInput]
  · intro a b
    simp [Semantic.c2Hash,Semantic.c2Address,AspisRR.Repaired.frameAddress,nodeAddress]
  · intro j jb
    exact List.mem_of_getElem? (c2_leaf_slot10 x H ti 18 j jb)
  · intro k kb j jb
    exact List.mem_of_getElem? (c2_node_slot10 x H ti 18 k j kb jb)

theorem c2_source_domain35 (H : Hash) (d : AttemptData) (x : AspisRR.Public)
    (ready : Ready) (q : PreludeSource35 H d x ready) (attempt : Nat)
    (hs : List Semantic.Q) (enc : Semantic.EncodeC2) :
    let ti := Semantic.c2Input attempt ready hs enc
    ForestDomain35 H (readDomain35
      ((eval H (preludeProgram14m d x)).1 ++ (eval H (c2Code3 x ti 18)).1)) 18
      (preludeForest35 H d x ready q 0xf1 ti.payload) := by
  dsimp only
  constructor
  · intro i ib
    have read := prelude_salt_read35 H d x ready q i
      (by simpa only [PModel.width,Nat.sub_zero] using ib) 0xf1 (Or.inr rfl)
    exact ⟨_,List.mem_append_left _ read⟩
  · intro l lb i ib
    exact ⟨_,List.mem_append_right _ (c2_forest_read35 H d x ready q attempt hs enc l lb i ib)⟩


theorem readDomain_mono35 (R T : List (Bytes × State)) (sub : ∀ v ∈ R, v ∈ T) :
    readDomain35 R ⊆ readDomain35 T := by
  rintro a ⟨v,hv⟩
  exact ⟨v,sub (a,v) hv⟩

theorem forest_domain_mono35 (H : Hash) (D E : Set Bytes) (height : Nat) (f : Forest35)
    (sub : D ⊆ E) (domain : ForestDomain35 H D height f) : ForestDomain35 H E height f :=
  ⟨fun i ib => sub (domain.1 i ib),fun l lb i ib => sub (domain.2 l lb i ib)⟩

theorem prefix_reads35 {C D : Type} (H : Hash) (d : AttemptData) (x : AspisRR.Public)
    (history : AspisRR.History) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D) :
    ∀ v ∈ (eval H (honestCode3 (fun _ : Unit => d) () x history helper padding enc mask)).1,
    v ∈ (eval H (honestCode6 (fun _ : Unit => d) () x history helper padding enc mask a4 a5)).1 := by
  intro v hv
  simp only [honestCode6,honestCode4,eval_bind,record_eval]
  exact List.mem_append_left _ (List.mem_append_left _ hv)

theorem tree_body_prefix35 (x : AspisRR.Public) (H : Hash) (d : PModel.Input) (h : Nat) :
    (eval H (treeCode x d h)).1 = (eval H (treeBodyCode3 x d h)).1 ++
      [(AspisRR.Repaired.frameAddress x (.start (PModel.foldRow x H d h 0)),
        H (AspisRR.Repaired.frameAddress x (.start (PModel.foldRow x H d h 0))))] := by
  rw [treeCode_eval,treeCode_eval3]
  simp [PModel.events_exact,bodyEvents3,sreads_append,sreads,SEvent.erase,PVSim.Round23.eventReads]

theorem c1_block_prefix35 (d : AttemptData) (x : AspisRR.Public) (hist : AspisRR.History) (H : Hash)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (r : Ready)
    (accepted : (eval H (preludeProgram14m d x)).2.outcome = .Accepted r) :
    ∃ after,
      (eval H (honestCode3 (fun _ : Unit => d) () x hist helper padding enc mask)).1 =
      (eval H (preludeProgram14m d x)).1 ++
      (eval H (treeBodyCode3 x (input (nonceId d.coins.1) r) 18)).1 ++ after := by
  simp only [preludeProgram14m] at accepted ⊢
  simp only [honestCode3,eval_bind,record_eval,accepted]
  rw [tree_body_prefix35]
  simp only [eval,List.append_nil,List.append_assoc]
  exact ⟨_,rfl⟩

/-- Actual C1 provenance survives every later arithmetic or scanner cut. -/
theorem c1_honest_domain35 {C D : Type} (H : Hash) (d : AttemptData) (x : AspisRR.Public)
    (history : AspisRR.History) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D)
    (ready : Ready) (q : PreludeSource35 H d x ready)
    (accepted : (eval H (preludeProgram14m d x)).2.outcome = .Accepted ready) :
    ForestDomain35 H (readDomain35
      (eval H (honestCode6 (fun _ : Unit => d) () x history helper padding enc mask a4 a5)).1) 18
      (preludeForest35 H d x ready q 0x71 ready.payload) := by
  apply forest_domain_mono35 _ _ _ _ _ _ (c1_source_domain35 H d x ready q)
  apply readDomain_mono35
  obtain ⟨after,eq⟩ := c1_block_prefix35 d x history H helper padding enc mask ready accepted
  intro v hv
  apply prefix_reads35 H d x history helper padding enc mask a4 a5 v
  rw [eq]
  exact List.mem_append_left _ hv

/-- Reachability is defined by the literal retry branch, including the actual
threaded store. It has no success-only restriction. -/
inductive Reached35 {C D : Type} (H : Hash) (s : CallInputs21 C D) :
    Nat → Nat → Store → Nat → Store → Prop where
  | here (n k : Nat) (store : Store) : Reached35 H s (n+1) k store k store
  | next (n k : Nat) (store : Store) (why : Refusal21) (j : Nat) (target : Store)
      (refused : (eval H (attemptCode21 s k store)).2.outcome = .refused why)
      (tail : Reached35 H s n (k+1) (eval H (attemptCode21 s k store)).2.store j target) :
      Reached35 H s (n+1) k store j target

theorem reached_reads35 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (n k : Nat) (store : Store) (j : Nat) (target : Store)
    (reached : Reached35 H s n k store j target) :
    ∀ v ∈ (eval H (attemptCode21 s j target)).1,
      v ∈ (eval H (callCode21 s n k store)).1 := by
  induction reached with
  | here n k store =>
    intro v hv
    simp only [callCode21,eval_bind,record_eval]
    exact List.mem_append_left _ hv
  | next n k store why j target refused tail ih =>
    intro v hv
    simp only [callCode21,eval_bind,record_eval,refused,eval,List.append_nil]
    exact List.mem_append_right _ (ih v hv)

theorem reached_guarded_reads35 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (store : Store) (j : Nat) (target : Store) (precheck : publicPrecheck21 s = true)
    (reached : Reached35 H s 8 0 store j target) :
    ∀ v ∈ (eval H (attemptCode21 s j target)).1,
      v ∈ (eval H (honestCallGuarded21 s store)).1 := by
  simpa only [honestCallGuarded21,precheck,ite_true,honestCall21] using
    reached_reads35 H s 8 0 store j target reached


def foldedForest35 (H : Hash) (ctx : Context) (seed : State) (payload : Nat → Bytes) : Forest35 :=
  ⟨ctx.nonce,answer H (bindingFrame ctx),seed,0x72,payload⟩

def foldedInput35 (H : Hash) (ctx : Context) (seed : State) (attempt : Nat)
    (payload : Nat → Bytes) : PModel.Input :=
  ⟨attempt,payload,answerAt (eval H (saltsCode ctx seed 0x72 (List.range (2^18)))).2.1⟩

theorem folded_forest_read35 (H : Hash) (ctx : Context) (seed : State) (x : AspisRR.Public)
    (attempt : Nat) (payload : Nat → Bytes)
    (l : Nat) (lb : l ≤ 18) (i : Nat) (ib : i < PModel.width 18 l) :
    let ti := foldedInput35 H ctx seed attempt payload
    let f := foldedForest35 H ctx seed payload
    (forestAddress35 H f l i,H (forestAddress35 H f l i)) ∈
      (eval H (foldedTreeCode6 x ti 18)).1 := by
  dsimp only
  let ti := foldedInput35 H ctx seed attempt payload
  let f := foldedForest35 H ctx seed payload
  apply forest_reads35 x H (foldedHash6 H) ti f 18 _ (fun _ _ => rfl) _ _ _ _ _ l lb i ib
  · intro j jb
    exact salt_lookup H ctx seed 0x72 j (by simpa only [PModel.width,Nat.sub_zero] using jb)
  · intro p s
    simp [foldedHash6,foldedAddress6,AspisRR.Repaired.frameAddress,
      f,foldedForest35,saltedLeafAddress,AspisR1.BinMerkle32Leaf.leafInput]
  · intro a b
    simp [foldedHash6,foldedAddress6,AspisRR.Repaired.frameAddress,nodeAddress]
  · intro j jb
    exact List.mem_of_getElem? (folded_leaf_slot10 x H ti 18 j jb)
  · intro k kb j jb
    exact List.mem_of_getElem? (folded_node_slot10 x H ti 18 k j kb jb)

theorem salts_read35 (H : Hash) (ctx : Context) (seed : State) (tag : Fin 256)
    (indices : List Nat) (i : Nat) (member : i ∈ indices) :
    ((saltFrame H ctx seed tag i).address,answer H (saltFrame H ctx seed tag i)) ∈
      (eval H (saltsCode ctx seed tag indices)).1 := by
  rw [saltsCode_eval]
  change _ ∈ (indices.flatMap (fun j => [bindingFrame ctx,saltFrame H ctx seed tag j])).map
    (fun f => (f.address,answer H f))
  exact List.mem_map.mpr ⟨saltFrame H ctx seed tag i,
    List.mem_flatMap.mpr ⟨i,member,by simp⟩,rfl⟩

theorem folded_source_domain35 (H : Hash) (ctx : Context) (seed : State) (x : AspisRR.Public)
    (attempt : Nat) (payload : Nat → Bytes) :
    ForestDomain35 H (readDomain35
      ((eval H (saltsCode ctx seed 0x72 (List.range (2^18)))).1 ++
       (eval H (foldedTreeCode6 x (foldedInput35 H ctx seed attempt payload) 18)).1)) 18
      (foldedForest35 H ctx seed payload) := by
  constructor
  · intro i ib
    have bound : i < 2^18 := by simpa only [PModel.width,Nat.sub_zero] using ib
    have read := salts_read35 H ctx seed 0x72 (List.range (2^18)) i (List.mem_range.mpr bound)
    exact ⟨_,List.mem_append_left _ read⟩
  · intro l lb i ib
    exact ⟨_,List.mem_append_right _ (folded_forest_read35 H ctx seed x attempt payload l lb i ib)⟩


/-- Every salt and tree address is a whole-answer address at the actual width. -/
theorem forest_shapes35 (x : AspisRR.Public) (guard : sourcePublicCheck x = true)
    (H : Hash) (f : Forest35) (height : Nat) (kind : Kind35)
    (leafKind : kind = .c1 ∨ kind = .c2 ∨ kind = .folded)
    (tag : f.tag = if kind = .c1 then 0x71 else if kind = .c2 then 0xf1 else 0x72)
    (width : ∀ i, i < PModel.width height 0 → (f.payload i).length+34 = length35 x.pubBytes.length kind) :
    (∀ i, ∃ k w, Shape35 x.pubBytes.length k (forestSaltAddress35 f i) ∧ wholeKind35 k = some w) ∧
    (∀ l, l ≤ height → ∀ i, i < PModel.width height l →
      ∃ k w, Shape35 x.pubBytes.length k (forestAddress35 H f l i) ∧ wholeKind35 k = some w) := by
  constructor
  · intro i
    exact ⟨.salt,.salt,extra_shape35 x guard (.salt f.binding f.nonce f.tag i f.saltSeed) trivial,rfl⟩
  · intro l lb i ib
    cases l with
    | zero =>
      refine ⟨kind,.digest,?_,?_⟩
      · dsimp only [forestAddress35]
        rw [tag]
        exact leaf_shape35 _ kind _ _ leafKind (width i ib)
      · rcases leafKind with rfl | rfl | rfl <;> rfl
    | succ l =>
      exact ⟨.parent,.digest,parent_shape35 _ _ _,rfl⟩

/-- Final-cache provenance for a whole source subdomain. -/
theorem source_whole_domain35 {O : Type} (P : Nat) (AD : Finset Bytes) [Fintype (↥AD)]
    (anchor : ↥AD) (S : Finset (↥AD)) (n : Nat) (p : Program Bytes State O) (cut : O)
    (u : Fin n → State) (sigma : ↥S → State) (cover : ComposeP.addresses n p ⊆ AD)
    (bound : (eval (fun b => firstTouchHash29 S (ComposeP.recode AD anchor) n p cut u sigma (ComposeP.recode AD anchor b)) p).1.length ≤ n)
    (D : Set Bytes)
    (read : D ⊆ readDomain35 (eval
      (fun b => firstTouchHash29 S (ComposeP.recode AD anchor) n p cut u sigma (ComposeP.recode AD anchor b)) p).1)
    (shape : ∀ a ∈ D, ∃ k w, Shape35 P k a ∧ wholeKind35 k = some w) :
    D ⊆ wholeDomain35 P AD anchor S n p cut u sigma := by
  intro a ha
  obtain ⟨v,hv⟩ := read ha
  obtain ⟨k,w,sk,wk⟩ := shape a ha
  exact whole_read_domain35 P AD anchor S n p cut u sigma cover bound (a,v) hv k w sk wk

/-- Forest membership in the final whole-answer cache, derived from actual
source reads. No oracle-injectivity or salt-uniqueness premise is supplied. -/
theorem forest_whole_domain35 {O : Type} (x : AspisRR.Public) (guard : sourcePublicCheck x = true)
    (AD : Finset Bytes) [Fintype (↥AD)] (anchor : ↥AD) (S : Finset (↥AD))
    (n : Nat) (p : Program Bytes State O) (cut : O) (u : Fin n → State) (sigma : ↥S → State)
    (cover : ComposeP.addresses n p ⊆ AD)
    (bound : (eval (fun b => firstTouchHash29 S (ComposeP.recode AD anchor) n p cut u sigma (ComposeP.recode AD anchor b)) p).1.length ≤ n)
    (f : Forest35) (height : Nat) (kind : Kind35)
    (leafKind : kind = .c1 ∨ kind = .c2 ∨ kind = .folded)
    (tag : f.tag = if kind = .c1 then 0x71 else if kind = .c2 then 0xf1 else 0x72)
    (width : ∀ i, i < PModel.width height 0 → (f.payload i).length+34 = length35 x.pubBytes.length kind)
    (domain : ForestDomain35
      (fun b => firstTouchHash29 S (ComposeP.recode AD anchor) n p cut u sigma (ComposeP.recode AD anchor b))
      (readDomain35 (eval (fun b => firstTouchHash29 S (ComposeP.recode AD anchor) n p cut u sigma (ComposeP.recode AD anchor b)) p).1) height f) :
    ForestDomain35
      (fun b => firstTouchHash29 S (ComposeP.recode AD anchor) n p cut u sigma (ComposeP.recode AD anchor b))
      (wholeDomain35 x.pubBytes.length AD anchor S n p cut u sigma) height f := by
  have shapes := forest_shapes35 x guard
    (fun b => firstTouchHash29 S (ComposeP.recode AD anchor) n p cut u sigma (ComposeP.recode AD anchor b))
    f height kind leafKind tag width
  have lift (a : Bytes) (read : a ∈ readDomain35 (eval
      (fun b => firstTouchHash29 S (ComposeP.recode AD anchor) n p cut u sigma (ComposeP.recode AD anchor b)) p).1)
      (shape : ∃ k w, Shape35 x.pubBytes.length k a ∧ wholeKind35 k = some w) :
      a ∈ wholeDomain35 x.pubBytes.length AD anchor S n p cut u sigma := by
    obtain ⟨v,hv⟩ := read
    obtain ⟨k,w,sk,wk⟩ := shape
    exact whole_read_domain35 x.pubBytes.length AD anchor S n p cut u sigma cover bound (a,v) hv k w sk wk
  exact ⟨fun i ib => lift _ (domain.1 i ib) (shapes.1 i),
    fun l lb i ib => lift _ (domain.2 l lb i ib) (shapes.2 l lb i ib)⟩


theorem accepted_width35 (H : Hash) (d : AttemptData) (x : AspisRR.Public)
    (guard : sourcePublicCheck x = true) (ready : Ready)
    (accepted : (eval H (preludeProgram14m d x)).2.outcome = .Accepted ready) : ready_width35 ready := by
  have width := (hoare_eval35 _ _ _
    (prelude_shapes35 x guard d.variant d.witness d.coins d.encoder d.available d.store) H).1
  change result_width35 (eval H (preludeProgram14m d x)).2 at width
  simpa only [result_width35,accepted] using width

/-- C1's full reached domain is part of the exact native 21 attempt. -/
theorem c1_attempt_domain35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (ready : Ready)
    (q : PreludeSource35 H (attemptData7 (backbone21 s).data k store) s.publicInput ready)
    (accepted : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)).2.outcome = .Accepted ready) :
    ForestDomain35 H (readDomain35 (eval H (attemptCode21 s k store)).1) 18
      (preludeForest35 H (attemptData7 (backbone21 s).data k store) s.publicInput ready q 0x71 ready.payload) := by
  have same := congrArg Prod.fst (ComposeObligations26P.attempt_body26 H s k store)
  dsimp only at same
  rw [same]
  exact c1_honest_domain35 H _ _ _ _ _ _ _ _ _ ready q accepted

/-- Full-call provenance, including an attempt whose later stages refuse. -/
theorem c1_reached_domain35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (k : Nat) (target : Store) (precheck : publicPrecheck21 s = true)
    (reached : Reached35 H s 8 0 store k target) (ready : Ready)
    (q : PreludeSource35 H (attemptData7 (backbone21 s).data k target) s.publicInput ready)
    (accepted : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).2.outcome = .Accepted ready) :
    ForestDomain35 H (readDomain35 (eval H (honestCallGuarded21 s store)).1) 18
      (preludeForest35 H (attemptData7 (backbone21 s).data k target) s.publicInput ready q 0x71 ready.payload) := by
  apply forest_domain_mono35 _ _ _ _ _ _ (c1_attempt_domain35 H s k target ready q accepted)
  exact readDomain_mono35 _ _ (reached_guarded_reads35 H s store k target precheck reached)


theorem reached_threaded35 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (n k : Nat) (store : Store) (j : Nat) (target : Store)
    (reached : Reached35 H s n k store j target) :
    ∃ m, j = k+m ∧ target = threadedStore21 H s k store m := by
  induction reached with
  | here n k store => exact ⟨0,by omega,rfl⟩
  | next n k store why j target refused tail ih =>
    obtain ⟨m,jm,tm⟩ := ih
    refine ⟨m+1,by omega,?_⟩
    simpa only [threadedStore21,attemptAnswers21] using tm

theorem reached_nonces35 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (n k : Nat) (store : Store) (j : Nat) (target : Store)
    (reached : Reached35 H s n k store j target) :
    target.map Prod.snd = nonceHistory35 s k (store.map Prod.snd) (j-k) := by
  obtain ⟨m,jm,rfl⟩ := reached_threaded35 H s n k store j target reached
  rw [jm,Nat.add_sub_cancel_left]
  exact threaded_nonces35 H s k store m

theorem reservation_fresh35 (digest nonce : State) (store nextStore : Store)
    (reserved : reserve digest nonce store = some nextStore) : nonce ∉ store.map Prod.snd := by
  intro member
  have old := (nonce_mem35 store nonce).mpr member
  simp only [reserve,ite_eq_left old,reduceCtorEq] at reserved

theorem reached_nonce_distinct35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (i j : Nat) (target : Store) (before : i < j)
    (reached : Reached35 H s 8 0 store j target) (earlier : Secrets)
    (old : getSecrets (s.data i).coins (s.data i).available = .ok earlier)
    (ready : Ready)
    (q : PreludeSource35 H (attemptData7 (backbone21 s).data j target) s.publicInput ready) :
    earlier.nonce ≠ q.sec.nonce := by
  apply active_nonce_distinct35 s (store.map Prod.snd) i j before earlier q.sec old
  have nonces := reached_nonces35 H s 8 0 store j target reached
  simp only [Nat.sub_zero] at nonces
  rw [← nonces]
  exact reservation_fresh35 _ _ target q.nextStore q.reservation


/-- Unlike an unlabelled existential tree receipt, this decomposition keeps
C2's actual Ready salt function and its received helper answer. -/
theorem semantic_c2_source35 (x : AspisRR.Public) (H : Hash) (attempt : Nat) (coins : Coins)
    (store : Store) (r : Ready) (state : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (sem : Semantic.Success)
    (success : (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).2.outcome = .success sem) :
    ∃ hs before after,
      before.length = 6 ∧
      (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).1 =
        before ++ (eval H (c2Code3 x
          (Semantic.c2Input attempt r hs (fun _ => enc (restrictReady r))) 18)).1 ++ after := by
  simp only [semanticCode,eval_bind,stepCode3_eval] at success ⊢
  split at success
  · simp [eval] at success
  · split at success
    · simp [eval] at success
    · split at success
      · simp [eval] at success
      · split at success
        · simp [eval] at success
        · rename_i hs hpad hlen hsum
          simp only [if_neg hlen,if_neg hsum,eval_bind,eval,List.append_nil]
          refine ⟨hs,
            ereads3 x H (Semantic.step x H state 0 0 []).events ++
              ereads3 x H (Semantic.step x H (Semantic.step x H state 0 0 []).state 1 0 []).events,
            (eval H (rowsCode3 x
              (Semantic.payloads (eval H (c2Code3 x (Semantic.c2Input attempt r hs
                (fun _ => enc (restrictReady r))) 18)).2.1 (mask (restrictReady r) hs))
              2 13 (Semantic.step x H (Semantic.step x H state 0 0 []).state 1 0 []).state)).1,?_,?_⟩
          · simp [ereads3,Semantic.step,Semantic.query,PreludeJoin.eventReads,SEvent.erase,
              PVSim.Round23.eventReads]
          · simp only [eval_bind,eval,List.append_nil,List.append_assoc]


theorem label_injective35 (r t : Nat) (rb : r < 40) (tb : t < 40)
    (equal : AspisR1.RawTranscriptFrameBytes.label r = AspisR1.RawTranscriptFrameBytes.label t) : r = t := by
  have vals := congrArg Fin.val equal
  simp only [AspisR1.RawTranscriptFrameBytes.label] at vals
  omega

/-- Row labels, not just domain tags, distinguish equal-width semantic rows. -/
theorem semantic_row35 (s t : State) (r q : Nat) (tag tag' : Fin 256) (p p' : Bytes)
    (rb : r < 27) (qb : q < 27)
    (equal : semanticAbsorbAddress s r tag p = semanticAbsorbAddress t q tag' p') : r = q := by
  have marks := congrArg (fun a : Bytes => a[33]?) equal
  rw [(semantic_marker35 s r tag p).2,(semantic_marker35 t q tag' p').2] at marks
  exact label_injective35 r q (by omega) (by omega) (Option.some.inj marks)

theorem opening_row35 (s t : State) (r q : Nat) (p p' : Bytes)
    (rb : r < 40) (qb : q < 40)
    (equal : (OpeningFrame5.absorb s r p).address = (OpeningFrame5.absorb t q p').address) : r = q := by
  have marks := congrArg (fun a : Bytes => a[33]?) equal
  have label (v : State) (row : Nat) (ps : Bytes) :
      (OpeningFrame5.absorb v row ps).address[33]? = some (AspisR1.RawTranscriptFrameBytes.label row) := by
    simp only [OpeningFrame5.address,List.append_assoc]
    rw [show 33 = 32+1 from rfl,after_state_index35]
    rfl
  have left := label s r p
  have right := label t q p'
  rw [left,right] at marks
  exact label_injective35 r q rb qb (Option.some.inj marks)

/-- A symbolic advance orbit. No concrete 32-byte recurrence is evaluated. -/
def advanceOrbit35 (H : Hash) (seed : State) : Nat → State
  | 0 => seed
  | n+1 => H (advanceInput (advanceOrbit35 H seed n))

def OrbitDomain35 (H : Hash) (D : Set Bytes) (root : Bytes) (cap : Nat) : Prop :=
  root ∈ D ∧ ∀ i, i < cap → advanceInput (advanceOrbit35 H (H root) i) ∈ D

/-- A finite advance orbit cannot cycle back into an absorb, or merge with a
different rooted orbit, off whole-answer collisions. -/
theorem orbit_injective35 (H : Hash) (D : Set Bytes) (root other : Bytes) (cap : Nat)
    (hd : OrbitDomain35 H D root cap) (he : OrbitDomain35 H D other cap)
    (injective : Set.InjOn H D) (rootWidth : root.length ≠ 33) (otherWidth : other.length ≠ 33)
    (i j : Nat) (ib : i ≤ cap) (jb : j ≤ cap)
    (equal : advanceOrbit35 H (H root) i = advanceOrbit35 H (H other) j) : root = other ∧ i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨injective hd.1 he.1 equal,rfl⟩
    | succ j =>
      have inputs := injective hd.1 (he.2 j (by omega)) equal
      have widths := congrArg List.length inputs
      exact (rootWidth (widths.trans (phase_lengths35 _).2.1)).elim
  | succ i ih =>
    cases j with
    | zero =>
      have inputs := injective (hd.2 i (by omega)) he.1 equal
      have widths := congrArg List.length inputs
      exact (otherWidth (widths.symm.trans (phase_lengths35 _).2.1)).elim
    | succ j =>
      have inputs := injective (hd.2 i (by omega)) (he.2 j (by omega)) equal
      have previous := advance_operand35 _ _ inputs
      have result := ih j (by omega) (by omega) previous
      exact ⟨result.1,congrArg Nat.succ result.2⟩


theorem orbit_shift35 (H : Hash) (seed : State) (i : Nat) :
    advanceOrbit35 H (H (advanceInput seed)) i = advanceOrbit35 H seed (i+1) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [advanceOrbit35,ih]

/-- Actual scanner reads, including blocks after the scanner could already
have collected its positions. The source asks all eight pairs. -/
theorem pairs_advance_read35 (H : Hash) (cap : Nat) (seed : State) (i : Nat) (bound : i < cap) :
    (advanceInput (advanceOrbit35 H seed i),advanceOrbit35 H seed (i+1)) ∈
      (eval H (pairsCode5 cap seed)).1 := by
  induction cap generalizing seed i with
  | zero => omega
  | succ cap ih =>
    simp only [pairsCode5,eval,eval_bind,List.append_nil]
    cases i with
    | zero =>
      exact List.mem_cons_of_mem _ (List.mem_cons_self)
    | succ i =>
      have read := ih (H (advanceInput seed)) i (by omega)
      rw [orbit_shift35,orbit_shift35] at read
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ read)

theorem pairs_squeeze_read35 (H : Hash) (cap : Nat) (seed : State) (i : Nat) (bound : i < cap) :
    (challengeInput (advanceOrbit35 H seed i),H (challengeInput (advanceOrbit35 H seed i))) ∈
      (eval H (pairsCode5 cap seed)).1 := by
  induction cap generalizing seed i with
  | zero => omega
  | succ cap ih =>
    simp only [pairsCode5,eval,eval_bind,List.append_nil]
    cases i with
    | zero => exact List.mem_cons_self
    | succ i =>
      have read := ih (H (advanceInput seed)) i (by omega)
      rw [orbit_shift35] at read
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ read)

theorem query_orbit_domain35 (H : Hash) (s : State) (payload : Bytes) :
    OrbitDomain35 H (readDomain35 (eval H (queryCode5 s payload)).1)
      (OpeningFrame5.absorb s 31 payload).address 8 := by
  constructor
  · exact ⟨_,List.mem_cons_self⟩
  · intro i ib
    have read := pairs_advance_read35 H 8 (H (OpeningFrame5.absorb s 31 payload).address) i ib
    exact ⟨_,List.mem_cons_of_mem _ (by simpa only [queryCode5,eval,eval_bind,List.append_nil] using read)⟩


/-- Symbolic two-builder prefix transport. The salt program is abstract:
checking this lemma never evaluates a concrete 262144-iteration loop. -/
theorem salts_tree_prefix_reads35 {O : Type} (H : Hash) (x : AspisRR.Public)
    (attempt : Nat) (payload : Nat → Bytes)
    (p : Program Bytes State (List State × Prelude.Trace))
    (tail : (List (Bytes × State) × (List State × Prelude.Trace)) →
      (State × List SEvent) → Program Bytes State O) :
    ∀ v ∈ (eval H p).1 ++
      (eval H (foldedTreeCode6 x ⟨attempt,payload,answerAt (eval H p).2.1⟩ 18)).1,
      v ∈ (eval H (bind (record p) fun salts =>
        bind (foldedTreeCode6 x ⟨attempt,payload,answerAt salts.2.1⟩ 18) (tail salts))).1 := by
  intro v hv
  simp only [eval_bind,record_eval]
  rw [List.mem_append] at hv ⊢
  rcases hv with hp | ht
  · exact Or.inl hp
  · exact Or.inr (List.mem_append_left _ ht)

/-- The folded domain remains reached even if query scanning subsequently
fails; the only premise is the allocation branch entering this builder. -/
theorem folded_after_alpha_domain35 {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (attempt : Nat) (ctx : Context) (seed : State)
    (q w : Vector5 1024) (o : OpeningResult6) (b0 : Block5) (word : Vector5 (2^18))
    (allocated : a.evaluate (a.fold q (ordinarySample5 b0.squeezed) false) = some word) :
    ForestDomain35 H (readDomain35 (eval H (afterAlpha06 a m x attempt ctx seed q w o b0)).1) 18
      (foldedForest35 H ctx seed (fun i => (foldedPayload5 a word i).1)) := by
  apply forest_domain_mono35 _ _ _ _ _ _
    (folded_source_domain35 H ctx seed x attempt (fun i => (foldedPayload5 a word i).1))
  apply readDomain_mono35
  intro v hv
  simp only [afterAlpha06,allocated]
  exact salts_tree_prefix_reads35 H x attempt (fun i => (foldedPayload5 a word i).1)
    (saltsCode ctx seed 0x72 (List.range (2^18))) _ v hv


theorem c2_semantic_domain35 (H : Hash) (d : AttemptData) (x : AspisRR.Public)
    (ready : Ready) (q : PreludeSource35 H d x ready) (attempt : Nat) (coins : Coins)
    (store : Store) (state : State) (prior : List EEvent) (helper : Semantic.Helper)
    (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (sem : Semantic.Success)
    (success : (eval H (semanticCode x attempt coins store ready state prior helper pad enc mask)).2.outcome = .success sem) :
    ∃ hs, ForestDomain35 H (readDomain35
      ((eval H (preludeProgram14m d x)).1 ++
       (eval H (semanticCode x attempt coins store ready state prior helper pad enc mask)).1)) 18
      (preludeForest35 H d x ready q 0xf1
        (Semantic.c2Input attempt ready hs (fun _ => enc (restrictReady ready))).payload) := by
  obtain ⟨hs,before,after,_,eq⟩ := semantic_c2_source35 x H attempt coins store ready state prior helper pad enc mask sem success
  refine ⟨hs,?_⟩
  apply forest_domain_mono35 _ _ _ _ _ _
    (c2_source_domain35 H d x ready q attempt hs (fun _ => enc (restrictReady ready)))
  apply readDomain_mono35
  intro v hv
  rw [List.mem_append] at hv ⊢
  rcases hv with hp | ht
  · exact Or.inl hp
  · right
    rw [eq,List.append_assoc]
    exact List.mem_append_right _ (List.mem_append_left _ ht)

/-- The exact continuation selected by the native accepted C1 prefix. -/
def semanticProgram35 (H : Hash) (d : AttemptData) (x : AspisRR.Public) (ready : Ready)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :=
  let p := (eval H (preludeProgram14m d x)).2
  let t := (eval H (treeCode x (input (nonceId d.coins.1) ready) 18)).2
  semanticCode x (nonceId d.coins.1) d.coins p.store ready (lastState3 t)
    (p.trace.map EEvent.read ++ t.events.map (fun e => .structured (relocate p.trace.length e)))
    helper (Semantic.applyPadding padding) enc mask

theorem c2_honest_domain35 {C D : Type} (H : Hash) (d : AttemptData) (x : AspisRR.Public)
    (history : AspisRR.History) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D)
    (ready : Ready) (q : PreludeSource35 H d x ready)
    (accepted : (eval H (preludeProgram14m d x)).2.outcome = .Accepted ready)
    (sem : Semantic.Success)
    (success : (eval H (semanticProgram35 H d x ready helper padding enc mask)).2.outcome = .success sem) :
    ∃ hs, ForestDomain35 H (readDomain35
      (eval H (honestCode6 (fun _ : Unit => d) () x history helper padding enc mask a4 a5)).1) 18
      (preludeForest35 H d x ready q 0xf1
        (Semantic.c2Input (nonceId d.coins.1) ready hs (fun _ => enc (restrictReady ready))).payload) := by
  obtain ⟨hs,domain⟩ := c2_semantic_domain35 H d x ready q (nonceId d.coins.1) d.coins
    (eval H (preludeProgram14m d x)).2.store
    (lastState3 (eval H (treeCode x (input (nonceId d.coins.1) ready) 18)).2)
    _ helper (Semantic.applyPadding padding) enc mask sem success
  refine ⟨hs,?_⟩
  apply forest_domain_mono35 _ _ _ _ _ _ domain
  apply readDomain_mono35
  intro v hv
  apply prefix_reads35 H d x history helper padding enc mask a4 a5 v
  simp only [preludeProgram14m] at accepted
  simp only [honestCode3,eval_bind,record_eval,accepted,eval,List.append_nil]
  rw [List.mem_append] at hv
  rcases hv with hp | ht
  · exact List.mem_append_left _ hp
  · exact List.mem_append_right _ (List.mem_append_right _ ht)


/-- Finite address support of the actual guarded source, with its one shared
public statement retained even on a zero-read entropy branch. -/
def sourceAddresses35 {C D : Type} (s : CallInputs21 C D) (store : Store) : Finset Bytes :=
  insert s.publicInput.pubBytes (ComposeP.addresses 28427056 (honestCallGuarded21 s store))

def sourceAnchor35 {C D : Type} (s : CallInputs21 C D) (store : Store) : ↥(sourceAddresses35 s store) :=
  ⟨s.publicInput.pubBytes,Finset.mem_insert_self _ _⟩

def sourceShared35 {C D : Type} (s : CallInputs21 C D) (store : Store) : Finset (↥(sourceAddresses35 s store)) :=
  {sourceAnchor35 s store}

def sourceHash35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State) : Hash :=
  fun b => firstTouchHash29 (sourceShared35 s store)
    (ComposeP.recode (sourceAddresses35 s store) (sourceAnchor35 s store)) 28427056
    (honestCallGuarded21 s store) cut u sigma
    (ComposeP.recode (sourceAddresses35 s store) (sourceAnchor35 s store) b)

def sourceBad35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State) : Prop :=
  let tree := observationTree29 (ComposeP.recode (sourceAddresses35 s store) (sourceAnchor35 s store))
    id cut 28427056 (honestCallGuarded21 s store)
  AnswerCollision30 (sourceShared35 s store) tree sigma
    (wholeClassifier35 s.publicInput.pubBytes.length Subtype.val (sourceShared35 s store) tree sigma) u

def sourceWhole35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State) : Set Bytes :=
  wholeDomain35 s.publicInput.pubBytes.length (sourceAddresses35 s store) (sourceAnchor35 s store)
    (sourceShared35 s store) 28427056 (honestCallGuarded21 s store) cut u sigma

theorem source_cover35 {C D : Type} (s : CallInputs21 C D) (store : Store) :
    ComposeP.addresses 28427056 (honestCallGuarded21 s store) ⊆ sourceAddresses35 s store :=
  Finset.subset_insert _ _

theorem source_injective35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (safe : ¬ sourceBad35 s store cut u sigma) :
    Set.InjOn (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma) := by
  apply whole_domain_injective35 s.publicInput guard (sourceAddresses35 s store) (sourceAnchor35 s store)
    (Finset.mem_insert_self _ _) (sourceShared35 s store) _ 28427056
    (honestCallGuarded21 s store) cut u sigma safe
  have member : s.publicInput.pubBytes ∈ sourceAddresses35 s store := Finset.mem_insert_self _ _
  simp only [sourceShared35,ComposeP.recode,dite_eq_left member]
  rfl


theorem width_word_bound35 (height : Nat) (bound : height ≤ 32) :
    PModel.width height 0 ≤ 2^32 := by
  simpa only [PModel.width,Nat.sub_zero] using Nat.pow_le_pow_right (by decide : 0 < 2) bound

theorem source_c1_domain35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (ready : Ready)
    (q : PreludeSource35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data k target) s.publicInput ready)
    (accepted : (eval (sourceHash35 s store cut u sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).2.outcome = .Accepted ready) :
    ForestDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma) 18
      (preludeForest35 (sourceHash35 s store cut u sigma)
        (attemptData7 (backbone21 s).data k target) s.publicInput ready q 0x71 ready.payload) := by
  let H := sourceHash35 s store cut u sigma
  have width := accepted_width35 H _ s.publicInput guard ready accepted
  exact forest_whole_domain35 s.publicInput guard
    (sourceAddresses35 s store) (sourceAnchor35 s store) (sourceShared35 s store)
    28427056 (honestCallGuarded21 s store) cut u sigma (source_cover35 s store)
    (read_counts21 H s store).2 _ 18 .c1 (Or.inl rfl) (by simp [preludeForest35])
    (by intro i ib; simpa only [preludeForest35,length35,width i] using (show 480+34 = 514 from rfl))
    (c1_reached_domain35 H s store k target precheck reached ready q accepted)

/-- Native full-history C1 label separation. All domain and first-touch
premises are discharged by the source program above. -/
theorem source_c1_labels35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (a b : Nat) (sa sb : Store)
    (ra : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a sa)
    (rb : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store b sb)
    (va vb : Ready)
    (qa : PreludeSource35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data a sa) s.publicInput va)
    (qb : PreludeSource35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data b sb) s.publicInput vb)
    (aa : (eval (sourceHash35 s store cut u sigma) (preludeProgram14m (attemptData7 (backbone21 s).data a sa) s.publicInput)).2.outcome = .Accepted va)
    (ab : (eval (sourceHash35 s store cut u sigma) (preludeProgram14m (attemptData7 (backbone21 s).data b sb) s.publicInput)).2.outcome = .Accepted vb)
    (l m i j : Nat) (lb : l ≤ 18) (mb : m ≤ 18)
    (ib : i < PModel.width 18 l) (jb : j < PModel.width 18 m)
    (equal :
      sourceHash35 s store cut u sigma (forestAddress35 (sourceHash35 s store cut u sigma)
        (preludeForest35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data a sa) s.publicInput va qa 0x71 va.payload) l i) =
      sourceHash35 s store cut u sigma (forestAddress35 (sourceHash35 s store cut u sigma)
        (preludeForest35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data b sb) s.publicInput vb qb 0x71 vb.payload) m j)) :
    a = b ∧ l = m ∧ i = j := by
  let H := sourceHash35 s store cut u sigma
  have labels := forest_labels35 H (sourceWhole35 s store cut u sigma) 18 _ _
    (source_c1_domain35 s store cut u sigma guard precheck a sa ra va qa aa)
    (source_c1_domain35 s store cut u sigma guard precheck b sb rb vb qb ab)
    (source_injective35 s store cut u sigma guard safe) (width_word_bound35 18 (by omega)) l m i j lb mb ib jb equal
  have sameNonce : qa.sec.nonce = qb.sec.nonce := labels.1
  have sameAttempt : a = b := by
    rcases lt_trichotomy a b with before | same | after
    · exact (reached_nonce_distinct35 H s store a b sb before rb qa.sec qa.secrets vb qb sameNonce).elim
    · exact same
    · exact (reached_nonce_distinct35 H s store b a sa after ra qb.sec qb.secrets va qa sameNonce.symm).elim
  exact ⟨sameAttempt,labels.2.2.1,labels.2.2.2⟩


theorem c2_attempt_domain35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (ready : Ready) (q : PreludeSource35 H (attemptData7 (backbone21 s).data k store) s.publicInput ready)
    (accepted : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)).2.outcome = .Accepted ready)
    (sem : Semantic.Success)
    (success : (eval H (semanticProgram35 H (attemptData7 (backbone21 s).data k store) s.publicInput ready s.helper
      (paddingAt14m H (backbone21 s) (padding21 s) (attemptData7 (backbone21 s).data k store))
      (backbone21 s).encodeC2 (backbone21 s).maskSum)).2.outcome = .success sem) :
    ∃ hs, ForestDomain35 H (readDomain35 (eval H (attemptCode21 s k store)).1) 18
      (preludeForest35 H (attemptData7 (backbone21 s).data k store) s.publicInput ready q 0xf1
        (Semantic.c2Input (nonceId (s.data k).coins.1) ready hs
          (fun _ => (backbone21 s).encodeC2 (restrictReady ready))).payload) := by
  obtain ⟨hs,domain⟩ := c2_honest_domain35 H _ _ s.history s.helper _
    (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4 (backbone21 s).arith5
    ready q accepted sem success
  refine ⟨hs,?_⟩
  have same := congrArg Prod.fst (ComposeObligations26P.attempt_body26 H s k store)
  dsimp only at same
  rw [same]
  exact domain

theorem c2_reached_domain35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (k : Nat) (target : Store) (precheck : publicPrecheck21 s = true)
    (reached : Reached35 H s 8 0 store k target) (ready : Ready)
    (q : PreludeSource35 H (attemptData7 (backbone21 s).data k target) s.publicInput ready)
    (accepted : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).2.outcome = .Accepted ready)
    (sem : Semantic.Success)
    (success : (eval H (semanticProgram35 H (attemptData7 (backbone21 s).data k target) s.publicInput ready s.helper
      (paddingAt14m H (backbone21 s) (padding21 s) (attemptData7 (backbone21 s).data k target))
      (backbone21 s).encodeC2 (backbone21 s).maskSum)).2.outcome = .success sem) :
    ∃ hs, ForestDomain35 H (readDomain35 (eval H (honestCallGuarded21 s store)).1) 18
      (preludeForest35 H (attemptData7 (backbone21 s).data k target) s.publicInput ready q 0xf1
        (Semantic.c2Input (nonceId (s.data k).coins.1) ready hs
          (fun _ => (backbone21 s).encodeC2 (restrictReady ready))).payload) := by
  obtain ⟨hs,domain⟩ := c2_attempt_domain35 H s k target ready q accepted sem success
  refine ⟨hs,?_⟩
  apply forest_domain_mono35 _ _ _ _ _ _ domain
  exact readDomain_mono35 _ _ (reached_guarded_reads35 H s store k target precheck reached)


theorem bind_tail_reads35 {A B : Type} (H : Hash) (p : Program Bytes State A)
    (f : A → Program Bytes State B) :
    ∀ v ∈ (eval H (f (eval H p).2)).1, v ∈ (eval H (bind p f)).1 := by
  intro v hv
  rw [eval_bind]
  exact List.mem_append_right _ hv

/-- Earlier received opening blocks, before any folded salt/tree work. -/
def openingStem35 {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (variant : Fin 256) (semanticState : State) : Vector5 1024 × Block5 × OpeningResult6 :=
  let m := restrictMaterial5 m
  let start := (OpeningFrame5.start variant semanticState).address
  let g := blockAnswers5 H (H start) 27 (a.encode (a.y1 (a.columns m) m.z1)).1
  let q := a.batch (a.columns m) (gammaSample5 g.squeezed)
  let k := blockAnswers5 H g.advanced 28 (a.encode (fun _ : Fin 1 => a.inactive q m)).1
  (q,k,{emptyOpening6 .success with start := [(start,H start)],first := [g,k]})

def openingB035 {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (variant : Fin 256) (semanticState : State) (w : Vector5 1024) : Block5 :=
  let stem := openingStem35 H a m variant semanticState
  blockAnswers5 H stem.2.1.advanced 29 (a.encode (a.round stem.1 w)).1

attribute [local irreducible] afterAlpha06

theorem opening_after_alpha_reads35 {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (variant : Fin 256) (semanticState : State) (attempt : Nat)
    (ctx : Context) (seed : State) (w : Vector5 1024) (supported : variant = 2)
    (weights : a.weights (restrictMaterial5 m)
      (ordinarySample5 (openingStem35 H a m variant semanticState).2.1.squeezed) = some w) :
    ∀ v ∈ (eval H (afterAlpha06 a (restrictMaterial5 m) x attempt ctx seed
      (openingStem35 H a m variant semanticState).1 w
      (openingStem35 H a m variant semanticState).2.2 (openingB035 H a m variant semanticState w))).1,
      v ∈ (eval H (openingCode a m x variant semanticState attempt ctx seed)).1 := by
  intro v hv
  simp only [openingCode,show ¬ variant ≠ 2 by simpa using supported,ite_false,
    eval,eval_bind,blockCode5_eval]
  simp only [openingStem35] at weights
  rw [weights]
  simp only [eval_bind,blockCode5_eval]
  exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hv)))


theorem source_c2_domain35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (ready : Ready)
    (q : PreludeSource35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data k target) s.publicInput ready)
    (accepted : (eval (sourceHash35 s store cut u sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).2.outcome = .Accepted ready)
    (sem : Semantic.Success)
    (success : (eval (sourceHash35 s store cut u sigma)
      (semanticProgram35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data k target) s.publicInput ready s.helper
        (paddingAt14m (sourceHash35 s store cut u sigma) (backbone21 s) (padding21 s)
          (attemptData7 (backbone21 s).data k target)) (backbone21 s).encodeC2 (backbone21 s).maskSum)).2.outcome = .success sem) :
    ∃ hs, ForestDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma) 18
      (preludeForest35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data k target) s.publicInput ready q 0xf1
        (Semantic.c2Input (nonceId (s.data k).coins.1) ready hs
          (fun _ => (backbone21 s).encodeC2 (restrictReady ready))).payload) := by
  let H := sourceHash35 s store cut u sigma
  obtain ⟨hs,domain⟩ := c2_reached_domain35 H s store k target precheck reached ready q accepted sem success
  refine ⟨hs,?_⟩
  exact forest_whole_domain35 s.publicInput guard
    (sourceAddresses35 s store) (sourceAnchor35 s store) (sourceShared35 s store)
    28427056 (honestCallGuarded21 s store) cut u sigma (source_cover35 s store)
    (read_counts21 H s store).2 _ 18 .c2 (Or.inr (Or.inl rfl)) (by simp [preludeForest35])
    (by intro i ib; simp only [preludeForest35,Semantic.c2Input,c2width,length35]) domain


theorem folded_opening_domain35 {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (variant : Fin 256) (semanticState : State) (attempt : Nat)
    (ctx : Context) (seed : State) (w : Vector5 1024) (word : Vector5 (2^18)) (supported : variant = 2)
    (weights : a.weights (restrictMaterial5 m)
      (ordinarySample5 (openingStem35 H a m variant semanticState).2.1.squeezed) = some w)
    (allocated : a.evaluate (a.fold (openingStem35 H a m variant semanticState).1
      (ordinarySample5 (openingB035 H a m variant semanticState w).squeezed) false) = some word) :
    ForestDomain35 H (readDomain35 (eval H (openingCode a m x variant semanticState attempt ctx seed)).1) 18
      (foldedForest35 H ctx seed (fun i => (foldedPayload5 a word i).1)) := by
  apply forest_domain_mono35 _ _ _ _ _ _
    (folded_after_alpha_domain35 H a (restrictMaterial5 m) x attempt ctx seed
      (openingStem35 H a m variant semanticState).1 w (openingStem35 H a m variant semanticState).2.2
      (openingB035 H a m variant semanticState w) word allocated)
  exact readDomain_mono35 _ _ (opening_after_alpha_reads35 H a m x variant semanticState attempt ctx seed w supported weights)

attribute [local irreducible] openingCode

theorem opening_honest_reads35 {C D : Type} (H : Hash) (d : AttemptData) (x : AspisRR.Public)
    (history : AspisRR.History) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D)
    (m : Material5) (ctx : Context) (seed semanticState : State)
    (opened : openingMaterial6 d x
      (eval H (honestCode4 (fun _ : Unit => d) () x history helper padding enc mask a4)).1 helper padding enc mask
      (eval H (honestCode4 (fun _ : Unit => d) () x history helper padding enc mask a4)).2 = some (m,ctx,seed,semanticState)) :
    ∀ v ∈ (eval H (openingCode a5 m x d.variant semanticState (nonceId d.coins.1) ctx seed)).1,
      v ∈ (eval H (honestCode6 (fun _ : Unit => d) () x history helper padding enc mask a4 a5)).1 := by
  intro v hv
  simp only [honestCode6,eval_bind,record_eval,afterPrefix6,opened,eval,List.append_nil]
  exact List.mem_append_right _ hv

def sourcePrefix435 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store) :=
  let b := backbone21 s
  let d := attemptData7 b.data k store
  eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history s.helper
    (paddingAt14m H b (padding21 s) d) b.encodeC2 b.maskSum b.arith4)

def sourceOpeningMaterial35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store) :=
  let b := backbone21 s
  let d := attemptData7 b.data k store
  let pad := paddingAt14m H b (padding21 s) d
  let p := sourcePrefix435 H s k store
  openingMaterial6 d s.publicInput p.1 s.helper pad b.encodeC2 b.maskSum p.2

theorem opening_attempt_reads35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (m : Material5) (ctx : Context) (seed semanticState : State)
    (opened : sourceOpeningMaterial35 H s k store = some (m,ctx,seed,semanticState)) :
    ∀ v ∈ (eval H (openingCode (backbone21 s).arith5 m s.publicInput s.variant semanticState
      (nonceId (s.data k).coins.1) ctx seed)).1,
      v ∈ (eval H (attemptCode21 s k store)).1 := by
  intro v hv
  have same := congrArg Prod.fst (ComposeObligations26P.attempt_body26 H s k store)
  dsimp only at same
  rw [same]
  exact opening_honest_reads35 H _ _ s.history s.helper _ (backbone21 s).encodeC2 (backbone21 s).maskSum
    (backbone21 s).arith4 (backbone21 s).arith5 m ctx seed semanticState opened v hv


theorem opening_secrets35 (d : AttemptData) (x : AspisRR.Public) (rs : List (Bytes × State))
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (o : Result4) (m : Material5) (ctx : Context) (seed semanticState : State)
    (opened : openingMaterial6 d x rs helper padding enc mask o = some (m,ctx,seed,semanticState)) :
    ∃ sec, getSecrets d.coins d.available = .ok sec ∧ ctx.nonce = sec.nonce ∧ seed = sec.saltSeed := by
  cases hs : getSecrets d.coins d.available with
  | error os =>
    simp only [openingMaterial6,hs] at opened
    split at opened <;> contradiction
  | ok sec =>
    refine ⟨sec,rfl,?_⟩
    simp only [openingMaterial6,hs] at opened
    split at opened
    · simp_all only [Except.ok.injEq,Option.some.injEq,Prod.mk.injEq]
      exact ⟨(congrArg Context.nonce opened.2.1).symm,trivial⟩
    · contradiction

theorem folded_reached_domain35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (k : Nat) (target : Store) (precheck : publicPrecheck21 s = true)
    (reached : Reached35 H s 8 0 store k target)
    (m : Material5) (ctx : Context) (seed semanticState : State)
    (opened : sourceOpeningMaterial35 H s k target = some (m,ctx,seed,semanticState))
    (w : Vector5 1024) (word : Vector5 (2^18)) (supported : s.variant = 2)
    (weights : (backbone21 s).arith5.weights (restrictMaterial5 m)
      (ordinarySample5 (openingStem35 H (backbone21 s).arith5 m s.variant semanticState).2.1.squeezed) = some w)
    (allocated : (backbone21 s).arith5.evaluate
      ((backbone21 s).arith5.fold (openingStem35 H (backbone21 s).arith5 m s.variant semanticState).1
        (ordinarySample5 (openingB035 H (backbone21 s).arith5 m s.variant semanticState w).squeezed) false) = some word) :
    ForestDomain35 H (readDomain35 (eval H (honestCallGuarded21 s store)).1) 18
      (foldedForest35 H ctx seed (fun i => (foldedPayload5 (backbone21 s).arith5 word i).1)) := by
  apply forest_domain_mono35 _ _ _ _ _ _
    (folded_opening_domain35 H (backbone21 s).arith5 m s.publicInput s.variant semanticState
      (nonceId (s.data k).coins.1) ctx seed w word supported weights allocated)
  apply readDomain_mono35
  intro v hv
  apply reached_guarded_reads35 H s store k target precheck reached v
  exact opening_attempt_reads35 H s k target m ctx seed semanticState opened v hv

theorem source_folded_domain35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (m : Material5) (ctx : Context) (seed semanticState : State)
    (opened : sourceOpeningMaterial35 (sourceHash35 s store cut u sigma) s k target = some (m,ctx,seed,semanticState))
    (w : Vector5 1024) (word : Vector5 (2^18)) (supported : s.variant = 2)
    (weights : (backbone21 s).arith5.weights (restrictMaterial5 m)
      (ordinarySample5 (openingStem35 (sourceHash35 s store cut u sigma) (backbone21 s).arith5 m s.variant semanticState).2.1.squeezed) = some w)
    (allocated : (backbone21 s).arith5.evaluate
      ((backbone21 s).arith5.fold (openingStem35 (sourceHash35 s store cut u sigma) (backbone21 s).arith5 m s.variant semanticState).1
        (ordinarySample5 (openingB035 (sourceHash35 s store cut u sigma) (backbone21 s).arith5 m s.variant semanticState w).squeezed) false) = some word) :
    ForestDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma) 18
      (foldedForest35 (sourceHash35 s store cut u sigma) ctx seed (fun i => (foldedPayload5 (backbone21 s).arith5 word i).1)) := by
  let H := sourceHash35 s store cut u sigma
  exact forest_whole_domain35 s.publicInput guard
    (sourceAddresses35 s store) (sourceAnchor35 s store) (sourceShared35 s store)
    28427056 (honestCallGuarded21 s store) cut u sigma (source_cover35 s store)
    (read_counts21 H s store).2 _ 18 .folded (Or.inr (Or.inr rfl)) (by simp [foldedForest35])
    (by intro i ib; simp only [foldedForest35,(foldedPayload5 (backbone21 s).arith5 word i).property,length35])
    (folded_reached_domain35 H s store k target precheck reached m ctx seed semanticState opened w word supported weights allocated)


def afterTreeQuery35 {C : Type} (H : Hash) (a : Arith5 C)
    (q1 w1 : Vector5 256) (b0 : Block5) (t : State × List SEvent) : State × Bytes :=
  let b1 := blockAnswers5 H b0.advanced 30 (bytes t.1 ++ (a.encode (a.round q1 w1)).1)
  let finalMessage : Vector5 64 := a.fold q1 (ordinarySample5 b1.squeezed) false
  (b1.advanced,(a.encode finalMessage).1)

attribute [local irreducible] queryCode5

theorem after_tree_query_reads35 {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (q1 w1 : Vector5 256) (x : AspisRR.Public) (b0 : Block5) (o : OpeningResult6)
    (t : State × List SEvent) :
    ∀ v ∈ (eval H (queryCode5 (afterTreeQuery35 H a q1 w1 b0 t).1
      (afterTreeQuery35 H a q1 w1 b0 t).2)).1,
      v ∈ (eval H (afterTree6 a m q1 w1 x b0 o t)).1 := by
  intro v hv
  simp only [afterTree6,eval_bind,blockCode5_eval]
  exact List.mem_append_right _ (List.mem_append_left _ hv)

/-- Symbolic suffix transport through the native salt and folded-tree builders. -/
theorem salts_tree_tail_reads35 {O : Type} (H : Hash) (x : AspisRR.Public)
    (attempt : Nat) (payload : Nat → Bytes)
    (p : Program Bytes State (List State × Prelude.Trace))
    (tail : (List (Bytes × State) × (List State × Prelude.Trace)) →
      (State × List SEvent) → Program Bytes State O) :
    ∀ v ∈ (eval H (tail ((eval H p).1,(eval H p).2)
      (eval H (foldedTreeCode6 x ⟨attempt,payload,answerAt (eval H p).2.1⟩ 18)).2)).1,
      v ∈ (eval H (bind (record p) fun salts =>
        bind (foldedTreeCode6 x ⟨attempt,payload,answerAt salts.2.1⟩ 18) (tail salts))).1 := by
  intro v hv
  simp only [eval_bind,record_eval]
  exact List.mem_append_right _ (List.mem_append_right _ hv)

def foldedQuery35 {C : Type} (H : Hash) (a : Arith5 C) (x : AspisRR.Public)
    (attempt : Nat) (ctx : Context) (seed : State) (q w : Vector5 1024) (b0 : Block5)
    (word : Vector5 (2^18)) : State × Bytes :=
  let q1 := a.fold q (ordinarySample5 b0.squeezed) false
  let w1 := a.fold w (ordinarySample5 b0.squeezed) true
  let d := foldedInput35 H ctx seed attempt (fun i => (foldedPayload5 a word i).1)
  afterTreeQuery35 H a q1 w1 b0 (eval H (foldedTreeCode6 x d 18)).2

theorem after_alpha_query_reads35 {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (attempt : Nat) (ctx : Context) (seed : State)
    (q w : Vector5 1024) (o : OpeningResult6) (b0 : Block5) (word : Vector5 (2^18))
    (allocated : a.evaluate (a.fold q (ordinarySample5 b0.squeezed) false) = some word) :
    ∀ v ∈ (eval H (queryCode5 (foldedQuery35 H a x attempt ctx seed q w b0 word).1
      (foldedQuery35 H a x attempt ctx seed q w b0 word).2)).1,
      v ∈ (eval H (afterAlpha06 a m x attempt ctx seed q w o b0)).1 := by
  intro v hv
  simp only [afterAlpha06,allocated]
  apply bind_tail_reads35 H _ _ v
  rw [record_eval]
  dsimp only
  apply bind_tail_reads35 H _ _ v
  exact after_tree_query_reads35 H a m _ _ x b0 _ _ v hv


def openingQuery35 {C : Type} (H : Hash) (a : Arith5 C) (m : Material5) (x : AspisRR.Public)
    (variant : Fin 256) (semanticState : State) (attempt : Nat) (ctx : Context) (seed : State)
    (w : Vector5 1024) (word : Vector5 (2^18)) : State × Bytes :=
  foldedQuery35 H a x attempt ctx seed (openingStem35 H a m variant semanticState).1 w
    (openingB035 H a m variant semanticState w) word

theorem opening_query_reads35 {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (variant : Fin 256) (semanticState : State) (attempt : Nat)
    (ctx : Context) (seed : State) (w : Vector5 1024) (word : Vector5 (2^18)) (supported : variant = 2)
    (weights : a.weights (restrictMaterial5 m)
      (ordinarySample5 (openingStem35 H a m variant semanticState).2.1.squeezed) = some w)
    (allocated : a.evaluate (a.fold (openingStem35 H a m variant semanticState).1
      (ordinarySample5 (openingB035 H a m variant semanticState w).squeezed) false) = some word) :
    ∀ v ∈ (eval H (queryCode5 (openingQuery35 H a m x variant semanticState attempt ctx seed w word).1
      (openingQuery35 H a m x variant semanticState attempt ctx seed w word).2)).1,
      v ∈ (eval H (openingCode a m x variant semanticState attempt ctx seed)).1 := by
  intro v hv
  apply opening_after_alpha_reads35 H a m x variant semanticState attempt ctx seed w supported weights v
  exact after_alpha_query_reads35 H a (restrictMaterial5 m) x attempt ctx seed
    (openingStem35 H a m variant semanticState).1 w (openingStem35 H a m variant semanticState).2.2
    (openingB035 H a m variant semanticState w) word allocated v hv

theorem opening_query_width35 {C : Type} (H : Hash) (a : Arith5 C) (m : Material5) (x : AspisRR.Public)
    (variant : Fin 256) (semanticState : State) (attempt : Nat) (ctx : Context) (seed : State)
    (w : Vector5 1024) (word : Vector5 (2^18)) :
    (openingQuery35 H a m x variant semanticState attempt ctx seed w word).2.length = 2048 := by
  exact (a.encode _).property

/-- Whole-answer provenance for all scanner states from its actual read list. -/
theorem source_query_domain35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (before : State) (payload : Bytes) (width : payload.length = 2048)
    (reads : ∀ v ∈ (eval (sourceHash35 s store cut u sigma) (queryCode5 before payload)).1,
      v ∈ (eval (sourceHash35 s store cut u sigma) (honestCallGuarded21 s store)).1) :
    OrbitDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma)
      (OpeningFrame5.absorb before 31 payload).address 8 := by
  let H := sourceHash35 s store cut u sigma
  have native := query_orbit_domain35 H before payload
  have sub := readDomain_mono35 _ _ reads
  have lift (a : Bytes) (member : a ∈ readDomain35 (eval H (queryCode5 before payload)).1)
      (k : Kind35) (w : WholeKind30) (shape : Shape35 s.publicInput.pubBytes.length k a)
      (whole : wholeKind35 k = some w) : a ∈ sourceWhole35 s store cut u sigma := by
    obtain ⟨v,hv⟩ := sub member
    exact whole_read_domain35 s.publicInput.pubBytes.length (sourceAddresses35 s store) (sourceAnchor35 s store)
      (sourceShared35 s store) 28427056 (honestCallGuarded21 s store) cut u sigma (source_cover35 s store)
      (read_counts21 H s store).2 (a,v) hv k w shape whole
  constructor
  · exact lift _ native.1 .open31 .transcriptState
      (source_opening_shape35 _ before 31 payload (by omega) (by omega) width) rfl
  · intro i ib
    exact lift _ (native.2 i ib) .advance .transcriptState (advance_shape35 _ _) rfl


theorem mask_nonce35 (b d n r b' d' n' r' : State)
    (equal : (ExtraFrame.maskSeed b d n r).address = (ExtraFrame.maskSeed b' d' n' r').address) : n = n' := by
  have tail := (prefix_state35 (ascii "aspis:state-only:private-mask-seed:v1") b b'
    (contextBytes d n ++ bytes r) (contextBytes d' n' ++ bytes r')
    (by simpa only [ExtraFrame.address,List.append_assoc] using equal)).2
  have contexts := split_fixed35 (contextBytes d n) (bytes r) (contextBytes d' n') (bytes r')
    (by simp only [contextBytes_length]) tail
  exact ((context_inputs35 d n d' n').mp contexts.1).2

theorem source_nonce35 (b d n r b' d' n' r' : State)
    (equal : (ExtraFrame.sourceSeed b d n r).address = (ExtraFrame.sourceSeed b' d' n' r').address) : n = n' := by
  have tail := (prefix_state35 (ascii "aspis:state-only:pool-v1:source-seed:v1") b b'
    (contextBytes d n ++ bytes r) (contextBytes d' n' ++ bytes r')
    (by simpa only [ExtraFrame.address,List.append_assoc] using equal)).2
  have contexts := split_fixed35 (contextBytes d n) (bytes r) (contextBytes d' n') (bytes r')
    (by simp only [contextBytes_length]) tail
  exact ((context_inputs35 d n d' n').mp contexts.1).2

theorem binding_nonce35 (b d n b' d' n' : State)
    (equal : (ExtraFrame.attemptBinding b d n).address = (ExtraFrame.attemptBinding b' d' n').address) : n = n' := by
  have tail := (prefix_state35 (ascii "aspis:state-only:pool-v1:private-attempt-binding:v1") b b'
    (contextBytes d n ++ descriptor) (contextBytes d' n' ++ descriptor)
    (by simpa only [ExtraFrame.address,List.append_assoc] using equal)).2
  have contexts := split_fixed35 (contextBytes d n) descriptor (contextBytes d' n') descriptor
    (by simp only [contextBytes_length]) tail
  exact ((context_inputs35 d n d' n').mp contexts.1).2

/-- Entering material generation does not assert that either rejection
sampler succeeds. This receipt therefore also covers both exhaustion exits. -/
structure MaterialEntry35 (H : Hash) (d : AttemptData) (x : AspisRR.Public) where
  sec : Secrets
  nextStore : Store
  secrets : getSecrets d.coins d.available = .ok sec
  reservation : reserve (ComposeObligations26P.preludeContext26 H ⟨x,d.variant⟩ sec).digest sec.nonce d.store = some nextStore

theorem prelude_material_read35 (H : Hash) (d : AttemptData) (x : AspisRR.Public)
    (q : MaterialEntry35 H d x) (frame : ExtraFrame)
    (member : frame ∈ (material H (eraseEncoder d.encoder) d.witness
      (ComposeObligations26P.preludeContext26 H ⟨x,d.variant⟩ q.sec) q.sec q.nextStore).trace) :
    (frame.address,answer H frame) ∈ (eval H (preludeProgram14m d x)).1 := by
  rw [preludeProgram14m,preludeCode_eval]
  apply List.mem_map.mpr
  refine ⟨frame,?_,rfl⟩
  unfold prelude
  rw [q.secrets]
  dsimp only
  have reserved : reserve (answer H (.statement x.pubBytes)) q.sec.nonce d.store = some q.nextStore := q.reservation
  rw [reserved]
  dsimp only
  exact List.mem_append_right _ member

theorem prelude_mask_read35 (H : Hash) (d : AttemptData) (x : AspisRR.Public)
    (q : MaterialEntry35 H d x) :
    let frame := maskFrame (ComposeObligations26P.preludeContext26 H ⟨x,d.variant⟩ q.sec) q.sec.root
    (frame.address,answer H frame) ∈ (eval H (preludeProgram14m d x)).1 := by
  apply prelude_material_read35 H d x q
  rw [material_events]
  exact List.mem_cons_self


def sourceWeights35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (m : Material5)
    (semanticState : State) (w : Vector5 1024) : Prop :=
  (backbone21 s).arith5.weights (restrictMaterial5 m)
    (ordinarySample5 (openingStem35 H (backbone21 s).arith5 m s.variant semanticState).2.1.squeezed) = some w

def sourceEvaluation35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (m : Material5)
    (semanticState : State) (w : Vector5 1024) (word : Vector5 (2^18)) : Prop :=
  (backbone21 s).arith5.evaluate ((backbone21 s).arith5.fold
    (openingStem35 H (backbone21 s).arith5 m s.variant semanticState).1
    (ordinarySample5 (openingB035 H (backbone21 s).arith5 m s.variant semanticState w).squeezed) false) = some word

def sourceQuery35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat)
    (m : Material5) (ctx : Context) (seed semanticState : State)
    (w : Vector5 1024) (word : Vector5 (2^18)) : State × Bytes :=
  openingQuery35 H (backbone21 s).arith5 m s.publicInput s.variant semanticState
    (nonceId (s.data k).coins.1) ctx seed w word

theorem query_reached_reads35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (k : Nat) (target : Store) (precheck : publicPrecheck21 s = true)
    (reached : Reached35 H s 8 0 store k target)
    (m : Material5) (ctx : Context) (seed semanticState : State)
    (opened : sourceOpeningMaterial35 H s k target = some (m,ctx,seed,semanticState))
    (w : Vector5 1024) (word : Vector5 (2^18)) (supported : s.variant = 2)
    (weights : sourceWeights35 H s m semanticState w) (allocated : sourceEvaluation35 H s m semanticState w word) :
    ∀ v ∈ (eval H (queryCode5 (sourceQuery35 H s k m ctx seed semanticState w word).1
      (sourceQuery35 H s k m ctx seed semanticState w word).2)).1,
      v ∈ (eval H (honestCallGuarded21 s store)).1 := by
  intro v hv
  apply reached_guarded_reads35 H s store k target precheck reached v
  apply opening_attempt_reads35 H s k target m ctx seed semanticState opened v
  exact opening_query_reads35 H (backbone21 s).arith5 m s.publicInput s.variant semanticState
    (nonceId (s.data k).coins.1) ctx seed w word supported weights allocated v hv

def phaseInput35 (s : State) (advance : Bool) : Bytes :=
  if advance then advanceInput s else challengeInput s

theorem phase_key35 (s t : State) (a b : Bool) (equal : phaseInput35 s a = phaseInput35 t b) :
    s = t ∧ a = b := by
  cases a <;> cases b
  · exact ⟨phase_operand35 s t equal,rfl⟩
  · have marker := congrArg (fun v : Bytes => v[32]?) equal
    simp only [phaseInput35,Bool.false_eq_true,ite_false,ite_true,challengeInput,advanceInput,after_state35] at marker
    cases marker
  · have marker := congrArg (fun v : Bytes => v[32]?) equal
    simp only [phaseInput35,Bool.false_eq_true,ite_false,ite_true,challengeInput,advanceInput,after_state35] at marker
    cases marker
  · exact ⟨advance_operand35 s t equal,rfl⟩

theorem source_query_pairs35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (m : Material5) (ctx : Context) (seed semanticState : State)
    (opened : sourceOpeningMaterial35 (sourceHash35 s store cut u sigma) s k target = some (m,ctx,seed,semanticState))
    (w : Vector5 1024) (word : Vector5 (2^18)) (supported : s.variant = 2)
    (weights : sourceWeights35 (sourceHash35 s store cut u sigma) s m semanticState w)
    (allocated : sourceEvaluation35 (sourceHash35 s store cut u sigma) s m semanticState w word)
    (i j : Nat) (ib : i < 8) (jb : j < 8) (a b : Bool)
    (equal :
      phaseInput35 (advanceOrbit35 (sourceHash35 s store cut u sigma)
        (sourceHash35 s store cut u sigma (OpeningFrame5.absorb
          (sourceQuery35 (sourceHash35 s store cut u sigma) s k m ctx seed semanticState w word).1 31
          (sourceQuery35 (sourceHash35 s store cut u sigma) s k m ctx seed semanticState w word).2).address) i) a =
      phaseInput35 (advanceOrbit35 (sourceHash35 s store cut u sigma)
        (sourceHash35 s store cut u sigma (OpeningFrame5.absorb
          (sourceQuery35 (sourceHash35 s store cut u sigma) s k m ctx seed semanticState w word).1 31
          (sourceQuery35 (sourceHash35 s store cut u sigma) s k m ctx seed semanticState w word).2).address) j) b) :
    i = j ∧ a = b := by
  let H := sourceHash35 s store cut u sigma
  let q := sourceQuery35 H s k m ctx seed semanticState w word
  have reads := query_reached_reads35 H s store k target precheck reached m ctx seed semanticState opened w word supported weights allocated
  have domain := source_query_domain35 s store cut u sigma q.1 q.2
    (opening_query_width35 H (backbone21 s).arith5 m s.publicInput s.variant semanticState
      (nonceId (s.data k).coins.1) ctx seed w word) reads
  have states := phase_key35 _ _ a b equal
  have width : (OpeningFrame5.absorb q.1 31 q.2).address.length ≠ 33 := by
    rw [source_opening_length35]
    omega
  have keys := orbit_injective35 H (sourceWhole35 s store cut u sigma)
    (OpeningFrame5.absorb q.1 31 q.2).address (OpeningFrame5.absorb q.1 31 q.2).address 8
    domain domain (source_injective35 s store cut u sigma guard safe) width width i j (by omega) (by omega) states.1
  exact ⟨keys.2,states.2⟩


theorem prelude_honest_reads35 {C D : Type} (H : Hash) (d : AttemptData) (x : AspisRR.Public)
    (history : AspisRR.History) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D) :
    ∀ v ∈ (eval H (preludeProgram14m d x)).1,
      v ∈ (eval H (honestCode6 (fun _ : Unit => d) () x history helper padding enc mask a4 a5)).1 := by
  intro v hv
  apply prefix_reads35 H d x history helper padding enc mask a4 a5 v
  simp only [honestCode3,eval_bind,record_eval]
  exact List.mem_append_left _ hv

theorem prelude_attempt_reads35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store) :
    ∀ v ∈ (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)).1,
      v ∈ (eval H (attemptCode21 s k store)).1 := by
  intro v hv
  have same := congrArg Prod.fst (ComposeObligations26P.attempt_body26 H s k store)
  dsimp only at same
  rw [same]
  exact prelude_honest_reads35 H _ _ s.history s.helper _ (backbone21 s).encodeC2 (backbone21 s).maskSum
    (backbone21 s).arith4 (backbone21 s).arith5 v hv

theorem prelude_reached_reads35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (k : Nat) (target : Store) (precheck : publicPrecheck21 s = true)
    (reached : Reached35 H s 8 0 store k target) :
    ∀ v ∈ (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).1,
      v ∈ (eval H (honestCallGuarded21 s store)).1 := by
  intro v hv
  apply reached_guarded_reads35 H s store k target precheck reached v
  exact prelude_attempt_reads35 H s k target v hv

theorem source_prelude_whole35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (frame : ExtraFrame) (operands : PublicOperands35 s.publicInput frame) (w : WholeKind30)
    (whole : wholeKind35 (extraKind35 frame) = some w)
    (member : (frame.address,answer (sourceHash35 s store cut u sigma) frame) ∈
      (eval (sourceHash35 s store cut u sigma)
        (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).1) :
    frame.address ∈ sourceWhole35 s store cut u sigma := by
  let H := sourceHash35 s store cut u sigma
  exact whole_read_domain35 s.publicInput.pubBytes.length (sourceAddresses35 s store) (sourceAnchor35 s store)
    (sourceShared35 s store) 28427056 (honestCallGuarded21 s store) cut u sigma (source_cover35 s store)
    (read_counts21 H s store).2 (frame.address,answer H frame)
    (prelude_reached_reads35 H s store k target precheck reached _ member)
    (extraKind35 frame) w (extra_shape35 s.publicInput guard frame operands) whole

theorem source_mask_domain35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (q : MaterialEntry35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data k target) s.publicInput) :
    (maskFrame (ComposeObligations26P.preludeContext26 (sourceHash35 s store cut u sigma)
      ⟨s.publicInput,s.variant⟩ q.sec) q.sec.root).address ∈ sourceWhole35 s store cut u sigma := by
  exact source_prelude_whole35 s store cut u sigma guard precheck k target reached _ trivial .seed rfl
    (prelude_mask_read35 _ _ _ q)

theorem entry_nonce_distinct35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (i j : Nat) (si sj : Store) (before : i < j) (reached : Reached35 H s 8 0 store j sj)
    (qi : MaterialEntry35 H (attemptData7 (backbone21 s).data i si) s.publicInput)
    (qj : MaterialEntry35 H (attemptData7 (backbone21 s).data j sj) s.publicInput) : qi.sec.nonce ≠ qj.sec.nonce := by
  apply active_nonce_distinct35 s (store.map Prod.snd) i j before qi.sec qj.sec qi.secrets
  have nonces := reached_nonces35 H s 8 0 store j sj reached
  simp only [Nat.sub_zero] at nonces
  rw [← nonces]
  exact reservation_fresh35 _ _ sj qj.nextStore qj.reservation


theorem material_derivation_frame35 (H : Hash) (enc : Encoder) (w : Witness) (ctx : Context)
    (sec : Secrets) (store : Store) (ms : List Nat)
    (maskOk : (Prelude.stream H false (answer H (maskFrame ctx sec.root)) 21375 initial).value = some ms)
    (frame : ExtraFrame)
    (member : frame ∈ [sourceFrame ctx sec.root,bindingFrame ctx,
      ExtraFrame.dSeed (answer H (bindingFrame ctx)) (answer H (sourceFrame ctx sec.root))]) :
    frame ∈ (material H enc w ctx sec store).trace := by
  rw [material_events]
  dsimp only
  rw [maskOk]
  dsimp only
  simp only [List.mem_cons,List.mem_append] at member ⊢
  tauto

theorem prelude_derivation_read35 (H : Hash) (d : AttemptData) (x : AspisRR.Public)
    (q : MaterialEntry35 H d x) (ms : List Nat)
    (maskOk : (Prelude.stream H false
      (answer H (maskFrame (ComposeObligations26P.preludeContext26 H ⟨x,d.variant⟩ q.sec) q.sec.root)) 21375 initial).value = some ms)
    (frame : ExtraFrame)
    (member : frame ∈ [sourceFrame (ComposeObligations26P.preludeContext26 H ⟨x,d.variant⟩ q.sec) q.sec.root,
      bindingFrame (ComposeObligations26P.preludeContext26 H ⟨x,d.variant⟩ q.sec),
      ExtraFrame.dSeed (answer H (bindingFrame (ComposeObligations26P.preludeContext26 H ⟨x,d.variant⟩ q.sec)))
        (answer H (sourceFrame (ComposeObligations26P.preludeContext26 H ⟨x,d.variant⟩ q.sec) q.sec.root))]) :
    (frame.address,answer H frame) ∈ (eval H (preludeProgram14m d x)).1 := by
  apply prelude_material_read35 H d x q frame
  exact material_derivation_frame35 H (eraseEncoder d.encoder) d.witness _ q.sec q.nextStore ms maskOk frame member

/-- Generic full-history implication for an equality of genuine whole operands.
The two addresses and their cached values are tied to actual first touches. -/
theorem source_operand_collision35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (a b : Bytes)
    (ha : a ∈ sourceWhole35 s store cut u sigma) (hb : b ∈ sourceWhole35 s store cut u sigma)
    (different : a ≠ b) (equal : sourceHash35 s store cut u sigma a = sourceHash35 s store cut u sigma b) :
    sourceBad35 s store cut u sigma := by
  by_contra safe
  exact different (source_injective35 s store cut u sigma guard safe ha hb equal)


/-- Symbolic transcript rail. Payload callbacks may differ between attempts;
only the actual byte address and its whole predecessor state are retained. -/
def railBefore35 (H : Hash) (root : Bytes) (absorb : Nat → State → Bytes) : Nat → State
  | 0 => H root
  | n+1 => H (advanceInput (H (absorb n (railBefore35 H root absorb n))))

def RailDomain35 (H : Hash) (D : Set Bytes) (root : Bytes) (absorb : Nat → State → Bytes) (cap : Nat) : Prop :=
  root ∈ D ∧ ∀ i, i < cap → absorb i (railBefore35 H root absorb i) ∈ D ∧
    advanceInput (H (absorb i (railBefore35 H root absorb i))) ∈ D

theorem rail_anchor35 (H : Hash) (D : Set Bytes) (root other : Bytes)
    (A B : Nat → State → Bytes) (cap : Nat)
    (da : RailDomain35 H D root A cap) (db : RailDomain35 H D other B cap)
    (injective : Set.InjOn H D)
    (operand : ∀ i, i < cap → ∀ s t, A i s = B i t → s = t)
    (i : Nat) (bound : i ≤ cap)
    (equal : railBefore35 H root A i = railBefore35 H other B i) : root = other := by
  induction i with
  | zero => exact injective da.1 db.1 equal
  | succ i ih =>
    have inputs := injective (da.2 i (by omega)).2 (db.2 i (by omega)).2 equal
    have values := advance_operand35 _ _ inputs
    have absorbs := injective (da.2 i (by omega)).1 (db.2 i (by omega)).1 values
    exact ih (by omega) (operand i (by omega) _ _ absorbs)

theorem rail_absorb_key35 (H : Hash) (D : Set Bytes) (root other : Bytes)
    (A B : Nat → State → Bytes) (cap : Nat)
    (da : RailDomain35 H D root A cap) (db : RailDomain35 H D other B cap)
    (injective : Set.InjOn H D)
    (operand : ∀ i, i < cap → ∀ s t, A i s = B i t → s = t)
    (row : ∀ i, i < cap → ∀ j, j < cap → ∀ s t, A i s = B j t → i = j)
    (i j : Nat) (ib : i < cap) (jb : j < cap)
    (equal : H (A i (railBefore35 H root A i)) = H (B j (railBefore35 H other B j))) :
    root = other ∧ i = j := by
  have inputs := injective (da.2 i ib).1 (db.2 j jb).1 equal
  have ij := row i ib j jb _ _ inputs
  subst j
  exact ⟨rail_anchor35 H D root other A B cap da db injective operand i (by omega)
    (operand i ib _ _ inputs),rfl⟩

theorem rail_phase_key35 (H : Hash) (D : Set Bytes) (root other : Bytes)
    (A B : Nat → State → Bytes) (cap : Nat)
    (da : RailDomain35 H D root A cap) (db : RailDomain35 H D other B cap)
    (injective : Set.InjOn H D)
    (operand : ∀ i, i < cap → ∀ s t, A i s = B i t → s = t)
    (row : ∀ i, i < cap → ∀ j, j < cap → ∀ s t, A i s = B j t → i = j)
    (i j : Nat) (ib : i < cap) (jb : j < cap) (a b : Bool)
    (equal : phaseInput35 (H (A i (railBefore35 H root A i))) a =
      phaseInput35 (H (B j (railBefore35 H other B j))) b) : root = other ∧ i = j ∧ a = b := by
  have states := phase_key35 _ _ a b equal
  have keys := rail_absorb_key35 H D root other A B cap da db injective operand row i j ib jb states.1
  exact ⟨keys.1,keys.2,states.2⟩

def semanticRail35 (messages : Nat → Fin 256 × Bytes) (row : Nat) (before : State) : Bytes :=
  semanticAbsorbAddress before row (messages row).1 (messages row).2

theorem semantic_rail_operands35 (A B : Nat → Fin 256 × Bytes) (i : Nat) (s t : State)
    (equal : semanticRail35 A i s = semanticRail35 B i t) : s = t :=
  semantic_operand35 s t i i (A i).1 (B i).1 (A i).2 (B i).2 equal

theorem semantic_rail_rows35 (A B : Nat → Fin 256 × Bytes) (i j : Nat) (ib : i < 27) (jb : j < 27)
    (s t : State) (equal : semanticRail35 A i s = semanticRail35 B j t) : i = j :=
  semantic_row35 s t i j (A i).1 (B j).1 (A i).2 (B j).2 ib jb equal


theorem step_reads35 (x : AspisRR.Public) (H : Hash) (s : State) (row : Nat) (tag : Fin 256) (payload : Bytes) :
    (eval H (stepCode3 x s row tag payload)).1 =
      let absorbed := H (semanticAbsorbAddress s row tag payload)
      [(semanticAbsorbAddress s row tag payload,absorbed),
       (challengeInput absorbed,H (challengeInput absorbed)),
       (advanceInput absorbed,H (advanceInput absorbed))] := by rfl

theorem step_rail_state35 (x : AspisRR.Public) (H : Hash) (root : Bytes)
    (messages : Nat → Fin 256 × Bytes) (row : Nat) :
    (eval H (stepCode3 x (railBefore35 H root (semanticRail35 messages) row)
      row (messages row).1 (messages row).2)).2.state =
      railBefore35 H root (semanticRail35 messages) (row+1) := by rfl

theorem rows_rail_state35 (x : AspisRR.Public) (H : Hash) (root : Bytes)
    (messages : Nat → Fin 256 × Bytes) (row n : Nat) :
    (eval H (rowsCode3 x messages row n (railBefore35 H root (semanticRail35 messages) row))).2.state =
      railBefore35 H root (semanticRail35 messages) (row+n) := by
  induction n generalizing row with
  | zero => simp only [rowsCode3,eval,Nat.add_zero]
  | succ n ih =>
    simp only [rowsCode3,eval_bind,eval,step_rail_state35]
    simpa only [Nat.add_assoc,Nat.add_comm 1 n] using ih (row+1)

/-- The actual rows program contains each individual row's reads, with its
exact earlier state. Interspersed tree reads can be handled by list transport. -/
theorem rows_rail_reads35 (x : AspisRR.Public) (H : Hash) (root : Bytes)
    (messages : Nat → Fin 256 × Bytes) (row n i : Nat) (bound : i < n) :
    ∀ v ∈ (eval H (stepCode3 x (railBefore35 H root (semanticRail35 messages) (row+i))
      (row+i) (messages (row+i)).1 (messages (row+i)).2)).1,
      v ∈ (eval H (rowsCode3 x messages row n (railBefore35 H root (semanticRail35 messages) row))).1 := by
  induction n generalizing row i with
  | zero => omega
  | succ n ih =>
    intro v hv
    simp only [rowsCode3,eval_bind,eval,List.append_nil,step_rail_state35]
    cases i with
    | zero => exact List.mem_append_left _ (by simpa only [Nat.add_zero] using hv)
    | succ i =>
      apply List.mem_append_right
      apply ih (row+1) i (by omega) v
      simpa only [Nat.add_assoc,Nat.add_comm 1 i] using hv

theorem rows_rail_domain35 (x : AspisRR.Public) (H : Hash) (root : Bytes)
    (messages : Nat → Fin 256 × Bytes) (cap : Nat) :
    RailDomain35 H (readDomain35 ((root,H root)::
      (eval H (rowsCode3 x messages 0 cap (H root))).1)) root (semanticRail35 messages) cap := by
  constructor
  · exact ⟨_,List.mem_cons_self⟩
  · intro i ib
    have rowReads := rows_rail_reads35 x H root messages 0 cap i ib
    simp only [Nat.zero_add] at rowReads
    constructor
    · refine ⟨H (semanticRail35 messages i (railBefore35 H root (semanticRail35 messages) i)),
        List.mem_cons_of_mem _ (rowReads _ ?_)⟩
      rw [step_reads35]
      exact List.mem_cons_self
    · refine ⟨H (advanceInput (H (semanticRail35 messages i (railBefore35 H root (semanticRail35 messages) i)))),
        List.mem_cons_of_mem _ (rowReads _ ?_)⟩
      rw [step_reads35]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)


theorem two_prefix_reads35 {A B O : Type} (H : Hash) (p : Program Bytes State A)
    (q : A → Program Bytes State B) (tail : A → B → Program Bytes State O) :
    ∀ v ∈ (eval H p).1 ++ (eval H (q (eval H p).2)).1,
      v ∈ (eval H (bind p fun a => bind (q a) (tail a))).1 := by
  intro v hv
  simp only [eval_bind]
  rw [List.mem_append] at hv ⊢
  rcases hv with hp | hq
  · exact Or.inl hp
  · exact Or.inr (List.mem_append_left _ hq)

theorem rows_two_trace35 (x : AspisRR.Public) (H : Hash) (state : State) :
    (eval H (rowsCode3 x (fun _ => (0,[])) 0 2 state)).1 =
      (eval H (stepCode3 x state 0 0 [])).1 ++
      (eval H (stepCode3 x (eval H (stepCode3 x state 0 0 [])).2.state 1 0 [])).1 := by
  simp only [rowsCode3,eval_bind,eval,List.append_nil]

theorem semantic_two_reads35 (x : AspisRR.Public) (H : Hash) (attempt : Nat) (coins : Coins)
    (store : Store) (ready : Ready) (state : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    ∀ v ∈ (eval H (rowsCode3 x (fun _ => (0,[])) 0 2 state)).1,
      v ∈ (eval H (semanticCode x attempt coins store ready state prior helper pad enc mask)).1 := by
  intro v hv
  rw [rows_two_trace35] at hv
  unfold semanticCode
  exact two_prefix_reads35 H (stepCode3 x state 0 0 [])
    (fun z0 => stepCode3 x z0.state 1 0 []) _ v hv


/-- Unintended tree-input reuse on the full source cache, including parents.
The source domain lemmas above instantiate both finite forest domains for
C1, C2 and folded builders, including refusing attempts. -/
theorem source_tree_hit35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (f g : Forest35)
    (df : ForestDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma) 18 f)
    (dg : ForestDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma) 18 g)
    (l m i j : Nat) (lb : l ≤ 18) (mb : m ≤ 18)
    (ib : i < PModel.width 18 l) (jb : j < PModel.width 18 m)
    (unintended : ¬ (f.nonce = g.nonce ∧ f.tag = g.tag ∧ l = m ∧ i = j))
    (equal : forestAddress35 (sourceHash35 s store cut u sigma) f l i =
      forestAddress35 (sourceHash35 s store cut u sigma) g m j) : sourceBad35 s store cut u sigma := by
  by_contra safe
  exact unintended (forest_labels35 _ _ 18 f g df dg
    (source_injective35 s store cut u sigma guard safe) (width_word_bound35 18 (by omega))
    l m i j lb mb ib jb (congrArg (sourceHash35 s store cut u sigma) equal))

/-- Parent equality exposes BOTH whole child answers before their provenance
is resolved by the finite forest labels. -/
theorem source_parent_hit35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (f g : Forest35)
    (df : ForestDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma) 18 f)
    (dg : ForestDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma) 18 g)
    (l m i j : Nat) (lb : l < 18) (mb : m < 18)
    (ib : i < PModel.width 18 (l+1)) (jb : j < PModel.width 18 (m+1))
    (unintended : ¬ (f.nonce = g.nonce ∧ f.tag = g.tag ∧ l = m ∧ i = j))
    (equal : nodeAddress
      (sourceHash35 s store cut u sigma (forestAddress35 (sourceHash35 s store cut u sigma) f l (2*i)))
      (sourceHash35 s store cut u sigma (forestAddress35 (sourceHash35 s store cut u sigma) f l (2*i+1))) =
      nodeAddress
      (sourceHash35 s store cut u sigma (forestAddress35 (sourceHash35 s store cut u sigma) g m (2*j)))
      (sourceHash35 s store cut u sigma (forestAddress35 (sourceHash35 s store cut u sigma) g m (2*j+1)))) :
    sourceBad35 s store cut u sigma := by
  by_contra safe
  have children := (parent_operands35 _ _ _ _).mp equal
  exact unintended (forest_parent_key35 _ _ 18 f g df dg
    (source_injective35 s store cut u sigma guard safe) (width_word_bound35 18 (by omega))
    l m i j lb mb ib jb ((parent_operands35 _ _ _ _).mpr children))


def sourceSemanticRoot35 (H : Hash) (d : AttemptData) (x : AspisRR.Public) (ready : Ready)
    (q : PreludeSource35 H d x ready) : Bytes :=
  semanticStartAddress x (H (forestAddress35 H (preludeForest35 H d x ready q 0x71 ready.payload) 18 0))

theorem native_c1_root35 (H : Hash) (d : AttemptData) (x : AspisRR.Public) (ready : Ready)
    (q : PreludeSource35 H d x ready) :
    PModel.foldRow x H (input (nonceId d.coins.1) ready) 18 0 =
      H (forestAddress35 H (preludeForest35 H d x ready q 0x71 ready.payload) 18 0) := by
  apply c1_fold_forest35 x H _ _ 18 rfl (fun _ _ => rfl) _ 18 (by omega) 0 (by simp [PModel.width])
  intro i ib
  exact (retained_salts35 H d x ready q i (by simpa only [PModel.width,Nat.sub_zero] using ib)).1

theorem native_semantic_state35 (H : Hash) (d : AttemptData) (x : AspisRR.Public) (ready : Ready)
    (q : PreludeSource35 H d x ready) :
    lastState3 (eval H (treeCode x (input (nonceId d.coins.1) ready) 18)).2 =
      H (sourceSemanticRoot35 H d x ready q) := by
  simp only [treeCode_eval]
  rw [lastState3_run,native_c1_root35 H d x ready q]
  rfl

theorem c1_tree_honest_reads35 {C D : Type} (H : Hash) (d : AttemptData) (x : AspisRR.Public)
    (history : AspisRR.History) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D)
    (ready : Ready) (accepted : (eval H (preludeProgram14m d x)).2.outcome = .Accepted ready) :
    ∀ v ∈ (eval H (treeCode x (input (nonceId d.coins.1) ready) 18)).1,
      v ∈ (eval H (honestCode6 (fun _ : Unit => d) () x history helper padding enc mask a4 a5)).1 := by
  intro v hv
  apply prefix_reads35 H d x history helper padding enc mask a4 a5 v
  simp only [preludeProgram14m] at accepted
  simp only [honestCode3,eval_bind,record_eval,accepted,eval,List.append_nil]
  exact List.mem_append_right _ (List.mem_append_left _ hv)

theorem semantic_honest_reads35 {C D : Type} (H : Hash) (d : AttemptData) (x : AspisRR.Public)
    (history : AspisRR.History) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D)
    (ready : Ready) (accepted : (eval H (preludeProgram14m d x)).2.outcome = .Accepted ready) :
    ∀ v ∈ (eval H (semanticProgram35 H d x ready helper padding enc mask)).1,
      v ∈ (eval H (honestCode6 (fun _ : Unit => d) () x history helper padding enc mask a4 a5)).1 := by
  intro v hv
  apply prefix_reads35 H d x history helper padding enc mask a4 a5 v
  simp only [preludeProgram14m] at accepted
  simp only [honestCode3,eval_bind,record_eval,accepted,eval,List.append_nil]
  exact List.mem_append_right _ (List.mem_append_right _ hv)

/-- Start and the first two semantic rows are actual source reads even when
the helper, padding or later samplers reject. -/
theorem first_rows_honest_reads35 {C D : Type} (H : Hash) (d : AttemptData) (x : AspisRR.Public)
    (history : AspisRR.History) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D)
    (ready : Ready) (q : PreludeSource35 H d x ready)
    (accepted : (eval H (preludeProgram14m d x)).2.outcome = .Accepted ready) :
    ∀ v ∈ (sourceSemanticRoot35 H d x ready q,H (sourceSemanticRoot35 H d x ready q)) ::
      (eval H (rowsCode3 x (fun _ => (0,[])) 0 2 (H (sourceSemanticRoot35 H d x ready q)))).1,
      v ∈ (eval H (honestCode6 (fun _ : Unit => d) () x history helper padding enc mask a4 a5)).1 := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · apply c1_tree_honest_reads35 H d x history helper padding enc mask a4 a5 ready accepted
    rw [tree_body_prefix35,native_c1_root35 H d x ready q]
    exact List.mem_append_right _ List.mem_cons_self
  · apply semantic_honest_reads35 H d x history helper padding enc mask a4 a5 ready accepted v
    unfold semanticProgram35
    apply semantic_two_reads35
    rw [native_semantic_state35 H d x ready q]
    exact hv


theorem rail_domain_mono35 (H : Hash) (D E : Set Bytes) (root : Bytes)
    (absorb : Nat → State → Bytes) (cap : Nat) (sub : D ⊆ E)
    (domain : RailDomain35 H D root absorb cap) : RailDomain35 H E root absorb cap :=
  ⟨sub domain.1,fun i ib => ⟨sub (domain.2 i ib).1,sub (domain.2 i ib).2⟩⟩

theorem source_rail_domain35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (root : Bytes) (A : Nat → State → Bytes) (cap : Nat)
    (domain : RailDomain35 (sourceHash35 s store cut u sigma)
      (readDomain35 (eval (sourceHash35 s store cut u sigma) (honestCallGuarded21 s store)).1) root A cap)
    (kr : Kind35) (wr : WholeKind30) (rootShape : Shape35 s.publicInput.pubBytes.length kr root)
    (rootWhole : wholeKind35 kr = some wr)
    (shapes : ∀ i, i < cap → ∃ k w, Shape35 s.publicInput.pubBytes.length k
      (A i (railBefore35 (sourceHash35 s store cut u sigma) root A i)) ∧ wholeKind35 k = some w) :
    RailDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma) root A cap := by
  let H := sourceHash35 s store cut u sigma
  have lift (a : Bytes) (member : a ∈ readDomain35 (eval H (honestCallGuarded21 s store)).1)
      (k : Kind35) (w : WholeKind30) (shape : Shape35 s.publicInput.pubBytes.length k a)
      (whole : wholeKind35 k = some w) : a ∈ sourceWhole35 s store cut u sigma := by
    obtain ⟨v,hv⟩ := member
    exact whole_read_domain35 s.publicInput.pubBytes.length (sourceAddresses35 s store) (sourceAnchor35 s store)
      (sourceShared35 s store) 28427056 (honestCallGuarded21 s store) cut u sigma (source_cover35 s store)
      (read_counts21 H s store).2 (a,v) hv k w shape whole
  constructor
  · exact lift root domain.1 kr wr rootShape rootWhole
  · intro i ib
    obtain ⟨k,w,shape,whole⟩ := shapes i ib
    exact ⟨lift _ (domain.2 i ib).1 k w shape whole,
      lift _ (domain.2 i ib).2 .advance .transcriptState (advance_shape35 _ _) rfl⟩

theorem first_rows_reached_reads35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (k : Nat) (target : Store) (precheck : publicPrecheck21 s = true)
    (reached : Reached35 H s 8 0 store k target) (ready : Ready)
    (q : PreludeSource35 H (attemptData7 (backbone21 s).data k target) s.publicInput ready)
    (accepted : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).2.outcome = .Accepted ready) :
    let root := sourceSemanticRoot35 H (attemptData7 (backbone21 s).data k target) s.publicInput ready q
    ∀ v ∈ (root,H root)::(eval H (rowsCode3 s.publicInput (fun _ => (0,[])) 0 2 (H root))).1,
      v ∈ (eval H (honestCallGuarded21 s store)).1 := by
  dsimp only
  intro v hv
  apply reached_guarded_reads35 H s store k target precheck reached v
  have same := congrArg Prod.fst (ComposeObligations26P.attempt_body26 H s k target)
  dsimp only at same
  rw [same]
  exact first_rows_honest_reads35 H _ _ s.history s.helper _ (backbone21 s).encodeC2 (backbone21 s).maskSum
    (backbone21 s).arith4 (backbone21 s).arith5 ready q accepted v hv

theorem source_first_rail_domain35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (precheck : publicPrecheck21 s = true)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (ready : Ready)
    (q : PreludeSource35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data k target) s.publicInput ready)
    (accepted : (eval (sourceHash35 s store cut u sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).2.outcome = .Accepted ready) :
    RailDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma)
      (sourceSemanticRoot35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data k target) s.publicInput ready q)
      (semanticRail35 (fun _ => (0,[]))) 2 := by
  let H := sourceHash35 s store cut u sigma
  let root := sourceSemanticRoot35 H (attemptData7 (backbone21 s).data k target) s.publicInput ready q
  have domain := rows_rail_domain35 s.publicInput H root (fun _ => (0,[])) 2
  have sourceDomain := rail_domain_mono35 H _ _ root (semanticRail35 (fun _ => (0,[]))) 2
    (readDomain_mono35 _ _ (first_rows_reached_reads35 H s store k target precheck reached ready q accepted)) domain
  apply source_rail_domain35 s store cut u sigma root _ 2 sourceDomain .semanticStart .transcriptState
    (semantic_start_shape35 s.publicInput _) rfl
  intro i ib
  refine ⟨.semEmpty,.transcriptState,?_,rfl⟩
  interval_cases i <;> exact semantic_shape35 _ _ _ _ _ (by omega) rfl


/-- Exact attempt/row/phase keys for the first received challenge rows. -/
theorem source_first_rows_keys35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (a b : Nat) (sa sb : Store)
    (ra : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a sa)
    (rb : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store b sb)
    (va vb : Ready)
    (qa : PreludeSource35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data a sa) s.publicInput va)
    (qb : PreludeSource35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data b sb) s.publicInput vb)
    (aa : (eval (sourceHash35 s store cut u sigma) (preludeProgram14m (attemptData7 (backbone21 s).data a sa) s.publicInput)).2.outcome = .Accepted va)
    (ab : (eval (sourceHash35 s store cut u sigma) (preludeProgram14m (attemptData7 (backbone21 s).data b sb) s.publicInput)).2.outcome = .Accepted vb)
    (i j : Nat) (ib : i < 2) (jb : j < 2) (pa pb : Bool)
    (equal : phaseInput35 (sourceHash35 s store cut u sigma
      (semanticRail35 (fun _ => (0,[])) i
        (railBefore35 (sourceHash35 s store cut u sigma)
          (sourceSemanticRoot35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data a sa) s.publicInput va qa)
          (semanticRail35 (fun _ => (0,[]))) i))) pa =
      phaseInput35 (sourceHash35 s store cut u sigma
      (semanticRail35 (fun _ => (0,[])) j
        (railBefore35 (sourceHash35 s store cut u sigma)
          (sourceSemanticRoot35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data b sb) s.publicInput vb qb)
          (semanticRail35 (fun _ => (0,[]))) j))) pb) : a = b ∧ i = j ∧ pa = pb := by
  let H := sourceHash35 s store cut u sigma
  have railKeys := rail_phase_key35 H (sourceWhole35 s store cut u sigma) _ _
    (semanticRail35 (fun _ => (0,[]))) (semanticRail35 (fun _ => (0,[]))) 2
    (source_first_rail_domain35 s store cut u sigma precheck a sa ra va qa aa)
    (source_first_rail_domain35 s store cut u sigma precheck b sb rb vb qb ab)
    (source_injective35 s store cut u sigma guard safe)
    (fun row _ st sv eq => semantic_rail_operands35 _ _ row st sv eq)
    (fun row rh col ch st sv eq => semantic_rail_rows35 _ _ row col (by omega) (by omega) st sv eq)
    i j ib jb pa pb equal
  have roots := semantic_start_operand35 s.publicInput _ _ railKeys.1
  have treeKeys := source_c1_labels35 s store cut u sigma guard precheck safe a b sa sb ra rb va vb qa qb aa ab
    18 18 0 0 (by omega) (by omega) (by simp [PModel.width]) (by simp [PModel.width]) roots
  exact ⟨treeKeys.1,railKeys.2.1,railKeys.2.2⟩


theorem next_frames35 (H : Hash) (source : Bool) (seed : State) (cursor : Cursor)
    (bound : cursor.counter < 2^64) :
    (next H source seed cursor).2.1.counter < 2^64 ∧
    ∀ f ∈ (next H source seed cursor).2.2, ∃ j, j < 2^64 ∧ f = ExtraFrame.expand source seed j := by
  unfold next
  split
  · exact ⟨Nat.mod_lt _ (by positivity),fun f hf => ⟨cursor.counter,bound,by simpa using hf⟩⟩
  · exact ⟨bound,by simp⟩

theorem sample_frames35 (H : Hash) (source : Bool) (seed : State) (fuel : Nat) (cursor : Cursor)
    (bound : cursor.counter < 2^64) :
    (Prelude.sample H source seed fuel cursor).cursor.counter < 2^64 ∧
    ∀ f ∈ (Prelude.sample H source seed fuel cursor).trace,
      ∃ j, j < 2^64 ∧ f = ExtraFrame.expand source seed j := by
  induction fuel generalizing cursor with
  | zero =>
    constructor
    · simpa only [Prelude.sample] using bound
    · simp [Prelude.sample]
  | succ fuel ih =>
    have nx := next_frames35 H source seed cursor bound
    by_cases accepted : (next H source seed cursor).1 < modulus
    · simpa only [Prelude.sample,accepted,ite_true] using nx
    · have tail := ih (next H source seed cursor).2.1 nx.1
      simp only [Prelude.sample,accepted,ite_false]
      refine ⟨tail.1,?_⟩
      intro f member
      rcases List.mem_append.mp member with first | later
      · exact nx.2 f first
      · exact tail.2 f later

theorem stream_frames35 (H : Hash) (source : Bool) (seed : State) (count : Nat) (cursor : Cursor)
    (bound : cursor.counter < 2^64) :
    (Prelude.stream H source seed count cursor).cursor.counter < 2^64 ∧
    ∀ f ∈ (Prelude.stream H source seed count cursor).trace,
      ∃ j, j < 2^64 ∧ f = ExtraFrame.expand source seed j := by
  induction count generalizing cursor with
  | zero =>
    constructor
    · simpa only [Prelude.stream] using bound
    · simp [Prelude.stream]
  | succ count ih =>
    have first := sample_frames35 H source seed 16 cursor bound
    cases value : (Prelude.sample H source seed 16 cursor).value with
    | none => simpa only [Prelude.stream,value] using first
    | some v =>
      have tail := ih (Prelude.sample H source seed 16 cursor).cursor first.1
      simp only [Prelude.stream,value]
      refine ⟨tail.1,?_⟩
      intro f member
      rcases List.mem_append.mp member with now | later
      · exact first.2 f now
      · exact tail.2 f later


/-- Consecutive expansion counters, stated with a symbolic finite range. -/
def CounterRun35 (source : Bool) (seed : State) (start finish : Nat) (frames : Prelude.Trace) : Prop :=
  ∃ n, frames = (List.range' start n).map (ExtraFrame.expand source seed) ∧ finish = start+n

theorem counter_run_append35 (source : Bool) (seed : State) (start middle finish : Nat)
    (a b : Prelude.Trace) (ha : CounterRun35 source seed start middle a)
    (hb : CounterRun35 source seed middle finish b) : CounterRun35 source seed start finish (a++b) := by
  obtain ⟨n,rfl,rfl⟩ := ha
  obtain ⟨m,rfl,rfl⟩ := hb
  refine ⟨n+m,?_,by omega⟩
  rw [← List.map_append,List.range'_append_1]

theorem next_run35 (H : Hash) (source : Bool) (seed : State) (cursor : Cursor)
    (budget : cursor.counter+1 < 2^64) :
    CounterRun35 source seed cursor.counter (next H source seed cursor).2.1.counter (next H source seed cursor).2.2 ∧
      (next H source seed cursor).2.1.counter ≤ cursor.counter+1 := by
  unfold next
  split
  · rw [Nat.mod_eq_of_lt budget]
    exact ⟨⟨1,by simp,rfl⟩,Nat.le_refl _⟩
  · dsimp only
    exact ⟨⟨0,by simp,by simp⟩,by omega⟩

theorem sample_run35 (H : Hash) (source : Bool) (seed : State) (fuel : Nat) (cursor : Cursor)
    (budget : cursor.counter+fuel < 2^64) :
    CounterRun35 source seed cursor.counter (Prelude.sample H source seed fuel cursor).cursor.counter
      (Prelude.sample H source seed fuel cursor).trace ∧
      (Prelude.sample H source seed fuel cursor).cursor.counter ≤ cursor.counter+fuel := by
  induction fuel generalizing cursor with
  | zero => exact ⟨⟨0,by simp [Prelude.sample],by simp [Prelude.sample]⟩,by simp [Prelude.sample]⟩
  | succ fuel ih =>
    have nx := next_run35 H source seed cursor (by omega)
    by_cases accepted : (next H source seed cursor).1 < modulus
    · simpa only [Prelude.sample,accepted,ite_true] using
        (show CounterRun35 source seed cursor.counter (next H source seed cursor).2.1.counter (next H source seed cursor).2.2 ∧
          (next H source seed cursor).2.1.counter ≤ cursor.counter+(fuel+1) from ⟨nx.1,by omega⟩)
    · have tail := ih (next H source seed cursor).2.1 (by omega)
      simp only [Prelude.sample,accepted,ite_false]
      refine ⟨counter_run_append35 source seed _ _ _ _ _ nx.1 tail.1,?_⟩
      exact Nat.le_trans tail.2 (by omega)


theorem stream_run35 (H : Hash) (source : Bool) (seed : State) (count : Nat) (cursor : Cursor)
    (budget : cursor.counter+16*count < 2^64) :
    CounterRun35 source seed cursor.counter (Prelude.stream H source seed count cursor).cursor.counter
      (Prelude.stream H source seed count cursor).trace ∧
      (Prelude.stream H source seed count cursor).cursor.counter ≤ cursor.counter+16*count := by
  induction count generalizing cursor with
  | zero => exact ⟨⟨0,by simp [Prelude.stream],by simp [Prelude.stream]⟩,by simp [Prelude.stream]⟩
  | succ count ih =>
    have first := sample_run35 H source seed 16 cursor (by omega)
    cases value : (Prelude.sample H source seed 16 cursor).value with
    | none =>
      simp only [Prelude.stream,value]
      exact ⟨first.1,Nat.le_trans first.2 (by omega)⟩
    | some v =>
      have tail := ih (Prelude.sample H source seed 16 cursor).cursor (by omega)
      simp only [Prelude.stream,value]
      refine ⟨counter_run_append35 source seed _ _ _ _ _ first.1 tail.1,?_⟩
      exact Nat.le_trans tail.2 (by omega)


theorem nodup_map_on35 {A B : Type} (f : A → B) (xs : List A) (nd : xs.Nodup)
    (injective : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have parts := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro member
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp member
      have ab := injective a List.mem_cons_self b (List.mem_cons_of_mem _ hb) eq.symm
      exact parts.1 (ab.symm ▸ hb)
    · exact ih parts.2 (fun a ha b hb eq => injective a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) eq)

theorem counter_run_nodup35 (source : Bool) (seed : State) (start finish : Nat) (frames : Prelude.Trace)
    (run : CounterRun35 source seed start finish frames) (bound : finish < 2^64) :
    (frames.map ExtraFrame.address).Nodup := by
  obtain ⟨n,rfl,rfl⟩ := run
  rw [List.map_map]
  apply nodup_map_on35 _ _ (List.nodup_range')
  intro i hi j hj equal
  have ib := (List.mem_range'_1.mp hi).2
  have jb := (List.mem_range'_1.mp hj).2
  exact (expand_inputs35 source seed seed i j (by omega) (by omega) equal).2

/-- No wrap and no repeated expansion input for either emitted stream, even
when the final required sample exhausts. -/
theorem actual_stream_nodup35 (H : Hash) (source : Bool) (seed : State) (count : Nat) (bound : count ≤ 21375) :
    ((Prelude.stream H source seed count initial).trace.map ExtraFrame.address).Nodup := by
  have budget : initial.counter+16*count < 2^64 := by simp only [initial]; omega
  have run := stream_run35 H source seed count initial budget
  exact counter_run_nodup35 source seed initial.counter _ _ run.1 (Nat.lt_of_le_of_lt run.2 budget)

def entryMask35 (H : Hash) (d : AttemptData) (x : AspisRR.Public) (q : MaterialEntry35 H d x) : Bytes :=
  (maskFrame (ComposeObligations26P.preludeContext26 H ⟨x,d.variant⟩ q.sec) q.sec.root).address

theorem source_mask_seed_keys35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma) (i j : Nat) (si sj : Store)
    (ri : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store i si)
    (rj : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store j sj)
    (qi : MaterialEntry35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data i si) s.publicInput)
    (qj : MaterialEntry35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data j sj) s.publicInput)
    (equal : sourceHash35 s store cut u sigma (entryMask35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data i si) s.publicInput qi) =
      sourceHash35 s store cut u sigma (entryMask35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data j sj) s.publicInput qj)) : i = j := by
  let H := sourceHash35 s store cut u sigma
  have inputs := source_injective35 s store cut u sigma guard safe
    (source_mask_domain35 s store cut u sigma guard precheck i si ri qi)
    (source_mask_domain35 s store cut u sigma guard precheck j sj rj qj) equal
  have nonces := mask_nonce35 _ _ _ _ _ _ _ _ inputs
  rcases lt_trichotomy i j with before | same | after
  · exact (entry_nonce_distinct35 H s store i j si sj before rj qi qj nonces).elim
  · exact same
  · exact (entry_nonce_distinct35 H s store j i sj si after ri qj qi nonces.symm).elim


def entryContext35 (H : Hash) (d : AttemptData) (x : AspisRR.Public) (q : MaterialEntry35 H d x) : Context :=
  ComposeObligations26P.preludeContext26 H ⟨x,d.variant⟩ q.sec

def entrySource35 (H : Hash) (d : AttemptData) (x : AspisRR.Public) (q : MaterialEntry35 H d x) : Bytes :=
  (sourceFrame (entryContext35 H d x q) q.sec.root).address

def entryBinding35 (H : Hash) (d : AttemptData) (x : AspisRR.Public) (q : MaterialEntry35 H d x) : Bytes :=
  (bindingFrame (entryContext35 H d x q)).address

def entryDSeed35 (H : Hash) (d : AttemptData) (x : AspisRR.Public) (q : MaterialEntry35 H d x) : Bytes :=
  (ExtraFrame.dSeed (H (entryBinding35 H d x q)) (H (entrySource35 H d x q))).address

theorem source_derivation_domains35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (q : MaterialEntry35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data k target) s.publicInput)
    (ms : List Nat)
    (maskOk : (Prelude.stream (sourceHash35 s store cut u sigma) false
      (sourceHash35 s store cut u sigma (entryMask35 (sourceHash35 s store cut u sigma)
        (attemptData7 (backbone21 s).data k target) s.publicInput q)) 21375 initial).value = some ms) :
    entrySource35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data k target) s.publicInput q ∈ sourceWhole35 s store cut u sigma ∧
    entryBinding35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data k target) s.publicInput q ∈ sourceWhole35 s store cut u sigma ∧
    entryDSeed35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data k target) s.publicInput q ∈ sourceWhole35 s store cut u sigma := by
  let H := sourceHash35 s store cut u sigma
  let d := attemptData7 (backbone21 s).data k target
  let ctx := entryContext35 H d s.publicInput q
  have all (f : ExtraFrame) (member : f ∈ [sourceFrame ctx q.sec.root,bindingFrame ctx,
      ExtraFrame.dSeed (answer H (bindingFrame ctx)) (answer H (sourceFrame ctx q.sec.root))]) :
      f.address ∈ sourceWhole35 s store cut u sigma := by
    have read := prelude_derivation_read35 H d s.publicInput q ms maskOk f member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · exact source_prelude_whole35 s store cut u sigma guard precheck k target reached _ trivial .seed rfl read
    · exact source_prelude_whole35 s store cut u sigma guard precheck k target reached _ trivial .binding rfl read
    · exact source_prelude_whole35 s store cut u sigma guard precheck k target reached _ trivial .seed rfl read
  exact ⟨all _ List.mem_cons_self,
    all _ (List.mem_cons_of_mem _ List.mem_cons_self),
    all _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩

/-- Chronological stream-read ordinal equals the emitted counter, on all
success and exhaustion paths. This attaches stream roles to native encoders. -/
theorem actual_stream_slot35 (H : Hash) (source : Bool) (seed : State) (count : Nat) (bound : count ≤ 21375)
    (i : Nat) (ib : i < (Prelude.stream H source seed count initial).trace.length) :
    (Prelude.stream H source seed count initial).trace[i]? = some (ExtraFrame.expand source seed i) := by
  have budget : initial.counter+16*count < 2^64 := by simp only [initial]; omega
  obtain ⟨n,frames,_⟩ := (stream_run35 H source seed count initial budget).1
  have length : (Prelude.stream H source seed count initial).trace.length = n := by
    rw [frames,List.length_map,List.length_range']
  rw [frames,List.getElem?_map,List.getElem?_range' (by omega)]
  simp only [initial,Nat.one_mul,Nat.zero_add,Option.map_some]

theorem native_stream_slot35 (H : Hash) (source : Bool) (seed : State) (count : Nat) (bound : count ≤ 21375)
    (i : Nat) (ib : i < (eval H (streamCode source seed count initial)).1.length) :
    (eval H (streamCode source seed count initial)).1[i]? =
      some ((ExtraFrame.expand source seed i).address,answer H (ExtraFrame.expand source seed i)) := by
  rw [streamCode_eval] at ib ⊢
  simp only [reads,List.length_map] at ib
  change ((Prelude.stream H source seed count initial).trace.map (fun f => (f.address,answer H f)))[i]? = _
  rw [List.getElem?_map,actual_stream_slot35 H source seed count bound i ib]
  rfl


theorem source_d_seed_keys35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma) (i j : Nat) (si sj : Store)
    (ri : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store i si)
    (rj : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store j sj)
    (qi : MaterialEntry35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data i si) s.publicInput)
    (qj : MaterialEntry35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data j sj) s.publicInput)
    (mi mj : List Nat)
    (maskI : (Prelude.stream (sourceHash35 s store cut u sigma) false
      (sourceHash35 s store cut u sigma (entryMask35 (sourceHash35 s store cut u sigma)
        (attemptData7 (backbone21 s).data i si) s.publicInput qi)) 21375 initial).value = some mi)
    (maskJ : (Prelude.stream (sourceHash35 s store cut u sigma) false
      (sourceHash35 s store cut u sigma (entryMask35 (sourceHash35 s store cut u sigma)
        (attemptData7 (backbone21 s).data j sj) s.publicInput qj)) 21375 initial).value = some mj)
    (equal : sourceHash35 s store cut u sigma (entryDSeed35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data i si) s.publicInput qi) =
      sourceHash35 s store cut u sigma (entryDSeed35 (sourceHash35 s store cut u sigma)
      (attemptData7 (backbone21 s).data j sj) s.publicInput qj)) : i = j := by
  let H := sourceHash35 s store cut u sigma
  have di := source_derivation_domains35 s store cut u sigma guard precheck i si ri qi mi maskI
  have dj := source_derivation_domains35 s store cut u sigma guard precheck j sj rj qj mj maskJ
  have inputs := source_injective35 s store cut u sigma guard safe di.2.2 dj.2.2 equal
  have bindings := (dseed_operands35 _ _ _ _ inputs).1
  have bindingInputs := source_injective35 s store cut u sigma guard safe di.2.1 dj.2.1 bindings
  have nonces := binding_nonce35 _ _ _ _ _ _ bindingInputs
  rcases lt_trichotomy i j with before | same | after
  · exact (entry_nonce_distinct35 H s store i j si sj before rj qi qj nonces).elim
  · exact same
  · exact (entry_nonce_distinct35 H s store j i sj si after ri qj qi nonces.symm).elim


theorem sample_cursor_witness35 (H : Hash) (source : Bool) (seed : State) (fuel i : Nat) :
    ∃ used, used ≤ fuel ∧ (Prelude.sample H source seed fuel (ComposeArithmetic17P.cursor17 H source seed i)).cursor =
      ComposeArithmetic17P.cursor17 H source seed (i+used) := by
  induction fuel generalizing i with
  | zero => exact ⟨0,by omega,by simp only [Prelude.sample,Nat.add_zero]⟩
  | succ fuel ih =>
    have nx := (ComposeArithmetic17P.next_cursor17 H source seed i).2
    by_cases accepted : (next H source seed (ComposeArithmetic17P.cursor17 H source seed i)).1 < modulus
    · refine ⟨1,by omega,?_⟩
      simpa only [Prelude.sample,accepted,ite_true] using nx
    · obtain ⟨used,ub,eq⟩ := ih (i+1)
      refine ⟨used+1,by omega,?_⟩
      simp only [Prelude.sample,accepted,ite_false]
      rw [nx,eq]
      congr 1
      omega

theorem stream_cursor_witness35 (H : Hash) (source : Bool) (seed : State) (count i : Nat) :
    ∃ used, used ≤ 16*count ∧ (Prelude.stream H source seed count (ComposeArithmetic17P.cursor17 H source seed i)).cursor =
      ComposeArithmetic17P.cursor17 H source seed (i+used) := by
  induction count generalizing i with
  | zero => exact ⟨0,by omega,by simp only [Prelude.stream,Nat.add_zero]⟩
  | succ count ih =>
    obtain ⟨first,fb,firstEq⟩ := sample_cursor_witness35 H source seed 16 i
    cases value : (Prelude.sample H source seed 16 (ComposeArithmetic17P.cursor17 H source seed i)).value with
    | none =>
      refine ⟨first,by omega,?_⟩
      simpa only [Prelude.stream,value] using firstEq
    | some v =>
      obtain ⟨later,lb,laterEq⟩ := ih (i+first)
      refine ⟨first+later,by omega,?_⟩
      simp only [Prelude.stream,value]
      rw [firstEq,laterEq]
      congr 1
      omega

/-- Tight emitted stream capacities, without evaluating any sample or oracle
answer. Exhaustion is covered by the same candidate-budget witness. -/
theorem actual_stream_capacity35 (H : Hash) (source : Bool) (seed : State) (count : Nat) (bound : count ≤ 21375) :
    (Prelude.stream H source seed count initial).trace.length ≤ 2*count := by
  obtain ⟨used,ub,cursor⟩ := stream_cursor_witness35 H source seed count 0
  simp only [ComposeArithmetic17P.cursor_initial17,Nat.zero_add] at cursor
  have counter := congrArg Cursor.counter cursor
  simp only [ComposeArithmetic17P.cursor17] at counter
  have ceil : (used+7)/8 ≤ 2*count := by omega
  have cb : (Prelude.stream H source seed count initial).cursor.counter ≤ 2*count := by
    rw [counter]
    exact Nat.le_trans (Nat.mod_le _ _) ceil
  have budget : initial.counter+16*count < 2^64 := by simp only [initial]; omega
  obtain ⟨n,frames,finish⟩ := (stream_run35 H source seed count initial budget).1
  have length : (Prelude.stream H source seed count initial).trace.length = n := by
    rw [frames,List.length_map,List.length_range']
  have countEq : (Prelude.stream H source seed count initial).cursor.counter = n := by
    simpa only [initial,Nat.zero_add] using finish
  rw [countEq] at cb
  rw [length]
  exact cb

theorem native_stream_capacity35 (H : Hash) (source : Bool) (seed : State) (count : Nat) (bound : count ≤ 21375) :
    (eval H (streamCode source seed count initial)).1.length ≤ 2*count := by
  rw [streamCode_eval]
  simpa only [reads,List.length_map] using actual_stream_capacity35 H source seed count bound


/-- Tight role indices used by ReceivedTape18, including exhausted attempts. -/
theorem native_stream_index_bounds35 (H : Hash) (maskSeed dSeed : State) :
    (∀ i, i < (eval H (streamCode false maskSeed 21375 initial)).1.length → i < 42750) ∧
    (∀ i, i < (eval H (streamCode true dSeed 4096 initial)).1.length → i < 8192) := by
  constructor
  · intro i ib
    have cap := native_stream_capacity35 H false maskSeed 21375 (by omega)
    omega
  · intro i ib
    have cap := native_stream_capacity35 H true dSeed 4096 (by omega)
    omega


/-- Symbolic row concatenation. The second segment begins at the first
segment's actual returned state; neither segment is concretely replayed. -/
theorem rows_add35 (x : AspisRR.Public) (H : Hash) (messages : Nat → Fin 256 × Bytes)
    (row m n : Nat) (state : State) :
    (eval H (rowsCode3 x messages row (m+n) state)).1 =
      (eval H (rowsCode3 x messages row m state)).1 ++
      (eval H (rowsCode3 x messages (row+m) n
        (eval H (rowsCode3 x messages row m state)).2.state)).1 ∧
    (eval H (rowsCode3 x messages row (m+n) state)).2.state =
      (eval H (rowsCode3 x messages (row+m) n
        (eval H (rowsCode3 x messages row m state)).2.state)).2.state := by
  induction m generalizing row state with
  | zero => simp only [Nat.zero_add,Nat.add_zero,rowsCode3,eval,List.nil_append,and_self]
  | succ m ih =>
    simp only [Nat.succ_add,rowsCode3,eval_bind,eval,List.append_nil]
    have splitRows := ih (row+1) (eval H (stepCode3 x state row (messages row).1 (messages row).2)).2.state
    constructor
    · rw [splitRows.1]
      simp only [List.append_assoc,Nat.add_assoc,Nat.add_comm 1 m]
    · simpa only [Nat.add_assoc,Nat.add_comm 1 m] using splitRows.2


theorem rows_two_code35 (x : AspisRR.Public) (p : Nat → Fin 256 × Bytes) (state : State)
    (h0 : p 0 = (0,[])) (h1 : p 1 = (0,[])) :
    rowsCode3 x p 0 2 state = rowsCode3 x (fun _ => (0,[])) 0 2 state := by
  simp only [rowsCode3,h0,h1]

theorem rows_two_state35 (x : AspisRR.Public) (H : Hash) (state : State) :
    (eval H (rowsCode3 x (fun _ => (0,[])) 0 2 state)).2.state =
      (Semantic.step x H (Semantic.step x H state 0 0 []).state 1 0 []).state := by
  rw [rowsCode3_eval]
  rfl

theorem rows_fifteen_split35 (x : AspisRR.Public) (H : Hash) (root : State) (mask : Semantic.Q) (state : State) :
    (eval H (rowsCode3 x (Semantic.payloads root mask) 0 15 state)).1 =
      (eval H (rowsCode3 x (fun _ => (0,[])) 0 2 state)).1 ++
      (eval H (rowsCode3 x (Semantic.payloads root mask) 2 13
        (Semantic.step x H (Semantic.step x H state 0 0 []).state 1 0 []).state)).1 := by
  have h := (rows_add35 x H (Semantic.payloads root mask) 0 2 13 state).1
  rw [rows_two_code35 x _ state rfl rfl,rows_two_state35] at h
  exact h

/-- All fifteen semantic rows, transported around the interposed C2 builder.
Failure before C2 is covered separately by the first-two-row theorem. -/
theorem semantic_fifteen_reads35 (x : AspisRR.Public) (H : Hash) (attempt : Nat) (coins : Coins)
    (store : Store) (r : Ready) (state : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (sem : Semantic.Success)
    (success : (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).2.outcome = .success sem) :
    ∃ hs root, root = (eval H (c2Code3 x (Semantic.c2Input attempt r hs (fun _ => enc (restrictReady r))) 18)).2.1 ∧
      ∀ v ∈ (eval H (rowsCode3 x (Semantic.payloads root (mask (restrictReady r) hs)) 0 15 state)).1,
        v ∈ (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).1 := by
  simp only [semanticCode,eval_bind,stepCode3_eval] at success ⊢
  split at success
  · simp [eval] at success
  · split at success
    · simp [eval] at success
    · split at success
      · simp [eval] at success
      · split at success
        · simp [eval] at success
        · rename_i hs hpad hlen hsum
          simp only [if_neg hlen,if_neg hsum,eval_bind,eval,List.append_nil]
          refine ⟨hs,_,rfl,?_⟩
          intro v member
          rw [rows_fifteen_split35,List.mem_append] at member
          rcases member with first | later
          · rw [rows_two_trace35] at first
            simp only [stepCode3_eval,List.mem_append] at first ⊢
            tauto
          · simp only [List.mem_append]
            tauto


theorem semantic_kind_whole35 (row : Nat) : wholeKind35 (semanticKind35 row) = some .transcriptState := by
  unfold semanticKind35
  split_ifs <;> rfl

theorem semantic_prefix_payload_width35 (root : State) (mask : Semantic.Q) (row : Nat) (bound : row < 15) :
    (Semantic.payloads root mask row).2.length = semanticPayloadWidth35 row := by
  interval_cases row <;> simp [Semantic.payloads,semanticPayloadWidth35,bytes_length,semantic_wide_width35]

theorem fifteen_rows_honest_reads35 {C D : Type} (H : Hash) (d : AttemptData) (x : AspisRR.Public)
    (history : AspisRR.History) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D)
    (ready : Ready) (q : PreludeSource35 H d x ready)
    (accepted : (eval H (preludeProgram14m d x)).2.outcome = .Accepted ready)
    (sem : Semantic.Success)
    (success : (eval H (semanticProgram35 H d x ready helper padding enc mask)).2.outcome = .success sem) :
    ∃ hs c2root, c2root = (eval H (c2Code3 x
      (Semantic.c2Input (nonceId d.coins.1) ready hs (fun _ => enc (restrictReady ready))) 18)).2.1 ∧
      ∀ v ∈ (sourceSemanticRoot35 H d x ready q,H (sourceSemanticRoot35 H d x ready q)) ::
        (eval H (rowsCode3 x (Semantic.payloads c2root (mask (restrictReady ready) hs)) 0 15
          (H (sourceSemanticRoot35 H d x ready q)))).1,
        v ∈ (eval H (honestCode6 (fun _ : Unit => d) () x history helper padding enc mask a4 a5)).1 := by
  obtain ⟨hs,c2root,rootEq,reads⟩ := semantic_fifteen_reads35 x H (nonceId d.coins.1) d.coins
    (eval H (preludeProgram14m d x)).2.store ready
    (lastState3 (eval H (treeCode x (input (nonceId d.coins.1) ready) 18)).2)
    _ helper (Semantic.applyPadding padding) enc mask sem success
  rw [native_semantic_state35 H d x ready q] at reads
  refine ⟨hs,c2root,rootEq,?_⟩
  intro v member
  rcases List.mem_cons.mp member with rfl | later
  · exact first_rows_honest_reads35 H d x history helper padding enc mask a4 a5 ready q accepted _ List.mem_cons_self
  · apply semantic_honest_reads35 H d x history helper padding enc mask a4 a5 ready accepted v
    unfold semanticProgram35
    dsimp only
    rw [native_semantic_state35 H d x ready q]
    exact reads v later


theorem source_fifteen_rail_domain35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (precheck : publicPrecheck21 s = true)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (ready : Ready)
    (q : PreludeSource35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data k target) s.publicInput ready)
    (accepted : (eval (sourceHash35 s store cut u sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).2.outcome = .Accepted ready)
    (sem : Semantic.Success)
    (success : (eval (sourceHash35 s store cut u sigma)
      (semanticProgram35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data k target) s.publicInput ready s.helper
        (paddingAt14m (sourceHash35 s store cut u sigma) (backbone21 s) (padding21 s)
          (attemptData7 (backbone21 s).data k target)) (backbone21 s).encodeC2 (backbone21 s).maskSum)).2.outcome = .success sem) :
    ∃ hs c2root, c2root = (eval (sourceHash35 s store cut u sigma) (c2Code3 s.publicInput
      (Semantic.c2Input (nonceId (s.data k).coins.1) ready hs
        (fun _ => (backbone21 s).encodeC2 (restrictReady ready))) 18)).2.1 ∧
      RailDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma)
        (sourceSemanticRoot35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data k target) s.publicInput ready q)
        (semanticRail35 (Semantic.payloads c2root ((backbone21 s).maskSum (restrictReady ready) hs))) 15 := by
  let H := sourceHash35 s store cut u sigma
  let d := attemptData7 (backbone21 s).data k target
  let pad := paddingAt14m H (backbone21 s) (padding21 s) d
  let root := sourceSemanticRoot35 H d s.publicInput ready q
  obtain ⟨hs,c2root,rootEq,reads⟩ := fifteen_rows_honest_reads35 H d s.publicInput s.history s.helper pad
    (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4 (backbone21 s).arith5 ready q accepted sem success
  let messages := Semantic.payloads c2root ((backbone21 s).maskSum (restrictReady ready) hs)
  refine ⟨hs,c2root,rootEq,?_⟩
  have nativeReads : ∀ v ∈ (root,H root)::(eval H (rowsCode3 s.publicInput messages 0 15 (H root))).1,
      v ∈ (eval H (honestCallGuarded21 s store)).1 := by
    intro v hv
    apply reached_guarded_reads35 H s store k target precheck reached v
    have same := congrArg Prod.fst (ComposeObligations26P.attempt_body26 H s k target)
    dsimp only at same
    rw [same]
    exact reads v hv
  have domain := rows_rail_domain35 s.publicInput H root messages 15
  have sourceDomain := rail_domain_mono35 H _ _ root (semanticRail35 messages) 15
    (readDomain_mono35 _ _ nativeReads) domain
  apply source_rail_domain35 s store cut u sigma root _ 15 sourceDomain .semanticStart .transcriptState
    (semantic_start_shape35 s.publicInput _) rfl
  intro i ib
  refine ⟨semanticKind35 i,.transcriptState,?_,semantic_kind_whole35 i⟩
  exact semantic_shape35 _ _ i (messages i).1 (messages i).2 (by omega)
    (semantic_prefix_payload_width35 c2root _ i ib)


/-- Source semantic-rail keys for arbitrary emitted payload callbacks. The
native prefix lemma above supplies the complete first fifteen-row domains. -/
theorem source_semantic_rail_keys35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (a b : Nat) (sa sb : Store)
    (ra : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a sa)
    (rb : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store b sb)
    (va vb : Ready)
    (qa : PreludeSource35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data a sa) s.publicInput va)
    (qb : PreludeSource35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data b sb) s.publicInput vb)
    (aa : (eval (sourceHash35 s store cut u sigma) (preludeProgram14m (attemptData7 (backbone21 s).data a sa) s.publicInput)).2.outcome = .Accepted va)
    (ab : (eval (sourceHash35 s store cut u sigma) (preludeProgram14m (attemptData7 (backbone21 s).data b sb) s.publicInput)).2.outcome = .Accepted vb)
    (A B : Nat → Fin 256 × Bytes) (cap : Nat) (capBound : cap ≤ 27)
    (da : RailDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma)
      (sourceSemanticRoot35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data a sa) s.publicInput va qa) (semanticRail35 A) cap)
    (db : RailDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma)
      (sourceSemanticRoot35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data b sb) s.publicInput vb qb) (semanticRail35 B) cap)
    (i j : Nat) (ib : i < cap) (jb : j < cap) (pa pb : Bool)
    (equal : phaseInput35 (sourceHash35 s store cut u sigma
      (semanticRail35 A i (railBefore35 (sourceHash35 s store cut u sigma)
        (sourceSemanticRoot35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data a sa) s.publicInput va qa) (semanticRail35 A) i))) pa =
      phaseInput35 (sourceHash35 s store cut u sigma
      (semanticRail35 B j (railBefore35 (sourceHash35 s store cut u sigma)
        (sourceSemanticRoot35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data b sb) s.publicInput vb qb) (semanticRail35 B) j))) pb) :
    a = b ∧ i = j ∧ pa = pb := by
  let H := sourceHash35 s store cut u sigma
  have keys := rail_phase_key35 H (sourceWhole35 s store cut u sigma) _ _ (semanticRail35 A) (semanticRail35 B) cap
    da db (source_injective35 s store cut u sigma guard safe)
    (fun row _ st sv eq => semantic_rail_operands35 A B row st sv eq)
    (fun row rh col ch st sv eq => semantic_rail_rows35 A B row col (by omega) (by omega) st sv eq)
    i j ib jb pa pb equal
  have roots := semantic_start_operand35 s.publicInput _ _ keys.1
  have treeKeys := source_c1_labels35 s store cut u sigma guard precheck safe a b sa sb ra rb va vb qa qb aa ab
    18 18 0 0 (by omega) (by omega) (by simp [PModel.width]) (by simp [PModel.width]) roots
  exact ⟨treeKeys.1,keys.2.1,keys.2.2⟩


theorem rail_domain_le35 (H : Hash) (D : Set Bytes) (root : Bytes) (A : Nat → State → Bytes)
    (small large : Nat) (bound : small ≤ large) (domain : RailDomain35 H D root A large) :
    RailDomain35 H D root A small :=
  ⟨domain.1,fun i ib => domain.2 i (by omega)⟩

/-- Two attempts may stop at different private boundaries. Only their
actually reached prefixes are used; no unused suffix is added to the domain. -/
theorem rail_absorb_key_cuts35 (H : Hash) (D : Set Bytes) (root other : Bytes)
    (A B : Nat → State → Bytes) (capA capB : Nat)
    (da : RailDomain35 H D root A capA) (db : RailDomain35 H D other B capB)
    (injective : Set.InjOn H D)
    (operand : ∀ i, i < min capA capB → ∀ s t, A i s = B i t → s = t)
    (row : ∀ i, i < capA → ∀ j, j < capB → ∀ s t, A i s = B j t → i = j)
    (i j : Nat) (ib : i < capA) (jb : j < capB)
    (equal : H (A i (railBefore35 H root A i)) = H (B j (railBefore35 H other B j))) :
    root = other ∧ i = j := by
  have inputs := injective (da.2 i ib).1 (db.2 j jb).1 equal
  have ij := row i ib j jb _ _ inputs
  subst j
  have im : i < min capA capB := by omega
  exact ⟨rail_anchor35 H D root other A B (min capA capB)
    (rail_domain_le35 H D root A _ capA (Nat.min_le_left _ _) da)
    (rail_domain_le35 H D other B _ capB (Nat.min_le_right _ _) db)
    injective operand i (by omega) (operand i im _ _ inputs),rfl⟩

theorem rail_phase_key_cuts35 (H : Hash) (D : Set Bytes) (root other : Bytes)
    (A B : Nat → State → Bytes) (capA capB : Nat)
    (da : RailDomain35 H D root A capA) (db : RailDomain35 H D other B capB)
    (injective : Set.InjOn H D)
    (operand : ∀ i, i < min capA capB → ∀ s t, A i s = B i t → s = t)
    (row : ∀ i, i < capA → ∀ j, j < capB → ∀ s t, A i s = B j t → i = j)
    (i j : Nat) (ib : i < capA) (jb : j < capB) (a b : Bool)
    (equal : phaseInput35 (H (A i (railBefore35 H root A i))) a =
      phaseInput35 (H (B j (railBefore35 H other B j))) b) : root = other ∧ i = j ∧ a = b := by
  have states := phase_key35 _ _ a b equal
  have keys := rail_absorb_key_cuts35 H D root other A B capA capB da db injective operand row i j ib jb states.1
  exact ⟨keys.1,keys.2,states.2⟩


/-- A native row chain retains actual received states and payloads, including
its final row when a private refusal follows that row. -/
inductive RowChain35 (x : AspisRR.Public) (H : Hash) : Nat → State → List Row4 → Prop where
  | nil (row : Nat) (state : State) : RowChain35 x H row state []
  | cons (row : Nat) (state : State) (tag : Fin 256) (payload : Bytes) (tail : List Row4)
      (next : RowChain35 x H (row+1) (rowAnswers4 x H state row tag payload).advanced tail) :
      RowChain35 x H row state ((rowAnswers4 x H state row tag payload)::tail)

def RowDomain35 (x : AspisRR.Public) (D : Set Bytes) (rows : List Row4) : Prop :=
  ∀ z ∈ rows, AspisRR.Repaired.frameAddress x (.semantic z.before z.row z.tag z.payload) ∈ D ∧
    advanceInput z.absorbed ∈ D

theorem sumcheck_chain35 {C : Type} (a : Arith4 C) (columns : C) (sem : Semantic.Success)
    (x : AspisRR.Public) (H : Hash) (n r : Nat) (c : Cursor4) (o : SumResult4)
    (path : SumPath4 a columns sem x H n r c o) : RowChain35 x H (15+r) c.state o.rows := by
  induction path with
  | terminal r c => exact .nil _ _
  | boundary n r c hb => exact .nil _ _
  | extra n r c hb he => exact .cons _ _ _ _ _ (.nil _ _)
  | next n r c o hb he tail ih =>
    apply RowChain35.cons
    simpa only [acceptedRound4,challenged4,Nat.add_assoc] using ih

theorem sumcheck_row_shapes35 {C : Type} (a : Arith4 C) (columns : C) (sem : Semantic.Success)
    (x : AspisRR.Public) (H : Hash) (n r : Nat) (c : Cursor4) (o : SumResult4)
    (path : SumPath4 a columns sem x H n r c o) :
    ∀ z ∈ o.rows, 15+r ≤ z.row ∧ z.row < 15+r+n ∧ z.tag = 2 ∧ z.payload.length = 896 := by
  induction path with
  | terminal r c => simp
  | boundary n r c hb => simp
  | extra n r c hb he =>
    intro z member
    have eq := List.mem_singleton.mp member
    subst z
    exact ⟨by simp [rowAnswers4],by simp [rowAnswers4],rfl,(a.encodeRound _).property⟩
  | next n r c o hb he tail ih =>
    intro z member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨by simp [rowAnswers4],by simp [rowAnswers4],rfl,(a.encodeRound _).property⟩
    · have h := ih z later
      exact ⟨by omega,by omega,h.2.2.1,h.2.2.2⟩

theorem row_chain_row35 (x : AspisRR.Public) (H : Hash) (row : Nat) (state : State) (rows : List Row4)
    (chain : RowChain35 x H row state rows) (i : Nat) (z : Row4) (hit : rows[i]? = some z) : z.row = row+i := by
  induction chain generalizing i with
  | nil row state => simp at hit
  | cons row state tag payload tail next ih =>
    cases i with
    | zero =>
      have eq := Option.some.inj hit
      subst z
      rfl
    | succ i =>
      have eq := ih i (by simpa only [List.getElem?_cons_succ] using hit)
      simpa only [Nat.add_assoc,Nat.add_comm 1 i] using eq


theorem row_chain_answers35 (x : AspisRR.Public) (H : Hash) (row : Nat) (state : State) (rows : List Row4)
    (chain : RowChain35 x H row state rows) :
    ∀ z ∈ rows,
      z.absorbed = H (AspisRR.Repaired.frameAddress x (.semantic z.before z.row z.tag z.payload)) ∧
      z.squeezed = H (challengeInput z.absorbed) ∧ z.advanced = H (advanceInput z.absorbed) := by
  induction chain with
  | nil => simp
  | cons row state tag payload tail next ih =>
    intro z member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨rfl,rfl,rfl⟩
    · exact ih z later

/-- Backward provenance through an actually reached row prefix. It permits
arbitrary tags/payloads and does not assume either arithmetic path succeeds. -/
theorem row_chain_back35 (x : AspisRR.Public) (H : Hash) (D : Set Bytes) (injective : Set.InjOn H D)
    (row : Nat) (sa sb : State) (rowsA rowsB : List Row4)
    (cha : RowChain35 x H row sa rowsA) (chb : RowChain35 x H row sb rowsB)
    (da : RowDomain35 x D rowsA) (db : RowDomain35 x D rowsB)
    (i : Nat) (z w : Row4) (za : rowsA[i]? = some z) (wb : rowsB[i]? = some w)
    (equal : z.before = w.before) : sa = sb := by
  induction i generalizing row sa sb rowsA rowsB z w with
  | zero =>
    cases cha with
    | nil => simp at za
    | cons row sa ta pa tailA nextA =>
      cases chb with
      | nil => simp at wb
      | cons row sb tb pb tailB nextB =>
        have ze := Option.some.inj za
        have we := Option.some.inj wb
        subst z
        subst w
        exact equal
  | succ i ih =>
    cases cha with
    | nil => simp at za
    | cons row sa ta pa tailA nextA =>
      cases chb with
      | nil => simp at wb
      | cons row sb tb pb tailB nextB =>
        have daTail : RowDomain35 x D tailA := fun z hz => da z (List.mem_cons_of_mem _ hz)
        have dbTail : RowDomain35 x D tailB := fun z hz => db z (List.mem_cons_of_mem _ hz)
        have previous := ih (row+1) _ _ tailA tailB nextA nextB daTail dbTail z w
          (by simpa only [List.getElem?_cons_succ] using za)
          (by simpa only [List.getElem?_cons_succ] using wb) equal
        have ha := da _ List.mem_cons_self
        have hb := db _ List.mem_cons_self
        have advanceInputs := injective ha.2 hb.2 previous
        have absorbed := advance_operand35 _ _ advanceInputs
        have inputs := injective ha.1 hb.1 absorbed
        exact semantic_operand35 sa sb row row ta tb pa pb inputs


theorem row_chain_absorb_keys35 (x : AspisRR.Public) (H : Hash) (D : Set Bytes) (injective : Set.InjOn H D)
    (row : Nat) (sa sb : State) (rowsA rowsB : List Row4)
    (cha : RowChain35 x H row sa rowsA) (chb : RowChain35 x H row sb rowsB)
    (da : RowDomain35 x D rowsA) (db : RowDomain35 x D rowsB)
    (i j : Nat) (z w : Row4) (za : rowsA[i]? = some z) (wb : rowsB[j]? = some w)
    (zb : z.row < 27) (wbound : w.row < 27) (equal : z.absorbed = w.absorbed) : sa = sb ∧ i = j := by
  have zm := List.mem_of_getElem? za
  have wm := List.mem_of_getElem? wb
  have zaHash := (row_chain_answers35 x H row sa rowsA cha z zm).1
  have wbHash := (row_chain_answers35 x H row sb rowsB chb w wm).1
  have inputs := injective (da z zm).1 (db w wm).1 (zaHash.symm.trans (equal.trans wbHash))
  have rows := semantic_row35 z.before w.before z.row w.row z.tag w.tag z.payload w.payload zb wbound inputs
  have zi := row_chain_row35 x H row sa rowsA cha i z za
  have wj := row_chain_row35 x H row sb rowsB chb j w wb
  have ij : i = j := by omega
  subst j
  have previous := semantic_operand35 z.before w.before z.row w.row z.tag w.tag z.payload w.payload inputs
  exact ⟨row_chain_back35 x H D injective row sa sb rowsA rowsB cha chb da db i z w za wb previous,rfl⟩

theorem row_chain_phase_keys35 (x : AspisRR.Public) (H : Hash) (D : Set Bytes) (injective : Set.InjOn H D)
    (row : Nat) (sa sb : State) (rowsA rowsB : List Row4)
    (cha : RowChain35 x H row sa rowsA) (chb : RowChain35 x H row sb rowsB)
    (da : RowDomain35 x D rowsA) (db : RowDomain35 x D rowsB)
    (i j : Nat) (z w : Row4) (za : rowsA[i]? = some z) (wb : rowsB[j]? = some w)
    (zb : z.row < 27) (wbound : w.row < 27) (a b : Bool)
    (equal : phaseInput35 z.absorbed a = phaseInput35 w.absorbed b) : sa = sb ∧ i = j ∧ a = b := by
  have states := phase_key35 _ _ a b equal
  have keys := row_chain_absorb_keys35 x H D injective row sa sb rowsA rowsB cha chb da db i j z w za wb zb wbound states.1
  exact ⟨keys.1,keys.2,states.2⟩

attribute [local irreducible] Semantic.rows Semantic.root Semantic.tree

/-- Fixed-carrier state equation via the existing symbolic semantic receipt;
no concrete C2 result is substituted through a dependent carrier. -/
theorem semantic_fixed_state35 (x : AspisRR.Public) (H : Hash) (attempt : Nat) (coins : Coins)
    (store : Store) (r : Ready) (state : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (sem : Semantic.Success)
    (success : (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).2.outcome = .success sem) :
    sem.state = (eval H (rowsCode3 x (Semantic.payloads sem.c2 (mask (restrictReady r) sem.helper)) 0 15 state)).2.state := by
  obtain ⟨raw,hs,hh,hp,hl,hz,semEq,_⟩ := ComposeObligations26P.semantic_data26 x H attempt coins store r state prior helper pad enc mask sem success
  rw [semEq,rowsCode3_eval]
  let root := Semantic.root x H (Semantic.c2Input attempt r hs (fun _ => enc (restrictReady r))) 18
  let messages := Semantic.payloads root (mask (restrictReady r) hs)
  have eq := (rows_add35 x H messages 0 2 13 state).2
  rw [rows_two_code35 x _ state rfl rfl,rows_two_state35] at eq
  simp only [rowsCode3_eval] at eq
  exact eq.symm


theorem source_read_whole35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (address : Bytes) (value : State)
    (member : (address,value) ∈ (eval (sourceHash35 s store cut u sigma) (honestCallGuarded21 s store)).1)
    (k : Kind35) (w : WholeKind30) (shape : Shape35 s.publicInput.pubBytes.length k address)
    (whole : wholeKind35 k = some w) : address ∈ sourceWhole35 s store cut u sigma :=
  whole_read_domain35 s.publicInput.pubBytes.length (sourceAddresses35 s store) (sourceAnchor35 s store)
    (sourceShared35 s store) 28427056 (honestCallGuarded21 s store) cut u sigma (source_cover35 s store)
    (read_counts21 (sourceHash35 s store cut u sigma) s store).2 (address,value) member k w shape whole

theorem source_sumcheck_domain35 {C D X : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (a : Arith4 X) (columns : X) (sem : Semantic.Success) (n r : Nat) (c : Cursor4) (o : SumResult4)
    (path : SumPath4 a columns sem s.publicInput (sourceHash35 s store cut u sigma) n r c o)
    (bound : r+n ≤ 10)
    (included : ∀ v ∈ (eval (sourceHash35 s store cut u sigma) (sumcheckCode a columns sem s.publicInput n r c)).1,
      v ∈ (eval (sourceHash35 s store cut u sigma) (honestCallGuarded21 s store)).1) :
    RowDomain35 s.publicInput (sourceWhole35 s store cut u sigma) o.rows := by
  let H := sourceHash35 s store cut u sigma
  intro z member
  have data := sumcheck_row_shapes35 a columns sem s.publicInput H n r c o path z member
  have rb : z.row < 27 := by omega
  have payload : z.payload.length = semanticPayloadWidth35 z.row := by
    rw [data.2.2.2]
    simp only [semanticPayloadWidth35,if_neg (by omega : z.row ≠ 2),
      if_neg (by omega : ¬ z.row < 14),if_neg (by omega : z.row ≠ 14),if_pos (by omega : z.row < 25)]
  have rowRead : (AspisRR.Repaired.frameAddress s.publicInput (.semantic z.before z.row z.tag z.payload),z.absorbed) ∈
      (eval H (sumcheckCode a columns sem s.publicInput n r c)).1 := by
    rw [sumcheckCode_path _ _ _ _ _ _ _ _ _ path]
    exact List.mem_flatMap.mpr ⟨z,member,List.mem_cons_self⟩
  have advanceRead : (advanceInput z.absorbed,z.advanced) ∈
      (eval H (sumcheckCode a columns sem s.publicInput n r c)).1 := by
    rw [sumcheckCode_path _ _ _ _ _ _ _ _ _ path]
    exact List.mem_flatMap.mpr ⟨z,member,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  exact ⟨source_read_whole35 s store cut u sigma _ _ (included _ rowRead) (semanticKind35 z.row) .transcriptState
      (semantic_shape35 _ z.before z.row z.tag z.payload rb payload) (semantic_kind_whole35 z.row),
    source_read_whole35 s store cut u sigma _ _ (included _ advanceRead) .advance .transcriptState (advance_shape35 _ _) rfl⟩


theorem prefix_second35 (H : Hash) (d : AttemptData) (x : AspisRR.Public)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (ready : Ready) (accepted : (eval H (preludeProgram14m d x)).2.outcome = .Accepted ready) :
    (eval H (prefixExecution9 d x helper padding enc mask)).2.2 =
      some (eval H (semanticProgram35 H d x ready helper padding enc mask)).2 := by
  simp only [preludeProgram14m] at accepted
  simp only [prefixExecution9,eval_bind,accepted,eval]
  rfl

/-- A reached arithmetic material is recovered from the literal successful
native prefix, not from a publishing-only record or a consistency premise. -/
theorem native_material_prefix35 (H : Hash) (d : AttemptData) (x : AspisRR.Public) (history : AspisRR.History)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (m : Material4)
    (material : prefixMaterial4 d x (eval H (honestCode3 (fun _ : Unit => d) () x history helper padding enc mask)).1
      helper padding enc mask = some m) :
    ∃ ready sem, (eval H (preludeProgram14m d x)).2.outcome = .Accepted ready ∧
      (eval H (semanticProgram35 H d x ready helper padding enc mask)).2.outcome = .success sem ∧
      m = restrictMaterial4 ⟨x,d.variant,d.witness,ready,sem⟩ := by
  have sub : ∀ v ∈ (eval H (prefixExecution9 d x helper padding enc mask)).1,
      v ∈ (eval H (honestCode3 (fun _ : Unit => d) () x history helper padding enc mask)).1 := by
    rw [prefixExecution9_trace d x history H helper padding enc mask]
    exact fun _ h => h
  have recovered := (prefix_recovery_in_trace10 d x H
    (honestCode3 (fun _ : Unit => d) () x history helper padding enc mask) helper padding enc mask sub).2
  rw [recovered] at material
  unfold materialOfPrefix10 at material
  rw [prefix_first35] at material
  cases accepted : (eval H (preludeProgram14m d x)).2.outcome with
  | Rejected why => simp only [accepted,reduceCtorEq] at material
  | Accepted ready =>
    rw [accepted,prefix_second35 H d x helper padding enc mask ready accepted] at material
    cases success : (eval H (semanticProgram35 H d x ready helper padding enc mask)).2.outcome with
    | stopped why => simp only [success,reduceCtorEq] at material
    | success sem =>
      simp only [success,Option.some.injEq] at material
      exact ⟨ready,sem,rfl,success,material.symm⟩

attribute [local irreducible] circleSample4 circleTry4 circleMap4 qpow4 afterPrefix6

theorem sumcheck_honest_reads35 {C D : Type} (H : Hash) (d : AttemptData) (x : AspisRR.Public)
    (history : AspisRR.History) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D) (m : Material4)
    (material : prefixMaterial4 d x (eval H (honestCode3 (fun _ : Unit => d) () x history helper padding enc mask)).1
      helper padding enc mask = some m) :
    ∀ v ∈ (eval H (sumcheckCode a4 (a4.columns (restrictMaterial4 m)) m.semantic x 10 0
      (initialCursor4 a4 (a4.columns (restrictMaterial4 m)) m.semantic))).1,
      v ∈ (eval H (honestCode6 (fun _ : Unit => d) () x history helper padding enc mask a4 a5)).1 := by
  intro v member
  simp only [honestCode6,eval_bind,record_eval]
  apply List.mem_append_left
  simp only [honestCode4,eval_bind,record_eval,afterPrefix4,material,suffixCode4,eval_bind]
  exact List.mem_append_right _ (List.mem_append_left _ member)


/-- Literal row schedule for the fixed received carrier, using symbolic C2
and row evaluation theorems throughout. -/
theorem semantic_fixed_reads35 (x : AspisRR.Public) (H : Hash) (attempt : Nat) (coins : Coins)
    (store : Store) (r : Ready) (state : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (sem : Semantic.Success)
    (success : (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).2.outcome = .success sem) :
    ∀ v ∈ (eval H (rowsCode3 x (Semantic.payloads sem.c2 (mask (restrictReady r) sem.helper)) 0 15 state)).1,
      v ∈ (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).1 := by
  obtain ⟨raw,hs,hh,hp,hl,hz,semEq,_⟩ := ComposeObligations26P.semantic_data26 x H attempt coins store r state prior helper pad enc mask sem success
  rw [semEq]
  intro v member
  simp only [semanticCode,eval_bind,stepCode3_eval,hh,hp,hl,hz,ne_eq,not_true_eq_false,ite_false,
    c2Code3_eval,eval,List.append_nil]
  rw [rows_fifteen_split35,List.mem_append] at member
  rcases member with first | later
  · rw [rows_two_trace35] at first
    simp only [stepCode3_eval,List.mem_append] at first ⊢
    tauto
  · simp only [List.mem_append]
    tauto


theorem source_fixed_semantic_domain35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (precheck : publicPrecheck21 s = true)
    (k : Nat) (target : Store) (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (ready : Ready)
    (q : PreludeSource35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data k target) s.publicInput ready)
    (accepted : (eval (sourceHash35 s store cut u sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).2.outcome = .Accepted ready)
    (sem : Semantic.Success)
    (success : (eval (sourceHash35 s store cut u sigma)
      (semanticProgram35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data k target) s.publicInput ready s.helper
        (paddingAt14m (sourceHash35 s store cut u sigma) (backbone21 s) (padding21 s)
          (attemptData7 (backbone21 s).data k target)) (backbone21 s).encodeC2 (backbone21 s).maskSum)).2.outcome = .success sem) :
    let root := sourceSemanticRoot35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data k target) s.publicInput ready q
    let messages := Semantic.payloads sem.c2 ((backbone21 s).maskSum (restrictReady ready) sem.helper)
    RailDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma) root (semanticRail35 messages) 15 ∧
      sem.state = railBefore35 (sourceHash35 s store cut u sigma) root (semanticRail35 messages) 15 := by
  dsimp only
  let H := sourceHash35 s store cut u sigma
  let d := attemptData7 (backbone21 s).data k target
  let pad := paddingAt14m H (backbone21 s) (padding21 s) d
  let root := sourceSemanticRoot35 H d s.publicInput ready q
  let messages := Semantic.payloads sem.c2 ((backbone21 s).maskSum (restrictReady ready) sem.helper)
  have reads := semantic_fixed_reads35 s.publicInput H (nonceId d.coins.1) d.coins
    (eval H (preludeProgram14m d s.publicInput)).2.store ready
    (lastState3 (eval H (treeCode s.publicInput (input (nonceId d.coins.1) ready) 18)).2)
    _ s.helper (Semantic.applyPadding pad) (backbone21 s).encodeC2 (backbone21 s).maskSum sem success
  rw [native_semantic_state35 H d s.publicInput ready q] at reads
  have nativeReads : ∀ v ∈ (root,H root)::(eval H (rowsCode3 s.publicInput messages 0 15 (H root))).1,
      v ∈ (eval H (honestCallGuarded21 s store)).1 := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | later
    · exact first_rows_reached_reads35 H s store k target precheck reached ready q accepted _ List.mem_cons_self
    · apply reached_guarded_reads35 H s store k target precheck reached v
      have same := congrArg Prod.fst (ComposeObligations26P.attempt_body26 H s k target)
      dsimp only at same
      rw [same]
      apply semantic_honest_reads35 H d s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum
        (backbone21 s).arith4 (backbone21 s).arith5 ready accepted v
      unfold semanticProgram35
      dsimp only
      rw [native_semantic_state35 H d s.publicInput ready q]
      exact reads v later
  have base := rows_rail_domain35 s.publicInput H root messages 15
  have domain := rail_domain_mono35 H _ _ root (semanticRail35 messages) 15 (readDomain_mono35 _ _ nativeReads) base
  constructor
  · apply source_rail_domain35 s store cut u sigma root _ 15 domain .semanticStart .transcriptState
      (semantic_start_shape35 s.publicInput _) rfl
    intro i ib
    exact ⟨semanticKind35 i,.transcriptState,
      semantic_shape35 _ _ i (messages i).1 (messages i).2 (by omega) (semantic_prefix_payload_width35 sem.c2 _ i ib),
      semantic_kind_whole35 i⟩
  · have stateEq := semantic_fixed_state35 s.publicInput H (nonceId d.coins.1) d.coins
      (eval H (preludeProgram14m d s.publicInput)).2.store ready
      (lastState3 (eval H (treeCode s.publicInput (input (nonceId d.coins.1) ready) 18)).2)
      _ s.helper (Semantic.applyPadding pad) (backbone21 s).encodeC2 (backbone21 s).maskSum sem success
    rw [native_semantic_state35 H d s.publicInput ready q] at stateEq
    have finalState := rows_rail_state35 s.publicInput H root messages 0 15
    change (eval H (rowsCode3 s.publicInput messages 0 15 (H root))).2.state =
      railBefore35 H root (semanticRail35 messages) 15 at finalState
    exact stateEq.trans finalState


def sourcePrefix335 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store) :=
  let b := backbone21 s
  let d := attemptData7 b.data k store
  eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper
    (paddingAt14m H b (padding21 s) d) b.encodeC2 b.maskSum)

def sourceMaterial335 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store) :=
  let b := backbone21 s
  let d := attemptData7 b.data k store
  let pad := paddingAt14m H b (padding21 s) d
  prefixMaterial4 d s.publicInput (sourcePrefix335 H s k store).1 s.helper pad b.encodeC2 b.maskSum

structure ArithmeticPrefix35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store) where
  material : Material4
  entered : sourceMaterial335 H s k store = some material
  result : SumResult4
  path : SumPath4 (backbone21 s).arith4 ((backbone21 s).arith4.columns (restrictMaterial4 material))
    material.semantic s.publicInput H 10 0
    (initialCursor4 (backbone21 s).arith4 ((backbone21 s).arith4.columns (restrictMaterial4 material)) material.semantic) result

theorem arithmetic_prefix35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (m : Material4) (entered : sourceMaterial335 H s k store = some m) : Nonempty (ArithmeticPrefix35 H s k store) := by
  obtain ⟨o,path⟩ := sumcheckCode_total (backbone21 s).arith4 ((backbone21 s).arith4.columns (restrictMaterial4 m))
    m.semantic s.publicInput H 10 0
    (initialCursor4 (backbone21 s).arith4 ((backbone21 s).arith4.columns (restrictMaterial4 m)) m.semantic)
  exact ⟨⟨m,entered,o,path⟩⟩

theorem sumcheck_attempt_reads35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (q : ArithmeticPrefix35 H s k store) :
    ∀ v ∈ (eval H (sumcheckCode (backbone21 s).arith4
      ((backbone21 s).arith4.columns (restrictMaterial4 q.material)) q.material.semantic s.publicInput 10 0
      (initialCursor4 (backbone21 s).arith4 ((backbone21 s).arith4.columns (restrictMaterial4 q.material)) q.material.semantic))).1,
      v ∈ (eval H (attemptCode21 s k store)).1 := by
  intro v member
  have same := congrArg Prod.fst (ComposeObligations26P.attempt_body26 H s k store)
  dsimp only at same
  rw [same]
  exact sumcheck_honest_reads35 H _ _ s.history s.helper _ (backbone21 s).encodeC2 (backbone21 s).maskSum
    (backbone21 s).arith4 (backbone21 s).arith5 q.material q.entered v member

theorem source_arithmetic_domain35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (precheck : publicPrecheck21 s = true) (k : Nat) (target : Store)
    (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (q : ArithmeticPrefix35 (sourceHash35 s store cut u sigma) s k target) :
    RowDomain35 s.publicInput (sourceWhole35 s store cut u sigma) q.result.rows := by
  let H := sourceHash35 s store cut u sigma
  apply source_sumcheck_domain35 s store cut u sigma (backbone21 s).arith4
    ((backbone21 s).arith4.columns (restrictMaterial4 q.material)) q.material.semantic 10 0 _ q.result q.path (by omega)
  intro v member
  apply reached_guarded_reads35 H s store k target precheck reached v
  exact sumcheck_attempt_reads35 H s k target q v member


theorem arithmetic_material_data35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (target : Store)
    (q : ArithmeticPrefix35 H s k target) :
    ∃ ready sem, (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).2.outcome = .Accepted ready ∧
      (eval H (semanticProgram35 H (attemptData7 (backbone21 s).data k target) s.publicInput ready s.helper
        (paddingAt14m H (backbone21 s) (padding21 s) (attemptData7 (backbone21 s).data k target))
        (backbone21 s).encodeC2 (backbone21 s).maskSum)).2.outcome = .success sem ∧
      q.material = restrictMaterial4 ⟨s.publicInput,s.variant,(s.data k).witness,ready,sem⟩ :=
  native_material_prefix35 H _ s.publicInput s.history s.helper _ (backbone21 s).encodeC2 (backbone21 s).maskSum q.material q.entered

/-- Full native arithmetic keys, including boundary, extra-mask and terminal
cuts. The entry state is traced back through the received semantic prefix and
then through its actual C1 forest. -/
theorem source_arithmetic_keys35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma)
    (a b : Nat) (sa sb : Store)
    (ra : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a sa)
    (rb : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store b sb)
    (qa : ArithmeticPrefix35 (sourceHash35 s store cut u sigma) s a sa)
    (qb : ArithmeticPrefix35 (sourceHash35 s store cut u sigma) s b sb)
    (i j : Nat) (z w : Row4) (za : qa.result.rows[i]? = some z) (wb : qb.result.rows[j]? = some w)
    (pa pb : Bool) (equal : phaseInput35 z.absorbed pa = phaseInput35 w.absorbed pb) :
    a = b ∧ i = j ∧ pa = pb := by
  let H := sourceHash35 s store cut u sigma
  have injective := source_injective35 s store cut u sigma guard safe
  have rowA := sumcheck_row_shapes35 _ _ _ _ _ _ _ _ _ qa.path z (List.mem_of_getElem? za)
  have rowB := sumcheck_row_shapes35 _ _ _ _ _ _ _ _ _ qb.path w (List.mem_of_getElem? wb)
  have sumKeys := row_chain_phase_keys35 s.publicInput H (sourceWhole35 s store cut u sigma) injective 15 _ _
    qa.result.rows qb.result.rows (sumcheck_chain35 _ _ _ _ _ _ _ _ _ qa.path)
    (sumcheck_chain35 _ _ _ _ _ _ _ _ _ qb.path)
    (source_arithmetic_domain35 s store cut u sigma precheck a sa ra qa)
    (source_arithmetic_domain35 s store cut u sigma precheck b sb rb qb)
    i j z w za wb (by omega) (by omega) pa pb equal
  obtain ⟨va,sema,aa,ha,ma⟩ := arithmetic_material_data35 H s a sa qa
  obtain ⟨vb,semb,ab,hb,mb⟩ := arithmetic_material_data35 H s b sb qb
  obtain ⟨pqa⟩ := prelude_source35 H _ s.publicInput va aa
  obtain ⟨pqb⟩ := prelude_source35 H _ s.publicInput vb ab
  have stateA : qa.material.semantic.state = sema.state := congrArg (fun m : Material4 => m.semantic.state) ma
  have stateB : qb.material.semantic.state = semb.state := congrArg (fun m : Material4 => m.semantic.state) mb
  have states : sema.state = semb.state := by
    exact stateA.symm.trans (sumKeys.1.trans stateB)
  have da := source_fixed_semantic_domain35 s store cut u sigma precheck a sa ra va pqa aa sema ha
  have db := source_fixed_semantic_domain35 s store cut u sigma precheck b sb rb vb pqb ab semb hb
  have anchors := rail_anchor35 H (sourceWhole35 s store cut u sigma) _ _ _ _ 15 da.1 db.1 injective
    (fun row _ st sv eq => semantic_rail_operands35 _ _ row st sv eq) 15 (by omega)
    (da.2.symm.trans (states.trans db.2))
  have roots := semantic_start_operand35 s.publicInput _ _ anchors
  have treeKeys := source_c1_labels35 s store cut u sigma guard precheck safe a b sa sb ra rb va vb pqa pqb aa ab
    18 18 0 0 (by omega) (by omega) (by simp [PModel.width]) (by simp [PModel.width]) roots
  exact ⟨treeKeys.1,sumKeys.2.1,sumKeys.2.2⟩


def rowEnd35 : State → List Row4 → State
  | state,[] => state
  | _,z::tail => rowEnd35 z.advanced tail

theorem sumcheck_end35 {C : Type} (a : Arith4 C) (columns : C) (sem : Semantic.Success)
    (x : AspisRR.Public) (H : Hash) (n r : Nat) (c : Cursor4) (o : SumResult4)
    (path : SumPath4 a columns sem x H n r c o) : rowEnd35 c.state o.rows = o.cursor.state := by
  induction path with
  | terminal => rfl
  | boundary => rfl
  | extra => rfl
  | next n r c o hb he tail ih => simpa only [prepend4,rowEnd35,acceptedRound4,challenged4] using ih

theorem row_chain_append35 (x : AspisRR.Public) (H : Hash) (row : Nat) (state : State) (a b : List Row4)
    (first : RowChain35 x H row state a)
    (second : RowChain35 x H (row+a.length) (rowEnd35 state a) b) : RowChain35 x H row state (a++b) := by
  induction first with
  | nil row state => simpa only [List.nil_append,List.length_nil,Nat.add_zero,rowEnd35] using second
  | cons row state tag payload tail next ih =>
    apply RowChain35.cons
    apply ih
    simpa only [List.length_cons,rowEnd35,Nat.add_assoc,Nat.add_comm 1 tail.length] using second

theorem circle_chain35 {C : Type} (a : Arith4 C) (columns : C) (x : AspisRR.Public) (H : Hash) (c : Cursor4) :
    RowChain35 x H 25 c.state (eval H (circleCode a columns x c)).2.rows := by
  rw [circleCode_eval]
  exact .cons _ _ _ _ _ (.cons _ _ _ _ _ (.nil _ _))

theorem circle_end35 {C : Type} (a : Arith4 C) (columns : C) (x : AspisRR.Public) (H : Hash) (c : Cursor4) :
    rowEnd35 c.state (eval H (circleCode a columns x c)).2.rows = (eval H (circleCode a columns x c)).2.state := by
  rw [circleCode_eval]
  rfl

theorem circle_read_list35 {C : Type} (a : Arith4 C) (columns : C) (x : AspisRR.Public) (H : Hash) (c : Cursor4) :
    (eval H (circleCode a columns x c)).1 = (eval H (circleCode a columns x c)).2.rows.flatMap (fun z => z.reads x) := by
  rw [circleCode_eval]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem circle_row_shapes35 {C : Type} (a : Arith4 C) (columns : C) (x : AspisRR.Public) (H : Hash) (c : Cursor4) :
    ∀ z ∈ (eval H (circleCode a columns x c)).2.rows,
      (z.row = 25 ∧ z.payload.length = 3712) ∨ (z.row = 26 ∧ z.payload.length = 928) := by
  rw [circleCode_eval]
  intro z member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact Or.inl ⟨rfl,(a.encodeClaims _).property⟩
  · exact Or.inr ⟨rfl,(a.encodeEndpoint _).property⟩


theorem source_rows_domain35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State) (rows : List Row4)
    (shapes : ∀ z ∈ rows, ∃ k w, Shape35 s.publicInput.pubBytes.length k
      (AspisRR.Repaired.frameAddress s.publicInput (.semantic z.before z.row z.tag z.payload)) ∧ wholeKind35 k = some w)
    (included : ∀ z ∈ rows, ∀ v ∈ z.reads s.publicInput,
      v ∈ (eval (sourceHash35 s store cut u sigma) (honestCallGuarded21 s store)).1) :
    RowDomain35 s.publicInput (sourceWhole35 s store cut u sigma) rows := by
  intro z member
  obtain ⟨k,w,shape,whole⟩ := shapes z member
  exact ⟨source_read_whole35 s store cut u sigma _ z.absorbed
      (included z member _ List.mem_cons_self) k w shape whole,
    source_read_whole35 s store cut u sigma _ z.advanced
      (included z member _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      .advance .transcriptState (advance_shape35 _ _) rfl⟩

theorem source_circle_domain35 {C D X : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (a : Arith4 X) (columns : X) (c : Cursor4)
    (included : ∀ v ∈ (eval (sourceHash35 s store cut u sigma) (circleCode a columns s.publicInput c)).1,
      v ∈ (eval (sourceHash35 s store cut u sigma) (honestCallGuarded21 s store)).1) :
    RowDomain35 s.publicInput (sourceWhole35 s store cut u sigma)
      (eval (sourceHash35 s store cut u sigma) (circleCode a columns s.publicInput c)).2.rows := by
  let H := sourceHash35 s store cut u sigma
  apply source_rows_domain35 s store cut u sigma _
  · intro z member
    have sh := circle_row_shapes35 a columns s.publicInput H c z member
    have rb : z.row < 27 := by rcases sh with h | h <;> omega
    have width : z.payload.length = semanticPayloadWidth35 z.row := by
      rcases sh with ⟨eq,len⟩ | ⟨eq,len⟩
      · simpa [eq,semanticPayloadWidth35] using len
      · simpa [eq,semanticPayloadWidth35] using len
    exact ⟨semanticKind35 z.row,.transcriptState,semantic_shape35 _ _ _ _ _ rb width,semantic_kind_whole35 z.row⟩
  · intro z member v hv
    apply included v
    rw [circle_read_list35]
    exact List.mem_flatMap.mpr ⟨z,member,hv⟩

theorem circle_attempt_reads35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (q : ArithmeticPrefix35 H s k store) (complete : q.result.cut = none) :
    ∀ v ∈ (eval H (circleCode (backbone21 s).arith4
      ((backbone21 s).arith4.columns (restrictMaterial4 q.material)) s.publicInput q.result.cursor)).1,
      v ∈ (eval H (attemptCode21 s k store)).1 := by
  intro v member
  have entered := q.entered
  simp only [sourceMaterial335,sourcePrefix335] at entered
  have same := congrArg Prod.fst (ComposeObligations26P.attempt_body26 H s k store)
  dsimp only at same
  rw [same]
  simp only [honestCode6,eval_bind,record_eval]
  apply List.mem_append_left
  simp only [honestCode4,eval_bind,record_eval,afterPrefix4,entered,suffixCode4,eval_bind]
  rw [sumcheckCode_path _ _ _ _ _ _ _ _ _ q.path]
  simp only [complete,eval_bind,eval,List.append_nil]
  exact List.mem_append_right _ (List.mem_append_right _ member)


def arithmeticRows35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (q : ArithmeticPrefix35 H s k store) : List Row4 :=
  match q.result.cut with
  | some _ => q.result.rows
  | none => q.result.rows ++ (eval H (circleCode (backbone21 s).arith4
      ((backbone21 s).arith4.columns (restrictMaterial4 q.material)) s.publicInput q.result.cursor)).2.rows

theorem arithmetic_rows_chain35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (q : ArithmeticPrefix35 H s k store) :
    RowChain35 s.publicInput H 15 q.material.semantic.state (arithmeticRows35 H s k store q) := by
  have base := sumcheck_chain35 _ _ _ _ _ _ _ _ _ q.path
  cases complete : q.result.cut with
  | some why => simpa only [arithmeticRows35,complete,initialCursor4,Nat.add_zero] using base
  | none =>
    have count := (sumcheck_count4 _ _ _ _ _ _ _ _ _ q.path).1
    have length : q.result.rows.length = 10 := by simpa only [complete,sumCount4] using count
    simp only [arithmeticRows35,complete]
    apply row_chain_append35 _ _ _ _ _ _ base
    rw [length,sumcheck_end35 _ _ _ _ _ _ _ _ _ q.path]
    exact circle_chain35 _ _ _ _ _

theorem source_arithmetic_rows_domain35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (precheck : publicPrecheck21 s = true) (k : Nat) (target : Store)
    (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (q : ArithmeticPrefix35 (sourceHash35 s store cut u sigma) s k target) :
    RowDomain35 s.publicInput (sourceWhole35 s store cut u sigma)
      (arithmeticRows35 (sourceHash35 s store cut u sigma) s k target q) := by
  let H := sourceHash35 s store cut u sigma
  have base := source_arithmetic_domain35 s store cut u sigma precheck k target reached q
  cases complete : q.result.cut with
  | some why => simpa only [arithmeticRows35,complete] using base
  | none =>
    have circles := source_circle_domain35 s store cut u sigma (backbone21 s).arith4
      ((backbone21 s).arith4.columns (restrictMaterial4 q.material)) q.result.cursor (by
        intro v hv
        apply reached_guarded_reads35 H s store k target precheck reached v
        exact circle_attempt_reads35 H s k target q complete v hv)
    intro z member
    simp only [arithmeticRows35,complete,List.mem_append] at member
    exact member.elim (base z) (circles z)


theorem arithmetic_rows_bounds35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (q : ArithmeticPrefix35 H s k store) :
    ∀ z ∈ arithmeticRows35 H s k store q, 15 ≤ z.row ∧ z.row < 27 := by
  have sums := sumcheck_row_shapes35 _ _ _ _ _ _ _ _ _ q.path
  cases complete : q.result.cut with
  | some why =>
    simp only [arithmeticRows35,complete]
    intro z hz
    have sh := sums z hz
    exact ⟨by omega,by omega⟩
  | none =>
    intro z hz
    simp only [arithmeticRows35,complete,List.mem_append] at hz
    rcases hz with sum | circle
    · have sh := sums z sum
      exact ⟨by omega,by omega⟩
    · have sh := circle_row_shapes35 _ _ _ H q.result.cursor z circle
      rcases sh with sh | sh <;> omega


theorem source_arithmetic_entry_key35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma) (a b : Nat) (sa sb : Store)
    (ra : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a sa)
    (rb : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store b sb)
    (qa : ArithmeticPrefix35 (sourceHash35 s store cut u sigma) s a sa)
    (qb : ArithmeticPrefix35 (sourceHash35 s store cut u sigma) s b sb)
    (equal : qa.material.semantic.state = qb.material.semantic.state) : a = b := by
  let H := sourceHash35 s store cut u sigma
  obtain ⟨va,sema,aa,ha,ma⟩ := arithmetic_material_data35 H s a sa qa
  obtain ⟨vb,semb,ab,hb,mb⟩ := arithmetic_material_data35 H s b sb qb
  obtain ⟨pqa⟩ := prelude_source35 H _ s.publicInput va aa
  obtain ⟨pqb⟩ := prelude_source35 H _ s.publicInput vb ab
  have stateA : qa.material.semantic.state = sema.state := congrArg (fun m : Material4 => m.semantic.state) ma
  have stateB : qb.material.semantic.state = semb.state := congrArg (fun m : Material4 => m.semantic.state) mb
  have states := stateA.symm.trans (equal.trans stateB)
  have da := source_fixed_semantic_domain35 s store cut u sigma precheck a sa ra va pqa aa sema ha
  have db := source_fixed_semantic_domain35 s store cut u sigma precheck b sb rb vb pqb ab semb hb
  have anchors := rail_anchor35 H (sourceWhole35 s store cut u sigma) _ _ _ _ 15 da.1 db.1
    (source_injective35 s store cut u sigma guard safe)
    (fun row _ st sv eq => semantic_rail_operands35 _ _ row st sv eq) 15 (by omega)
    (da.2.symm.trans (states.trans db.2))
  have roots := semantic_start_operand35 s.publicInput _ _ anchors
  exact (source_c1_labels35 s store cut u sigma guard precheck safe a b sa sb ra rb va vb pqa pqb aa ab
    18 18 0 0 (by omega) (by omega) (by simp [PModel.width]) (by simp [PModel.width]) roots).1

/-- Native keys for every arithmetic row, including both circle rows and the
EqualCirclePoints exit. Different private cuts retain their actual prefixes. -/
theorem source_arithmetic_all_keys35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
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
    (pa pb : Bool) (equal : phaseInput35 z.absorbed pa = phaseInput35 w.absorbed pb) :
    a = b ∧ i = j ∧ pa = pb := by
  let H := sourceHash35 s store cut u sigma
  have shapeA := arithmetic_rows_bounds35 H s a sa qa z (List.mem_of_getElem? za)
  have shapeB := arithmetic_rows_bounds35 H s b sb qb w (List.mem_of_getElem? wb)
  have keys := row_chain_phase_keys35 s.publicInput H (sourceWhole35 s store cut u sigma)
    (source_injective35 s store cut u sigma guard safe) 15 _ _ _ _
    (arithmetic_rows_chain35 H s a sa qa) (arithmetic_rows_chain35 H s b sb qb)
    (source_arithmetic_rows_domain35 s store cut u sigma precheck a sa ra qa)
    (source_arithmetic_rows_domain35 s store cut u sigma precheck b sb rb qb)
    i j z w za wb shapeA.2 shapeB.2 pa pb equal
  exact ⟨source_arithmetic_entry_key35 s store cut u sigma guard precheck safe a b sa sb ra rb qa qb keys.1,
    keys.2.1,keys.2.2⟩


theorem rowEnd_append35 (state : State) (a b : List Row4) :
    rowEnd35 state (a++b) = rowEnd35 (rowEnd35 state a) b := by
  induction a generalizing state with
  | nil => rfl
  | cons z tail ih => exact ih z.advanced

theorem row_chain_end_back35 (x : AspisRR.Public) (H : Hash) (D : Set Bytes) (injective : Set.InjOn H D)
    (row : Nat) (sa sb : State) (rowsA rowsB : List Row4)
    (cha : RowChain35 x H row sa rowsA) (chb : RowChain35 x H row sb rowsB)
    (da : RowDomain35 x D rowsA) (db : RowDomain35 x D rowsB)
    (length : rowsA.length = rowsB.length) (equal : rowEnd35 sa rowsA = rowEnd35 sb rowsB) : sa = sb := by
  induction cha generalizing sb rowsB with
  | nil row sa =>
    have empty : rowsB = [] := List.eq_nil_of_length_eq_zero (by simpa only [List.length_nil] using length.symm)
    subst rowsB
    exact equal
  | cons row sa ta pa tailA nextA ih =>
    cases chb with
    | nil => simp at length
    | cons row sb tb pb tailB nextB =>
      have daTail : RowDomain35 x D tailA := fun z hz => da z (List.mem_cons_of_mem _ hz)
      have dbTail : RowDomain35 x D tailB := fun z hz => db z (List.mem_cons_of_mem _ hz)
      have previous := ih _ tailB nextB daTail dbTail
        (by simpa only [List.length_cons,Nat.add_right_cancel_iff] using length) equal
      have ha := da _ List.mem_cons_self
      have hb := db _ List.mem_cons_self
      have advanceInputs := injective ha.2 hb.2 previous
      have absorbed := advance_operand35 _ _ advanceInputs
      have inputs := injective ha.1 hb.1 absorbed
      exact semantic_operand35 sa sb row row ta tb pa pb inputs

theorem arithmetic_rows_complete_length35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (q : ArithmeticPrefix35 H s k store) (complete : q.result.cut = none) :
    (arithmeticRows35 H s k store q).length = 12 := by
  have count := (sumcheck_count4 _ _ _ _ _ _ _ _ _ q.path).1
  have length : q.result.rows.length = 10 := by simpa only [complete,sumCount4] using count
  simp only [arithmeticRows35,complete,List.length_append,length]
  rw [circleCode_eval]
  rfl

theorem arithmetic_rows_complete_end35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (q : ArithmeticPrefix35 H s k store) (complete : q.result.cut = none) :
    rowEnd35 q.material.semantic.state (arithmeticRows35 H s k store q) =
      (eval H (circleCode (backbone21 s).arith4
        ((backbone21 s).arith4.columns (restrictMaterial4 q.material)) s.publicInput q.result.cursor)).2.state := by
  simp only [arithmeticRows35,complete,rowEnd_append35]
  have finish := sumcheck_end35 _ _ _ _ _ _ _ _ _ q.path
  change rowEnd35 q.material.semantic.state q.result.rows = q.result.cursor.state at finish
  rw [finish]
  exact circle_end35 _ _ _ _ _


theorem source_four_eq35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (q : ArithmeticPrefix35 H s k store) :
    sourcePrefix435 H s k store =
      let tail := eval H (suffixCode4 (backbone21 s).arith4
        ((backbone21 s).arith4.columns (restrictMaterial4 q.material)) q.material.semantic s.publicInput (sourcePrefix335 H s k store).2)
      ((sourcePrefix335 H s k store).1 ++ tail.1,tail.2) := by
  have entered := q.entered
  simp only [sourceMaterial335,sourcePrefix335] at entered
  simp only [sourcePrefix435,honestCode4,eval_bind,record_eval,afterPrefix4,entered,sourcePrefix335]

theorem source_four_prefix35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (absent : sourceMaterial335 H s k store = none) : (sourcePrefix435 H s k store).2.cut = .prefix := by
  simp only [sourceMaterial335,sourcePrefix335] at absent
  simp only [sourcePrefix435,honestCode4,eval_bind,record_eval,afterPrefix4,absent,eval]

theorem source_four_cut35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (q : ArithmeticPrefix35 H s k store) (why : SumCut4) (stopped : q.result.cut = some why) :
    (sourcePrefix435 H s k store).2.cut = .sumcheck why := by
  rw [source_four_eq35 H s k store q]
  simp only [suffixCode4,eval_bind]
  rw [sumcheckCode_path _ _ _ _ _ _ _ _ _ q.path]
  simp only [stopped,eval,finishSum4]

theorem source_four_circle35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (q : ArithmeticPrefix35 H s k store) (complete : q.result.cut = none) :
    (sourcePrefix435 H s k store).2.circle = some (eval H (circleCode (backbone21 s).arith4
      ((backbone21 s).arith4.columns (restrictMaterial4 q.material)) s.publicInput q.result.cursor)).2 := by
  rw [source_four_eq35 H s k store q]
  simp only [suffixCode4,eval_bind]
  rw [sumcheckCode_path _ _ _ _ _ _ _ _ _ q.path]
  simp only [complete,eval_bind,eval,finishCircle4]

theorem opening_material_shape35 (d : AttemptData) (x : AspisRR.Public) (rs : List (Bytes × State))
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (o : Result4) (m : Material5) (ctx : Context) (seed semanticState : State)
    (opened : openingMaterial6 d x rs helper padding enc mask o = some (m,ctx,seed,semanticState)) :
    o.cut = .success ∧ ∃ sc circ, o.sumcheck = some sc ∧ o.circle = some circ ∧ semanticState = circ.state := by
  unfold openingMaterial6 at opened
  split at opened
  · simp only [Option.some.injEq,Prod.mk.injEq] at opened
    refine ⟨by assumption,_,_,by assumption,by assumption,?_⟩
    exact opened.2.2.2.symm
  · contradiction


/-- The native opening start receives the retained final arithmetic state. -/
theorem opening_arithmetic_state35 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (target : Store)
    (m : Material5) (ctx : Context) (seed semanticState : State)
    (opened : sourceOpeningMaterial35 H s k target = some (m,ctx,seed,semanticState)) :
    ∃ q : ArithmeticPrefix35 H s k target, q.result.cut = none ∧
      semanticState = (eval H (circleCode (backbone21 s).arith4
        ((backbone21 s).arith4.columns (restrictMaterial4 q.material)) s.publicInput q.result.cursor)).2.state := by
  have shape := opening_material_shape35 (attemptData7 (backbone21 s).data k target) s.publicInput
    (sourcePrefix435 H s k target).1 s.helper
    (paddingAt14m H (backbone21 s) (padding21 s) (attemptData7 (backbone21 s).data k target))
    (backbone21 s).encodeC2 (backbone21 s).maskSum (sourcePrefix435 H s k target).2 m ctx seed semanticState opened
  cases entered : sourceMaterial335 H s k target with
  | none =>
    have bad := (source_four_prefix35 H s k target entered).symm.trans shape.1
    cases bad
  | some mat =>
    obtain ⟨q⟩ := arithmetic_prefix35 H s k target mat entered
    cases complete : q.result.cut with
    | some why =>
      have bad := (source_four_cut35 H s k target q why complete).symm.trans shape.1
      cases bad
    | none =>
      obtain ⟨sc,circ,_,seen,stateEq⟩ := shape.2
      have same := Option.some.inj (seen.symm.trans (source_four_circle35 H s k target q complete))
      exact ⟨q,complete,stateEq.trans (congrArg CircleResult4.state same)⟩

theorem source_arithmetic_end_key35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma) (a b : Nat) (sa sb : Store)
    (ra : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a sa)
    (rb : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store b sb)
    (qa : ArithmeticPrefix35 (sourceHash35 s store cut u sigma) s a sa)
    (qb : ArithmeticPrefix35 (sourceHash35 s store cut u sigma) s b sb)
    (ca : qa.result.cut = none) (cb : qb.result.cut = none)
    (equal : (eval (sourceHash35 s store cut u sigma) (circleCode (backbone21 s).arith4
      ((backbone21 s).arith4.columns (restrictMaterial4 qa.material)) s.publicInput qa.result.cursor)).2.state =
      (eval (sourceHash35 s store cut u sigma) (circleCode (backbone21 s).arith4
      ((backbone21 s).arith4.columns (restrictMaterial4 qb.material)) s.publicInput qb.result.cursor)).2.state) : a = b := by
  let H := sourceHash35 s store cut u sigma
  have ends := (arithmetic_rows_complete_end35 H s a sa qa ca).trans
    (equal.trans (arithmetic_rows_complete_end35 H s b sb qb cb).symm)
  have length := (arithmetic_rows_complete_length35 H s a sa qa ca).trans
    (arithmetic_rows_complete_length35 H s b sb qb cb).symm
  have states := row_chain_end_back35 s.publicInput H (sourceWhole35 s store cut u sigma)
    (source_injective35 s store cut u sigma guard safe) 15 _ _ _ _
    (arithmetic_rows_chain35 H s a sa qa) (arithmetic_rows_chain35 H s b sb qb)
    (source_arithmetic_rows_domain35 s store cut u sigma precheck a sa ra qa)
    (source_arithmetic_rows_domain35 s store cut u sigma precheck b sb rb qb) length ends
  exact source_arithmetic_entry_key35 s store cut u sigma guard precheck safe a b sa sb ra rb qa qb states



theorem opening_start_reads35 {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (variant : Fin 256) (state : State) (attempt : Nat)
    (ctx : Context) (seed : State) (supported : variant = 2) :
    ((OpeningFrame5.start variant state).address,H (OpeningFrame5.start variant state).address) ∈
      (eval H (openingCode a m x variant state attempt ctx seed)).1 := by
  simp only [openingCode,show ¬ variant ≠ 2 by simpa using supported,ite_false,eval,eval_bind]
  exact List.mem_cons_self

theorem source_opening_start_domain35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (precheck : publicPrecheck21 s = true) (k : Nat) (target : Store)
    (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (m : Material5) (ctx : Context) (seed state : State)
    (opened : sourceOpeningMaterial35 (sourceHash35 s store cut u sigma) s k target = some (m,ctx,seed,state)) :
    (OpeningFrame5.start s.variant state).address ∈ sourceWhole35 s store cut u sigma := by
  let H := sourceHash35 s store cut u sigma
  have supported : s.variant = 2 := of_decide_eq_true (Bool.and_eq_true_iff.mp precheck).1
  apply source_read_whole35 s store cut u sigma _ (H (OpeningFrame5.start s.variant state).address) _
    .openingStart .transcriptState (opening_start_shape35 _ _ _) rfl
  apply reached_guarded_reads35 H s store k target precheck reached
  apply opening_attempt_reads35 H s k target m ctx seed state opened
  exact opening_start_reads35 H _ _ _ _ _ _ _ _ supported


theorem source_opening_start_key35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma) (a b : Nat) (sa sb : Store)
    (ra : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a sa)
    (rb : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store b sb)
    (ma mb : Material5) (ca cb : Context) (za zb ta tb : State)
    (oa : sourceOpeningMaterial35 (sourceHash35 s store cut u sigma) s a sa = some (ma,ca,za,ta))
    (ob : sourceOpeningMaterial35 (sourceHash35 s store cut u sigma) s b sb = some (mb,cb,zb,tb))
    (equal : sourceHash35 s store cut u sigma (OpeningFrame5.start s.variant ta).address =
      sourceHash35 s store cut u sigma (OpeningFrame5.start s.variant tb).address) : a = b := by
  let H := sourceHash35 s store cut u sigma
  have keys := source_injective35 s store cut u sigma guard safe
    (source_opening_start_domain35 s store cut u sigma precheck a sa ra ma ca za ta oa)
    (source_opening_start_domain35 s store cut u sigma precheck b sb rb mb cb zb tb ob) equal
  have states := opening_start_operand35 s.variant s.variant ta tb keys
  obtain ⟨qa,completeA,stateA⟩ := opening_arithmetic_state35 H s a sa ma ca za ta oa
  obtain ⟨qb,completeB,stateB⟩ := opening_arithmetic_state35 H s b sb mb cb zb tb ob
  exact source_arithmetic_end_key35 s store cut u sigma guard precheck safe a b sa sb ra rb qa qb
    completeA completeB (stateA.symm.trans (states.trans stateB))


def openingRail35 (messages : Nat → Bytes) (row : Nat) (before : State) : Bytes :=
  (OpeningFrame5.absorb before (27+row) (messages row)).address

theorem opening_rail_operands35 (A B : Nat → Bytes) (i : Nat) (s t : State)
    (equal : openingRail35 A i s = openingRail35 B i t) : s = t :=
  source_opening_operand35 s t _ _ _ _ equal

theorem opening_rail_rows35 (A B : Nat → Bytes) (i j : Nat) (ib : i < 13) (jb : j < 13)
    (s t : State) (equal : openingRail35 A i s = openingRail35 B j t) : i = j := by
  have eq := opening_row35 s t (27+i) (27+j) (A i) (B j) (by omega) (by omega) equal
  omega

def openingRowsCode35 (messages : Nat → Bytes) : Nat → Nat → State → Program Bytes State State
  | _,0,state => .done state
  | row,n+1,state => bind (blockCode5 state (27+row) (messages row)) fun b =>
      openingRowsCode35 messages (row+1) n b.advanced

theorem opening_rows_state35 (H : Hash) (root : Bytes) (messages : Nat → Bytes) (row n : Nat) :
    (eval H (openingRowsCode35 messages row n (railBefore35 H root (openingRail35 messages) row))).2 =
      railBefore35 H root (openingRail35 messages) (row+n) := by
  induction n generalizing row with
  | zero => rfl
  | succ n ih =>
    simp only [openingRowsCode35,eval_bind,blockCode5_eval]
    change (eval H (openingRowsCode35 messages (row+1) n
      (railBefore35 H root (openingRail35 messages) (row+1)))).2 = _
    simpa only [Nat.add_assoc,Nat.add_comm 1 n] using ih (row+1)

theorem opening_rows_reads35 (H : Hash) (root : Bytes) (messages : Nat → Bytes)
    (row n i : Nat) (bound : i < n) :
    ∀ v ∈ (eval H (blockCode5 (railBefore35 H root (openingRail35 messages) (row+i))
      (27+(row+i)) (messages (row+i)))).1,
      v ∈ (eval H (openingRowsCode35 messages row n (railBefore35 H root (openingRail35 messages) row))).1 := by
  induction n generalizing row i with
  | zero => omega
  | succ n ih =>
    intro v member
    simp only [openingRowsCode35,eval_bind,blockCode5_eval]
    cases i with
    | zero => exact List.mem_append_left _ (by simpa only [Nat.add_zero,blockCode5_eval] using member)
    | succ i =>
      apply List.mem_append_right
      change v ∈ (eval H (openingRowsCode35 messages (row+1) n
        (railBefore35 H root (openingRail35 messages) (row+1)))).1
      apply ih (row+1) i (by omega) v
      simpa only [Nat.add_assoc,Nat.add_comm 1 i] using member


theorem opening_rows_domain35 (H : Hash) (root : Bytes) (messages : Nat → Bytes) (cap : Nat) :
    RailDomain35 H (readDomain35 ((root,H root)::
      (eval H (openingRowsCode35 messages 0 cap (H root))).1)) root (openingRail35 messages) cap := by
  constructor
  · exact ⟨_,List.mem_cons_self⟩
  · intro i ib
    have rowReads := opening_rows_reads35 H root messages 0 cap i ib
    simp only [Nat.zero_add] at rowReads
    constructor
    · refine ⟨H (openingRail35 messages i (railBefore35 H root (openingRail35 messages) i)),
        List.mem_cons_of_mem _ (rowReads _ ?_)⟩
      rw [blockCode5_eval]
      exact List.mem_cons_self
    · refine ⟨H (advanceInput (H (openingRail35 messages i (railBefore35 H root (openingRail35 messages) i)))),
        List.mem_cons_of_mem _ (rowReads _ ?_)⟩
      rw [blockCode5_eval]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

def openingMessages35 {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (variant : Fin 256) (state : State) (row : Nat) : Bytes :=
  if row = 0 then (a.encode (a.y1 (a.columns (restrictMaterial5 m)) (restrictMaterial5 m).z1)).1
  else (a.encode (fun _ : Fin 1 => a.inactive (openingStem35 H a m variant state).1 (restrictMaterial5 m))).1

theorem opening_first_reads35 {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (variant : Fin 256) (state : State) (attempt : Nat)
    (ctx : Context) (seed : State) (supported : variant = 2) :
    ∀ v ∈ (eval H (openingRowsCode35 (openingMessages35 H a m variant state) 0 2
      (H (OpeningFrame5.start variant state).address))).1,
      v ∈ (eval H (openingCode a m x variant state attempt ctx seed)).1 := by
  intro v member
  simp only [openingRowsCode35,openingMessages35,ite_true,ite_false,show (1 : Nat) ≠ 0 by omega,
    eval_bind,eval,blockCode5_eval,List.append_nil] at member
  simp only [openingCode,show ¬ variant ≠ 2 by simpa using supported,ite_false,eval,eval_bind]
  apply List.mem_cons_of_mem
  rcases List.mem_append.mp member with first | second
  · apply List.mem_append_left
    simpa only [blockCode5_eval,openingStem35] using first
  · apply List.mem_append_right
    apply List.mem_append_left
    simpa only [blockCode5_eval,openingStem35] using second


theorem opening_kind_whole35 (row : Nat) : wholeKind35 (openingKind35 row) = some .transcriptState := by
  unfold openingKind35
  split_ifs <;> rfl

theorem opening_messages_width35 {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (variant : Fin 256) (state : State) (i : Nat) (bound : i < 2) :
    (openingMessages35 H a m variant state i).length = openingPayloadWidth35 (27+i) := by
  interval_cases i
  · simpa only [openingMessages35,ite_true,openingPayloadWidth35,Nat.add_zero] using (a.encode _).property
  · simpa [openingMessages35,openingPayloadWidth35] using (a.encode
      (fun _ : Fin 1 => a.inactive (openingStem35 H a m variant state).1 (restrictMaterial5 m))).property

theorem source_opening_first_domain35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (precheck : publicPrecheck21 s = true) (k : Nat) (target : Store)
    (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (m : Material5) (ctx : Context) (seed state : State)
    (opened : sourceOpeningMaterial35 (sourceHash35 s store cut u sigma) s k target = some (m,ctx,seed,state)) :
    RailDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma)
      (OpeningFrame5.start s.variant state).address
      (openingRail35 (openingMessages35 (sourceHash35 s store cut u sigma) (backbone21 s).arith5 m s.variant state)) 2 := by
  let H := sourceHash35 s store cut u sigma
  let root := (OpeningFrame5.start s.variant state).address
  let messages := openingMessages35 H (backbone21 s).arith5 m s.variant state
  have supported : s.variant = 2 := of_decide_eq_true (Bool.and_eq_true_iff.mp precheck).1
  have included : ∀ v ∈ (root,H root)::(eval H (openingRowsCode35 messages 0 2 (H root))).1,
      v ∈ (eval H (honestCallGuarded21 s store)).1 := by
    intro v member
    apply reached_guarded_reads35 H s store k target precheck reached
    apply opening_attempt_reads35 H s k target m ctx seed state opened
    rcases List.mem_cons.mp member with rfl | tail
    · exact opening_start_reads35 H _ _ _ _ _ _ _ _ supported
    · exact opening_first_reads35 H _ _ _ _ _ _ _ _ supported v tail
  have nativeDomain := rail_domain_mono35 H _ _ root (openingRail35 messages) 2
    (readDomain_mono35 _ _ included) (opening_rows_domain35 H root messages 2)
  apply source_rail_domain35 s store cut u sigma root (openingRail35 messages) 2 nativeDomain
    .openingStart .transcriptState (opening_start_shape35 _ _ _) rfl
  intro i ib
  exact ⟨openingKind35 (27+i),.transcriptState,
    source_opening_shape35 _ _ _ _ (by omega) (by omega)
      (opening_messages_width35 H _ _ _ _ i ib),opening_kind_whole35 (27+i)⟩


/-- Attempt, row and phase identity for both opening blocks, even when the
following weights allocation fails. -/
theorem source_opening_first_keys35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (safe : ¬ sourceBad35 s store cut u sigma) (a b : Nat) (sa sb : Store)
    (ra : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a sa)
    (rb : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store b sb)
    (ma mb : Material5) (ca cb : Context) (za zb ta tb : State)
    (oa : sourceOpeningMaterial35 (sourceHash35 s store cut u sigma) s a sa = some (ma,ca,za,ta))
    (ob : sourceOpeningMaterial35 (sourceHash35 s store cut u sigma) s b sb = some (mb,cb,zb,tb))
    (i j : Nat) (ib : i < 2) (jb : j < 2) (pa pb : Bool)
    (equal : phaseInput35 (sourceHash35 s store cut u sigma
      (openingRail35 (openingMessages35 (sourceHash35 s store cut u sigma) (backbone21 s).arith5 ma s.variant ta) i
        (railBefore35 (sourceHash35 s store cut u sigma) (OpeningFrame5.start s.variant ta).address
          (openingRail35 (openingMessages35 (sourceHash35 s store cut u sigma) (backbone21 s).arith5 ma s.variant ta)) i))) pa =
      phaseInput35 (sourceHash35 s store cut u sigma
      (openingRail35 (openingMessages35 (sourceHash35 s store cut u sigma) (backbone21 s).arith5 mb s.variant tb) j
        (railBefore35 (sourceHash35 s store cut u sigma) (OpeningFrame5.start s.variant tb).address
          (openingRail35 (openingMessages35 (sourceHash35 s store cut u sigma) (backbone21 s).arith5 mb s.variant tb)) j))) pb) :
    a = b ∧ i = j ∧ pa = pb := by
  let H := sourceHash35 s store cut u sigma
  have keys := rail_phase_key35 H (sourceWhole35 s store cut u sigma) _ _ _ _ 2
    (source_opening_first_domain35 s store cut u sigma precheck a sa ra ma ca za ta oa)
    (source_opening_first_domain35 s store cut u sigma precheck b sb rb mb cb zb tb ob)
    (source_injective35 s store cut u sigma guard safe)
    (fun row _ st sv eq => opening_rail_operands35 _ _ row st sv eq)
    (fun row rh col ch st sv eq => opening_rail_rows35 _ _ row col (by omega) (by omega) st sv eq)
    i j ib jb pa pb equal
  exact ⟨source_opening_start_key35 s store cut u sigma guard precheck safe a b sa sb ra rb
    ma mb ca cb za zb ta tb oa ob (congrArg H keys.1),keys.2.1,keys.2.2⟩


/-- Bounded opening-address separation uses the full native first-touch
history, with no successful weights-allocation premise. This is deliberately
scoped to rows27/28, rather than the still-open full role survey. -/
theorem opening_first_hit_implies_collision35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (a b : Nat) (sa sb : Store)
    (ra : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a sa)
    (rb : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store b sb)
    (ma mb : Material5) (ca cb : Context) (za zb ta tb : State)
    (oa : sourceOpeningMaterial35 (sourceHash35 s store cut u sigma) s a sa = some (ma,ca,za,ta))
    (ob : sourceOpeningMaterial35 (sourceHash35 s store cut u sigma) s b sb = some (mb,cb,zb,tb))
    (i j : Nat) (ib : i < 2) (jb : j < 2) (pa pb : Bool)
    (unintended : ¬ (a = b ∧ i = j ∧ pa = pb))
    (equal : phaseInput35 (sourceHash35 s store cut u sigma
      (openingRail35 (openingMessages35 (sourceHash35 s store cut u sigma) (backbone21 s).arith5 ma s.variant ta) i
        (railBefore35 (sourceHash35 s store cut u sigma) (OpeningFrame5.start s.variant ta).address
          (openingRail35 (openingMessages35 (sourceHash35 s store cut u sigma) (backbone21 s).arith5 ma s.variant ta)) i))) pa =
      phaseInput35 (sourceHash35 s store cut u sigma
      (openingRail35 (openingMessages35 (sourceHash35 s store cut u sigma) (backbone21 s).arith5 mb s.variant tb) j
        (railBefore35 (sourceHash35 s store cut u sigma) (OpeningFrame5.start s.variant tb).address
          (openingRail35 (openingMessages35 (sourceHash35 s store cut u sigma) (backbone21 s).arith5 mb s.variant tb)) j))) pb) :
    sourceBad35 s store cut u sigma := by
  by_contra safe
  exact unintended (source_opening_first_keys35 s store cut u sigma guard precheck safe a b sa sb ra rb
    ma mb ca cb za zb ta tb oa ob i j ib jb pa pb equal)


/-- Raw absorb-input equality, separately from the following squeeze/advance
inputs, has the same actual arithmetic attempt/row provenance. -/
theorem source_arithmetic_absorb_keys35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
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
    (equal : AspisRR.Repaired.frameAddress s.publicInput (.semantic z.before z.row z.tag z.payload) =
      AspisRR.Repaired.frameAddress s.publicInput (.semantic w.before w.row w.tag w.payload)) :
    a = b ∧ i = j := by
  let H := sourceHash35 s store cut u sigma
  have az := (row_chain_answers35 s.publicInput H 15 _ _ (arithmetic_rows_chain35 H s a sa qa)
    z (List.mem_of_getElem? za)).1
  have bw := (row_chain_answers35 s.publicInput H 15 _ _ (arithmetic_rows_chain35 H s b sb qb)
    w (List.mem_of_getElem? wb)).1
  have values : z.absorbed = w.absorbed := az.trans ((congrArg H equal).trans bw.symm)
  have keys := source_arithmetic_all_keys35 s store cut u sigma guard precheck safe a b sa sb ra rb
    qa qb i j z w za wb false false (congrArg (fun st => phaseInput35 st false) values)
  exact ⟨keys.1,keys.2.1⟩


/-- Distinct actual-width grammars cannot supply equal whole operands on the
native history except on the chronological whole-answer collision event. -/
theorem source_cross_grammar_answers35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (a b : Bytes) (va vb : State)
    (ha : (a,va) ∈ (eval (sourceHash35 s store cut u sigma) (honestCallGuarded21 s store)).1)
    (hb : (b,vb) ∈ (eval (sourceHash35 s store cut u sigma) (honestCallGuarded21 s store)).1)
    (ka kb : Kind35) (wa wb : WholeKind30)
    (sa : Shape35 s.publicInput.pubBytes.length ka a) (sb : Shape35 s.publicInput.pubBytes.length kb b)
    (ca : wholeKind35 ka = some wa) (cb : wholeKind35 kb = some wb) (different : ka ≠ kb)
    (equal : sourceHash35 s store cut u sigma a = sourceHash35 s store cut u sigma b) :
    sourceBad35 s store cut u sigma := by
  apply source_operand_collision35 s store cut u sigma guard a b
    (source_read_whole35 s store cut u sigma a va ha ka wa sa ca)
    (source_read_whole35 s store cut u sigma b vb hb kb wb sb cb)
  · exact different_kinds35 _ (public_guard35 s.publicInput guard).1 ka kb a b sa sb different
  · exact equal


/-- This covers shared squeeze/advance byte grammars whose embedded whole
state came from different native address constructors. The state equality is
resolved at the retained predecessor first touches. -/
theorem source_cross_grammar_phases35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (a b : Bytes) (va vb : State)
    (ha : (a,va) ∈ (eval (sourceHash35 s store cut u sigma) (honestCallGuarded21 s store)).1)
    (hb : (b,vb) ∈ (eval (sourceHash35 s store cut u sigma) (honestCallGuarded21 s store)).1)
    (ka kb : Kind35) (wa wb : WholeKind30)
    (sa : Shape35 s.publicInput.pubBytes.length ka a) (sb : Shape35 s.publicInput.pubBytes.length kb b)
    (ca : wholeKind35 ka = some wa) (cb : wholeKind35 kb = some wb) (different : ka ≠ kb)
    (pa pb : Bool)
    (equal : phaseInput35 (sourceHash35 s store cut u sigma a) pa =
      phaseInput35 (sourceHash35 s store cut u sigma b) pb) : sourceBad35 s store cut u sigma := by
  exact source_cross_grammar_answers35 s store cut u sigma guard a b va vb ha hb ka kb wa wb
    sa sb ca cb different (phase_key35 _ _ pa pb equal).1


theorem semantic_opening_kinds35 (r q : Nat) : semanticKind35 r ≠ openingKind35 q := by
  unfold semanticKind35 openingKind35
  split_ifs <;> intro equal <;> cases equal


/-- Native cross-grammar phase reuse: semantic versus opening/final absorbs.
The payload widths and actual read membership expose their complete whole
predecessor answers, so no answer-prefix event is introduced. -/
theorem source_semantic_opening_phases35 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true)
    (before other : State) (r q : Nat) (tag : Fin 256) (p payload : Bytes) (va vb : State)
    (rb : r < 27) (ql : 27 ≤ q) (qb : q < 40)
    (pw : p.length = semanticPayloadWidth35 r) (qw : payload.length = openingPayloadWidth35 q)
    (ha : (semanticAbsorbAddress before r tag p,va) ∈
      (eval (sourceHash35 s store cut u sigma) (honestCallGuarded21 s store)).1)
    (hb : ((OpeningFrame5.absorb other q payload).address,vb) ∈
      (eval (sourceHash35 s store cut u sigma) (honestCallGuarded21 s store)).1)
    (pa pb : Bool)
    (equal : phaseInput35 (sourceHash35 s store cut u sigma (semanticAbsorbAddress before r tag p)) pa =
      phaseInput35 (sourceHash35 s store cut u sigma (OpeningFrame5.absorb other q payload).address) pb) :
    sourceBad35 s store cut u sigma := by
  exact source_cross_grammar_phases35 s store cut u sigma guard _ _ va vb ha hb
    (semanticKind35 r) (openingKind35 q) .transcriptState .transcriptState
    (semantic_shape35 _ before r tag p rb pw) (source_opening_shape35 _ other q payload ql qb qw)
    (semantic_kind_whole35 r) (opening_kind_whole35 q) (semantic_opening_kinds35 r q) pa pb equal

/- Verified boundary: actual-width byte grammars, native finite-cache whole
provenance, forest keys, sampler counters, semantic/arithmetic keys and the
first opening blocks. The complete site33 survey, cross-block scanner join,
received TC/J/TR decoders and independent-attempt factor law remain open.
No unintended_hit_implies_collision35, cOf35, issued35 or records_value_instance35
is asserted by this file. -/

#print axioms Kind35
#print axioms length35
#print axioms ascii0_35
#print axioms ascii1_35
#print axioms ascii2_35
#print axioms ascii3_35
#print axioms ascii4_35
#print axioms ascii5_35
#print axioms ascii6_35
#print axioms ascii7_35
#print axioms byteArray_length35
#print axioms ascii8_35
#print axioms ascii9_35
#print axioms extra_lengths35
#print axioms semantic_length35
#print axioms opening_length35
#print axioms source_opening_length35
#print axioms start_lengths35
#print axioms phase_lengths35
#print axioms rawQ_width35
#print axioms semantic_wide_width35
#print axioms semantic_encoder_width35
#print axioms opening_encoder_width35
#print axioms c1_leaf_width35
#print axioms folded_leaf_width35
#print axioms c2_encoder_width35
#print axioms c2_leaf_width35
#print axioms public_guard35
#print axioms precommit_absorb_separation35
#print axioms head35
#print axioms second35
#print axioms marker35
#print axioms rowMarker35
#print axioms test35
#print axioms Shape35
#print axioms different_kinds35
#print axioms extraKind35
#print axioms PublicOperands35
#print axioms extra_shape35
#print axioms leaf_shape35
#print axioms parent_shape35
#print axioms semantic_start_shape35
#print axioms opening_start_shape35
#print axioms after_state35
#print axioms after_state_index35
#print axioms semanticKind35
#print axioms semanticPayloadWidth35
#print axioms semantic_marker35
#print axioms semantic_shape35
#print axioms openingKind35
#print axioms openingPayloadWidth35
#print axioms source_opening_marker35
#print axioms source_opening_shape35
#print axioms squeeze_shape35
#print axioms advance_shape35
#print axioms state_operand35
#print axioms semantic_operand35
#print axioms opening_operand35
#print axioms source_opening_operand35
#print axioms phase_operand35
#print axioms advance_operand35
#print axioms suffix_operand35
#print axioms leaf_operand35
#print axioms parent_operands35
#print axioms Hoare35
#print axioms hoare_bind35
#print axioms hoare_askAll35
#print axioms hoare_record35
#print axioms hoare_eval35
#print axioms next_shapes35
#print axioms sample_shapes35
#print axioms stream_shapes35
#print axioms salts_shapes35
#print axioms levels_shapes35
#print axioms c1_shapes35
#print axioms readdress_bind35
#print axioms readdress_askAll35
#print axioms body_levels_shapes35
#print axioms body_shapes35
#print axioms c2_shapes35
#print axioms folded_shapes35
#print axioms hoare_extra35
#print axioms ready_width35
#print axioms result_width35
#print axioms material_shapes35
#print axioms prelude_shapes35
#print axioms step_shapes35
#print axioms row_shapes35
#print axioms rows_shapes35
#print axioms prefix_payload_width35
#print axioms semantic_shapes35
#print axioms sumcheck_shapes35
#print axioms circle_shapes35
#print axioms suffix_shapes35
#print axioms block_shapes35
#print axioms pairs_shapes35
#print axioms query_shapes35
#print axioms finish_query_shapes35
#print axioms after_tree_shapes35
#print axioms after_alpha_shapes35
#print axioms opening_shapes35
#print axioms after_prefix4_shapes35
#print axioms after_prefix6_shapes35
#print axioms after_prelude3_shapes35
#print axioms after_prelude6_shapes35
#print axioms attempt_shapes35
#print axioms call_shapes35
#print axioms guarded_shapes35
#print axioms full_history_table35
#print axioms shared_only_statement35
#print axioms touch_empty35
#print axioms touch_nonshared35
#print axioms touches_unique35
#print axioms operand_collision35
#print axioms state_split35
#print axioms prefix_state35
#print axioms split_fixed35
#print axioms context_inputs35
#print axioms precommit_inputs35
#print axioms mask_operand35
#print axioms source_operand35
#print axioms binding_operand35
#print axioms dseed_operands35
#print axioms expand_inputs35
#print axioms salt_inputs35
#print axioms semantic_start_operand35
#print axioms opening_start_operand35
#print axioms kindOf35
#print axioms kindOf_shape35
#print axioms kindOf_eq35
#print axioms wholeKind35
#print axioms wholeClassifier35
#print axioms classify_touch35
#print axioms MemoTree35
#print axioms memo_tree35
#print axioms memo_no_alias35
#print axioms touch_value35
#print axioms prefix_first35
#print axioms attempt_store35
#print axioms material_store35
#print axioms nonceStep35
#print axioms nonce_mem35
#print axioms prelude_nonces35
#print axioms attempt_nonces35
#print axioms nonceHistory35
#print axioms threaded_nonces35
#print axioms nonceStep_retains35
#print axioms nonceStep_records35
#print axioms nonceHistory_retains35
#print axioms nonceHistory_add35
#print axioms earlier_nonce35
#print axioms active_nonce_distinct35
#print axioms active_precommit_distinct35
#print axioms addresses_done35
#print axioms address_cover_shapes35
#print axioms touch_image35
#print axioms touch_shape35
#print axioms instance_shapes35
#print axioms cache_origin35
#print axioms touch_hash35
#print axioms whole_cached_answers35
#print axioms Forest35
#print axioms forestSaltAddress35
#print axioms forestAddress35
#print axioms ForestDomain35
#print axioms width_double35
#print axioms child_bounds35
#print axioms forest_leaf_key35
#print axioms forest_labels35
#print axioms forest_parent_key35
#print axioms native_read_cache35
#print axioms first_hash_read_cache35
#print axioms eval_address35
#print axioms wholeDomain35
#print axioms whole_nonshared35
#print axioms whole_domain_injective35
#print axioms whole_read_domain35
#print axioms PreludeSource35
#print axioms prelude_source35
#print axioms material_salts35
#print axioms retained_salts35
#print axioms material_salt_frame35
#print axioms prelude_salt_read35
#print axioms fold_forest35
#print axioms c1_fold_forest35
#print axioms c2_fold_forest35
#print axioms folded_fold_forest35
#print axioms preludeForest35
#print axioms prelude_forest_salt35
#print axioms readDomain35
#print axioms c1_forest_read35
#print axioms c1_source_domain35
#print axioms forest_reads35
#print axioms c2_forest_read35
#print axioms c2_source_domain35
#print axioms readDomain_mono35
#print axioms forest_domain_mono35
#print axioms prefix_reads35
#print axioms tree_body_prefix35
#print axioms c1_block_prefix35
#print axioms c1_honest_domain35
#print axioms Reached35
#print axioms reached_reads35
#print axioms reached_guarded_reads35
#print axioms foldedForest35
#print axioms foldedInput35
#print axioms folded_forest_read35
#print axioms salts_read35
#print axioms folded_source_domain35
#print axioms forest_shapes35
#print axioms source_whole_domain35
#print axioms forest_whole_domain35
#print axioms accepted_width35
#print axioms c1_attempt_domain35
#print axioms c1_reached_domain35
#print axioms reached_threaded35
#print axioms reached_nonces35
#print axioms reservation_fresh35
#print axioms reached_nonce_distinct35
#print axioms semantic_c2_source35
#print axioms label_injective35
#print axioms semantic_row35
#print axioms opening_row35
#print axioms advanceOrbit35
#print axioms OrbitDomain35
#print axioms orbit_injective35
#print axioms orbit_shift35
#print axioms pairs_advance_read35
#print axioms pairs_squeeze_read35
#print axioms query_orbit_domain35
#print axioms salts_tree_prefix_reads35
#print axioms folded_after_alpha_domain35
#print axioms c2_semantic_domain35
#print axioms semanticProgram35
#print axioms c2_honest_domain35
#print axioms sourceAddresses35
#print axioms sourceAnchor35
#print axioms sourceShared35
#print axioms sourceHash35
#print axioms sourceBad35
#print axioms sourceWhole35
#print axioms source_cover35
#print axioms source_injective35
#print axioms width_word_bound35
#print axioms source_c1_domain35
#print axioms source_c1_labels35
#print axioms c2_attempt_domain35
#print axioms c2_reached_domain35
#print axioms bind_tail_reads35
#print axioms openingStem35
#print axioms openingB035
#print axioms opening_after_alpha_reads35
#print axioms source_c2_domain35
#print axioms folded_opening_domain35
#print axioms opening_honest_reads35
#print axioms sourcePrefix435
#print axioms sourceOpeningMaterial35
#print axioms opening_attempt_reads35
#print axioms opening_secrets35
#print axioms folded_reached_domain35
#print axioms source_folded_domain35
#print axioms afterTreeQuery35
#print axioms after_tree_query_reads35
#print axioms salts_tree_tail_reads35
#print axioms foldedQuery35
#print axioms after_alpha_query_reads35
#print axioms openingQuery35
#print axioms opening_query_reads35
#print axioms opening_query_width35
#print axioms source_query_domain35
#print axioms mask_nonce35
#print axioms source_nonce35
#print axioms binding_nonce35
#print axioms MaterialEntry35
#print axioms prelude_material_read35
#print axioms prelude_mask_read35
#print axioms sourceWeights35
#print axioms sourceEvaluation35
#print axioms sourceQuery35
#print axioms query_reached_reads35
#print axioms phaseInput35
#print axioms phase_key35
#print axioms source_query_pairs35
#print axioms prelude_honest_reads35
#print axioms prelude_attempt_reads35
#print axioms prelude_reached_reads35
#print axioms source_prelude_whole35
#print axioms source_mask_domain35
#print axioms entry_nonce_distinct35
#print axioms material_derivation_frame35
#print axioms prelude_derivation_read35
#print axioms source_operand_collision35
#print axioms railBefore35
#print axioms RailDomain35
#print axioms rail_anchor35
#print axioms rail_absorb_key35
#print axioms rail_phase_key35
#print axioms semanticRail35
#print axioms semantic_rail_operands35
#print axioms semantic_rail_rows35
#print axioms step_reads35
#print axioms step_rail_state35
#print axioms rows_rail_state35
#print axioms rows_rail_reads35
#print axioms rows_rail_domain35
#print axioms two_prefix_reads35
#print axioms rows_two_trace35
#print axioms semantic_two_reads35
#print axioms source_tree_hit35
#print axioms source_parent_hit35
#print axioms sourceSemanticRoot35
#print axioms native_c1_root35
#print axioms native_semantic_state35
#print axioms c1_tree_honest_reads35
#print axioms semantic_honest_reads35
#print axioms first_rows_honest_reads35
#print axioms rail_domain_mono35
#print axioms source_rail_domain35
#print axioms first_rows_reached_reads35
#print axioms source_first_rail_domain35
#print axioms source_first_rows_keys35
#print axioms next_frames35
#print axioms sample_frames35
#print axioms stream_frames35
#print axioms CounterRun35
#print axioms counter_run_append35
#print axioms next_run35
#print axioms sample_run35
#print axioms stream_run35
#print axioms nodup_map_on35
#print axioms counter_run_nodup35
#print axioms actual_stream_nodup35
#print axioms entryMask35
#print axioms source_mask_seed_keys35
#print axioms entryContext35
#print axioms entrySource35
#print axioms entryBinding35
#print axioms entryDSeed35
#print axioms source_derivation_domains35
#print axioms actual_stream_slot35
#print axioms native_stream_slot35
#print axioms source_d_seed_keys35
#print axioms sample_cursor_witness35
#print axioms stream_cursor_witness35
#print axioms actual_stream_capacity35
#print axioms native_stream_capacity35
#print axioms native_stream_index_bounds35
#print axioms rows_add35
#print axioms rows_two_code35
#print axioms rows_two_state35
#print axioms rows_fifteen_split35
#print axioms semantic_fifteen_reads35
#print axioms semantic_kind_whole35
#print axioms semantic_prefix_payload_width35
#print axioms fifteen_rows_honest_reads35
#print axioms source_fifteen_rail_domain35
#print axioms source_semantic_rail_keys35
#print axioms rail_domain_le35
#print axioms rail_absorb_key_cuts35
#print axioms rail_phase_key_cuts35
#print axioms RowChain35
#print axioms RowDomain35
#print axioms sumcheck_chain35
#print axioms sumcheck_row_shapes35
#print axioms row_chain_row35
#print axioms row_chain_answers35
#print axioms row_chain_back35
#print axioms row_chain_absorb_keys35
#print axioms row_chain_phase_keys35
#print axioms semantic_fixed_state35
#print axioms source_read_whole35
#print axioms source_sumcheck_domain35
#print axioms prefix_second35
#print axioms native_material_prefix35
#print axioms sumcheck_honest_reads35
#print axioms semantic_fixed_reads35
#print axioms source_fixed_semantic_domain35
#print axioms sourcePrefix335
#print axioms sourceMaterial335
#print axioms ArithmeticPrefix35
#print axioms arithmetic_prefix35
#print axioms sumcheck_attempt_reads35
#print axioms source_arithmetic_domain35
#print axioms arithmetic_material_data35
#print axioms source_arithmetic_keys35
#print axioms rowEnd35
#print axioms sumcheck_end35
#print axioms row_chain_append35
#print axioms circle_chain35
#print axioms circle_end35
#print axioms circle_read_list35
#print axioms circle_row_shapes35
#print axioms source_rows_domain35
#print axioms source_circle_domain35
#print axioms circle_attempt_reads35
#print axioms arithmeticRows35
#print axioms arithmetic_rows_chain35
#print axioms source_arithmetic_rows_domain35
#print axioms arithmetic_rows_bounds35
#print axioms source_arithmetic_entry_key35
#print axioms source_arithmetic_all_keys35
#print axioms rowEnd_append35
#print axioms row_chain_end_back35
#print axioms arithmetic_rows_complete_length35
#print axioms arithmetic_rows_complete_end35
#print axioms source_four_eq35
#print axioms source_four_prefix35
#print axioms source_four_cut35
#print axioms source_four_circle35
#print axioms opening_material_shape35
#print axioms opening_arithmetic_state35
#print axioms source_arithmetic_end_key35
#print axioms opening_start_reads35
#print axioms source_opening_start_domain35
#print axioms source_opening_start_key35
#print axioms openingRail35
#print axioms opening_rail_operands35
#print axioms opening_rail_rows35
#print axioms openingRowsCode35
#print axioms opening_rows_state35
#print axioms opening_rows_reads35
#print axioms opening_rows_domain35
#print axioms openingMessages35
#print axioms opening_first_reads35
#print axioms opening_kind_whole35
#print axioms opening_messages_width35
#print axioms source_opening_first_domain35
#print axioms source_opening_first_keys35
#print axioms opening_first_hit_implies_collision35
#print axioms source_arithmetic_absorb_keys35
#print axioms source_cross_grammar_answers35
#print axioms source_cross_grammar_phases35
#print axioms semantic_opening_kinds35
#print axioms source_semantic_opening_phases35

end PTOP.ComposeWidths35P
end

#print axioms PTOP.ComposeWidths35P.parent_fixed_lengths35
#print axioms PTOP.ComposeWidths35P.parent_public_lengths35
#print axioms PTOP.ComposeWidths35P.parent_head_unique35
