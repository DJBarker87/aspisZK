import iff.Pin5Algebra
import fwd8.Withdrawal8

/-!
# Accepting V2-PIN-5 Fixture Equivalence (`True ↔ True`), Genuine Rejections, and Non-Trivial `WithdrawalFailure` Inhabitation (`iff.AcceptingFixture`)

Closes the referee's finding in `REFEREE-REFINE-PIN3.md` (Section 2, Item 1):
1. **`fixture_true_iff_true`**: on the frozen V2-PIN-5 withdrawal (`ae8c6915`, `ASPIS5F5`,
   `byte6 = 70`) and its recorded `1,263`-query oracle trace (`b3replay/chain-fixtures/step3_withdrawal_C1_to_C2`), BOTH sides
   of `fixture_verify_iff_model_recorded_pure` hold (`True ↔ True`).
2. **Genuine rejections on `ASPIS5F5` (`byte6 = 70`) proofs**:
   - `fixture_reject_empty_trace`: `ae8c6915` (`byte6 = 70`) is rejected (`False ↔ False`) on
     the empty trace `[]` (`CleanTrace 0 []`).
   - `fixture_reject_mutated_c1_root`: flipping byte 16 (first byte of C1 root, preserving
     `ASPIS5F5` and `byte6 = 70`) is rejected (`False ↔ False`) on the full `1,263`-query
     `frozenTrace` (`CleanTrace 1263 frozenTrace`).
3. **Non-trivial inhabitation of `WithdrawalFailure`, `Rev.wireMiss`, and `VerifierWireFailure`**:
   - `frozenTrace_no_extract`: proves `¬ ∃ cl, ExtractsAt fixturePay fixtureEnv 1263 frozenTrace proofBytes37 cl realOrd`
     (since `final_poly_ne_zero` forces every `i ∈ support` to have a checked folded leaf in
     `tM`, while `parent_mem_unique` + `leaf_digests_card_le_63` cap the number of distinct
     checked folded indices at `≤ 63`, giving `support.card ≤ 252 < 256`).
   - `withdrawalFailure_on_frozenTrace` & `withdrawalFailure_inhabited`: `∃ z, WithdrawalFailure fixturePay 1263 z`.
   - `wireMiss_on_frozenTrace` & `verifierWireFailure_inhabited`: `∃ z, VerifierWireFailure fixturePay fixtureEnv 1263 z`.
-/

namespace V2.Refine.Iff.Accepting
open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev V2.Refine.Fwd8 V2.Refine.Iff V2.Refine.Iff.Fixture
open Polynomial Finset
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

local notation "mEx" => Record.excluded
local notation "bF" => V2.Refine.OnlineProof.basisF
local notation "pack₀" => V2.Refine.OnlineProof.v2Packing v2Geometry
local notation "tM" => Pin3Wire.mapTrace frozenTrace
local notation "xM" => Pin3Wire.swapMagic proofBytes37

/-! ### 1. Accepting `WireAcceptance`, `ModelAccepted`, and `True ↔ True` on `ae8c6915` -/

theorem fixture_wireAcceptance :
    WireAcceptance txRecorded fixture_success fixtureLeaves fixturePay fixtureEnv
      xM frozenClaimsBytes fixtureStops := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fixture_stopsMinimal, ⟨c1Layers, c2Layers, vLayers, fixture_nodesOrd⟩⟩
  · rw [fixture_parseProof_some]; simp
  · obtain ⟨perm, hnodes, _⟩ := (nodesOrd_iff_nodes_aligned v2Geometry tM fixtureAttempt fixtureOrd xM
      c1Layers c2Layers vLayers).mp fixture_nodesOrd
    exact ⟨perm, c1Layers, c2Layers, vLayers, hnodes⟩
  · exact fixture_readG_claims_0
  · exact fixture_readG_claims_1
  · exact fixture_acceptOrd

theorem fixture_modelAccepted_true :
    ModelAccepted fixturePay fixtureEnv 1263 frozenTrace fixtureProofBytes :=
  ⟨txChain, txRecorded, fixture_success, fixtureLeaves, frozenClaimsBytes, fixtureStops,
    fixture_wireAcceptance⟩

theorem fixture_verify_true (alloc : VerifierAllocations) (s : SolanaDigest) :
    verify_unobserved_with_slices (pureDispatch (recordedHandler frozenTrace))
      fixturePub (some fixtureSlices) fixtureProof s = Result.ok (.Ok ()) :=
  (fixture_verify_iff_model_recorded_pure alloc fixture_cleanTrace).mpr fixture_modelAccepted_true

/-- Genuine `True ↔ True` witness for the recorded-fixture biconditional on the frozen
V2-PIN-5 withdrawal (`ae8c6915`, `ASPIS5F5`, `byte6 = 70`). -/
theorem fixture_true_iff_true (alloc : VerifierAllocations) (s : SolanaDigest) :
    verify_unobserved_with_slices (pureDispatch (recordedHandler frozenTrace))
      fixturePub (some fixtureSlices) fixtureProof s = Result.ok (.Ok ()) ∧
    ModelAccepted fixturePay fixtureEnv 1263 frozenTrace fixtureProofBytes ∧
    (bytes fixtureProof.val)[6]? = some (70 : UInt8) :=
  ⟨fixture_verify_true alloc s, fixture_modelAccepted_true, fixtureProof_byte6_eq_70⟩

/-! ### 2. Genuine rejections on `ASPIS5F5` (`byte6 = 70`) proofs -/

theorem cleanTrace_nil : CleanTrace 0 [] where
  consistent := fun h => nomatch h
  ordered := {
    size := rfl
    first := fun h => nomatch h
    separate := fun h => nomatch h
    earlier := fun {a} => Fin.elim0 a
  }
  uncontested := fun a => Fin.elim0 a
  leafInjective := fun h => nomatch h

/-- Genuine rejection (`False ↔ False`) of the valid `ASPIS5F5` (`byte6 = 70`) proof on the
empty oracle trace `[]`. -/
theorem fixture_reject_empty_trace (alloc : VerifierAllocations) (s : SolanaDigest) :
    verify_unobserved_with_slices (pureDispatch (recordedHandler []))
      fixturePub (some fixtureSlices) fixtureProof s ≠ Result.ok (.Ok ()) ∧
    ¬ ModelAccepted fixturePay fixtureEnv 0 [] fixtureProofBytes ∧
    (bytes fixtureProof.val)[6]? = some (70 : UInt8) := by
  have hno : ¬ ModelAccepted fixturePay fixtureEnv 0 [] fixtureProofBytes := by
    rintro ⟨l, log, _, _, _, _, hwa⟩
    have hparse := hwa.1.1
    unfold parseProof at hparse
    have hnil : Pin3Wire.mapTrace [] = [] := rfl
    simp [hnil] at hparse
  exact ⟨fun h => hno ((fixture_verify_iff_model_recorded_pure alloc cleanTrace_nil).mp h),
    hno, fixtureProof_byte6_eq_70⟩

/-- Single-byte mutation of `fixtureProof`: flips byte 16 (first byte of the C1 Merkle root),
leaving the `16`-byte `ASPIS5F5` header (and `byte6 = 70`) completely intact. -/
def mutatedProofBytes : Bytes :=
  fixtureProofBytes.set 16 ((fixtureProofBytes[16]?.getD 0) ^^^ 1)

private theorem mutatedProofBytes_length : mutatedProofBytes.length = 65372 := by
  unfold mutatedProofBytes; rw [List.length_set, fixtureProofBytes_length]

def mutatedProof : Slice U8 :=
  Array.to_slice (Array.from (n := 65372#usize) (mutatedProofBytes.map fun b =>
    U8.ofNat b.toNat (by have := b.toNat_lt; change b.toNat ≤ 255; omega))
    (by simp only [List.length_map, mutatedProofBytes_length]; decide))

private theorem mutatedProof_bytes :
    bytes mutatedProof.val = fixtureProofBytes.set 16 ((fixtureProofBytes[16]?.getD 0) ^^^ 1) := by
  let f := fun b : UInt8 => U8.ofNat b.toNat (by have := b.toNat_lt; change b.toNat ≤ 255; omega)
  unfold bytes mutatedProof
  rw [Array.val_to_slice, Array.from_val]
  change (mutatedProofBytes.map f).map byte = mutatedProofBytes
  have hfn : byte ∘ f = id := by
    funext b
    apply UInt8.toNat_inj.mp
    rw [Function.comp_apply, byte_val]; simp [f]
  rw [List.map_map, hfn, List.map_id]

theorem mutatedProof_byte6_eq_70 : (bytes mutatedProof.val)[6]? = some (70 : UInt8) := by
  rw [mutatedProof_bytes, List.getElem?_set_ne (by decide : 16 ≠ 6), ← fixtureProof_bytes]
  exact fixtureProof_byte6_eq_70

theorem mutatedProof_magic_pin5 :
    (bytes mutatedProof.val).take 8 = Pin3Wire.pin3MagicBytes := by
  rw [mutatedProof_bytes]
  have htk : (fixtureProofBytes.set 16 ((fixtureProofBytes[16]?.getD 0) ^^^ 1)).take 8 =
      fixtureProofBytes.take 8 := by
    apply List.ext_getElem
    · simp [fixtureProofBytes_length]
    · intro i hi _
      have hi8 : i < 8 := by simp [fixtureProofBytes_length] at hi; exact hi
      simp [List.getElem_take, List.getElem_set_ne (by omega : 16 ≠ i)]
  rw [htk, ← fixtureProof_bytes]
  exact fixtureProof_magic_pin5

private theorem mem_of_lookup_eq_some' {α β : Type} [BEq α] [LawfulBEq α] {a : α} {b : β} :
    ∀ {l : List (α × β)}, l.lookup a = some b → (a, b) ∈ l
  | [], h => nomatch h
  | (k, v) :: tl, h => by
    simp only [List.lookup] at h
    cases hk : (a == k)
    · rw [hk] at h; exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some' h)
    · rw [hk] at h; simp only [Option.some.injEq] at h
      rw [beq_iff_eq.mp hk, h]; exact List.mem_cons_self

private theorem tag0_unique (i : Fin 1263) (ht : specTag i.val = 0) : i.val = 0 := by
  have h := specOk_all i.val i.isLt
  unfold specOkAt at h; dsimp only at h; rw [ht] at h
  exact (of_decide_eq_true h).1

private theorem mappedKey_len_2143_implies_tag0 (i : Fin 1263) (hlen : (mappedKey i).length = 2143) :
    specTag i.val = 0 := by
  have hlt : specTag i.val < 12 := by
    have h := specOk_all i.val i.isLt
    unfold specOkAt at h; dsimp only at h
    match ht : specTag i.val with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => omega
    | _ + 12 => rw [ht] at h; exact absurd h Bool.false_ne_true
  have hoct : ∀ d : Digest, (octets d).length = 32 := fun _ => by simp [octets]
  have hreseed : Exchange.reseed.length = 34 := by decide
  unfold mappedKey at hlen
  match ht : specTag i.val with
  | 0 => rfl
  | 1 =>
    rw [keyOfSpec_1 ht, List.length_append, hoct] at hlen
    exact ((fixtureFrame_length_bad (specB i.val)).2.1 (by omega)).elim
  | 2 => rw [keyOfSpec_2 ht, List.length_append, hoct] at hlen; simp at hlen
  | 3 => rw [keyOfSpec_3 ht, List.length_append, hoct] at hlen; simp at hlen
  | 4 => rw [keyOfSpec_4 ht, List.length_append, hoct] at hlen; simp at hlen
  | 5 => rw [keyOfSpec_5 ht, List.length_append, hoct] at hlen; simp at hlen
  | 6 => rw [keyOfSpec_6 ht, List.length_append, hoct] at hlen; simp at hlen
  | 7 => rw [keyOfSpec_7 ht, List.length_append, hreseed, hoct] at hlen; omega
  | 8 => rw [keyOfSpec_8 ht, openingLeaf0_length] at hlen; omega
  | 9 => rw [keyOfSpec_9 ht, openingLeaf1_length] at hlen; omega
  | 10 => rw [keyOfSpec_10 ht, openingLeaf2_length] at hlen; omega
  | 11 => rw [keyOfSpec_11 ht] at hlen; unfold branch at hlen; simp [hoct] at hlen
  | n + 12 => omega

private theorem parseProof_some_input {Q : ℕ} {t : Exchange.Trace} {b : Script Q}
    {x cl : Bytes} {stops : Stops} {pub : Bytes}
    (h : parseProof t b x cl stops pub ≠ none) :
    input t (b .copy 0).pos = header ++ pub ++ slice x 16 32 := by
  by_contra hne
  apply h
  unfold parseProof
  by_cases h1 : pub.length = 2037 ∧ format x
  · have hne' : ¬ (input t (b .copy 0).pos = header ++ (pub ++ slice x 16 32)) := by
      rwa [← List.append_assoc]
    simp [guard, h1, hne']
  · simp [guard, h1]

private theorem parseProof_none_of_lookup_none {Q : ℕ} {t : Exchange.Trace} {b : Script Q}
    {x cl : Bytes} {stops : Stops} {pub : Bytes}
    (hlu : List.lookup (header ++ pub ++ slice x 16 32) t = none) :
    parseProof t b x cl stops pub = none := by
  have hlu' : List.lookup (header ++ (pub ++ slice x 16 32)) t = none := by
    rwa [← List.append_assoc]
  unfold parseProof
  by_cases h1 : pub.length = 2037 ∧ format x
  · by_cases h2 : input t (b .copy 0).pos = header ++ (pub ++ slice x 16 32)
    · simp [guard, h1, h2, hlu']
    · simp [guard, h1, h2]
  · simp [guard, h1]

private theorem slice_xM_root0' : slice xM 16 32 = octets (mkDigest withdrawalRoot0) := by
  have hguard := parseProof_some_input (by rw [fixture_parseProof_some]; simp)
  rw [script_copy0.1, input_tM, fixture_publicBytes_eq] at hguard
  have hk0 : mappedKey ⟨0, by decide⟩ = header ++ fixturePubBytes ++ octets (mkDigest withdrawalRoot0) := by
    unfold mappedKey; rw [keyOfSpec_0 (by decide : specTag 0 = 0)]; rfl
  rw [hk0] at hguard
  exact List.append_cancel_left hguard.symm

private theorem not_modelAccepted_of_byte16_ne (x : Bytes) (hxlen : x.length = 65372)
    (hx16 : x[16]? ≠ fixtureProofBytes[16]?) :
    ¬ ModelAccepted fixturePay fixtureEnv 1263 frozenTrace x := by
  rintro ⟨l, log, _, _, _, _, hwa⟩
  have hparse := hwa.1.1
  rw [fixture_publicBytes_eq] at hparse
  have hlu_none :
      List.lookup (header ++ fixturePubBytes ++ slice (Pin3Wire.swapMagic x) 16 32) tM = none := by
    by_contra hne
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hne
    have hmem : (header ++ fixturePubBytes ++ slice (Pin3Wire.swapMagic x) 16 32, d) ∈ tM :=
      mem_of_lookup_eq_some' hd
    obtain ⟨i, hki, _⟩ := mem_mapTrace_frozenTrace_iff.mp hmem
    have hsw_len : (Pin3Wire.swapMagic x).length = 65372 := by
      rw [Pin3Wire.swapMagic_length, hxlen]
    have hsl_len : (slice (Pin3Wire.swapMagic x) 16 32).length = 32 := by
      unfold slice; simp [hsw_len]
    have hkey_len : (header ++ fixturePubBytes ++ slice (Pin3Wire.swapMagic x) 16 32).length = 2143 := by
      rw [List.length_append, List.length_append, Pin3Wire.header_length, fixturePubBytes_length, hsl_len]
    have htag : specTag i.val = 0 := mappedKey_len_2143_implies_tag0 i (by rw [hki, hkey_len])
    have hi0 : i = ⟨0, by decide⟩ := Fin.ext (tag0_unique i htag)
    subst hi0
    have hroot_eq : slice (Pin3Wire.swapMagic x) 16 32 = octets (mkDigest withdrawalRoot0) := by
      have hk0 : mappedKey ⟨0, by decide⟩ = header ++ fixturePubBytes ++ octets (mkDigest withdrawalRoot0) := by
        unfold mappedKey; rw [keyOfSpec_0 (by decide : specTag 0 = 0)]; rfl
      rw [hk0] at hki
      exact List.append_cancel_left hki.symm
    have hsw_x : slice (Pin3Wire.swapMagic x) 16 32 = slice x 16 32 :=
      Pin3Wire.swapMagic_slice_ge7 x 16 32 (by decide)
    have hbyte16_eq : x[16]? = (octets (mkDigest withdrawalRoot0))[0]? := by
      have h := congrArg (fun xs : Bytes => xs[0]?) (hsw_x.symm.trans hroot_eq)
      unfold slice at h
      simpa [List.getElem?_take, List.getElem?_drop] using h
    have horig16 : fixtureProofBytes[16]? = (octets (mkDigest withdrawalRoot0))[0]? := by
      have hsw_orig : slice xM 16 32 = slice fixtureProofBytes 16 32 :=
        Pin3Wire.swapMagic_slice_ge7 fixtureProofBytes 16 32 (by decide)
      have h := congrArg (fun xs : Bytes => xs[0]?) (hsw_orig.symm.trans slice_xM_root0')
      unfold slice at h
      simpa [List.getElem?_take, List.getElem?_drop] using h
    exact hx16 (hbyte16_eq.trans horig16.symm)
  exact hparse (parseProof_none_of_lookup_none hlu_none)

private theorem mutatedProof_byte16_ne :
    (bytes mutatedProof.val)[16]? ≠ fixtureProofBytes[16]? := by
  have h16lt : 16 < fixtureProofBytes.length := by rw [fixtureProofBytes_length]; decide
  rw [mutatedProof_bytes, List.getElem?_set_self h16lt, List.getElem?_eq_getElem h16lt,
    Option.getD_some, ne_eq, Option.some.injEq]
  set v := fixtureProofBytes[16]'h16lt
  intro heq
  have h1 : ((v ^^^ 1) ^^^ v) = (0 : UInt8) := by rw [heq]; exact UInt8.xor_self
  have h2 : ((v ^^^ 1) ^^^ v) = (1 : UInt8) := by
    rw [UInt8.xor_comm v 1, UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]
  rw [h2] at h1; exact (by decide : (1 : UInt8) ≠ 0) h1

/-- Genuine rejection (`False ↔ False`) of a 1-byte mutated `ASPIS5F5` (`byte6 = 70`) proof on
the full `1,263`-query `frozenTrace` (`CleanTrace 1263 frozenTrace`). -/
theorem fixture_reject_mutated_c1_root (alloc : VerifierAllocations) (s : SolanaDigest) :
    verify_unobserved_with_slices (pureDispatch (recordedHandler frozenTrace))
      fixturePub (some fixtureSlices) mutatedProof s ≠ Result.ok (.Ok ()) ∧
    ¬ ModelAccepted fixturePay fixtureEnv 1263 frozenTrace (bytes mutatedProof.val) ∧
    (bytes mutatedProof.val)[6]? = some (70 : UInt8) ∧
    (bytes mutatedProof.val).take 8 = Pin3Wire.pin3MagicBytes := by
  have hlen : (bytes mutatedProof.val).length = 65372 := by
    rw [mutatedProof_bytes, List.length_set, fixtureProofBytes_length]
  have hno : ¬ ModelAccepted fixturePay fixtureEnv 1263 frozenTrace (bytes mutatedProof.val) :=
    not_modelAccepted_of_byte16_ne (bytes mutatedProof.val) hlen mutatedProof_byte16_ne
  exact ⟨fun h => hno ((verify_iff_model_recorded_pure alloc fixture_commonCaller fixture_cleanTrace).mp h),
    hno, mutatedProof_byte6_eq_70, mutatedProof_magic_pin5⟩

/-! ### 3. Non-trivial inhabitation of `WithdrawalFailure` and `Rev.wireMiss` on `frozenTrace` -/

private def CheckedPath (t : Exchange.Trace) (root : Digest) : List Bool → Digest → Prop
  | [], d => root = d
  | b :: bs, d => ∃ a c, (branch a c, root) ∈ t ∧ CheckedPath t (if b then c else a) bs d

private theorem checked_iff_checkedPath (t : Exchange.Trace) (root : Digest) (bs : List Bool) (x : Bytes) :
    Checked t root bs x ↔ ∃ d, CheckedPath t root bs d ∧ leaf x ∧ (x, d) ∈ t := by
  induction bs generalizing root with
  | nil =>
    constructor
    · intro ⟨hl, hm⟩; exact ⟨root, rfl, hl, hm⟩
    · rintro ⟨d, rfl, hl, hm⟩; exact ⟨hl, hm⟩
  | cons b bs ih =>
    constructor
    · rintro ⟨a, c, hbr, hch⟩
      obtain ⟨d, hcp, hl, hm⟩ := (ih _).mp hch
      exact ⟨d, ⟨a, c, hbr, hcp⟩, hl, hm⟩
    · rintro ⟨d, ⟨a, c, hbr, hcp⟩, hl, hm⟩
      exact ⟨a, c, hbr, (ih _).mpr ⟨d, hcp, hl, hm⟩⟩

private theorem checkedPath_snoc_iff (t : Exchange.Trace) (root : Digest) (bs : List Bool) (b : Bool) (d : Digest) :
    CheckedPath t root (bs ++ [b]) d ↔
      ∃ p a c, CheckedPath t root bs p ∧ (branch a c, p) ∈ t ∧ (if b then c else a) = d := by
  induction bs generalizing root with
  | nil =>
    constructor
    · rintro ⟨a, c, hbr, heq⟩; exact ⟨root, a, c, rfl, hbr, heq⟩
    · rintro ⟨p, a, c, rfl, hbr, heq⟩; exact ⟨a, c, hbr, heq⟩
  | cons b0 bs ih =>
    constructor
    · rintro ⟨a0, c0, hbr0, hcp⟩
      obtain ⟨p, a, c, hcp', hbr, heq⟩ := (ih _).mp hcp
      exact ⟨p, a, c, ⟨a0, c0, hbr0, hcp'⟩, hbr, heq⟩
    · rintro ⟨p, a, c, ⟨a0, c0, hbr0, hcp'⟩, hbr, heq⟩
      exact ⟨a0, c0, hbr0, (ih _).mpr ⟨p, a, c, hcp', hbr, heq⟩⟩

private theorem checkedPath_unique_of_len :
    ∀ (n : ℕ) (r₁ r₂ : Digest) (bs₁ bs₂ : List Bool) (d : Digest),
      bs₁.length = n → bs₂.length = n →
      CheckedPath tM r₁ bs₁ d → CheckedPath tM r₂ bs₂ d → bs₁ = bs₂
  | 0, _, _, bs₁, bs₂, _, h₁, h₂, _, _ => by
    cases bs₁ with
    | nil =>
      cases bs₂ with
      | nil => rfl
      | cons _ _ => simp at h₂
    | cons _ _ => simp at h₁
  | n + 1, r₁, r₂, bs₁, bs₂, d, h₁, h₂, hc₁, hc₂ => by
    obtain ⟨init₁, b₁, rfl⟩ := List.eq_nil_or_concat bs₁ |>.resolve_left (by intro h; subst h; simp at h₁)
    obtain ⟨init₂, b₂, rfl⟩ := List.eq_nil_or_concat bs₂ |>.resolve_left (by intro h; subst h; simp at h₂)
    rw [List.concat_eq_append] at h₁ hc₁ ⊢
    rw [List.concat_eq_append] at h₂ hc₂ ⊢
    obtain ⟨p₁, a₁, c₁, hp₁, hbr₁, hd₁⟩ := (checkedPath_snoc_iff tM r₁ init₁ b₁ d).mp hc₁
    obtain ⟨p₂, a₂, c₂, hp₂, hbr₂, hd₂⟩ := (checkedPath_snoc_iff tM r₂ init₂ b₂ d).mp hc₂
    have hshared : a₁ = a₂ ∨ a₁ = c₂ ∨ c₁ = a₂ ∨ c₁ = c₂ := by
      cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hd₁ hd₂
      · exact Or.inl (hd₁.trans hd₂.symm)
      · exact Or.inr (Or.inl (hd₁.trans hd₂.symm))
      · exact Or.inr (Or.inr (Or.inl (hd₁.trans hd₂.symm)))
      · exact Or.inr (Or.inr (Or.inr (hd₁.trans hd₂.symm)))
    obtain ⟨ha, hc, hp, hne⟩ := parent_mem_unique hbr₁ hbr₂ hshared
    have hb : b₁ = b₂ := by
      cases b₁ <;> cases b₂
      · rfl
      · simp only [Bool.false_eq_true, ↓reduceIte] at hd₁ hd₂
        exact (hne (hd₁.trans (hd₂.symm.trans hc.symm))).elim
      · simp only [Bool.false_eq_true, ↓reduceIte] at hd₁ hd₂
        exact (hne (ha.trans (hd₂.trans hd₁.symm))).elim
      · rfl
    subst hp hb
    have hinit := checkedPath_unique_of_len n r₁ r₂ init₁ init₂ p₁
      (by simp at h₁; omega) (by simp at h₂; omega) hp₁ hp₂
    rw [hinit]

private theorem checked_folded_card_le_63 (root : Digest) :
    (Finset.univ.filter (fun f : Line₂ => ∃ x, Checked tM root (v2ScaledLayout.pathsLayout.foldedPath f) x)).card ≤ 63 := by
  set Fset := Finset.univ.filter (fun f : Line₂ => ∃ x, Checked tM root (v2ScaledLayout.pathsLayout.foldedPath f) x)
  have hex : ∀ f ∈ Fset, ∃ d x, CheckedPath tM root (v2ScaledLayout.pathsLayout.foldedPath f) d ∧ leaf x ∧ (x, d) ∈ tM := by
    intro f hf
    obtain ⟨x, hch⟩ := (Finset.mem_filter.mp hf).2
    obtain ⟨d, hcp, hl, hm⟩ := (checked_iff_checkedPath tM root _ x).mp hch
    exact ⟨d, x, hcp, hl, hm⟩
  let g : Line₂ → Digest := fun f =>
    if h : f ∈ Fset then (hex f h).choose else 0
  have hinj : Set.InjOn g (Fset : Set Line₂) := by
    intro f₁ hf₁ f₂ hf₂ heq
    have hg₁ := (hex f₁ hf₁).choose_spec
    have hg₂ := (hex f₂ hf₂).choose_spec
    have hf1 : f₁ ∈ Fset := hf₁
    have hf2 : f₂ ∈ Fset := hf₂
    dsimp only [g] at heq
    rw [dite_eq_left hf1, dite_eq_left hf2] at heq
    obtain ⟨x₁, hcp₁, _, _⟩ := hg₁
    obtain ⟨x₂, hcp₂, _, _⟩ := hg₂
    rw [heq] at hcp₁
    have hlen₁ : (v2ScaledLayout.pathsLayout.foldedPath f₁).length = 21 := v2ScaledLayout.foldedHeight f₁
    have hlen₂ : (v2ScaledLayout.pathsLayout.foldedPath f₂).length = 21 := v2ScaledLayout.foldedHeight f₂
    have hpath := checkedPath_unique_of_len 21 root root _ _ _ hlen₁ hlen₂ hcp₁ hcp₂
    by_contra hne
    exact hne (v2ScaledLayout.foldedDistinct hpath)
  calc Fset.card = (Fset.image g).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ 63 := by
      apply leaf_digests_card_le_63
      intro d hd
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hd
      dsimp only [g]
      rw [dite_eq_left hf]
      obtain ⟨x, _, hl, hm⟩ := (hex f hf).choose_spec
      exact ⟨x, hl, hm⟩

private theorem decodeGAt_nil (off : ℕ) : decodeGAt [] off = 0 := by
  unfold decodeGAt Payload.word
  have h0 : Payload.limbs.symm (fun _ _ => (0 : M)) = (0 : G) := by
    rw [basis2]
    have h5 : Payload.quinticBasis.symm (fun _ : Fin 5 => (0 : M)) = (0 : F) := by
      rw [basis5]; simp [eval5]
    rw [h5, map_zero, mul_zero, add_zero]
  simpa using h0

private theorem v2Layout_inv1_zero (j : Line₂) (k : Lane) :
    v2Geometry.inv₁ j (fun _ => 0) k = 0 := by
  rw [Fwd8.v2Geometry_inv1_eq]
  unfold lineInvMap
  fin_cases k
  · simp only [add_zero, mul_zero]
  · simp only [sub_self, zero_mul, add_zero, mul_zero]
  · simp only [add_zero, sub_self, mul_zero]
  · simp only [sub_self, zero_mul, mul_zero]

private theorem rightValue_eq_zero_of_no_leaf {m : Finset F} [Nonempty (Outside m)]
    (T : Messages M F G) (w : Coins v2Geometry m)
    (i : Line₁) (hV : ∀ s : Lane, T.V (i.1, s) = 0) :
    rightValue v2Geometry m T w i = 0 := by
  unfold rightValue mix
  refine Finset.sum_eq_zero fun j _ => ?_
  have hvc : Vchan v2Geometry T j i.1 = 0 := by
    unfold Vchan channels
    have hfun : (fun s => T.V (i.1, s)) = fun _ => 0 := funext hV
    rw [hfun]; exact v2Layout_inv1_zero i.1 j
  exact mul_eq_zero_of_right _ hvc

private theorem takeGood_subset {I : Type} [DecidableEq I] (l : List I) (S : Finset I) :
    takeGood l S ⊆ S := by
  intro i hi
  unfold takeGood at hi
  have hmem := List.mem_of_mem_take (List.mem_toFinset.mp hi)
  exact of_decide_eq_true (List.mem_filter.mp hmem).2

attribute [local irreducible] IOP.support

private theorem support_card_le_252_of_final_ne
    {m : Finset F} [Nonempty (Outside m)]
    (T : Messages M F G) (w : Coins v2Geometry m) (root : Digest)
    (hfinal_ne : ∀ z : M, ((lastBasis G).poly T.final).eval (toG z) ≠ 0)
    (hV : ∀ (f : Line₂) (s : Lane),
      T.V (f, s) = decodeGAt (bytesAt tM root (v2ScaledLayout.pathsLayout.foldedPath f) []) (2 + 40 * s.val)) :
    (IOP.support v2Geometry m T w).card ≤ 252 := by
  set Fset := Finset.univ.filter (fun f : Line₂ => ∃ x, Checked tM root (v2ScaledLayout.pathsLayout.foldedPath f) x)
  have hsub : IOP.support v2Geometry m T w ⊆ Fset ×ˢ (Finset.univ : Finset Lane) := by
    intro i hi
    rw [Finset.mem_product]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
    by_contra hno
    have hbytes : bytesAt tM root (v2ScaledLayout.pathsLayout.foldedPath i.1) [] = [] := by
      unfold bytesAt; rw [dite_eq_right hno]
    have hV0 : ∀ s : Lane, T.V (i.1, s) = 0 := by
      intro s; rw [hV i.1 s, hbytes, decodeGAt_nil]
    have hrv0 : rightValue v2Geometry m T w i = 0 := rightValue_eq_zero_of_no_leaf T w i hV0
    have hright : right v2Geometry m T w i = 0 := ((in_support v2Geometry m T w i).mp hi).2
    unfold right at hright
    rw [hrv0, zero_sub, neg_eq_zero] at hright
    exact hfinal_ne (zNode i.1) hright
  calc (IOP.support v2Geometry m T w).card
      ≤ (Fset ×ˢ (Finset.univ : Finset Lane)).card := Finset.card_le_card hsub
    _ = Fset.card * 4 := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ ≤ 63 * 4 := Nat.mul_le_mul_right 4 (checked_folded_card_le_63 root)
    _ = 252 := by decide

private theorem slice_xM_finalTable :
    Sequential.pieces xM frozenClaimsBytes 34 2560 = encoded 2560 (wordAt withdrawalFinalTableNat) := by
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp fixture_wireAcceptance.1.1
  have hb := Sequential.boundBody tM (script txRecorded) xM frozenClaimsBytes fixtureStops
    (publicBytes fixturePay fixtureEnv) z hz 34 [] 2560 (by decide) rfl (by decide)
  exact hb.symm.trans fixture_bodies_queries

private theorem final_ne_of_bound (b : Script 1263) {cl : Bytes} {stops : Stops}
    (hb : parseProof tM b xM cl stops (publicBytes fixturePay fixtureEnv) ≠ none) :
    ∀ z : M, ((lastBasis G).poly (Payload.decode (Sequential.bodies tM b .queries 0) : Tail → G)).eval (toG z) ≠ 0 := by
  obtain ⟨z0, hz0⟩ := Option.ne_none_iff_exists'.mp hb
  have hbody : Sequential.bodies tM b .queries 0 =
      Sequential.pieces xM cl 34 2560 :=
    Sequential.boundBody tM b xM cl stops (publicBytes fixturePay fixtureEnv) z0 hz0
      34 [] 2560 (by decide) rfl (by decide)
  have hpi : Sequential.pieces xM cl 34 2560 = Sequential.pieces xM frozenClaimsBytes 34 2560 := rfl
  rw [hbody, hpi, slice_xM_finalTable]
  exact final_poly_ne_zero

/-- No valid witness can be extracted from `frozenTrace` (`1,263` queries, `≤ 63` leaves)
for any `cl : Bytes`, because `final_poly_ne_zero` forces `support.card ≤ 252 < 256`. -/
theorem frozenTrace_no_extract :
    ¬ ∃ cl, ExtractsAt fixturePay fixtureEnv 1263 frozenTrace proofBytes37 cl realOrd := by
  rintro ⟨cl, l, log, success, leaves, stops, hacc, wit, hext, _, _⟩
  set a := Online.attempt v2EquivFDec v2Geometry v2PackingDec tM log success leaves
  set c := scaledClaim v2Geometry v2ScaledLayout tM a
  set T := scaledFill v2ScaledLayout c.messages (allLeaves v2Geometry v2ScaledLayout.pathsLayout tM c)
  have hfinal_ne : ∀ z : M, ((lastBasis G).poly T.final).eval (toG z) ≠ 0 :=
    final_ne_of_bound (script log) hacc.1
  have hcard_le : (support v2Geometry mEx T a.w).card ≤ 252 :=
    support_card_le_252_of_final_ne T a.w (script log .fold₁ 0).root hfinal_ne (fun _ _ => rfl)
  unfold extract at hext; dsimp only at hext
  split_ifs at hext with hok
  have h256 : (saved v2Geometry mEx T a.w v2Scan).card = 256 := hok.1
  have hle : (saved v2Geometry mEx T a.w v2Scan).card ≤ (support v2Geometry mEx T a.w).card :=
    Finset.card_le_card (takeGood_subset _ _)
  omega

private theorem fixture_verify_true_dispatch (alloc : VerifierAllocations) (s : SolanaDigest) :
    verify_unobserved_with_slices (dispatch (recordedHandler frozenTrace))
      fixturePub (some fixtureSlices) fixtureProof s = Result.ok (.Ok ()) := by
  rw [verify_iff_model_recorded alloc fixture_commonCaller fixture_cleanTrace, fixtureProof_bytes]
  exact fixture_modelAccepted_true

/-- `WithdrawalFailure` holds on the genuine accepting `1,263`-query `frozenTrace`. -/
theorem withdrawalFailure_on_frozenTrace (alloc : VerifierAllocations) (s : SolanaDigest) :
    WithdrawalFailure fixturePay 1263 frozenTrace :=
  ⟨fixture_payment_validate, fixturePub, some fixtureSlices, s, fixtureEnv,
    fixture_publicMatch_slices, fixture_statementMatch,
    fixture_verify_true_dispatch alloc s, frozenTrace_no_extract⟩

/-- `WithdrawalFailure` is non-trivially inhabited (discharging the referee's vacuity concern). -/
theorem withdrawalFailure_inhabited (alloc : VerifierAllocations) (s : SolanaDigest) :
    ∃ z, WithdrawalFailure fixturePay 1263 z :=
  ⟨frozenTrace, withdrawalFailure_on_frozenTrace alloc s⟩

/-- No witness can be extracted under `ModelExtracts` on `frozenTrace` for `proofBytes37`. -/
theorem frozenTrace_no_modelExtracts :
    ¬ ModelExtracts fixturePay fixtureEnv 1263 frozenTrace proofBytes37 := by
  rintro ⟨l, log, success, leaves, cl, stops, hwa, wit, hext, _, _⟩
  set a := Online.attempt bF v2Geometry pack₀ tM log success leaves
  set c := Sequential.claim v2Geometry v2Layout tM a
  set T := fillScaled v2Layout c.messages (allLeaves v2Geometry v2Layout tM c)
  have hfinal_ne : ∀ z : M, ((lastBasis G).poly T.final).eval (toG z) ≠ 0 :=
    final_ne_of_bound (script log) hwa.1.1
  have hcard_le : (support v2Geometry mEx T a.w).card ≤ 252 :=
    support_card_le_252_of_final_ne T a.w (script log .fold₁ 0).root hfinal_ne (fun _ _ => rfl)
  unfold extract at hext; dsimp only at hext
  split_ifs at hext with hok
  have h256 : (saved v2Geometry mEx T a.w v2Scan).card = 256 := hok.1
  have hle : (saved v2Geometry mEx T a.w v2Scan).card ≤ (support v2Geometry mEx T a.w).card :=
    Finset.card_le_card (takeGood_subset _ _)
  omega

/-- `Rev.wireMiss` also holds on `frozenTrace` (`V2-PIN-5` wire-trace extraction miss). -/
theorem wireMiss_on_frozenTrace :
    Rev.wireMiss fixturePay fixtureEnv 1263 frozenTrace := by
  refine ⟨fixture_payment_validate, txChain, txRecorded, fixture_success, fixtureLeaves,
    proofBytes37, frozenClaimsBytes, fixtureStops, fixture_wireAcceptance, ?_⟩
  dsimp only
  intro h
  exact frozenTrace_no_modelExtracts
    ⟨txChain, txRecorded, fixture_success, fixtureLeaves, frozenClaimsBytes, fixtureStops,
      fixture_wireAcceptance, h⟩

/-- `VerifierWireFailure` is non-trivially inhabited on `frozenTrace` (`pureDispatch`, zero
`solana_hash` axioms). -/
theorem verifierWireFailure_on_frozenTrace (alloc : VerifierAllocations) (s : SolanaDigest) :
    VerifierWireFailure fixturePay fixtureEnv 1263 frozenTrace :=
  ⟨fixture_payment_validate, fixturePub, some fixtureSlices, fixtureProof, s,
    fixture_commonCaller, fixture_verify_true alloc s,
    by rw [fixtureProof_bytes]; exact frozenTrace_no_modelExtracts⟩

theorem verifierWireFailure_inhabited (alloc : VerifierAllocations) (s : SolanaDigest) :
    ∃ z, VerifierWireFailure fixturePay fixtureEnv 1263 z :=
  ⟨frozenTrace, verifierWireFailure_on_frozenTrace alloc s⟩

#print axioms fixture_wireAcceptance
#print axioms fixture_modelAccepted_true
#print axioms fixture_verify_true
#print axioms fixture_true_iff_true
#print axioms fixture_reject_empty_trace
#print axioms fixture_reject_mutated_c1_root
#print axioms frozenTrace_no_extract
#print axioms withdrawalFailure_on_frozenTrace
#print axioms withdrawalFailure_inhabited
#print axioms wireMiss_on_frozenTrace
#print axioms verifierWireFailure_inhabited

end
end V2.Refine.Iff.Accepting
