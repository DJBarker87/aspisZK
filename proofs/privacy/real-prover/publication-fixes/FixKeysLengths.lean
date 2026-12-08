import ComposeWidths35P
import R2LCompilePublicShape
import AspisV8R19.UniformStateFirstHit

/-!
# FixKeysLengths — `upload.rs` `create_with_seed` Grammar, Uniformity, and Length Separation

Models the exact seed alphabet and `Pubkey::create_with_seed` SHA-256 input grammar of
`crates/aspis-wallet/src/upload.rs:10-77`:
- 64-symbol URL-safe ASCII alphabet `ALPHABET = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"`;
- `seed_symbol (draw : u8) = ALPHABET[draw & 63]` maps `Fin 256` uniformly 4-to-1 onto `Fin 64`;
- `Seed32 := Fin 32 → Fin 64` has exact cardinality `64^32 = 2^192`;
- `cwsAddr base seed program := bytes base ++ seedBytes seed ++ bytes program` has length `96`
  and is injective in `(base, seed, program)`.

Proves length separation between `96`-byte `create_with_seed` inputs and:
- every fixed-width honest query in `Kind35` (transcript, Merkle leaf/parent, prelude, expanders,
  leaf salts, and packing rows 33–39),
- every `Kind35` query with `k ≠ .statement` for any `P` with `P % 4 = 0`,
- every `Kind35` query (including `.statement`) for every compiled payment `pub : r0.Public`
  (`P ∈ {1596, 1600}`), and
- `DuplexFrames.squeeze` (33), `advance` (33), and `grind` (41).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

noncomputable section
namespace PTOP.R2L.FixKeys

open Classical
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PTOP.ComposeWidths35P PTOP.ComposeSeparation34P
open PVSim.Causal PVSim.Prelude AspisRR.Fixed
open ProverAspis aspis_statement.pool_v1.pair_forest_semantic_terminal

private abbrev DByte := AspisV8R19.DuplexFrames.Byte

/-! ## 1. The 64-byte URL-safe seed alphabet from `upload.rs:10` -/

/-- Exact 64-byte URL-safe alphabet from `crates/aspis-wallet/src/upload.rs:10`:
`"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"`. -/
def alphabet64 (i : Fin 64) : DByte :=
  if h1 : i.val < 26 then ⟨65 + i.val, by omega⟩
  else if h2 : i.val < 52 then ⟨97 + (i.val - 26), by omega⟩
  else if h3 : i.val < 62 then ⟨48 + (i.val - 52), by omega⟩
  else if i.val = 62 then ⟨45, by decide⟩
  else ⟨95, by decide⟩

theorem alphabet64_injective : Function.Injective alphabet64 := by
  decide

/-- `seed_symbol` from `upload.rs:13`: `draw & 63` = `draw % 64`. -/
def seedSymbol (draw : DByte) : Fin 64 :=
  ⟨draw.val % 64, Nat.mod_lt _ (by decide)⟩

/-- Exact 4-to-1 preimage count: every symbol in `Fin 64` has exactly 4 preimages in `Fin 256`,
so `seedSymbol` pushes the uniform distribution on `Fin 256` to the exact uniform distribution on
`Fin 64`. -/
theorem seedSymbol_card_preimage (s : Fin 64) :
    (Finset.univ.filter (fun b : DByte => seedSymbol b = s)).card = 4 := by
  revert s
  decide

/-- Exact uniform pushforward probability `4 / 256 = 1 / 64` for every symbol `s : Fin 64`. -/
theorem seedSymbol_uniform_prob (s : Fin 64) :
    ((Finset.univ.filter (fun b : DByte => seedSymbol b = s)).card : ℚ) /
      (Fintype.card DByte : ℚ) = 1 / 64 := by
  rw [seedSymbol_card_preimage]
  norm_num

/-! ## 2. 32-symbol seeds (`Seed32`) and `create_with_seed` 96-byte oracle input -/

/-- 32 symbols drawn from the 64-symbol alphabet (`upload.rs:58`). -/
abbrev Seed32 := Fin 32 → Fin 64

theorem seed32_card : Fintype.card Seed32 = 2 ^ 192 := by
  simp only [Seed32, Fintype.card_fun, Fintype.card_fin]
  norm_num

theorem seed32_card_rat : (Fintype.card Seed32 : ℚ) = (2 : ℚ) ^ 192 := by
  rw [seed32_card]
  norm_num

theorem state_card_rat : (Fintype.card State : ℚ) = (2 : ℚ) ^ 256 := by
  rw [AspisV8R19.UniformStateFirstHit.state_card]
  norm_num

/-- ASCII byte encoding of a 32-symbol seed (`upload.rs:59`). -/
def seedBytes (s : Seed32) : Bytes :=
  List.ofFn (fun j : Fin 32 => alphabet64 (s j))

theorem seedBytes_length (s : Seed32) : (seedBytes s).length = 32 := by
  simp [seedBytes]

theorem seedBytes_injective : Function.Injective seedBytes := by
  intro s₁ s₂ h
  funext j
  have hj := congrArg (fun l : Bytes => l[j.val]?) h
  simp only [seedBytes, List.getElem?_ofFn, j.isLt, ↓reduceDIte] at hj
  exact alphabet64_injective (Option.some.inj hj)

/-- Exact SHA-256 input of `Pubkey::create_with_seed(&base, seed, &program)` (`upload.rs:62`):
`base (32 bytes) || seed (32 ASCII bytes) || program (32 bytes)`, total length `96` bytes. -/
def cwsAddr (base : State) (seed : Seed32) (program : State) : Bytes :=
  bytes base ++ seedBytes seed ++ bytes program

theorem cwsAddr_length (base : State) (seed : Seed32) (program : State) :
    (cwsAddr base seed program).length = 96 := by
  simp [cwsAddr, bytes_length, seedBytes_length]

theorem bytes_injective : Function.Injective bytes := by
  intro s₁ s₂ h
  funext j
  have hj := congrArg (fun l : Bytes => l[j.val]?) h
  simp only [bytes, List.getElem?_ofFn, j.isLt, ↓reduceDIte] at hj
  exact Option.some.inj hj

theorem cwsAddr_injective {b₁ b₂ : State} {s₁ s₂ : Seed32} {p₁ p₂ : State}
    (h : cwsAddr b₁ s₁ p₁ = cwsAddr b₂ s₂ p₂) :
    b₁ = b₂ ∧ s₁ = s₂ ∧ p₁ = p₂ := by
  have h1 : bytes b₁ ++ seedBytes s₁ = bytes b₂ ++ seedBytes s₂ ∧ bytes p₁ = bytes p₂ := by
    have hlen : (bytes b₁ ++ seedBytes s₁).length = (bytes b₂ ++ seedBytes s₂).length := by
      simp [bytes_length, seedBytes_length]
    exact List.append_inj h hlen
  have h2 : bytes b₁ = bytes b₂ ∧ seedBytes s₁ = seedBytes s₂ := by
    have hlen : (bytes b₁).length = (bytes b₂).length := by simp [bytes_length]
    exact List.append_inj h1.1 hlen
  exact ⟨bytes_injective h2.1, seedBytes_injective h2.2, bytes_injective h1.2⟩

/-- Oracle inputs of the `create_with_seed` form (`base || seed || program`, 96 bytes with middle
32 bytes in `alphabet64`). -/
def IsCwsInput (a : Bytes) : Prop :=
  ∃ base seed program, a = cwsAddr base seed program

theorem isCwsInput_of_cwsAddr (base : State) (seed : Seed32) (program : State) :
    IsCwsInput (cwsAddr base seed program) :=
  ⟨base, seed, program, rfl⟩

theorem isCwsInput_length {a : Bytes} (h : IsCwsInput a) : a.length = 96 := by
  rcases h with ⟨b, s, p, rfl⟩
  exact cwsAddr_length b s p

/-! ## 3. Length Separation Against Every Honest Query Form -/

/-- `96` does not appear among any of the 27 fixed honest query lengths in `Kind35`
(including Merkle leaves `514`/`162`, Merkle parents `66`, duplex squeeze/advance `33`,
transcript rows `38..3751`, prelude/expander/salt `79..280`, and packing rows 33–39 `102`). -/
theorem cwsAddr_length_ne_fixed :
    96 ∉ ([182, 184, 280, 110, 79, 83, 138, 514, 162, 66, 62, 39, 71, 935, 3751, 967,
      966, 70, 262, 294, 2086, 38, 33, 102] : List Nat) := by
  decide

/-- For ANY public input width `P` satisfying the native width guard `P % 4 = 0`, `96` differs
from `length35 P k` for EVERY non-statement `Kind35` (including `precommit = 112 + P ≥ 112` and
`semanticStart = 75 + P ≡ 3 (mod 4)`). -/
theorem cwsAddr_length_ne_nonstatement (P : Nat) (hP : P % 4 = 0) (k : Kind35)
    (hk : k ≠ .statement) :
    length35 P k ≠ 96 := by
  cases k <;> simp [length35] at hk ⊢ <;> omega

/-- Every non-statement honest query matching `Shape35 P k a` (with `P % 4 = 0`) is disjoint from
every `create_with_seed` input. -/
theorem cwsAddr_ne_kind35 (P : Nat) (hP : P % 4 = 0) (k : Kind35) (hk : k ≠ .statement)
    (a : Bytes) (hshape : Shape35 P k a) :
    ¬ IsCwsInput a := by
  intro hcws
  have h1 : a.length = length35 P k := hshape.1
  have h2 : a.length = 96 := isCwsInput_length hcws
  exact cwsAddr_length_ne_nonstatement P hP k hk (h1.symm.trans h2)

/-- Every compiled payment `pub : r0.Public` has `pubBytes.length ∈ {1596, 1600}` (Transfer = 1596,
Withdrawal = 1600), which is `≠ 96` and `≡ 0 (mod 4)`. -/
theorem compiled_public_length_ne_96 (pub : r0.Public) :
    (PTOP.R2L.Compile.sourcePublic pub).pubBytes.length ≠ 96 ∧
    (PTOP.R2L.Compile.sourcePublic pub).pubBytes.length % 4 = 0 := by
  change (PTOP.R2L.Compile.publicModelBytes pub).length ≠ 96 ∧
    (PTOP.R2L.Compile.publicModelBytes pub).length % 4 = 0
  simp only [PTOP.R2L.Compile.publicModelBytes, List.length_map,
    PTOP.R2L.Compile.public_list_length]
  cases pub <;> norm_num

/-- Exhaustive separation for every compiled payment: ALL 30 `Kind35` honest query forms
(including `.statement`!) have length `≠ 96`, so NO honest prover, verifier, Merkle, transcript,
prelude, expander, salt, or packing query collides with any `create_with_seed` input. -/
theorem cwsAddr_ne_kind35_compiled (pub : r0.Public) (k : Kind35) (a : Bytes)
    (hshape : Shape35 (PTOP.R2L.Compile.sourcePublic pub).pubBytes.length k a) :
    ¬ IsCwsInput a := by
  have ⟨hne96, hmod4⟩ := compiled_public_length_ne_96 pub
  by_cases hk : k = .statement
  · subst hk
    intro hcws
    exact hne96 (hshape.1.symm.trans (isCwsInput_length hcws))
  · exact cwsAddr_ne_kind35 _ hmod4 k hk a hshape

/-- Direct separation from `DuplexFrames` (`squeeze` 33, `advance` 33, `grind` 41) and Merkle
`nodeAddress` (66). -/
theorem cwsAddr_ne_duplex_and_merkle (s l r : State) (nonce : Bytes) (hn : nonce.length = 8) :
    ¬ IsCwsInput (AspisV8R19.DuplexFrames.squeeze (bytes s)) ∧
    ¬ IsCwsInput (AspisV8R19.DuplexFrames.advance (bytes s)) ∧
    ¬ IsCwsInput (AspisV8R19.DuplexFrames.grind (bytes s) nonce) ∧
    ¬ IsCwsInput (nodeAddress l r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; have hl := isCwsInput_length h; simp [squeeze, bytes_length] at hl
  · intro h; have hl := isCwsInput_length h; simp [advance, bytes_length] at hl
  · intro h; have hl := isCwsInput_length h; simp [grind, bytes_length, hn] at hl
  · intro h; have hl := isCwsInput_length h; rw [parent_length34] at hl; omega

#print axioms alphabet64_injective
#print axioms seedSymbol_card_preimage
#print axioms seedSymbol_uniform_prob
#print axioms seed32_card
#print axioms cwsAddr_length
#print axioms cwsAddr_injective
#print axioms cwsAddr_length_ne_fixed
#print axioms cwsAddr_ne_kind35
#print axioms cwsAddr_ne_kind35_compiled
#print axioms cwsAddr_ne_duplex_and_merkle

end PTOP.R2L.FixKeys
end
