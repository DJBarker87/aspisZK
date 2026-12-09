import AspisRefusalTransportLaw
import AspisRefusalTraceG35

/-! # Full Real-Prover Random-Oracle Transport (`attemptCode21` + G35 + 8-Attempt `honestCall21`)

Completes piece B (THE TRANSPORT) for the real prover specification `ComposeInterface21P.attemptCode21`
and its 8-attempt retry loop `ComposeInterface21P.honestCall21`:

1. **Byte-Domain & Precommit Disjointness (`NoBadTable`, `NoUnreservedPrecommit`, `lazyMean_hasBadAnswer_le`)**:
   Every non-precommit address in `attemptCode21` either differs deterministically in domain byte/length
   from `ExtraFrame.precommit` or begins with `bytes a` for an oracle answer `a` drawn during the attempt
   (probability `≤ 1 / 2^240` per read, hence `≤ 3552902 / 2^240` per attempt).
2. **C1 Right-Subtree / Left-Spine Commutation (`subtreeCode`, `rightSiblingsCode`, `leftSpineCode`)**:
   Commutes non-spine C1/C2 salts and all right C1 subtrees ahead of the 21-step C1 left-spine chain
   (`c1Salt 0 → leaf 0 → 18 node hashes → semanticStartAddress → s0`), preserving `eval H` identically
   for every oracle `H : Bytes → State`.
3. **General Event Transport (`attemptDrawsIn21_transport_le`)**:
   For fixed payment `s`, attempt `k`, `store`, and ANY target predicate `B : AttemptChallenge → Prop`,
   over a uniformly random oracle:
   `Pr[attempt draws x ∈ B] ≤ transportC_pin3 * failFrac B + deltaColl_attempt M`.
4. **Full One-Attempt Real Refusal Probability (`attemptCode21_refusal_prob_le`)**:
   Directly on `ComposeInterface21P.attemptCode21 s k store` with ALL three sampler exhaustion terms
   (`.maskExhausted ≤ 21345 / 2^496`, `.dExhausted ≤ 4096 / 2^496`, `.queryExhausted ≤ 1 / 2^454`),
   the Circle Coupling Lemma (`transportC_pin3 * (2 * P^2 / P^4)`), and `transportC_pin3 ≤ 127 / 125`.
5. **G35 Three-Open-Guard Application (`attemptCode21_refusal_prob_of_three_open_guards`)**:
   Applies `AspisG35.Trace.real_perAttempt_refusal_bound_of_three_open_guards` keeping `pGuard3`,
   `pG4d`, and `pG4eTail` named:
   `Pr[attempt refuses] ≤ 85 / 1000 + (127 / 125) * (pGuard3 + pG4d + pG4eTail)`.
6. **8-Attempt Shared-Oracle Product Bound (`honestCall21_exhausted_prob_le`,
   `honestCall21_exhausted_prob_of_three_open_guards`)**:
   Proves adaptive independence across all 8 attempts of `ComposeInterface21P.honestCall21 s []`
   over the single shared random oracle via `NoUnreservedPrecommit` + `NoBadTable`:
   `Pr[honestCall21 s [] = .exhausted] ≤ pAttempt(7 * 3552902) ^ 8 + (8 * 3552902) / 2^240`
   `≤ (85 / 1000 + (127 / 125) * (pGuard3 + pG4d + pG4eTail)) ^ 8 + (8 * 3552902) / 2^240`.
-/

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1600000

noncomputable section
open scoped BigOperators
open Finset

namespace AspisCPT.Final

local infix:25 " ≃ₑ " => _root_.Equiv

open FieldInstance54
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.OracleResampling AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleProgramOps AspisV8R19.OracleFiniteSupport
open AspisV8PairedCommitment
open AspisRR.Repaired (frameAddress)
open PVSim PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.Causal PVSim.Round23 PVSim.Round23.Provenance
open ManySpend.Quick
open AspisG34.Pin3
open AspisG34.Generic (failFrac)
open PTOP.GuardModel (matricesFixed)
open AspisG35.Trace
open AspisCPT.Generic AspisCPT.Circle AspisCPT.Samplers AspisCPT.Law

attribute [local instance] Classical.propDecidable
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

/-! ## 1. Domain Tag Byte Facts, `BadPrecommitPrefix`, `NoBadTable`, and `NoUnreservedPrecommit` -/

/-- Exact 30-byte ASCII domain prefix of `ExtraFrame.precommit`. -/
def precommitPrefix : Bytes :=
  [85, 78, 80, 82, 79, 86, 69, 68, 58, 82, 49, 58, 80, 51, 58,
   80, 82, 73, 86, 65, 84, 69, 45, 65, 84, 84, 69, 77, 80, 84]

theorem precommitPrefix_len : precommitPrefix.length = 30 := by decide

theorem ascii_precommit_eq :
    ascii "UNPROVED:R1:P3:PRIVATE-ATTEMPT" = precommitPrefix := by
  simp [ascii, precommitPrefix, String.toUTF8, ← String.utf8Encode_toList, List.utf8Encode,
    String.utf8EncodeChar, ByteArray.toList, ByteArray.toList.loop, List.toByteArray,
    List.toByteArray.loop]
  all_goals decide

theorem ascii_opening_eq :
    ascii "UNPROVED:R1:PRIVATE-SALTED:P3" =
      [85, 78, 80, 82, 79, 86, 69, 68, 58, 82, 49, 58, 80, 82, 73,
       86, 65, 84, 69, 45, 83, 65, 76, 84, 69, 68, 58, 80, 51] := by
  simp [ascii, String.toUTF8, ← String.utf8Encode_toList, List.utf8Encode,
    String.utf8EncodeChar, ByteArray.toList, ByteArray.toList.loop, List.toByteArray,
    List.toByteArray.loop]
  all_goals decide

private theorem ascii_maskSeed_eq :
    ascii "aspis:state-only:private-mask-seed:v1" =
      [97, 115, 112, 105, 115, 58, 115, 116, 97, 116, 101, 45, 111, 110, 108, 121, 58,
       112, 114, 105, 118, 97, 116, 101, 45, 109, 97, 115, 107, 45, 115, 101, 101, 100, 58, 118, 49] := by
  simp [ascii, String.toUTF8, ← String.utf8Encode_toList, List.utf8Encode,
    String.utf8EncodeChar, ByteArray.toList, ByteArray.toList.loop, List.toByteArray,
    List.toByteArray.loop]
  all_goals decide

private theorem ascii_sourceSeed_eq :
    ascii "aspis:state-only:pool-v1:source-seed:v1" =
      [97, 115, 112, 105, 115, 58, 115, 116, 97, 116, 101, 45, 111, 110, 108, 121, 58,
       112, 111, 111, 108, 45, 118, 49, 58, 115, 111, 117, 114, 99, 101, 45, 115, 101, 101, 100, 58, 118, 49] := by
  simp [ascii, String.toUTF8, ← String.utf8Encode_toList, List.utf8Encode,
    String.utf8EncodeChar, ByteArray.toList, ByteArray.toList.loop, List.toByteArray,
    List.toByteArray.loop]
  all_goals decide

private theorem ascii_attemptBinding_eq :
    ascii "aspis:state-only:pool-v1:private-attempt-binding:v1" =
      [97, 115, 112, 105, 115, 58, 115, 116, 97, 116, 101, 45, 111, 110, 108, 121, 58,
       112, 111, 111, 108, 45, 118, 49, 58, 112, 114, 105, 118, 97, 116, 101, 45,
       97, 116, 116, 101, 109, 112, 116, 45, 98, 105, 110, 100, 105, 110, 103, 58, 118, 49] := by
  simp [ascii, String.toUTF8, ← String.utf8Encode_toList, List.utf8Encode,
    String.utf8EncodeChar, ByteArray.toList, ByteArray.toList.loop, List.toByteArray,
    List.toByteArray.loop]
  all_goals decide

private theorem ascii_dSeed_eq :
    ascii "aspis:state-only:pool-v1:zero-factor-d-seed:v1" =
      [97, 115, 112, 105, 115, 58, 115, 116, 97, 116, 101, 45, 111, 110, 108, 121, 58,
       112, 111, 111, 108, 45, 118, 49, 58, 122, 101, 114, 111, 45, 102, 97, 99, 116, 111, 114, 45, 100, 45,
       115, 101, 101, 100, 58, 118, 49] := by
  simp [ascii, String.toUTF8, ← String.utf8Encode_toList, List.utf8Encode,
    String.utf8EncodeChar, ByteArray.toList, ByteArray.toList.loop, List.toByteArray,
    List.toByteArray.loop]
  all_goals decide

private theorem ascii_expand_true_eq :
    ascii "aspis:state-only:profile21:source-expand:v1" =
      [97, 115, 112, 105, 115, 58, 115, 116, 97, 116, 101, 45, 111, 110, 108, 121, 58,
       112, 114, 111, 102, 105, 108, 101, 50, 49, 58, 115, 111, 117, 114, 99, 101, 45,
       101, 120, 112, 97, 110, 100, 58, 118, 49] := by
  simp [ascii, String.toUTF8, ← String.utf8Encode_toList, List.utf8Encode,
    String.utf8EncodeChar, ByteArray.toList, ByteArray.toList.loop, List.toByteArray,
    List.toByteArray.loop]
  all_goals decide

private theorem ascii_expand_false_eq :
    ascii "aspis:state-only:private-mask-expand:v1" =
      [97, 115, 112, 105, 115, 58, 115, 116, 97, 116, 101, 45, 111, 110, 108, 121, 58,
       112, 114, 105, 118, 97, 116, 101, 45, 109, 97, 115, 107, 45, 101, 120, 112, 97, 110, 100, 58, 118, 49] := by
  simp [ascii, String.toUTF8, ← String.utf8Encode_toList, List.utf8Encode,
    String.utf8EncodeChar, ByteArray.toList, ByteArray.toList.loop, List.toByteArray,
    List.toByteArray.loop]
  all_goals decide

private theorem ascii_salt_eq :
    ascii "aspis:state-only:private-leaf-salt:v1" =
      [97, 115, 112, 105, 115, 58, 115, 116, 97, 116, 101, 45, 111, 110, 108, 121, 58,
       112, 114, 105, 118, 97, 116, 101, 45, 108, 101, 97, 102, 45, 115, 97, 108, 116, 58, 118, 49] := by
  simp [ascii, String.toUTF8, ← String.utf8Encode_toList, List.utf8Encode,
    String.utf8EncodeChar, ByteArray.toList, ByteArray.toList.loop, List.toByteArray,
    List.toByteArray.loop]
  all_goals decide

/-- Exact lengths of prelude `ExtraFrame` addresses for pairwise distinctness. -/
theorem maskSeed_addr_len (b d n r : State) :
    (ExtraFrame.maskSeed b d n r).address.length = 182 := by
  simp [ExtraFrame.address, ascii_maskSeed_eq, AspisRR.Fixed.contextBytes, bytes_length]

theorem sourceSeed_addr_len (b d n r : State) :
    (ExtraFrame.sourceSeed b d n r).address.length = 184 := by
  simp [ExtraFrame.address, ascii_sourceSeed_eq, AspisRR.Fixed.contextBytes, bytes_length]

theorem attemptBinding_addr_len_ge (b d n : State) :
    164 ≤ (ExtraFrame.attemptBinding b d n).address.length := by
  simp only [ExtraFrame.address, ascii_attemptBinding_eq, AspisRR.Fixed.contextBytes,
    List.length_append, bytes_length, List.length_cons, List.length_nil]
  omega

theorem dSeed_addr_len (a s : State) :
    (ExtraFrame.dSeed a s).address.length = 110 := by
  simp [ExtraFrame.address, ascii_dSeed_eq, bytes_length]

theorem expand_false_addr_len (s : State) (c : Nat) :
    (ExtraFrame.expand false s c).address.length = 79 := by
  simp [ExtraFrame.address, ascii_expand_false_eq, bytes_length, le]

theorem expand_true_addr_len (s : State) (c : Nat) :
    (ExtraFrame.expand true s c).address.length = 83 := by
  simp [ExtraFrame.address, ascii_expand_true_eq, bytes_length, le]

theorem salt_addr_len (a n : State) (tag : Fin 256) (i : Nat) (s : State) :
    (ExtraFrame.salt a n tag i s).address.length = 138 := by
  simp [ExtraFrame.address, ascii_salt_eq, bytes_length, le]

theorem precommit_addr_take30 (p : Bytes) (v : Fin 256) (d n : State) :
    (ExtraFrame.precommit p v d n).address.take 30 = precommitPrefix := by
  simp only [ExtraFrame.address, ascii_precommit_eq, List.append_assoc]
  rw [List.take_append_of_le_length (le_of_eq precommitPrefix_len.symm),
      List.take_of_length_le (le_of_eq precommitPrefix_len)]

theorem precommit_addr_byte0 (p : Bytes) (v : Fin 256) (d n : State) :
    (ExtraFrame.precommit p v d n).address[0]? = some 85 := by
  simp [ExtraFrame.address, ascii_precommit_eq, precommitPrefix]

theorem precommit_addr_byte13 (p : Bytes) (v : Fin 256) (d n : State) :
    (ExtraFrame.precommit p v d n).address[13]? = some 51 := by
  simp [ExtraFrame.address, ascii_precommit_eq, precommitPrefix]

theorem precommit_addr_len (p : Bytes) (v : Fin 256) (d n : State) :
    (ExtraFrame.precommit p v d n).address.length = p.length + 112 := by
  simp only [ExtraFrame.address, ascii_precommit_eq, precommitPrefix, AspisRR.Fixed.contextBytes,
    List.length_append, bytes_length, List.length_cons, List.length_nil]
  omega

theorem statement_ne_precommit (p : Bytes) (v : Fin 256) (d n : State) :
    (ExtraFrame.statement p).address ≠ (ExtraFrame.precommit p v d n).address := by
  intro h
  have hl := congrArg List.length h
  rw [precommit_addr_len] at hl
  change p.length = p.length + 112 at hl
  omega

theorem precommit_ne_of_byte0_ne_85 {addr : Bytes} (h0 : addr[0]? ≠ some 85)
    (p : Bytes) (v : Fin 256) (d n : State) :
    addr ≠ (ExtraFrame.precommit p v d n).address := by
  intro heq; exact h0 (heq ▸ precommit_addr_byte0 p v d n)

theorem precommit_ne_of_byte13_ne_51 {addr : Bytes} (h13 : addr[13]? ≠ some 51)
    (p : Bytes) (v : Fin 256) (d n : State) :
    addr ≠ (ExtraFrame.precommit p v d n).address := by
  intro heq; exact h13 (heq ▸ precommit_addr_byte13 p v d n)

theorem precommit_ne_of_take30_ne {addr : Bytes} (h30 : addr.take 30 ≠ precommitPrefix)
    (p : Bytes) (v : Fin 256) (d n : State) :
    addr ≠ (ExtraFrame.precommit p v d n).address := by
  intro heq; exact h30 (heq ▸ precommit_addr_take30 p v d n)

/-- Event that a 256-bit oracle answer begins with the 30-byte `precommitPrefix` (`prob = 1/2^240`). -/
def BadPrecommitPrefix (a : State) : Prop :=
  (bytes a).take 30 = precommitPrefix

private theorem filter_card_le_irrel_f {α : Type*} (s : Finset α) (p : α → Prop)
    {d₁ d₂ : DecidablePred p} {K : ℕ}
    (h : (@Finset.filter α p d₁ s).card ≤ K) :
    (@Finset.filter α p d₂ s).card ≤ K := by
  have heq : @Finset.filter α p d₂ s = @Finset.filter α p d₁ s :=
    @Finset.filter_congr_decidable α s p d₂ d₁
  rwa [heq]

theorem badPrecommitPrefix_prob_le :
    uMean (fun a : State => ind (BadPrecommitPrefix a)) ≤ 1 / (2 : ℚ) ^ 240 := by
  rw [uMean_ind_eq_card_div, state_card]
  have hpow : ((2 ^ 256 : ℕ) : ℚ) = (2 : ℚ) ^ 256 := by norm_num
  rw [hpow]
  let tail2 : State → Fin 256 × Fin 256 := fun a => (a ⟨30, by decide⟩, a ⟨31, by decide⟩)
  have hinj : Set.InjOn tail2 ↑(Finset.univ.filter BadPrecommitPrefix) := by
    intro a ha b hb hEq
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    have hta : (bytes a).take 30 = precommitPrefix := ha.2
    have htb : (bytes b).take 30 = precommitPrefix := hb.2
    have htake_eq : (bytes a).take 30 = (bytes b).take 30 := hta.trans htb.symm
    funext i
    by_cases hi : i.val < 30
    · have hget := congrArg (fun l : Bytes => l[i.val]?) htake_eq
      rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi] at hget
      simp only [bytes, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hget
      exact hget
    · have hi' : i.val = 30 ∨ i.val = 31 := by omega
      rcases hi' with h30 | h31
      · have : i = ⟨30, by decide⟩ := Fin.ext h30
        rw [this]; exact congrArg Prod.fst hEq
      · have : i = ⟨31, by decide⟩ := Fin.ext h31
        rw [this]; exact congrArg Prod.snd hEq
  have hcard : (Finset.univ.filter BadPrecommitPrefix).card ≤ 2 ^ 16 := by
    calc (Finset.univ.filter BadPrecommitPrefix).card
        = ((Finset.univ.filter BadPrecommitPrefix).image tail2).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin 256 × Fin 256)).card :=
            Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ 16 := by simp [Fintype.card_prod]
  have hcard' : ((Finset.univ.filter BadPrecommitPrefix).card : ℚ) ≤ (2 : ℚ) ^ 16 := by
    exact_mod_cast filter_card_le_irrel_f Finset.univ _ hcard
  calc ((Finset.univ.filter BadPrecommitPrefix).card : ℚ) / (2 : ℚ) ^ 256
      ≤ (2 : ℚ) ^ 16 / (2 : ℚ) ^ 256 := div_le_div_of_nonneg_right hcard' (by positivity)
    _ = 1 / (2 : ℚ) ^ 240 := by norm_num

def HasBadAnswer (rs : List (Bytes × State)) : Prop :=
  ∃ av ∈ rs, BadPrecommitPrefix av.2

private theorem hasBadAnswer_append_left {rs₁ rs₂ : List (Bytes × State)}
    (h : ¬ HasBadAnswer (rs₁ ++ rs₂)) : ¬ HasBadAnswer rs₁ :=
  fun ⟨av, hav, hb⟩ => h ⟨av, List.mem_append_left rs₂ hav, hb⟩

private theorem hasBadAnswer_append_right {rs₁ rs₂ : List (Bytes × State)}
    (h : ¬ HasBadAnswer (rs₁ ++ rs₂)) : ¬ HasBadAnswer rs₂ :=
  fun ⟨av, hav, hb⟩ => h ⟨av, List.mem_append_right rs₁ hav, hb⟩

private theorem hasBadAnswer_cons_tail {hd : Bytes × State} {tl : List (Bytes × State)}
    (h : ¬ HasBadAnswer (hd :: tl)) : ¬ HasBadAnswer tl :=
  fun ⟨av, hav, hb⟩ => h ⟨av, List.mem_cons_of_mem hd hav, hb⟩

private theorem tableBounded_putReads_exact {t : Table Bytes State} {S : Finset Bytes}
    (ht : TableBounded t S) (rs : List (Bytes × State)) :
    TableBounded (putReads t rs) (S ∪ (rs.map Prod.fst).toFinset) ∧
      (S ∪ (rs.map Prod.fst).toFinset).card ≤ S.card + rs.length := by
  induction rs generalizing t S with
  | nil => exact ⟨by simpa [putReads] using ht, by simp⟩
  | cons hd tl ih =>
    rcases hd with ⟨i, a⟩
    unfold putReads
    cases hti : t i with
    | some _ =>
      obtain ⟨hbt, hcard⟩ := ih ht
      have hsub : S ∪ (tl.map Prod.fst).toFinset ⊆ S ∪ (((i, a) :: tl).map Prod.fst).toFinset := by
        intro x hx
        rw [Finset.mem_union] at hx ⊢
        rcases hx with h1 | h2
        · exact Or.inl h1
        · right; rw [List.mem_toFinset] at h2 ⊢; exact List.mem_cons_of_mem i h2
      refine ⟨fun q hq => hsub (hbt q hq), ?_⟩
      have hcard_le : (S ∪ (((i, a) :: tl).map Prod.fst).toFinset).card ≤
          S.card + (((i, a) :: tl).map Prod.fst).toFinset.card := Finset.card_union_le _ _
      have h2 : (((i, a) :: tl).map Prod.fst).toFinset.card ≤ (((i, a) :: tl).map Prod.fst).length :=
        List.toFinset_card_le _
      simp only [List.length_map, List.length_cons] at h2 ⊢
      omega
    | none =>
      obtain ⟨hbt, hcard⟩ := ih (tableBounded_put ht i a)
      have heq : insert i S ∪ (tl.map Prod.fst).toFinset = S ∪ (((i, a) :: tl).map Prod.fst).toFinset := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, List.map_cons, List.toFinset_cons]
        tauto
      rw [heq] at hbt
      refine ⟨hbt, ?_⟩
      have hcard_le : (S ∪ (((i, a) :: tl).map Prod.fst).toFinset).card ≤
          S.card + (((i, a) :: tl).map Prod.fst).toFinset.card := Finset.card_union_le _ _
      have h2 : (((i, a) :: tl).map Prod.fst).toFinset.card ≤ (((i, a) :: tl).map Prod.fst).length :=
        List.toFinset_card_le _
      simp only [List.length_map, List.length_cons] at h2 ⊢
      omega

def NoBadTable (t : Table Bytes State) : Prop :=
  ∀ q a, t q = some a → ¬ BadPrecommitPrefix a

theorem noBadTable_empty : NoBadTable (fun _ => none) := by
  intro _ _ h; cases h

theorem noBadTable_put {t : Table Bytes State} (ht : NoBadTable t)
    (q : Bytes) {a : State} (ha : ¬ BadPrecommitPrefix a) :
    NoBadTable (put t q a) := by
  intro q' a' hq'
  by_cases heq : q' = q
  · subst heq; simp only [put, ↓reduceIte, Option.some.injEq] at hq'; subst hq'; exact ha
  · simp only [put, heq, ↓reduceIte] at hq'; exact ht q' a' hq'

theorem noBadTable_putReads {t : Table Bytes State} (ht : NoBadTable t) :
    ∀ {rs : List (Bytes × State)}, ¬ HasBadAnswer rs → NoBadTable (putReads t rs)
  | [], _ => ht
  | (q, a) :: rest, hnb => by
    have ha : ¬ BadPrecommitPrefix a := fun h => hnb ⟨(q, a), List.mem_cons_self .., h⟩
    have hrest : ¬ HasBadAnswer rest := fun ⟨av, hav, hb⟩ => hnb ⟨av, List.mem_cons_of_mem _ hav, hb⟩
    unfold putReads
    cases t q with
    | some _ => exact noBadTable_putReads ht hrest
    | none => exact noBadTable_putReads (noBadTable_put ht q ha) hrest

/-- Universal bad-answer union bound: any program performing at most `Q` oracle reads under
all completions of a `NoBadTable` `t` returns a `BadPrecommitPrefix` answer with prob `≤ Q / 2^240`. -/
theorem lazyMean_hasBadAnswer_le {O : Type} (p : Program Bytes State O) :
    ∀ (Q : ℕ) (t : Table Bytes State),
      NoBadTable t →
      (∀ H : Hash, (eval (complete t H) p).1.length ≤ Q) →
      lazyMean p t (fun v => ind (HasBadAnswer v.1)) ≤ (Q : ℚ) / (2 : ℚ) ^ 240 := by
  induction p with
  | done o =>
    intro Q t _ _
    have h0 : ¬ HasBadAnswer ([] : List (Bytes × State)) := by rintro ⟨_, h, _⟩; exact List.not_mem_nil h
    simp only [lazyMean, ind, h0, ite_false]
    exact div_nonneg (Nat.cast_nonneg Q) (pow_nonneg (by norm_num) 240)
  | ask q k ih =>
    intro Q t ht hlen
    have hQpos : 1 ≤ Q := by
      have h0 := hlen (fun _ => PVSim.Causal.zero)
      simp only [eval, List.length_cons] at h0
      omega
    cases htq : t q with
    | some a =>
      have hna : ¬ BadPrecommitPrefix a := ht q a htq
      have hlen' : ∀ H : Hash, (eval (complete t H) (k a)).1.length ≤ Q - 1 := by
        intro H
        have hH := hlen H
        have hcomp : complete t H q = a := by simp [complete, htq]
        simp only [eval, hcomp, List.length_cons] at hH
        omega
      have hiff : ∀ r : View Bytes State O, HasBadAnswer ((q, a) :: r.1) ↔ HasBadAnswer r.1 := by
        intro r
        constructor
        · rintro ⟨av, hav, hb⟩
          rcases List.mem_cons.mp hav with rfl | hmem
          · exact absurd hb hna
          · exact ⟨av, hmem, hb⟩
        · rintro ⟨av, hav, hb⟩
          exact ⟨av, List.mem_cons_of_mem _ hav, hb⟩
      have heq : lazyMean (.ask q k) t (fun v => ind (HasBadAnswer v.1)) =
          lazyMean (k a) t (fun v => ind (HasBadAnswer v.1)) := by
        simp only [lazyMean, htq]
        exact lazyMean_congr (k a) t (fun r => by simp only [ind, hiff r])
      rw [heq]
      refine (ih a (Q - 1) t ht hlen').trans ?_
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.sub_le Q 1
    | none =>
      rw [lazyMean_ask_none _ _ _ _ htq]
      have hpt : ∀ a : State,
          lazyMean (k a) (put t q a) (fun r => ind (HasBadAnswer ((q, a) :: r.1))) ≤
            ((Q - 1 : ℕ) : ℚ) / (2 : ℚ) ^ 240 + ind (BadPrecommitPrefix a) := by
        intro a
        by_cases hbad : BadPrecommitPrefix a
        · simp only [hbad, ind, ite_true]
          have hle1 : lazyMean (k a) (put t q a) (fun r => if HasBadAnswer ((q, a) :: r.1) then (1 : ℚ) else 0) ≤ 1 :=
            (lazyMean_mono _ _ (fun _ => ind_le_one _)).trans (le_of_eq (lazyMean_const _ _ 1))
          have hnn : (0 : ℚ) ≤ ((Q - 1 : ℕ) : ℚ) / (2 : ℚ) ^ 240 :=
            div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) 240)
          linarith
        · simp only [hbad, ind, ite_false, add_zero]
          have hiff : ∀ r : View Bytes State O, HasBadAnswer ((q, a) :: r.1) ↔ HasBadAnswer r.1 := by
            intro r
            constructor
            · rintro ⟨av, hav, hb⟩
              rcases List.mem_cons.mp hav with rfl | hmem
              · exact absurd hb hbad
              · exact ⟨av, hmem, hb⟩
            · rintro ⟨av, hav, hb⟩
              exact ⟨av, List.mem_cons_of_mem _ hav, hb⟩
          have hlen' : ∀ H : Hash, (eval (complete (put t q a) H) (k a)).1.length ≤ Q - 1 := by
            intro H
            let H' : Hash := fun x => if x = q then a else H x
            have hagree : complete (put t q a) H = complete t H' := by
              funext x
              by_cases hxq : x = q
              · subst hxq; simp [complete, put, htq, H']
              · simp [complete, put, hxq, H']
            have hH := hlen H'
            have hcomp : complete t H' q = a := by simp [complete, htq, H']
            simp only [eval, hcomp, List.length_cons] at hH
            rw [hagree]
            omega
          have hcongr : lazyMean (k a) (put t q a) (fun r => if HasBadAnswer ((q, a) :: r.1) then (1 : ℚ) else 0) =
              lazyMean (k a) (put t q a) (fun r => ind (HasBadAnswer r.1)) :=
            lazyMean_congr (k a) (put t q a) (fun r => by simp only [ind, hiff r])
          rw [hcongr]
          exact ih a (Q - 1) (put t q a) (noBadTable_put ht q hbad) hlen'
      refine (uMean_mono hpt).trans ?_
      rw [uMean_add, uMean_const]
      have hsum : ((Q - 1 : ℕ) : ℚ) / (2 : ℚ) ^ 240 + 1 / (2 : ℚ) ^ 240 = (Q : ℚ) / (2 : ℚ) ^ 240 := by
        rw [← add_div]
        have hQ1 : ((Q - 1 : ℕ) : ℚ) + 1 = (Q : ℚ) := by
          have : (Q - 1) + 1 = Q := Nat.sub_add_cancel hQpos
          exact_mod_cast this
        rw [hQ1]
      linarith [badPrecommitPrefix_prob_le]

/-- Table invariant across the 8 attempts of `honestCall21`:
every `ExtraFrame.precommit pubBytes variant d n` address already in `S` has its nonce `n`
recorded in `store`. -/
def NoUnreservedPrecommit (pubBytes : Bytes) (variant : Fin 256) (store : Store)
    (S : Finset Bytes) : Prop :=
  ∀ addr ∈ S, ∀ d n : State,
    addr = (ExtraFrame.precommit pubBytes variant d n).address → ∃ old ∈ store, old.2 = n

theorem noUnreservedPrecommit_empty (pubBytes : Bytes) (variant : Fin 256) :
    NoUnreservedPrecommit pubBytes variant [] ∅ := by
  intro _ h; exact absurd h (Finset.notMem_empty _)

/-- Refusal predicate on `AttemptResult21`. -/
def isRefused21 (r : AttemptResult21) : Bool :=
  match r.outcome with
  | .refused _ => true
  | _ => false

theorem isRefused21_iff (r : AttemptResult21) :
    isRefused21 r = true ↔ ∃ why, r.outcome = .refused why := by
  unfold isRefused21
  cases r.outcome with
  | refused why => simp
  | terminal _ => simp
  | published _ => simp

/-! ### Deterministic `NoUnreservedPrecommit` preservation across `attemptCode21` -/

private theorem state_prefix_ne_precommit {st : State} {rest : Bytes}
    (hnb : ¬ BadPrecommitPrefix st) (p : Bytes) (v : Fin 256) (d n : State) :
    bytes st ++ rest ≠ (ExtraFrame.precommit p v d n).address := by
  apply precommit_ne_of_take30_ne _ p v d n
  rw [List.take_append_of_le_length (by rw [bytes_length]; omega)]
  exact hnb

private theorem materialFrame_byte0_97 {f : ExtraFrame}
    (h : (∃ b d n r, f = .maskSeed b d n r) ∨
         (∃ b d n r, f = .sourceSeed b d n r) ∨
         (∃ b d n, f = .attemptBinding b d n) ∨
         (∃ a s, f = .dSeed a s) ∨
         (∃ src s c, f = .expand src s c) ∨
         (∃ a n tag i s, f = .salt a n tag i s)) :
    f.address[0]? = some 97 := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ |
    ⟨src, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
  · simp [ExtraFrame.address, ascii_maskSeed_eq]
  · simp [ExtraFrame.address, ascii_sourceSeed_eq]
  · simp [ExtraFrame.address, ascii_attemptBinding_eq]
  · simp [ExtraFrame.address, ascii_dSeed_eq]
  · cases src <;> simp [ExtraFrame.address, ascii_expand_true_eq, ascii_expand_false_eq]
  · simp [ExtraFrame.address, ascii_salt_eq]

private theorem extraFrame_ne_precommit_of_material {f : ExtraFrame}
    (h : (∃ b d n r, f = .maskSeed b d n r) ∨
         (∃ b d n r, f = .sourceSeed b d n r) ∨
         (∃ b d n, f = .attemptBinding b d n) ∨
         (∃ a s, f = .dSeed a s) ∨
         (∃ src s c, f = .expand src s c) ∨
         (∃ a n tag i s, f = .salt a n tag i s))
    (p : Bytes) (v : Fin 256) (d n : State) :
    f.address ≠ (ExtraFrame.precommit p v d n).address := by
  apply precommit_ne_of_byte0_ne_85 _ p v d n
  rw [materialFrame_byte0_97 h]
  decide

private theorem leaf_byte0_16 (tag : Fin 256) (p : Bytes) (s : State) :
    (AspisRR.Fixed.saltedLeafAddress tag p s)[0]? = some 16 := rfl

private theorem node_byte0_18 (l r : State) :
    (AspisRR.Fixed.nodeAddress l r)[0]? = some 18 := rfl

private theorem semanticStart_byte13_82 (x : AspisRR.Public) (root : State) :
    (AspisRR.Fixed.semanticStartAddress x root)[13]? = some 82 := by
  simp [AspisRR.Fixed.semanticStartAddress, AspisR1.RawTranscriptFrameBytes.publicInit,
    AspisR1.RawTranscriptFrameBytes.semanticDomain]

private theorem openingStart_byte13_82 (v : Fin 256) (s : State) :
    (OpeningFrame5.start v s).address[13]? = some 82 := by
  simp [OpeningFrame5.address, ascii_opening_eq]

private theorem sample_trace_material (H : Hash) (src : Bool) (seed : State) :
    ∀ (k : Nat) (cur : Cursor) (f : ExtraFrame),
      f ∈ (PVSim.Prelude.sample H src seed k cur).trace →
      ∃ src' s' c', f = .expand src' s' c'
  | 0, _, _, h => by simp [PVSim.Prelude.sample] at h
  | k + 1, cur, f, h => by
    unfold PVSim.Prelude.sample at h
    dsimp only at h
    have hnext : ∀ f' ∈ (PVSim.Prelude.next H src seed cur).2.2, ∃ src' s' c', f' = .expand src' s' c' := by
      intro f' hf'
      unfold PVSim.Prelude.next at hf'
      split at hf'
      · simp at hf'; subst hf'; exact ⟨src, seed, cur.counter, rfl⟩
      · simp at hf'
    split at h
    · exact hnext f h
    · rcases List.mem_append.mp h with h1 | h2
      · exact hnext f h1
      · exact sample_trace_material H src seed k _ f h2

private theorem stream_trace_material (H : Hash) (src : Bool) (seed : State) :
    ∀ (n : Nat) (cur : Cursor) (f : ExtraFrame),
      f ∈ (PVSim.Prelude.stream H src seed n cur).trace →
      ∃ src' s' c', f = .expand src' s' c'
  | 0, _, _, h => by simp [PVSim.Prelude.stream] at h
  | n + 1, cur, f, h => by
    unfold PVSim.Prelude.stream at h
    dsimp only at h
    cases hval : (PVSim.Prelude.sample H src seed 16 cur).value with
    | none =>
      rw [hval] at h
      exact sample_trace_material H src seed 16 cur f h
    | some v =>
      rw [hval] at h
      rcases List.mem_append.mp h with h1 | h2
      · exact sample_trace_material H src seed 16 cur f h1
      · exact stream_trace_material H src seed n _ f h2

private theorem saltsCode_reads_byte0_97 (c : Context) (seed : State) (tag : Fin 256) :
    ∀ (is : List ℕ) (H : Hash) (av : Bytes × State),
      av ∈ (eval H (saltsCode c seed tag is)).1 → av.1[0]? = some 97
  | [], _, _, h => by simp [saltsCode, eval] at h
  | i :: rest, H, av, h => by
    simp only [saltsCode, eval_bind, askAll_eval, eval, List.mem_append, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | hrest
    · exact materialFrame_byte0_97 (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩)))
    · exact materialFrame_byte0_97 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, _, _, rfl⟩)))))
    · exact saltsCode_reads_byte0_97 c seed tag rest H av hrest

private theorem record_saltsCode_reads_byte0_97 (c : Context) (seed : State) (tag : Fin 256)
    (is : List ℕ) (H : Hash) (av : Bytes × State)
    (hav : av ∈ (eval H (record (saltsCode c seed tag is))).1) : av.1[0]? = some 97 := by
  rw [record_eval] at hav
  exact saltsCode_reads_byte0_97 c seed tag is H av hav

private theorem treeCode_reads_ne_precommit (x : AspisRR.Public) (d : PModel.Input) (H : Hash)
    (v : Fin 256) (dig n : State) (av : Bytes × State)
    (hav : av ∈ (eval H (treeCode x d 18)).1) :
    av.1 ≠ (ExtraFrame.precommit x.pubBytes v dig n).address := by
  rw [treeCode_eval] at hav
  unfold sreads at hav
  rw [List.mem_flatMap] at hav
  obtain ⟨e, he, hav'⟩ := hav
  rw [PModel.events_exact] at he
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he' | rfl | rfl
  · unfold PModel.closed at he'
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at he'
    rcases he' with ⟨i, _, rfl⟩ | ⟨l, _, i, _, rfl⟩
    · simp only [PModel.leafEvent, PModel.leaf, SEvent.erase, PVSim.Round23.eventReads,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hav'
      rw [hav']; exact precommit_ne_of_byte0_ne_85 (by change (AspisRR.Fixed.saltedLeafAddress _ _ _)[0]? ≠ some 85; rw [leaf_byte0_16]; decide) _ _ _ _
    · simp only [PModel.nodeEvent, SEvent.erase, PVSim.Round23.eventReads,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hav'
      rw [hav']; exact precommit_ne_of_byte0_ne_85 (by change (AspisRR.Fixed.nodeAddress _ _)[0]? ≠ some 85; rw [node_byte0_18]; decide) _ _ _ _
  · simp [SEvent.erase, PVSim.Round23.eventReads] at hav'
  · simp only [SEvent.erase, PVSim.Round23.eventReads, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hav'
    rw [hav']; exact precommit_ne_of_byte13_ne_51 (by change (AspisRR.Fixed.semanticStartAddress _ _)[13]? ≠ some 51; rw [semanticStart_byte13_82]; decide) _ _ _ _

private theorem c2Code3_reads_ne_precommit (x : AspisRR.Public) (d : PModel.Input) (H : Hash)
    (v : Fin 256) (dig n : State) (av : Bytes × State)
    (hav : av ∈ (eval H (c2Code3 x d 18)).1) :
    av.1 ≠ (ExtraFrame.precommit x.pubBytes v dig n).address := by
  rw [c2Code3_eval] at hav
  unfold sreads at hav
  rw [List.mem_flatMap] at hav
  obtain ⟨e, he, hav'⟩ := hav
  rw [PVSim.Semantic.tree_exact] at he
  unfold PVSim.Semantic.treeClosed at he
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨e', he', rfl⟩ | rfl
  · unfold PModel.closed at he'
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at he'
    rcases he' with ⟨i, _, rfl⟩ | ⟨l, _, i, _, rfl⟩
    · simp only [PVSim.Semantic.c2Event, PVSim.Semantic.c2Leaf, PModel.leafEvent, PModel.leaf,
        SEvent.erase, PVSim.Round23.eventReads, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hav'
      rw [hav']; exact precommit_ne_of_byte0_ne_85 (by change (AspisRR.Fixed.saltedLeafAddress _ _ _)[0]? ≠ some 85; rw [leaf_byte0_16]; decide) _ _ _ _
    · simp only [PVSim.Semantic.c2Event, PModel.nodeEvent, SEvent.erase, PVSim.Round23.eventReads,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hav'
      rw [hav']; exact precommit_ne_of_byte0_ne_85 (by change (AspisRR.Fixed.nodeAddress _ _)[0]? ≠ some 85; rw [node_byte0_18]; decide) _ _ _ _
  · simp [SEvent.erase, PVSim.Round23.eventReads] at hav'

private theorem foldedTreeCode6_reads_ne_precommit (x : AspisRR.Public) (d : PModel.Input) (H : Hash)
    (v : Fin 256) (dig n : State) (av : Bytes × State)
    (hav : av ∈ (eval H (foldedTreeCode6 x d 18)).1) :
    av.1 ≠ (ExtraFrame.precommit x.pubBytes v dig n).address := by
  rw [foldedTreeCode6_eval] at hav
  unfold sreads at hav
  rw [List.mem_flatMap] at hav
  obtain ⟨e, he, hav'⟩ := hav
  unfold foldedEvents6 at he
  simp only [List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  unfold bodyEvents3 PModel.closed at he'
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at he'
  rcases he' with (⟨i, _, rfl⟩ | ⟨l, _, i, _, rfl⟩) | rfl
  · simp only [foldedEvent6, foldedLeaf6, PModel.leafEvent, PModel.leaf, SEvent.erase,
      PVSim.Round23.eventReads, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hav'
    rw [hav']; exact precommit_ne_of_byte0_ne_85 (by change (AspisRR.Fixed.saltedLeafAddress _ _ _)[0]? ≠ some 85; rw [leaf_byte0_16]; decide) _ _ _ _
  · simp only [foldedEvent6, PModel.nodeEvent, SEvent.erase, PVSim.Round23.eventReads,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hav'
    rw [hav']; exact precommit_ne_of_byte0_ne_85 (by change (AspisRR.Fixed.nodeAddress _ _)[0]? ≠ some 85; rw [node_byte0_18]; decide) _ _ _ _
  · simp [foldedEvent6, SEvent.erase, PVSim.Round23.eventReads] at hav'

private theorem stepCode3_state_mem (x : AspisRR.Public) (H : Hash) (s : State) (row : Nat)
    (tag : Fin 256) (p : Bytes) :
    ∃ q, (q, (eval H (stepCode3 x s row tag p)).2.state) ∈ (eval H (stepCode3 x s row tag p)).1 :=
  ⟨frameAddress x (.advance (H (frameAddress x (.semantic s row tag p)))), by simp [stepCode3, eval]⟩

private theorem rowCode4_advanced_mem (x : AspisRR.Public) (H : Hash) (s : State) (r : Nat)
    (t : Fin 256) (p : Bytes) :
    ∃ q, (q, (eval H (rowCode4 x s r t p)).2.advanced) ∈ (eval H (rowCode4 x s r t p)).1 :=
  ⟨frameAddress x (.advance (H (frameAddress x (.semantic s r t p)))), by simp [rowCode4, eval]⟩

private theorem blockCode5_advanced_mem (H : Hash) (s : State) (r : Nat) (p : Bytes) :
    ∃ q, (q, (eval H (blockCode5 s r p)).2.advanced) ∈ (eval H (blockCode5 s r p)).1 :=
  ⟨(OpeningFrame5.advance (H (OpeningFrame5.absorb s r p).address)).address, by simp [blockCode5, eval]⟩

private theorem stepCode3_reads_ne_precommit (x : AspisRR.Public) (H : Hash) (s : State) (row : Nat)
    (tag : Fin 256) (p : Bytes) (v : Fin 256) (dig n : State)
    (hs : ¬ BadPrecommitPrefix s) (hnb : ¬ HasBadAnswer (eval H (stepCode3 x s row tag p)).1)
    (av : Bytes × State) (hav : av ∈ (eval H (stepCode3 x s row tag p)).1) :
    av.1 ≠ (ExtraFrame.precommit x.pubBytes v dig n).address := by
  simp only [stepCode3, eval, List.mem_cons, List.not_mem_nil, or_false] at hav
  have ha : ¬ BadPrecommitPrefix (H (frameAddress x (.semantic s row tag p))) :=
    fun h => hnb ⟨(frameAddress x (.semantic s row tag p), H (frameAddress x (.semantic s row tag p))),
      by simp [stepCode3, eval], h⟩
  rcases hav with rfl | rfl | rfl
  · exact state_prefix_ne_precommit hs _ _ _ _
  · exact state_prefix_ne_precommit ha _ _ _ _
  · exact state_prefix_ne_precommit ha _ _ _ _

private theorem rowsCode3_reads_ne_precommit (x : AspisRR.Public) (H : Hash)
    (payload : Nat → Fin 256 × Bytes) (v : Fin 256) (dig n : State) :
    ∀ (cnt row : Nat) (s : State),
      ¬ BadPrecommitPrefix s →
      ¬ HasBadAnswer (eval H (rowsCode3 x payload row cnt s)).1 →
      ∀ av ∈ (eval H (rowsCode3 x payload row cnt s)).1,
        av.1 ≠ (ExtraFrame.precommit x.pubBytes v dig n).address
  | 0, _, _, _, _, _, hav => by simp [rowsCode3, eval] at hav
  | cnt + 1, row, s, hs, hnb, av, hav => by
    simp only [rowsCode3, eval_bind, eval, List.append_nil, List.mem_append] at hav
    have hnb1 : ¬ HasBadAnswer (eval H (stepCode3 x s row (payload row).1 (payload row).2)).1 :=
      fun ⟨q, hq, hb⟩ => hnb ⟨q, by simp [rowsCode3, eval_bind, eval, hq], hb⟩
    have hnb2 : ¬ HasBadAnswer (eval H (rowsCode3 x payload (row + 1) cnt
        (eval H (stepCode3 x s row (payload row).1 (payload row).2)).2.state)).1 :=
      fun ⟨q, hq, hb⟩ => hnb ⟨q, by simp [rowsCode3, eval_bind, eval, hq], hb⟩
    have hs' : ¬ BadPrecommitPrefix (eval H (stepCode3 x s row (payload row).1 (payload row).2)).2.state := by
      intro hb
      obtain ⟨q', hq'⟩ := stepCode3_state_mem x H s row (payload row).1 (payload row).2
      exact hnb1 ⟨(q', _), hq', hb⟩
    rcases hav with h1 | h2
    · exact stepCode3_reads_ne_precommit x H s row _ _ v dig n hs hnb1 av h1
    · exact rowsCode3_reads_ne_precommit x H payload v dig n cnt (row + 1) _ hs' hnb2 av h2

private theorem rowCode4_reads_ne_precommit (x : AspisRR.Public) (H : Hash) (s : State) (r : Nat)
    (t : Fin 256) (p : Bytes) (v : Fin 256) (dig n : State)
    (hs : ¬ BadPrecommitPrefix s) (hnb : ¬ HasBadAnswer (eval H (rowCode4 x s r t p)).1)
    (av : Bytes × State) (hav : av ∈ (eval H (rowCode4 x s r t p)).1) :
    av.1 ≠ (ExtraFrame.precommit x.pubBytes v dig n).address := by
  simp only [rowCode4, eval, List.mem_cons, List.not_mem_nil, or_false] at hav
  have ha : ¬ BadPrecommitPrefix (H (frameAddress x (.semantic s r t p))) :=
    fun h => hnb ⟨(frameAddress x (.semantic s r t p), H (frameAddress x (.semantic s r t p))),
      by simp [rowCode4, eval], h⟩
  rcases hav with rfl | rfl | rfl
  · exact state_prefix_ne_precommit hs _ _ _ _
  · exact state_prefix_ne_precommit ha _ _ _ _
  · exact state_prefix_ne_precommit ha _ _ _ _

private theorem sumcheckCode_reads_ne_precommit {C : Type} (a : Arith4 C) (cols : C)
    (sem : PVSim.Semantic.Success) (x : AspisRR.Public) (H : Hash) (v : Fin 256) (dig n : State) :
    ∀ (cnt r : Nat) (c : Cursor4),
      ¬ BadPrecommitPrefix c.state →
      ¬ HasBadAnswer (eval H (sumcheckCode a cols sem x cnt r c)).1 →
      ∀ av ∈ (eval H (sumcheckCode a cols sem x cnt r c)).1,
        av.1 ≠ (ExtraFrame.precommit x.pubBytes v dig n).address
  | 0, _, _, _, _, _, hav => by simp [sumcheckCode, eval] at hav
  | cnt + 1, r, c, hs, hnb, av, hav => by
    unfold sumcheckCode at hav hnb
    dsimp only at hav hnb
    split_ifs at hav hnb with hbnd
    · simp only [eval_bind] at hav hnb
      let pR : Bytes := (a.encodeRound (roundPolynomial4 a cols c r)).1
      have hnb1 : ¬ HasBadAnswer (eval H (rowCode4 x c.state (15 + r) 2 pR)).1 :=
        fun ⟨q, hq, hb⟩ => hnb ⟨q, List.mem_append_left _ hq, hb⟩
      rcases List.mem_append.mp hav with h1 | h2
      · exact rowCode4_reads_ne_precommit x H c.state (15 + r) 2 pR v dig n hs hnb1 av h1
      · split_ifs at h2 hnb with hem
        · simp only [eval_bind, eval, List.append_nil] at h2 hnb
          have hnb2 : ¬ HasBadAnswer (eval H (sumcheckCode a cols sem x cnt (r + 1) _)).1 :=
            fun ⟨q, hq, hb⟩ => hnb ⟨q, List.mem_append_right _ hq, hb⟩
          have hs' : ¬ BadPrecommitPrefix (acceptedRound4 a c (roundPolynomial4 a cols c r)
              (eval H (rowCode4 x c.state (15 + r) 2 pR)).2).state := by
            intro hb
            obtain ⟨q', hq'⟩ := rowCode4_advanced_mem x H c.state (15 + r) 2 pR
            exact hnb1 ⟨(q', _), hq', hb⟩
          exact sumcheckCode_reads_ne_precommit a cols sem x H v dig n cnt (r + 1) _ hs' hnb2 av h2
        · simp [eval] at h2
    · simp [eval] at hav

private theorem blockCode5_reads_ne_precommit (H : Hash) (s : State) (r : Nat) (p : Bytes)
    (pub : Bytes) (v : Fin 256) (dig n : State)
    (hs : ¬ BadPrecommitPrefix s) (hnb : ¬ HasBadAnswer (eval H (blockCode5 s r p)).1)
    (av : Bytes × State) (hav : av ∈ (eval H (blockCode5 s r p)).1) :
    av.1 ≠ (ExtraFrame.precommit pub v dig n).address := by
  simp only [blockCode5, eval, List.mem_cons, List.not_mem_nil, or_false] at hav
  have ha : ¬ BadPrecommitPrefix (H (OpeningFrame5.absorb s r p).address) :=
    fun h => hnb ⟨((OpeningFrame5.absorb s r p).address, H (OpeningFrame5.absorb s r p).address),
      by simp [blockCode5, eval], h⟩
  rcases hav with rfl | rfl | rfl
  · simp only [OpeningFrame5.address, List.append_assoc]
    exact state_prefix_ne_precommit hs _ _ _ _
  · exact state_prefix_ne_precommit ha _ _ _ _
  · exact state_prefix_ne_precommit ha _ _ _ _

private theorem pairsCode5_reads_ne_precommit (H : Hash) (pub : Bytes) (v : Fin 256) (dig n : State) :
    ∀ (cnt : Nat) (s : State),
      ¬ BadPrecommitPrefix s →
      ¬ HasBadAnswer (eval H (pairsCode5 cnt s)).1 →
      ∀ av ∈ (eval H (pairsCode5 cnt s)).1,
        av.1 ≠ (ExtraFrame.precommit pub v dig n).address
  | 0, _, _, _, _, hav => by simp [pairsCode5, eval] at hav
  | cnt + 1, s, hs, hnb, av, hav => by
    simp only [pairsCode5, eval, eval_bind, List.append_nil, List.mem_cons] at hav hnb
    have hnb2 : ¬ HasBadAnswer (eval H (pairsCode5 cnt (H (OpeningFrame5.advance s).address))).1 :=
      fun ⟨q, hq, hb⟩ => hnb ⟨q, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq), hb⟩
    have hs' : ¬ BadPrecommitPrefix (H (OpeningFrame5.advance s).address) :=
      fun hb => hnb ⟨((OpeningFrame5.advance s).address, H (OpeningFrame5.advance s).address),
        List.mem_cons_of_mem _ (List.mem_cons_self ..), hb⟩
    rcases hav with rfl | rfl | hrest
    · exact state_prefix_ne_precommit hs _ _ _ _
    · exact state_prefix_ne_precommit hs _ _ _ _
    · exact pairsCode5_reads_ne_precommit H pub v dig n cnt _ hs' hnb2 av hrest

private theorem afterTree6_reads_ne_precommit {D : Type} (a : Arith5 D) (m : Material5)
    (q1 : Vector5 256) (w1 : Vector5 256) (x : AspisRR.Public) (b0 : Block5) (o : OpeningResult6)
    (t : State × List SEvent)
    (H : Hash) (v : Fin 256) (dig n : State)
    (hb0_adv : ¬ BadPrecommitPrefix b0.advanced)
    (hnb : ¬ HasBadAnswer (eval H (afterTree6 a m q1 w1 x b0 o t)).1)
    (av : Bytes × State)
    (hav : av ∈ (eval H (afterTree6 a m q1 w1 x b0 o t)).1) :
    av.1 ≠ (ExtraFrame.precommit x.pubBytes v dig n).address := by
  unfold afterTree6 at hav hnb
  dsimp only at hav hnb
  simp only [eval_bind, List.mem_append] at hav hnb
  let p30 := bytes t.1 ++ (a.encode (a.round q1 w1)).1
  let b1 := (eval H (blockCode5 b0.advanced 30 p30)).2
  let p31 := (a.encode (a.fold (n := 64) q1 (ordinarySample5 b1.squeezed) false)).1
  have hnb_b1 := hasBadAnswer_append_left hnb
  have hnb_rest := hasBadAnswer_append_right hnb
  have hnb_q31 := hasBadAnswer_append_left hnb_rest
  have hnb_rho := hasBadAnswer_append_right hnb_rest
  rcases hav with hb1 | hq
  · exact blockCode5_reads_ne_precommit H b0.advanced 30 p30 x.pubBytes v dig n hb0_adv hnb_b1 av hb1
  · have hb1_adv : ¬ BadPrecommitPrefix b1.advanced := by
      intro hb
      obtain ⟨q', hq'⟩ := blockCode5_advanced_mem H b0.advanced 30 p30
      exact hnb_b1 ⟨(q', _), hq', hb⟩
    rcases hq with hqr | hrho
    · simp only [queryCode5, eval, eval_bind, List.append_nil, List.mem_cons] at hqr
      have hqabs : ¬ BadPrecommitPrefix (H (OpeningFrame5.absorb b1.advanced 31 p31).address) :=
        fun hb => hnb_q31 ⟨((OpeningFrame5.absorb b1.advanced 31 p31).address, H (OpeningFrame5.absorb b1.advanced 31 p31).address),
          by simp [queryCode5, eval, eval_bind, b1, p30, p31], hb⟩
      rcases hqr with rfl | hpairs
      · simp only [OpeningFrame5.address, List.append_assoc]
        exact state_prefix_ne_precommit hb1_adv _ _ _ _
      · exact pairsCode5_reads_ne_precommit H x.pubBytes v dig n 8
          (H (OpeningFrame5.absorb b1.advanced 31 p31).address) hqabs
          (fun ⟨q, hq, hb⟩ => hnb_q31 ⟨q, by
            simp only [queryCode5, eval, eval_bind, List.append_nil, List.mem_cons]
            exact Or.inr hq, hb⟩) av hpairs
    · unfold finishQuery6 at hrho hnb_rho
      cases hqo : (eval H (queryCode5 b1.advanced p31)).2.outcome with
      | exhausted _ => rw [hqo] at hrho; simp [eval] at hrho
      | accepted pos st =>
        rw [hqo] at hrho hnb_rho
        simp only [eval_bind, eval, List.append_nil] at hrho hnb_rho
        have hst : ¬ BadPrecommitPrefix st := by
          intro hb
          have hmem_st : ∃ q', (q', st) ∈ (eval H (queryCode5 b1.advanced p31)).1 := by
            rw [queryCode5_eval] at hqo ⊢
            have hst_mem : st = H (OpeningFrame5.absorb b1.advanced 31 p31).address ∨
                ∃ pr ∈ (queryAnswers5 H b1.advanced p31).pairs, pr.advanced = st := by
              unfold QueryReceipt5.outcome at hqo
              have hscan : ∀ (ps : List Pair5) (acc : List Nat) (cur : State) (p' : List Nat) (s' : State),
                  scanPairs5 ps acc cur = .accepted p' s' →
                  s' = cur ∨ ∃ pr ∈ ps, pr.advanced = s' := by
                intro ps
                induction ps with
                | nil =>
                  intro acc cur p' s' hsc
                  simp only [scanPairs5] at hsc
                  split_ifs at hsc <;> cases hsc
                  exact Or.inl rfl
                | cons pr rest ih =>
                  intro acc cur p' s' hsc
                  simp only [scanPairs5] at hsc
                  split_ifs at hsc
                  · cases hsc; exact Or.inr ⟨pr, List.mem_cons_self .., rfl⟩
                  · rcases ih _ pr.advanced p' s' hsc with rfl | ⟨pr', hpr', rfl⟩
                    · exact Or.inr ⟨pr, List.mem_cons_self .., rfl⟩
                    · exact Or.inr ⟨pr', List.mem_cons_of_mem _ hpr', rfl⟩
              exact hscan _ [] _ pos st hqo
            rcases hst_mem with rfl | ⟨pr, hpr, rfl⟩
            · exact ⟨_, List.mem_cons_self ..⟩
            · refine ⟨(OpeningFrame5.advance pr.before).address, List.mem_cons_of_mem _ ?_⟩
              rw [List.mem_flatMap]
              exact ⟨pr, hpr, by simp [Pair5.reads]⟩
          obtain ⟨q', hq'⟩ := hmem_st
          exact hnb_q31 ⟨(q', st), hq', hb⟩
        exact blockCode5_reads_ne_precommit H st 32 [] x.pubBytes v dig n hst hnb_rho av hrho

private theorem afterAlpha06_reads_ne_precommit {D : Type} (a : Arith5 D) (m : Material5)
    (x : AspisRR.Public) (H : Hash) (attempt : Nat) (ctx : Context) (seed : State)
    (qVec w : Vector5 1024) (o : OpeningResult6) (b0 : Block5) (v : Fin 256) (dig n : State)
    (hb0_adv : ¬ BadPrecommitPrefix b0.advanced)
    (hnb : ¬ HasBadAnswer (eval H (afterAlpha06 a m x attempt ctx seed qVec w o b0)).1)
    (av : Bytes × State)
    (hav : av ∈ (eval H (afterAlpha06 a m x attempt ctx seed qVec w o b0)).1) :
    av.1 ≠ (ExtraFrame.precommit x.pubBytes v dig n).address := by
  unfold afterAlpha06 at hav hnb
  dsimp only at hav hnb
  let q1 := a.fold (n := 256) qVec (ordinarySample5 b0.squeezed) false
  let w1 := a.fold (n := 256) w (ordinarySample5 b0.squeezed) true
  cases hev : a.evaluate q1 with
  | none => rw [hev] at hav; simp [eval] at hav
  | some word =>
    rw [hev] at hav hnb
    simp only [eval_bind, List.mem_append] at hav hnb
    have hnb_rest := hasBadAnswer_append_right hnb
    rcases hav with hsalts | hrest2
    · have h97 := record_saltsCode_reads_byte0_97 ctx seed 0x72 _ H av hsalts
      exact precommit_ne_of_byte0_ne_85 (by rw [h97]; decide) _ _ _ _
    · have hnb_tree_after := hasBadAnswer_append_right hnb_rest
      rcases hrest2 with hfold | hrest3
      · exact foldedTreeCode6_reads_ne_precommit x _ H v dig n av hfold
      · exact afterTree6_reads_ne_precommit a m _ _ x b0 _ _ H v dig n hb0_adv hnb_tree_after av hrest3

private theorem openingCode_reads_ne_precommit {D : Type} (a : Arith5 D) (m : Material5)
    (x : AspisRR.Public) (H : Hash) (variant : Fin 256) (semSt : State) (attempt : Nat)
    (ctx : Context) (seed : State) (v : Fin 256) (dig n : State)
    (hnb : ¬ HasBadAnswer (eval H (openingCode a m x variant semSt attempt ctx seed)).1)
    (av : Bytes × State)
    (hav : av ∈ (eval H (openingCode a m x variant semSt attempt ctx seed)).1) :
    av.1 ≠ (ExtraFrame.precommit x.pubBytes v dig n).address := by
  unfold openingCode at hav hnb
  split_ifs at hav hnb with hv
  · simp [eval] at hav
  · dsimp only at hav hnb
    simp only [eval, eval_bind, List.mem_cons] at hav hnb
    have hs : ¬ BadPrecommitPrefix (H (OpeningFrame5.start variant semSt).address) :=
      fun hb => hnb ⟨((OpeningFrame5.start variant semSt).address, H (OpeningFrame5.start variant semSt).address),
        List.mem_cons_self .., hb⟩
    have hnb_rest := hasBadAnswer_cons_tail hnb
    rcases hav with rfl | hrest
    · exact precommit_ne_of_byte13_ne_51 (by rw [openingStart_byte13_82]; decide) _ _ _ _
    · let m5 := restrictMaterial5 m
      let cols := a.columns m5
      let s0 := H (OpeningFrame5.start variant semSt).address
      let p27 := (a.encode (a.y1 cols m5.z1)).1
      have hnb_g := hasBadAnswer_append_left hnb_rest
      have hnb_rest1 := hasBadAnswer_append_right hnb_rest
      rcases List.mem_append.mp hrest with hg | hrest
      · exact blockCode5_reads_ne_precommit H s0 27 p27 x.pubBytes v dig n hs hnb_g av hg
      · have hg_adv : ¬ BadPrecommitPrefix (eval H (blockCode5 s0 27 p27)).2.advanced := by
          intro hb
          obtain ⟨q', hq'⟩ := blockCode5_advanced_mem H s0 27 p27
          exact hnb_g ⟨(q', _), hq', hb⟩
        let g := (eval H (blockCode5 s0 27 p27)).2
        let qVec := a.batch cols (gammaSample5 g.squeezed)
        let p28 := (a.encode (fun _ : Fin 1 => a.inactive qVec m5)).1
        have hnb_k := hasBadAnswer_append_left hnb_rest1
        have hnb_rest2 := hasBadAnswer_append_right hnb_rest1
        rcases List.mem_append.mp hrest with hk | hrest
        · exact blockCode5_reads_ne_precommit H g.advanced 28 p28 x.pubBytes v dig n hg_adv hnb_k av hk
        · have hk_adv : ¬ BadPrecommitPrefix (eval H (blockCode5 g.advanced 28 p28)).2.advanced := by
            intro hb
            obtain ⟨q', hq'⟩ := blockCode5_advanced_mem H g.advanced 28 p28
            exact hnb_k ⟨(q', _), hq', hb⟩
          let k := (eval H (blockCode5 g.advanced 28 p28)).2
          cases hw : a.weights m5 (ordinarySample5 k.squeezed) with
          | none => rw [hw] at hrest; simp [eval] at hrest
          | some w =>
            rw [hw] at hrest hnb_rest2
            simp only [eval_bind, List.mem_append] at hrest hnb_rest2
            let p29 := (a.encode (a.round qVec w)).1
            have hnb_b0 := hasBadAnswer_append_left hnb_rest2
            have hnb_after := hasBadAnswer_append_right hnb_rest2
            rcases hrest with hb0 | hafter
            · exact blockCode5_reads_ne_precommit H k.advanced 29 p29 x.pubBytes v dig n hk_adv hnb_b0 av hb0
            · have hb0_adv : ¬ BadPrecommitPrefix (eval H (blockCode5 k.advanced 29 p29)).2.advanced := by
                intro hb
                obtain ⟨q', hq'⟩ := blockCode5_advanced_mem H k.advanced 29 p29
                exact hnb_b0 ⟨(q', _), hq', hb⟩
              exact afterAlpha06_reads_ne_precommit a m5 x H attempt ctx seed qVec w _ _ v dig n hb0_adv hnb_after av hafter

private theorem treeCode_lastState_noBad (x : AspisRR.Public) (d : PModel.Input) (h : Nat) (H : Hash)
    (hnb : ¬ HasBadAnswer (eval H (treeCode x d h)).1) :
    ¬ BadPrecommitPrefix (lastState3 (eval H (treeCode x d h)).2) := by
  intro hb
  have hmem : (frameAddress x (.start (PModel.foldRow x H d h 0)),
      lastState3 (eval H (treeCode x d h)).2) ∈ (eval H (treeCode x d h)).1 := by
    rw [treeCode_eval, lastState3_run]
    unfold sreads
    rw [List.mem_flatMap]
    refine ⟨SEvent.ordinary (.query (.start (PModel.foldRow x H d h 0))
      (H (frameAddress x (.start (PModel.foldRow x H d h 0))))
      false true (PModel.foldRow x H d h 0, [])), ?_, ?_⟩
    · rw [PModel.events_exact]; simp
    · simp [SEvent.erase, PVSim.Round23.eventReads]
  exact hnb ⟨(frameAddress x (.start (PModel.foldRow x H d h 0)),
      lastState3 (eval H (treeCode x d h)).2), hmem, hb⟩

private theorem rowsCode3_lastState_mem (x : AspisRR.Public) (H : Hash) (cnt : Nat) :
    ∀ (row : Nat) (st : State) (pl : Nat → Fin 256 × Bytes),
      ∃ q', (q', (eval H (rowsCode3 x pl row (cnt + 1) st)).2.state) ∈
        (eval H (rowsCode3 x pl row (cnt + 1) st)).1 := by
  induction cnt with
  | zero =>
    intro row st pl
    refine ⟨frameAddress x (.advance (H (frameAddress x (.semantic st row (pl row).1 (pl row).2)))), ?_⟩
    simp [rowsCode3, stepCode3, eval_bind, eval]
  | succ cnt ih =>
    intro row st pl
    obtain ⟨q', hq'⟩ := ih (row + 1) (eval H (stepCode3 x st row (pl row).1 (pl row).2)).2.state pl
    refine ⟨q', ?_⟩
    rw [rowsCode3]
    simp only [eval_bind, eval, List.append_nil, List.mem_append]
    exact Or.inr hq'

private theorem semanticCode_success_state_mem (x : AspisRR.Public) (H : Hash)
    (attempt : Nat) (coins : Coins) (store : Store) (ready : Ready)
    (c1St : State) (c1Ev : List EEvent)
    (helper : PVSim.Semantic.Helper)
    (pad : PVSim.Semantic.Pad)
    (enc : PVSim.Semantic.EncodeC2)
    (mask : PVSim.Semantic.MaskSum)
    (sem : PVSim.Semantic.Success)
    (hso : (eval H (semanticCode x attempt coins store ready c1St c1Ev helper pad enc mask)).2.outcome = .success sem) :
    ∃ q', (q', sem.state) ∈
      (eval H (semanticCode x attempt coins store ready c1St c1Ev helper pad enc mask)).1 := by
  unfold semanticCode at hso ⊢
  simp only [eval_bind] at hso ⊢
  cases hhlp : helper (eval H (stepCode3 x c1St 0 0 [])).2.value
      (eval H (stepCode3 x (eval H (stepCode3 x c1St 0 0 [])).2.state 1 0 [])).2.value with
  | error _ => rw [hhlp] at hso; simp [eval] at hso
  | ok raw =>
    rw [hhlp] at hso
    dsimp only at hso ⊢
    cases hpd : pad raw with
    | error _ => rw [hpd] at hso; simp [eval] at hso
    | ok hs =>
      rw [hpd] at hso
      dsimp only at hso ⊢
      split_ifs at hso ⊢
      · simp [eval] at hso
      · simp [eval] at hso
      · simp only [eval_bind, eval, List.append_nil] at hso ⊢
        cases hso
        obtain ⟨q', hq'⟩ := rowsCode3_lastState_mem x H 12 2
          (eval H (stepCode3 x (eval H (stepCode3 x c1St 0 0 [])).2.state 1 0 [])).2.state
          (PVSim.Semantic.payloads
            (eval H (c2Code3 x (PVSim.Semantic.c2Input attempt ready hs (fun _ => enc (restrictReady ready))) 18)).2.1
            (mask (restrictReady ready) hs))
        exact ⟨q', List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hq'))⟩

/-- **Deterministic Store & `NoUnreservedPrecommit` Preservation Across `attemptCode21`**:
For ANY oracle `H`, if `attemptCode21 s k store` refuses (`.refused _`) without returning a
`BadPrecommitPrefix` answer, then:
1. `store` is a subset of the output store `res.store`;
2. Every read in `(eval H (attemptCode21 s k store)).1` matching `ExtraFrame.precommit` has its
   nonce present in `res.store`. -/
theorem attemptCode21_preserves_noUnreserved {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (store : Store)
    (href : isRefused21 (eval H (attemptCode21 s k store)).2 = true)
    (hnb : ¬ HasBadAnswer (eval H (attemptCode21 s k store)).1) :
    (∀ old ∈ store, old ∈ (eval H (attemptCode21 s k store)).2.store) ∧
    (∀ av ∈ (eval H (attemptCode21 s k store)).1, ∀ dig n : State,
      av.1 = (ExtraFrame.precommit s.publicInput.pubBytes s.variant dig n).address →
      ∃ old ∈ (eval H (attemptCode21 s k store)).2.store, old.2 = n) := by
  let b := backbone21 s
  let d := attemptData7 b.data k store
  have hd_var : d.variant = s.variant := rfl
  have hd_store : d.store = store := rfl
  let r := eval H (preludeProgram14m d s.publicInput)
  let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
  let q := eval H (afterPrelude614m d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5 r)
  have hev_reads : (eval H (attemptCode21 s k store)).1 = r.1 ++ q.1 := by
    simp only [attemptCode21, eval_bind, record_eval, eval, List.append_nil, b, d, r, pad, q]
  have hev_res : (eval H (attemptCode21 s k store)).2 = finishAttempt21 s d pad (r.1 ++ q.1) q.2 := by
    simp only [attemptCode21, eval_bind, record_eval, eval, List.append_nil, b, d, r, pad, q]
  have hsix : (r.1 ++ q.1, q.2) = eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
      s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5) := by
    change (r.1 ++ q.1, q.2) = eval H (honestCode6 (fun _ : Unit => d) () b.publicInput b.history
      b.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5)
    rw [honestCode6_factor14m H b d pad]
    simp only [eval_bind, record_eval, r, q, b, d, backbone21]
  have hpr_id : prefixRun7 d s.publicInput (r.1 ++ q.1) s.helper pad b.encodeC2 b.maskSum =
      (eval H (prefixExecution9 d s.publicInput s.helper pad b.encodeC2 b.maskSum)).2 := by
    have h1 : r.1 ++ q.1 = (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
        s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5)).1 := congrArg Prod.fst hsix
    rw [h1]
    exact prefixRun7_identification9 d s.publicInput s.history H s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5
  have hr_eq : (eval H (prefixExecution9 d s.publicInput s.helper pad b.encodeC2 b.maskSum)).2.1 = r.2 := by
    simp only [prefixExecution9, preludeProgram14m, eval_bind, r]
    cases (eval H (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome <;>
      simp [eval_bind, eval]
  have hstore_eq : (eval H (attemptCode21 s k store)).2.store = r.2.store := by
    rw [hev_res, finishAttempt21, hpr_id, hr_eq]
  rw [hstore_eq]
  -- Analyze `preludeProgram14m` via `preludeCode_eval`
  have hr_eval : r = (reads H (prelude ⟨s.publicInput, d.variant⟩ d.witness d.coins H (eraseEncoder d.encoder) d.available d.store).trace,
      finiteResult (prelude ⟨s.publicInput, d.variant⟩ d.witness d.coins H (eraseEncoder d.encoder) d.available d.store)) :=
    preludeCode_eval H ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store
  unfold prelude at hr_eval
  dsimp only at hr_eval
  cases hsec : getSecrets d.coins d.available with
  | error os =>
    simp only [hsec] at hr_eval
    have hrej : r.2.outcome = .Rejected (if os then .entropyOS else .entropyZero) := by
      have h2 := congrArg Prod.snd hr_eval
      rw [h2]; simp [finiteResult, finiteOutcome]
    rw [hev_res, finishAttempt21, hpr_id] at href
    have hpo : (eval H (prefixExecution9 d s.publicInput s.helper pad b.encodeC2 b.maskSum)).2.1.outcome =
        .Rejected (if os then .entropyOS else .entropyZero) := hr_eq.symm ▸ hrej
    rw [hpo] at href
    cases os <;> simp [preludeFailure21, isRefused21] at href
  | ok sec =>
    simp only [hsec] at hr_eval
    cases hres : reserve (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce d.store with
    | none =>
      simp only [hres] at hr_eval
      have hrej : r.2.outcome = .Rejected .reservation := by
        have h2 := congrArg Prod.snd hr_eval
        rw [h2]; simp [finiteResult, finiteOutcome]
      rw [hev_res, finishAttempt21, hpr_id] at href
      have hpo : (eval H (prefixExecution9 d s.publicInput s.helper pad b.encodeC2 b.maskSum)).2.1.outcome =
          .Rejected .reservation := hr_eq.symm ▸ hrej
      rw [hpo] at href
      simp [preludeFailure21, isRefused21] at href
    | some ns =>
      simp only [hres] at hr_eval
      have hns_eq : ns = store ++ [(H s.publicInput.pubBytes, sec.nonce)] := by
        unfold reserve at hres
        split_ifs at hres <;> cases hres
        rfl
      have hr_store : r.2.store = ns := by
        have h2 := congrArg Prod.snd hr_eval
        rw [h2]
        unfold finiteResult material
        dsimp only
        split
        · rfl
        · split <;> rfl
      refine ⟨fun old hold => by rw [hr_store, hns_eq]; exact List.mem_append_left _ hold, ?_⟩
      intro av hav dig n heq
      rw [hev_reads, List.mem_append] at hav
      rcases hav with hav_r | hav_q
      · -- Read came from `preludeProgram14m`
        have hr1 : r.1 = reads H ([ExtraFrame.statement s.publicInput.pubBytes,
            ExtraFrame.precommit s.publicInput.pubBytes d.variant (answer H (.statement s.publicInput.pubBytes)) sec.nonce] ++
            (material H (eraseEncoder d.encoder) d.witness
              ⟨answer H (.statement s.publicInput.pubBytes),
               answer H (.precommit s.publicInput.pubBytes d.variant (answer H (.statement s.publicInput.pubBytes)) sec.nonce),
               sec.nonce⟩ sec ns).trace) := congrArg Prod.fst hr_eval
        rw [hr1] at hav_r
        simp only [reads, List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hav_r
        obtain ⟨f, hf, rfl⟩ := hav_r
        rcases hf with (rfl | rfl) | hmat
        · exact absurd heq (statement_ne_precommit s.publicInput.pubBytes s.variant dig n)
        · -- Attempt's own `precommit`: extract `n = sec.nonce` from `contextBytes`!
          rw [hd_var] at heq
          have hctx : AspisRR.Fixed.contextBytes (answer H (.statement s.publicInput.pubBytes)) sec.nonce =
              AspisRR.Fixed.contextBytes dig n := by
            simp only [ExtraFrame.address] at heq
            exact List.append_cancel_left heq
          unfold AspisRR.Fixed.contextBytes at hctx
          have hctx1 : bytes (answer H (.statement s.publicInput.pubBytes)) ++
              (bytes sec.nonce ++ ([0x6e, 0xbb, 0x0d, 0xbe, 0x1a, 0xdb, 0x7e, 0xe0] ++
                [0x4e, 0x0b, 0x81, 0x5a, 0xfe, 0x01, 0x60, 0x64])) =
              bytes dig ++
              (bytes n ++ ([0x6e, 0xbb, 0x0d, 0xbe, 0x1a, 0xdb, 0x7e, 0xe0] ++
                [0x4e, 0x0b, 0x81, 0x5a, 0xfe, 0x01, 0x60, 0x64])) := by
            simp only [List.append_assoc] at hctx
            exact List.append_cancel_left hctx
          have hdrop := congrArg (fun l : Bytes => (l.drop 32).take 32) hctx1
          have hdt : ∀ a b : State, ∀ rest : Bytes, ((bytes a ++ (bytes b ++ rest)).drop 32).take 32 = bytes b := fun a b rest => by
            rw [List.drop_append_of_le_length (by rw [bytes_length]),
                List.drop_eq_nil_of_le (by rw [bytes_length]), List.nil_append,
                bytes_append_take32]
          rw [hdt, hdt] at hdrop
          have hn_eq : sec.nonce = n := bytes_injective hdrop
          refine ⟨(H s.publicInput.pubBytes, sec.nonce), ?_, hn_eq⟩
          rw [hr_store, hns_eq]; exact List.mem_append_right _ (List.mem_cons_self ..)
        · -- `material` trace frames all start with `'a' = 97 ≠ 85`
          rw [material_events] at hmat
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmat
          have hmat_f : (∃ b d n r, f = .maskSeed b d n r) ∨
               (∃ b d n r, f = .sourceSeed b d n r) ∨
               (∃ b d n, f = .attemptBinding b d n) ∨
               (∃ a s, f = .dSeed a s) ∨
               (∃ src s c, f = .expand src s c) ∨
               (∃ a n tag i s, f = .salt a n tag i s) := by
            rcases hmat with (rfl | hms) | hrest
            · exact Or.inl ⟨_, _, _, _, rfl⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (stream_trace_material H false _ 21345 initial f hms)))))
            · split at hrest
              · exact absurd hrest (List.not_mem_nil)
              · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hrest
                rcases hrest with ((rfl | rfl | rfl) | hds) | hsalts
                · exact Or.inr (Or.inl ⟨_, _, _, _, rfl⟩)
                · exact Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩))
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (stream_trace_material H true _ 4096 initial f hds)))))
                · split at hsalts
                  · exact absurd hsalts (List.not_mem_nil)
                  · rcases List.mem_append.mp hsalts with hs1 | hs2
                    · unfold saltTrace at hs1
                      rw [List.mem_flatMap] at hs1
                      obtain ⟨i, _, hi⟩ := hs1
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                      rcases hi with rfl | rfl
                      · exact Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, _, _, rfl⟩))))
                    · unfold saltTrace at hs2
                      rw [List.mem_flatMap] at hs2
                      obtain ⟨i, _, hi⟩ := hs2
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                      rcases hi with rfl | rfl
                      · exact Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, _, _, rfl⟩))))
          exact absurd heq (extraFrame_ne_precommit_of_material hmat_f s.publicInput.pubBytes s.variant dig n)
      · -- Read came from `afterPrelude614m`: impossible to equal `ExtraFrame.precommit` when `¬ HasBadAnswer`
        exfalso
        have hnb_q : ¬ HasBadAnswer q.1 :=
          fun ⟨x, hx, hb⟩ => hnb ⟨x, by rw [hev_reads]; exact List.mem_append_right _ hx, hb⟩
        simp only [q, afterPrelude614m, eval_bind, record_eval, List.mem_append] at hav_q hnb_q
        rcases hav_q with hq3 | hq4 | hq6
        · -- `afterPrelude314m` = `treeCode` ++ `semanticCode`
          have hnb_q3 := hasBadAnswer_append_left hnb_q
          unfold afterPrelude314m at hq3 hnb_q3
          dsimp only at hq3 hnb_q3
          cases hro : r.2.outcome with
          | Rejected _ => rw [hro] at hq3; simp [eval] at hq3
          | Accepted ready =>
            rw [hro] at hq3 hnb_q3
            simp only [eval_bind, eval, List.append_nil, List.mem_append] at hq3 hnb_q3
            have hnb_tree := hasBadAnswer_append_left hnb_q3
            have hnb_sem := hasBadAnswer_append_right hnb_q3
            rcases hq3 with htree | hsem
            · exact treeCode_reads_ne_precommit s.publicInput _ H s.variant dig n av htree heq
            · have hs0 := treeCode_lastState_noBad s.publicInput (input (nonceId d.coins.1) ready) 18 H hnb_tree
              let s0 := lastState3 (eval H (treeCode s.publicInput (input (nonceId d.coins.1) ready) 18)).2
              unfold semanticCode at hsem hnb_sem
              simp only [eval_bind, List.mem_append] at hsem hnb_sem
              rcases hsem with hz0 | hrest1
              · exact stepCode3_reads_ne_precommit s.publicInput H s0 0 0 [] s.variant dig n hs0
                  (fun ⟨y, hy, hb⟩ => hnb_sem ⟨y, List.mem_append_left _ hy, hb⟩) av hz0 heq
              · have hz0s : ¬ BadPrecommitPrefix (eval H (stepCode3 s.publicInput s0 0 0 [])).2.state := by
                  intro hb
                  obtain ⟨q', hq'⟩ := stepCode3_state_mem s.publicInput H s0 0 0 []
                  exact hnb_sem ⟨(q', _), List.mem_append_left _ hq', hb⟩
                rcases hrest1 with hz1 | hrest2
                · exact stepCode3_reads_ne_precommit s.publicInput H (eval H (stepCode3 s.publicInput s0 0 0 [])).2.state 1 0 [] s.variant dig n hz0s
                    (fun ⟨y, hy, hb⟩ => hnb_sem ⟨y, List.mem_append_right _ (List.mem_append_left _ hy), hb⟩) av hz1 heq
                · have hz1s : ¬ BadPrecommitPrefix (eval H (stepCode3 s.publicInput (eval H (stepCode3 s.publicInput s0 0 0 [])).2.state 1 0 [])).2.state := by
                    intro hb
                    obtain ⟨q', hq'⟩ := stepCode3_state_mem s.publicInput H (eval H (stepCode3 s.publicInput s0 0 0 [])).2.state 1 0 []
                    exact hnb_sem ⟨(q', _), List.mem_append_right _ (List.mem_append_left _ hq'), hb⟩
                  cases hhlp : s.helper _ _ with
                  | error _ => rw [hhlp] at hrest2; simp [eval] at hrest2
                  | ok raw =>
                    rw [hhlp] at hrest2 hnb_sem
                    dsimp only at hrest2 hnb_sem
                    cases hpd : PVSim.Semantic.applyPadding pad raw with
                    | error _ => rw [hpd] at hrest2; simp [eval] at hrest2
                    | ok hs =>
                      rw [hpd] at hrest2 hnb_sem
                      dsimp only at hrest2 hnb_sem
                      split_ifs at hrest2 hnb_sem
                      · simp [eval] at hrest2
                      · simp [eval] at hrest2
                      · simp only [eval_bind, eval, List.append_nil, List.mem_append] at hrest2 hnb_sem
                        rcases hrest2 with hc2 | hrows
                        · exact c2Code3_reads_ne_precommit s.publicInput _ H s.variant dig n av hc2 heq
                        · exact rowsCode3_reads_ne_precommit s.publicInput H _ s.variant dig n 13 2 _ hz1s
                            (fun ⟨y, hy, hb⟩ => hnb_sem ⟨y, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hy)), hb⟩) av hrows heq
        · -- `afterPrefix4` = `sumcheckCode` ++ `circleCode`
          unfold afterPrefix4 at hq4 hnb_q
          cases hpm : prefixMaterial4 d s.publicInput _ s.helper pad b.encodeC2 b.maskSum with
          | none => rw [hpm] at hq4; simp [eval] at hq4
          | some m4 =>
            rw [hpm] at hq4 hnb_q
            -- Recover `¬ BadPrecommitPrefix m4.semantic.state` from `r.1 ++ q3.1`!
            have hnb_prefix : ¬ HasBadAnswer (r.1 ++ (eval H (afterPrelude314m d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum r)).1) :=
              fun ⟨y, hy, hb⟩ => hnb ⟨y, by
                rw [hev_reads]
                rcases List.mem_append.mp hy with h1 | h2
                · exact List.mem_append_left _ h1
                · exact List.mem_append_right _ (by simp only [q, afterPrelude614m, eval_bind, record_eval]; exact List.mem_append_left _ h2), hb⟩
            have h3eq : r.1 ++ (eval H (afterPrelude314m d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum r)).1 =
                (eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper pad b.encodeC2 b.maskSum)).1 := by
              simp only [honestCode3, preludeProgram14m, afterPrelude314m, eval_bind, record_eval, r]
              cases (eval H (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome <;>
                simp [eval_bind, eval]
            have hm4_state : ¬ BadPrecommitPrefix m4.semantic.state := by
              -- `m4.semantic.state` is the row-14 advance answer in `r.1 ++ q3.1`
              have hsub : ∀ av ∈ (eval H (prefixExecution9 d s.publicInput s.helper pad b.encodeC2 b.maskSum)).1,
                  av ∈ r.1 ++ (eval H (afterPrelude314m d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum r)).1 := by
                intro av hav
                rw [h3eq]
                have htr := prefixExecution9_trace d s.publicInput s.history H s.helper pad b.encodeC2 b.maskSum
                rw [← htr]; exact hav
              have hrec := received_subprogram9 H (prefixExecution9 d s.publicInput s.helper pad b.encodeC2 b.maskSum)
                (honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper pad b.encodeC2 b.maskSum)
                (fun av hav => by rw [← prefixExecution9_trace d s.publicInput s.history H s.helper pad b.encodeC2 b.maskSum]; exact hav)
              have hpm_eq : prefixMaterial4 d s.publicInput
                  (r.1 ++ (eval H (afterPrelude314m d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum r)).1)
                  s.helper pad b.encodeC2 b.maskSum =
                let pe := (eval H (prefixExecution9 d s.publicInput s.helper pad b.encodeC2 b.maskSum)).2
                match pe.1.outcome, pe.2 with
                | .Accepted ready, some v => match v.outcome with
                  | .success sem => some (restrictMaterial4 ⟨s.publicInput, d.variant, d.witness, ready, sem⟩)
                  | _ => none
                | _, _ => none := by
                rw [h3eq]
                have hpf_pe : ∀ (rs : List (Bytes × State)),
                    prefixMaterial4 d s.publicInput rs s.helper pad b.encodeC2 b.maskSum =
                      let pe := (eval (received rs) (prefixExecution9 d s.publicInput s.helper pad b.encodeC2 b.maskSum)).2
                      match pe.1.outcome, pe.2 with
                      | .Accepted ready, some v => match v.outcome with
                        | .success sem => some (restrictMaterial4 ⟨s.publicInput, d.variant, d.witness, ready, sem⟩)
                        | _ => none
                      | _, _ => none := by
                  intro rs
                  unfold prefixMaterial4 prefixExecution9
                  simp only [eval_bind]
                  cases hpo' : (eval (received rs) (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome with
                  | Rejected _ => simp [eval, hpo']
                  | Accepted ready' =>
                    simp only [eval_bind, eval, hpo']
                    cases (eval (received rs) (semanticCode s.publicInput (nonceId d.coins.1) d.coins
                      (eval (received rs) (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.store
                      ready' _ _ s.helper (PVSim.Semantic.applyPadding pad) b.encodeC2 b.maskSum)).2.outcome <;> rfl
                rw [hpf_pe, congrArg Prod.snd hrec]
              rw [hpm_eq] at hpm
              dsimp only at hpm
              cases hpo : (eval H (prefixExecution9 d s.publicInput s.helper pad b.encodeC2 b.maskSum)).2.1.outcome with
              | Rejected _ => rw [hpo] at hpm; simp at hpm
              | Accepted ready =>
                rw [hpo] at hpm
                cases hv : (eval H (prefixExecution9 d s.publicInput s.helper pad b.encodeC2 b.maskSum)).2.2 with
                | none => rw [hv] at hpm; simp at hpm
                | some semRun =>
                  rw [hv] at hpm
                  simp only at hpm
                  cases hso : semRun.outcome with
                  | stopped _ => rw [hso] at hpm; simp at hpm
                  | success sem =>
                    rw [hso] at hpm
                    simp only at hpm
                    have hm4_eq := Option.some.inj hpm
                    subst hm4_eq
                    change ¬ BadPrecommitPrefix sem.state
                    intro hb
                    -- `sem.state` is the final state of `rowsCode3 _ _ 2 13 _`, hence an answer in `prefixExecution9`
                    have hsem_in : ∃ q', (q', sem.state) ∈ (eval H (prefixExecution9 d s.publicInput s.helper pad b.encodeC2 b.maskSum)).1 := by
                      have hpr : (eval H (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome = .Accepted ready := by
                        simpa [hr_eq, r, preludeProgram14m] using hpo
                      simp only [prefixExecution9, eval_bind, eval, List.append_nil, hpr, Option.some.injEq] at hv ⊢
                      rw [← hv] at hso
                      obtain ⟨q', hq'⟩ := semanticCode_success_state_mem s.publicInput H (nonceId d.coins.1)
                        d.coins (eval H (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.store
                        ready _ _ s.helper (PVSim.Semantic.applyPadding pad) b.encodeC2 b.maskSum sem hso
                      exact ⟨q', List.mem_append_right _ (List.mem_append_right _ hq')⟩
                    obtain ⟨q', hq'⟩ := hsem_in
                    exact hnb_prefix ⟨(q', sem.state), hsub _ hq', hb⟩
            unfold suffixCode4 at hq4 hnb_q
            simp only [eval_bind, List.mem_append] at hq4 hnb_q
            rcases hq4 with hsc | hcirc
            · exact sumcheckCode_reads_ne_precommit b.arith4 _ m4.semantic s.publicInput H s.variant dig n 10 0
                (initialCursor4 b.arith4 _ m4.semantic) hm4_state
                (fun ⟨y, hy, hb⟩ => hnb_q ⟨y, List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hy)), hb⟩) av hsc heq
            · cases hcut : (eval H (sumcheckCode b.arith4 (b.arith4.columns (restrictMaterial4 m4)) m4.semantic s.publicInput 10 0
                  (initialCursor4 b.arith4 (b.arith4.columns (restrictMaterial4 m4)) m4.semantic))).2.cut with
              | some _ => rw [hcut] at hcirc; simp [eval] at hcirc
              | none =>
                rw [hcut] at hcirc hnb_q
                have hsc_st : ¬ BadPrecommitPrefix (eval H (sumcheckCode b.arith4 (b.arith4.columns (restrictMaterial4 m4)) m4.semantic s.publicInput 10 0
                    (initialCursor4 b.arith4 (b.arith4.columns (restrictMaterial4 m4)) m4.semantic))).2.cursor.state := by
                  have hcur_mem : ∀ (cnt r : Nat) (c : Cursor4),
                      (eval H (sumcheckCode b.arith4 (b.arith4.columns (restrictMaterial4 m4)) m4.semantic s.publicInput (cnt + 1) r c)).2.cut = none →
                      ∃ q', (q', (eval H (sumcheckCode b.arith4 (b.arith4.columns (restrictMaterial4 m4)) m4.semantic s.publicInput (cnt + 1) r c)).2.cursor.state) ∈
                        (eval H (sumcheckCode b.arith4 (b.arith4.columns (restrictMaterial4 m4)) m4.semantic s.publicInput (cnt + 1) r c)).1 := by
                    intro cnt
                    induction cnt with
                    | zero =>
                      intro r c hc
                      unfold sumcheckCode at hc ⊢
                      dsimp only at hc ⊢
                      split_ifs at hc ⊢ with hb1
                      · simp only [eval_bind] at hc ⊢
                        split_ifs at hc ⊢ with hb2
                        · simp only [eval_bind, sumcheckCode, eval, prepend4, acceptedRound4, challenged4] at hc ⊢
                          obtain ⟨q', hq'⟩ := rowCode4_advanced_mem s.publicInput H c.state (15 + r) 2 _
                          exact ⟨q', List.mem_append_left _ hq'⟩
                        · simp [eval] at hc
                      · simp [eval] at hc
                    | succ cnt ih =>
                      intro r c hc
                      unfold sumcheckCode at hc ⊢
                      dsimp only at hc ⊢
                      split_ifs at hc ⊢ with hb1
                      · simp only [eval_bind] at hc ⊢
                        split_ifs at hc ⊢ with hb2
                        · simp only [eval_bind, eval, prepend4] at hc ⊢
                          obtain ⟨q', hq'⟩ := ih (r + 1) _ hc
                          exact ⟨q', List.mem_append_right _ (List.mem_append_left _ hq')⟩
                        · simp [eval] at hc
                      · simp [eval] at hc
                  obtain ⟨q', hq'⟩ := hcur_mem 9 0 _ hcut
                  exact fun hb => hnb_q ⟨(q', _), List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hq')), hb⟩
                unfold circleCode at hcirc hnb_q
                simp only [eval_bind, eval, List.append_nil, List.mem_append] at hcirc hnb_q
                let cur4 := (eval H (sumcheckCode b.arith4 (b.arith4.columns (restrictMaterial4 m4)) m4.semantic s.publicInput 10 0
                  (initialCursor4 b.arith4 (b.arith4.columns (restrictMaterial4 m4)) m4.semantic))).2.cursor
                let p25 := (b.arith4.encodeClaims (b.arith4.claimsRecord (b.arith4.columns (restrictMaterial4 m4)) cur4.alpha)).1
                rcases hcirc with hr25 | hr26
                · exact rowCode4_reads_ne_precommit s.publicInput H cur4.state 25 4 p25 s.variant dig n hsc_st
                    (fun ⟨y, hy, hb⟩ => hnb_q ⟨y, List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hy))), hb⟩) av hr25 heq
                · have hr25_adv : ¬ BadPrecommitPrefix (eval H (rowCode4 s.publicInput cur4.state 25 4 p25)).2.advanced := by
                    intro hb
                    obtain ⟨q', hq'⟩ := rowCode4_advanced_mem s.publicInput H cur4.state 25 4 p25
                    exact hnb_q ⟨(q', _), List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hq'))), hb⟩
                  exact rowCode4_reads_ne_precommit s.publicInput H _ 26 5 _ s.variant dig n hr25_adv
                    (fun ⟨y, hy, hb⟩ => hnb_q ⟨y, List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hy))), hb⟩) av hr26 heq
        · -- `afterPrefix6` = `openingCode`
          unfold afterPrefix6 at hq6 hnb_q
          cases hom : openingMaterial6 d s.publicInput _ s.helper pad b.encodeC2 b.maskSum _ with
          | none => rw [hom] at hq6; simp [eval] at hq6
          | some tup =>
            rcases tup with ⟨m5, ctx, seed, st⟩
            rw [hom] at hq6 hnb_q
            simp only [eval_bind, eval, List.append_nil] at hq6 hnb_q
            exact openingCode_reads_ne_precommit b.arith5 m5 s.publicInput H d.variant st (nonceId d.coins.1) ctx seed
              s.variant dig n (fun ⟨y, hy, hb⟩ => hnb_q ⟨y, List.mem_append_right _ (List.mem_append_right _ hy), hb⟩) av hq6 heq

/-! ## 2. C1 Right-Subtree & Left-Spine Programs (`subtreeCode`, `rightSiblingsCode`, `leftSpineCode`) -/

/-- Recursive evaluation of a C1 subtree of height `l` at node index `i`. -/
def subtreeCode (x : AspisRR.Public) (payload : Nat → Bytes) (salt : Nat → State) :
    Nat → Nat → Program Bytes State State
  | 0, i => .ask (frameAddress x (.leaf 0x71 (payload i) (salt i))) .done
  | l + 1, i =>
    AspisV8R19.OracleProgramOps.bind (subtreeCode x payload salt l (2 * i)) fun left =>
    AspisV8R19.OracleProgramOps.bind (subtreeCode x payload salt l (2 * i + 1)) fun right =>
    .ask (frameAddress x (.node left right)) .done

theorem subtreeCode_eval (x : AspisRR.Public) (H : Hash) (d : PModel.Input) :
    ∀ (l i : Nat), (eval H (subtreeCode x d.payload d.salt l i)).2 = PModel.foldRow x H d l i
  | 0, i => rfl
  | l + 1, i => by
    simp only [subtreeCode, eval_bind, eval, subtreeCode_eval x H d l (2 * i),
      subtreeCode_eval x H d l (2 * i + 1)]
    rfl

theorem subtreeCode_reads_len (x : AspisRR.Public) (payload : Nat → Bytes) (salt : Nat → State)
    (H : Hash) :
    ∀ (l i : Nat), (eval H (subtreeCode x payload salt l i)).1.length = 2 ^ (l + 1) - 1
  | 0, i => by simp [subtreeCode, eval]
  | l + 1, i => by
    simp only [subtreeCode, eval_bind, eval, List.length_append, List.length_cons, List.length_nil,
      subtreeCode_reads_len x payload salt H l (2 * i),
      subtreeCode_reads_len x payload salt H l (2 * i + 1)]
    have hpos : 1 ≤ 2 ^ (l + 1) := Nat.one_le_pow _ _ (by decide)
    have hpow : 2 ^ (l + 1 + 1) = 2 ^ (l + 1) + 2 ^ (l + 1) := by ring
    omega

theorem subtreeCode_reads_head (x : AspisRR.Public) (payload : Nat → Bytes) (salt : Nat → State)
    (H : Hash) :
    ∀ (l i : Nat) (av : Bytes × State),
      av ∈ (eval H (subtreeCode x payload salt l i)).1 →
      av.1[0]? = some 16 ∨ av.1[0]? = some 18
  | 0, i, av, hav => by
    simp only [subtreeCode, eval, List.mem_cons, List.not_mem_nil, or_false] at hav
    rw [hav]; exact Or.inl (leaf_byte0_16 _ _ _)
  | l + 1, i, av, hav => by
    simp only [subtreeCode, eval_bind, eval, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hav
    rcases hav with h1 | h2 | rfl
    · exact subtreeCode_reads_head x payload salt H l (2 * i) av h1
    · exact subtreeCode_reads_head x payload salt H l (2 * i + 1) av h2
    · exact Or.inr (node_byte0_18 _ _)

theorem subtreeCode_congr_right (x : AspisRR.Public) (payload : Nat → Bytes)
    (s₁ s₂ : Nat → State) (hag : ∀ j, 1 ≤ j → s₁ j = s₂ j) :
    ∀ (l i : Nat), 1 ≤ i → subtreeCode x payload s₁ l i = subtreeCode x payload s₂ l i
  | 0, i, hi => by simp [subtreeCode, hag i hi]
  | l + 1, i, hi => by
    simp only [subtreeCode, subtreeCode_congr_right x payload s₁ s₂ hag l (2 * i) (by omega),
      subtreeCode_congr_right x payload s₁ s₂ hag l (2 * i + 1) (by omega)]

/-- Evaluates all 18 right-sibling subtrees (`foldRow l 1` for `l = 0..h-1`), never touching index `0`. -/
def rightSiblingsCode (x : AspisRR.Public) (payload : Nat → Bytes) (salt : Nat → State) :
    Nat → Program Bytes State (Nat → State)
  | 0 => .done (fun _ => PVSim.Causal.zero)
  | h + 1 =>
    AspisV8R19.OracleProgramOps.bind (rightSiblingsCode x payload salt h) fun rs =>
    AspisV8R19.OracleProgramOps.bind (subtreeCode x payload salt h 1) fun r =>
    .done (fun l => if l = h then r else rs l)

theorem rightSiblingsCode_eval (x : AspisRR.Public) (H : Hash) (d : PModel.Input) :
    ∀ (h l : Nat), l < h →
      (eval H (rightSiblingsCode x d.payload d.salt h)).2 l = PModel.foldRow x H d l 1
  | 0, l, hl => by omega
  | h + 1, l, hl => by
    simp only [rightSiblingsCode, eval_bind, eval, subtreeCode_eval]
    by_cases heq : l = h
    · subst heq; simp
    · simp only [heq, ↓reduceIte]
      exact rightSiblingsCode_eval x H d h l (by omega)

theorem rightSiblingsCode_reads_len (x : AspisRR.Public) (payload : Nat → Bytes) (salt : Nat → State)
    (H : Hash) :
    ∀ h : Nat, (eval H (rightSiblingsCode x payload salt h)).1.length ≤ 2 ^ (h + 1)
  | 0 => by simp [rightSiblingsCode, eval]
  | h + 1 => by
    simp only [rightSiblingsCode, eval_bind, eval, List.append_nil, List.length_append,
      subtreeCode_reads_len]
    have ih := rightSiblingsCode_reads_len x payload salt H h
    have hpow : 2 ^ (h + 1 + 1) = 2 ^ (h + 1) + 2 ^ (h + 1) := by ring
    omega

theorem rightSiblingsCode_reads_head (x : AspisRR.Public) (payload : Nat → Bytes) (salt : Nat → State)
    (H : Hash) :
    ∀ (h : Nat) (av : Bytes × State),
      av ∈ (eval H (rightSiblingsCode x payload salt h)).1 →
      av.1[0]? = some 16 ∨ av.1[0]? = some 18
  | 0, _, hav => by simp [rightSiblingsCode, eval] at hav
  | h + 1, av, hav => by
    simp only [rightSiblingsCode, eval_bind, eval, List.append_nil, List.mem_append] at hav
    rcases hav with h1 | h2
    · exact rightSiblingsCode_reads_head x payload salt H h av h1
    · exact subtreeCode_reads_head x payload salt H h 1 av h2

theorem rightSiblingsCode_congr_right (x : AspisRR.Public) (payload : Nat → Bytes)
    (s₁ s₂ : Nat → State) (hag : ∀ j, 1 ≤ j → s₁ j = s₂ j) :
    ∀ h : Nat, rightSiblingsCode x payload s₁ h = rightSiblingsCode x payload s₂ h
  | 0 => rfl
  | h + 1 => by
    simp only [rightSiblingsCode, rightSiblingsCode_congr_right x payload s₁ s₂ hag h,
      subtreeCode_congr_right x payload s₁ s₂ hag h 1 le_rfl]

/-- 18-step C1 left-spine Merkle chain from `h_l` up to `h_{l+rem}`. -/
def leftSpineCode (x : AspisRR.Public) (rightSib : Nat → State) (l : Nat) :
    Nat → State → Program Bytes State State
  | 0, h => .done h
  | rem + 1, h =>
    .ask (frameAddress x (.node h (rightSib l))) fun parent =>
    leftSpineCode x rightSib (l + 1) rem parent

theorem leftSpineCode_eval (x : AspisRR.Public) (H : Hash) (d : PModel.Input)
    (rightSib : Nat → State) :
    ∀ (rem l : Nat) (h : State),
      h = PModel.foldRow x H d l 0 →
      (∀ j < rem, rightSib (l + j) = PModel.foldRow x H d (l + j) 1) →
      (eval H (leftSpineCode x rightSib l rem h)).2 = PModel.foldRow x H d (l + rem) 0
  | 0, l, h, hh, _ => by simp [leftSpineCode, eval, hh]
  | rem + 1, l, h, hh, hr => by
    simp only [leftSpineCode, eval]
    have hr0 : rightSib l = PModel.foldRow x H d l 1 := by simpa using hr 0 (by omega)
    have hpar : H (frameAddress x (.node h (rightSib l))) = PModel.foldRow x H d (l + 1) 0 := by
      rw [hh, hr0]; rfl
    have hrec := leftSpineCode_eval x H d rightSib rem (l + 1)
      (H (frameAddress x (.node h (rightSib l)))) hpar
      (fun j hj => by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hr (j + 1) (by omega))
    simpa [Nat.add_assoc, Nat.add_comm 1 rem] using hrec

private theorem nodeAddress_inj_left (r : State) :
    Function.Injective (fun l : State => AspisRR.Fixed.nodeAddress l r) := by
  intro a b h
  have h1 : bytes a ++ ([0xFF] ++ bytes r) = bytes b ++ ([0xFF] ++ bytes r) := by
    simp only [AspisRR.Fixed.nodeAddress, List.cons_append, List.nil_append, List.cons.injEq,
      true_and, List.append_assoc] at h
    exact h
  exact bytes_injective (List.append_cancel_right h1)

private theorem semanticStartAddress_inj (x : AspisRR.Public) :
    Function.Injective (fun root : State => AspisRR.Fixed.semanticStartAddress x root) := by
  intro a b h
  unfold AspisRR.Fixed.semanticStartAddress AspisR1.RawTranscriptFrameBytes.publicInit at h
  exact bytes_injective (List.append_cancel_left h)

private theorem saltedLeafAddress_inj_salt (tag : Fin 256) (p : Bytes) :
    Function.Injective (fun salt : State => AspisRR.Fixed.saltedLeafAddress tag p salt) := by
  intro a b h
  unfold AspisRR.Fixed.saltedLeafAddress AspisR1.BinMerkle32Leaf.leafInput at h
  simp only [List.cons.injEq, true_and] at h
  exact bytes_injective (List.append_cancel_left h)

/-- Inductive collision-propagation bound along the `rem`-step C1 left-spine chain:
each step queries a fresh `nodeAddress h (rightSib l)`, returning a uniform `parent` that avoids
the next address (`nodeAddress parent (rightSib (l+1))` or `semanticStartAddress x parent`). -/
theorem lazyMean_leftSpine_le {O : Type} (x : AspisRR.Public) (rightSib : Nat → State)
    (obs : O → ℚ) (hobs1 : ∀ o, obs o ≤ 1) :
    ∀ (rem l : Nat) (h : State) (cont : State → Program Bytes State O)
      (t : Table Bytes State) (S : Finset Bytes),
      TableBounded t S →
      (rem = 0 → t (AspisRR.Fixed.semanticStartAddress x h) = none) →
      (0 < rem → t (AspisRR.Fixed.nodeAddress h (rightSib l)) = none) →
      ∀ (B : ℚ), 0 ≤ B →
      (∀ (root : State) (t' : Table Bytes State) (S' : Finset Bytes),
        TableBounded t' S' → S'.card ≤ S.card + rem →
        t' (AspisRR.Fixed.semanticStartAddress x root) = none →
        lazyMean (cont root) t' (fun v => obs v.2) ≤ B) →
      lazyMean (bind (leftSpineCode x rightSib l rem h) cont) t (fun v => obs v.2) ≤
        B + ((rem * (S.card + rem) : ℕ) : ℚ) / (2 : ℚ) ^ 256
  | 0, l, h, cont, t, S, ht, hf0, _, B, _, hcont => by
    simp only [leftSpineCode, AspisV8R19.OracleProgramOps.bind, zero_mul, Nat.cast_zero, zero_div, add_zero]
    exact hcont h t S ht (by simp) (hf0 rfl)
  | rem + 1, l, h, cont, t, S, ht, _, hfpos, B, hB0, hcont => by
    simp only [leftSpineCode, AspisV8R19.OracleProgramOps.bind]
    have hfresh : t (AspisRR.Fixed.nodeAddress h (rightSib l)) = none := hfpos (Nat.succ_pos rem)
    change lazyMean (.ask (AspisRR.Fixed.nodeAddress h (rightSib l)) _) t _ ≤ _
    rw [lazyMean_ask_none _ _ _ _ hfresh]
    let nextAddr : State → Bytes := fun parent =>
      if rem = 0 then AspisRR.Fixed.semanticStartAddress x parent
      else AspisRR.Fixed.nodeAddress parent (rightSib (l + 1))
    have hinj : Function.Injective nextAddr := by
      dsimp only [nextAddr]
      split_ifs
      · exact semanticStartAddress_inj x
      · exact nodeAddress_inj_left (rightSib (l + 1))
    let t1_fn : State → Table Bytes State := fun parent => put t (AspisRR.Fixed.nodeAddress h (rightSib l)) parent
    let S1 : Finset Bytes := insert (AspisRR.Fixed.nodeAddress h (rightSib l)) S
    have hS1c : S1.card ≤ S.card + 1 := Finset.card_insert_le _ _
    have hbad_prob : uMean (fun parent : State => ind (t1_fn parent (nextAddr parent) ≠ none)) ≤
        (S1.card : ℚ) / (2 : ℚ) ^ 256 := by
      -- Since `t1_fn parent` only extends `t` at `nodeAddress h (rightSib l)`, we bound via `S1`
      have hle : ∀ parent : State,
          ind (t1_fn parent (nextAddr parent) ≠ none) ≤
            ind (nextAddr parent ∈ S1) := fun parent =>
        ind_mono (fun hne => tableBounded_put ht (AspisRR.Fixed.nodeAddress h (rightSib l)) parent (nextAddr parent) hne)
      refine (uMean_mono hle).trans ?_
      rw [uMean_ind_eq_card_div, state_card]
      have hpow : ((2 ^ 256 : ℕ) : ℚ) = (2 : ℚ) ^ 256 := by norm_num
      rw [hpow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hsub : (Finset.univ.filter (fun a : State => nextAddr a ∈ S1)).image nextAddr ⊆ S1 := by
        intro b hb
        rw [Finset.mem_image] at hb
        obtain ⟨a, ha, rfl⟩ := hb
        rw [Finset.mem_filter] at ha
        exact ha.2
      have hc : (Finset.univ.filter (fun a : State => nextAddr a ∈ S1)).card ≤ S1.card :=
        calc _ = ((Finset.univ.filter (fun a : State => nextAddr a ∈ S1)).image nextAddr).card :=
                (Finset.card_image_of_injective _ hinj).symm
          _ ≤ S1.card := Finset.card_le_card hsub
      exact_mod_cast filter_card_le_irrel_f Finset.univ _ hc
    have hpt : ∀ parent : State,
        lazyMean (bind (leftSpineCode x rightSib (l + 1) rem parent) cont)
          (t1_fn parent) (fun v => obs v.2) ≤
        (B + ((rem * (S1.card + rem) : ℕ) : ℚ) / (2 : ℚ) ^ 256) +
          ind (t1_fn parent (nextAddr parent) ≠ none) := by
      intro parent
      by_cases hhit : t1_fn parent (nextAddr parent) ≠ none
      · rw [ind, if_pos hhit]
        have hle1 : lazyMean (AspisV8R19.OracleProgramOps.bind (leftSpineCode x rightSib (l + 1) rem parent) cont)
            (t1_fn parent) (fun v => obs v.2) ≤ 1 :=
          (lazyMean_mono _ _ (fun v => hobs1 v.2)).trans (le_of_eq (lazyMean_const _ _ 1))
        have hnn : 0 ≤ B + ((rem * (S1.card + rem) : ℕ) : ℚ) / (2 : ℚ) ^ 256 :=
          add_nonneg hB0 (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) 256))
        linarith
      · rw [ind, if_neg hhit, add_zero]
        have hnf : t1_fn parent (nextAddr parent) = none := Classical.not_not.mp hhit
        exact lazyMean_leftSpine_le x rightSib obs hobs1 rem (l + 1) parent cont (t1_fn parent) S1
          (tableBounded_put ht _ parent)
          (fun hr0 => by dsimp only [nextAddr] at hnf; rw [if_pos hr0] at hnf; exact hnf)
          (fun hrpos => by dsimp only [nextAddr] at hnf; rw [if_neg (Nat.ne_of_gt hrpos)] at hnf; exact hnf)
          B hB0
          (fun root t' S' ht' hS' hfr => hcont root t' S' ht' (by omega) hfr)
    refine (uMean_mono hpt).trans ?_
    rw [uMean_add, uMean_const]
    have hnum : rem * (S1.card + rem) + S1.card ≤ (rem + 1) * (S.card + (rem + 1)) := by
      have h1 : rem * (S1.card + rem) + S1.card ≤ rem * (S.card + 1 + rem) + (S.card + 1) :=
        Nat.add_le_add (Nat.mul_le_mul_left rem (Nat.add_le_add_right hS1c rem)) hS1c
      have h2 : rem * (S.card + 1 + rem) + (S.card + 1) =
          (rem + 1) * (S.card + 1) + rem * rem := by ring
      have h3 : (rem + 1) * (S.card + (rem + 1)) =
          (rem + 1) * (S.card + 1) + (rem + 1) * rem := by ring
      have h4 : rem * rem ≤ (rem + 1) * rem := Nat.mul_le_mul_right rem (Nat.le_succ rem)
      omega
    have hsum : ((rem * (S1.card + rem) : ℕ) : ℚ) / (2 : ℚ) ^ 256 + (S1.card : ℚ) / (2 : ℚ) ^ 256 ≤
        (((rem + 1) * (S.card + (rem + 1)) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
      rw [← add_div, ← Nat.cast_add]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
    linarith

/-! ## 3. Full One-Attempt Staged Program (`attemptStaged21`) & Pointwise `eval H` Equivalence -/

/-- Complete staged program for one attempt `k` of `ComposeInterface21P.attemptCode21 s k store`:
runs the prelude streams (`.maskExhausted`, `.dExhausted`), commutes non-spine salts and C1 right
subtrees ahead of the 21-step C1 left-spine chain, and invokes `postPreludeStaged`. -/
def attemptStaged21 {C D O : Type}
    (s : CallInputs21 C D) (k : Nat) (store : Store)
    (onTerminal : Program Bytes State O)
    (onMaskExhaust : Program Bytes State O)
    (onDExhaust : Program Bytes State O)
    (onPole : QM31 → QM31 → Program Bytes State O)
    (onExtraMask : QM31 → QM31 → List Q4 → Program Bytes State O)
    (onEqCircle : QM31 → QM31 → (Fin 10 → QM31) → QM31 → QM31 → Program Bytes State O)
    (onQueryExhaust : Program Bytes State O)
    (onChallenge : AttemptChallenge → Program Bytes State O) :
    Program Bytes State O :=
  let b := backbone21 s
  let d := attemptData7 b.data k store
  let x := s.publicInput
  match getSecrets d.coins d.available with
  | .error _ => onTerminal
  | .ok sec =>
    .ask (ExtraFrame.statement x.pubBytes).address fun digest =>
    match reserve digest sec.nonce store with
    | none => onTerminal
    | some _ =>
      .ask (ExtraFrame.precommit x.pubBytes s.variant digest sec.nonce).address fun bHash =>
      let ctx : Context := ⟨digest, bHash, sec.nonce⟩
      .ask (maskFrame ctx sec.root).address fun mSeed =>
      AspisV8R19.OracleProgramOps.bind (streamCode false mSeed 21345 initial) fun mRes =>
      match mRes.value with
      | none => onMaskExhaust
      | some ms =>
        .ask (PVSim.Prelude.sourceFrame ctx sec.root).address fun sSeed =>
        .ask (bindingFrame ctx).address fun aBind =>
        .ask (ExtraFrame.dSeed aBind sSeed).address fun dSeed =>
        AspisV8R19.OracleProgramOps.bind (streamCode true dSeed 4096 initial) fun dRes =>
        match dRes.value with
        | none => onDExhaust
        | some ds =>
          let payload := eraseEncoder d.encoder d.witness ⟨ms⟩ ds
          let pad := s.padding ⟨payload, ms, ds⟩
          AspisV8R19.OracleProgramOps.bind (saltsCode ctx sec.saltSeed 0x71 (List.range' 1 (2 ^ 18 - 1))) fun c1Rest =>
          AspisV8R19.OracleProgramOps.bind (saltsCode ctx sec.saltSeed 0xf1 (List.range (2 ^ 18))) fun c2 =>
          AspisV8R19.OracleProgramOps.bind (rightSiblingsCode x payload (fun i => answerAt (PVSim.Causal.zero :: c1Rest.1) i) 18) fun rightSib =>
          .ask (ExtraFrame.salt aBind sec.nonce 0x71 0 sec.saltSeed).address fun salt0 =>
          .ask (frameAddress x (.leaf 0x71 (payload 0) salt0)) fun h0 =>
          AspisV8R19.OracleProgramOps.bind (leftSpineCode x rightSib 0 18 h0) fun root =>
          .ask (frameAddress x (.start root)) fun s0 =>
          let ready : Ready := ⟨payload, answerAt (salt0 :: c1Rest.1), answerAt c2.1, ms, ds⟩
          postPreludeStaged s d.witness ready (nonceId d.coins.1) ctx sec.saltSeed s0 pad
            onTerminal onPole onExtraMask onEqCircle onQueryExhaust onChallenge

/-- Refusal instance of `attemptStaged21`: returns `true` on all 9 `Refusal21` exits. -/
def attemptStaged21_refusal {C D : Type} (s : CallInputs21 C D) (k : Nat) (store : Store) :
    Program Bytes State Bool :=
  attemptStaged21 s k store
    (.done false) (.done true) (.done true)
    (fun _ _ => .done true) (fun _ _ _ => .done true) (fun _ _ _ _ _ => .done true) (.done true)
    (fun x =>
      let ch := toRealPublicChallenges7 x
      .done (decide (ManySpend.Quick.realModelTraceGuard ch = false ∨
                     ManySpend.Quick.realModelGuard4 ch = false ∨
                     ManySpend.Quick.realModelNonDegenerateCheck ch = false)))

/-- General event instance of `attemptStaged21`: returns `true` iff the attempt draws a complete
`AttemptChallenge` tuple `x` with `B x`. -/
def attemptStaged21_event {C D : Type} (s : CallInputs21 C D) (k : Nat) (store : Store)
    (B : AttemptChallenge → Prop) : Program Bytes State Bool :=
  attemptStaged21 s k store
    (.done false) (.done false) (.done false)
    (fun _ _ => .done false) (fun _ _ _ => .done false) (fun _ _ _ _ _ => .done false) (.done false)
    (fun x => .done (decide (B x)))

/-- Direct challenge-event observer on the real `attemptCode21` execution: runs the exact same
`preludeProgram14m` + `afterPrelude614m` as `attemptCode21`, extracts the drawn `AttemptChallenge`
tuple when all 31 transcript rows succeed without `.queryExhausted`, and tests `B`. -/
def extractChallenge21 (sem : PVSim.Semantic.Success) (sc : SumResult4) (circ : CircleResult4)
    (op : OpeningResult6) : Option AttemptChallenge :=
  match circ.rows[0]?, circ.rows[1]?, op.first[0]?, op.first[1]?, op.first[2]?, op.second, op.queries with
  | some r25, some r26, some g, some k, some a0, some a1, some qr =>
    match qr.outcome with
    | .accepted pos _ =>
      if h : pos.length = 22 ∧ pos.Nodup ∧ (∀ v ∈ pos, v < 4 * 65536) then
        some
          { lam := realRep sem.lambda
            chi := realRep sem.chi
            alpha := fun i => realRep (sc.cursor.alpha.getD i.val PVSim.Semantic.zero)
            t0 := realRep (PVSim.Semantic.sample r25.squeezed)
            t1 := realRep (PVSim.Semantic.sample r26.squeezed)
            gamma := PTOP.Satisfier.ext (gammaSample5 g.squeezed)
            kappa := PTOP.Satisfier.ext (ordinarySample5 k.squeezed)
            alpha0 := PTOP.Satisfier.ext (ordinarySample5 a0.squeezed)
            alpha1 := PTOP.Satisfier.ext (ordinarySample5 a1.squeezed)
            queries :=
              { toFun := fun i => ⟨pos[i.val]'(by omega), h.2.2 _ (List.getElem_mem _)⟩
                inj' := fun i j hij => by
                  apply Fin.ext
                  exact (List.Nodup.getElem_inj_iff h.2.1).mp (congrArg Fin.val hij) } }
      else none
    | .exhausted _ => none
  | _, _, _, _, _, _, _ => none

def attemptDrawsIn21 {C D : Type} (s : CallInputs21 C D) (k : Nat) (store : Store)
    (B : AttemptChallenge → Prop) : Program Bytes State Bool :=
  let b := backbone21 s
  let d := attemptData7 b.data k store
  AspisV8R19.OracleProgramOps.bind (record (preludeProgram14m d s.publicInput)) fun r =>
  let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
  AspisV8R19.OracleProgramOps.bind (record (afterPrelude614m d s.publicInput s.history s.helper pad
    b.encodeC2 b.maskSum b.arith4 b.arith5 r)) fun q =>
  let p := prefixRun7 d s.publicInput (r.1 ++ q.1) s.helper pad b.encodeC2 b.maskSum
  match p.1.outcome, p.2 with
  | .Accepted _, some run =>
    match run.outcome, q.2.priorResult.cut, q.2.priorResult.sumcheck, q.2.priorResult.circle, q.2.opening with
    | .success sem, .success, some sc, some circ, some op =>
      match op.cut with
      | .success =>
        match extractChallenge21 sem sc circ op with
        | some x => .done (decide (B x))
        | none => .done false
      | _ => .done false
    | _, _, _, _, _ => .done false
  | _, _ => .done false

/-! ### Pointwise `eval H` equivalence lemmas for `sumcheckStaged`, `openingStaged`, and `attemptStaged21` -/

private theorem sumcheckStaged_eval_eq {C O : Type} (a : Arith4 C) (cols : C)
    (sem : PVSim.Semantic.Success) (x : AspisRR.Public) (H : Hash)
    (onCut : SumCut4 → List Q4 → State → Program Bytes State O)
    (onDone : Cursor4 → Program Bytes State O) :
    ∀ (n r : Nat) (c : Cursor4),
      (eval H (sumcheckStaged a cols sem x onCut onDone n r c)).2 =
        let res := (eval H (sumcheckCode a cols sem x n r c)).2
        match res.cut with
        | some why => (eval H (onCut why res.cursor.alpha res.cursor.state)).2
        | none => (eval H (onDone res.cursor)).2
  | 0, r, c => by
    simp only [sumcheckStaged, sumcheckCode, eval]
    split_ifs <;> rfl
  | n + 1, r, c => by
    unfold sumcheckStaged sumcheckCode
    dsimp only
    split_ifs with hbnd
    · have hch : ∀ s : State, frameAddress x (.challenge s) = bytes s ++ [1] := fun _ => rfl
      have hadv : ∀ s : State, frameAddress x (.advance s) = bytes s ++ [2] := fun _ => rfl
      simp only [eval_bind, rowCode4, eval, hch, hadv]
      by_cases hem : a.extraMaskOk r (c.alpha ++
          [({ before := c.state, row := 15 + r, tag := 2,
              payload := (a.encodeRound (roundPolynomial4 a cols c r)).1,
              absorbed := H (frameAddress x (.semantic c.state (15 + r) 2 (a.encodeRound (roundPolynomial4 a cols c r)).1)),
              squeezed := H (bytes (H (frameAddress x (.semantic c.state (15 + r) 2 (a.encodeRound (roundPolynomial4 a cols c r)).1))) ++ [1]),
              advanced := H (bytes (H (frameAddress x (.semantic c.state (15 + r) 2 (a.encodeRound (roundPolynomial4 a cols c r)).1))) ++ [2]) } : Row4).challenge]) = true
      · simp only [hem, ↓reduceIte, eval_bind, eval, prepend4]
        exact sumcheckStaged_eval_eq a cols sem x H onCut onDone n (r + 1) _
      · simp only [hem, Bool.false_eq_true, ↓reduceIte, eval, challenged4]
    · simp [eval]

private theorem openingStaged_eval_eq {D O : Type} (a : Arith5 D) (m : Material5)
    (x : AspisRR.Public) (H : Hash) (variant : Fin 256) (semSt : State) (attempt : Nat)
    (ctx : Context) (seed : State)
    (onTerminal onQueryExhaust : Program Bytes State O)
    (onDone : WideE → WideE → WideE → WideE → List Nat → Program Bytes State O) :
    let op := (eval H (openingCode a m x variant semSt attempt ctx seed)).2
    (eval H (openingStaged a m x variant semSt attempt ctx seed onTerminal onQueryExhaust onDone)).2 =
      match op.cut with
      | .queryExhausted => (eval H onQueryExhaust).2
      | .success =>
        match op.first[0]?, op.first[1]?, op.first[2]?, op.second, op.queries with
        | some g, some k, some a0, some a1, some qr =>
          match qr.outcome with
          | .accepted pos _ =>
            (eval H (onDone (PTOP.Satisfier.ext (gammaSample5 g.squeezed))
              (PTOP.Satisfier.ext (ordinarySample5 k.squeezed))
              (PTOP.Satisfier.ext (ordinarySample5 a0.squeezed))
              (PTOP.Satisfier.ext (ordinarySample5 a1.squeezed)) pos)).2
          | .exhausted _ => (eval H onTerminal).2
        | _, _, _, _, _ => (eval H onTerminal).2
      | _ => (eval H onTerminal).2 := by
  dsimp only
  rw [openingCode_eval]
  unfold openingStaged closedOpening6
  split_ifs with hv
  · simp [emptyOpening6]
  · dsimp only
    have hsq : ∀ s : State, (OpeningFrame5.squeeze s).address = bytes s ++ [1] := fun _ => rfl
    have hadv : ∀ s : State, (OpeningFrame5.advance s).address = bytes s ++ [2] := fun _ => rfl
    simp only [eval, blockAnswers5, hsq, hadv]
    generalize hg_s : H (bytes (H (OpeningFrame5.absorb (H (OpeningFrame5.start variant semSt).address) 27
      (a.encode (a.y1 (a.columns (restrictMaterial5 m)) (restrictMaterial5 m).z1)).1).address) ++ [1]) = g_sq
    generalize hg_a : H (bytes (H (OpeningFrame5.absorb (H (OpeningFrame5.start variant semSt).address) 27
      (a.encode (a.y1 (a.columns (restrictMaterial5 m)) (restrictMaterial5 m).z1)).1).address) ++ [2]) = g_adv
    generalize hq_v : a.batch (a.columns (restrictMaterial5 m)) (gammaSample5 g_sq) = qVec
    generalize hk_s : H (bytes (H (OpeningFrame5.absorb g_adv 28
      (a.encode (fun _ : Fin 1 => a.inactive qVec (restrictMaterial5 m))).1).address) ++ [1]) = k_sq
    generalize hk_a : H (bytes (H (OpeningFrame5.absorb g_adv 28
      (a.encode (fun _ : Fin 1 => a.inactive qVec (restrictMaterial5 m))).1).address) ++ [2]) = k_adv
    cases hw : a.weights (restrictMaterial5 m) (ordinarySample5 k_sq) with
    | none => simp [emptyOpening6]
    | some w =>
      dsimp only
      simp only [eval, blockAnswers5, hsq, hadv]
      generalize hb0_s : H (bytes (H (OpeningFrame5.absorb k_adv 29 (a.encode (a.round qVec w)).1).address) ++ [1]) = b0_sq
      generalize hq1 : a.fold (n := 256) qVec (ordinarySample5 b0_sq) false = q1
      generalize hw1 : a.fold (n := 256) w (ordinarySample5 b0_sq) true = w1
      cases hev : a.evaluate q1 with
      | none => simp [emptyOpening6]
      | some word =>
        dsimp only
        simp only [eval_bind, saltsCode_eval, foldedTreeCode6_eval, queryCode5_eval, eval, blockAnswers5, hsq, hadv]
        generalize hb0_a : H (bytes (H (OpeningFrame5.absorb k_adv 29 (a.encode (a.round qVec w)).1).address) ++ [2]) = b0_adv
        let dFold : PModel.Input := ⟨attempt, fun i => (foldedPayload5 a word i).1,
          answerAt ((List.range (2 ^ 18)).map fun i => answer H (saltFrame H ctx seed 0x72 i))⟩
        generalize hroot : foldedRoot6 x H dFold 18 = fRoot
        generalize hb1_s : H (bytes (H (OpeningFrame5.absorb b0_adv 30 (bytes fRoot ++ (a.encode (a.round q1 w1)).1)).address) ++ [1]) = b1_sq
        generalize hb1_a : H (bytes (H (OpeningFrame5.absorb b0_adv 30 (bytes fRoot ++ (a.encode (a.round q1 w1)).1)).address) ++ [2]) = b1_adv
        generalize hfm : a.fold (n := 64) q1 (ordinarySample5 b1_sq) false = fm
        generalize hqr : queryAnswers5 H b1_adv (a.encode fm).1 = qr
        cases hqo : qr.outcome with
        | exhausted pos => simp
        | accepted pos st => simp [hqo]

private theorem range_succ_cons (n : ℕ) :
    List.range (n + 1) = 0 :: List.range' 1 n := by
  rw [List.range_eq_range']; rfl

private theorem range_2p18_cons :
    List.range (2 ^ 18) = 0 :: List.range' 1 (2 ^ 18 - 1) := by
  have h1 : (2 ^ 18 : Nat) = (2 ^ 18 - 1) + 1 := by norm_num
  rw [h1]
  exact range_succ_cons (2 ^ 18 - 1)

private theorem queryAnswers5_accepted_props (H : Hash) (s : State) (p : Bytes)
    (pos : List Nat) (st : State) (h : (queryAnswers5 H s p).outcome = .accepted pos st) :
    pos.length = 22 ∧ pos.Nodup ∧ (∀ v ∈ pos, v < 4 * 65536) := by
  have hps_len : (queryAnswers5 H s p).pairs.length = 8 := by
    have hev := queryCode5_eval H s p
    have hlen : (eval H (queryCode5 s p)).2.pairs.length = 8 := by
      simp only [queryCode5, eval, eval_bind]
      have hp : ∀ n q, (eval H (pairsCode5 n q)).2.length = n := by
        intro n; induction n with
        | zero => intro _; simp [pairsCode5, eval]
        | succ n ih => intro _; simp [pairsCode5, eval, eval_bind, ih]
      exact hp 8 _
    rw [hev] at hlen; exact hlen
  let bs : Fin 8 → State := fun i => ((queryAnswers5 H s p).pairs[i.val]'(by omega)).squeezed
  have hflat := flatMap_queryWords5_eq (queryAnswers5 H s p).pairs hps_len bs (fun _ => rfl)
  have hsp := scanPairs5_positions_eq (queryAnswers5 H s p).pairs [] (queryAnswers5 H s p).absorbed
  unfold QueryReceipt5.outcome at h
  rw [h] at hsp
  simp only at hsp
  have hmap : scanDistinct 22 ((queryAnswers5 H s p).pairs.flatMap fun pr => queryWords5 pr.squeezed) [] =
      (scanDistinct 22 (List.ofFn (words64OfBlocks bs)) []).map Fin.val := by
    rw [hflat]
    simpa using scanDistinct_map_inj 22 Fin.val Fin.val_injective (List.ofFn (words64OfBlocks bs)) []
  rw [hsp.1, hmap]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hmap]; exact hsp.2.mp trivial
  · exact (scanDistinct_nodup 22 (List.ofFn (words64OfBlocks bs)) [] List.nodup_nil).map Fin.val_injective
  · intro v hv
    rw [List.mem_map] at hv
    obtain ⟨w, _, rfl⟩ := hv
    exact w.isLt

private theorem finiteSalts_eq_answerAt (f : Nat → State) (n : Nat) :
    finiteSalts f n = answerAt ((List.range n).map f) := by
  unfold finiteSalts; rfl

private theorem finiteSalts_succ_eq_cons (f : Nat → State) (n : Nat) :
    answerAt (f 0 :: (List.range' 1 n).map f) = finiteSalts f (n + 1) := by
  rw [finiteSalts_eq_answerAt, range_succ_cons, List.map_cons]

private theorem staged_c1_start_eq (x : AspisRR.Public) (H : Hash) (attempt : Nat)
    (payload : Nat → Bytes) (ms ds : List Nat) (c2 : Nat → State)
    (salt0 : State) (c1Tail : List State) (h : Nat) :
    let ready : Ready := ⟨payload, answerAt (salt0 :: c1Tail), c2, ms, ds⟩
    let rightSib := (eval H (rightSiblingsCode x payload (fun i => answerAt (PVSim.Causal.zero :: c1Tail) i) h)).2
    let h0 := H (frameAddress x (.leaf 0x71 (payload 0) salt0))
    let root := (eval H (leftSpineCode x rightSib 0 h h0)).2
    H (frameAddress x (.start root)) =
      lastState3 (eval H (treeCode x (input attempt ready) h)).2 := by
  intro ready rightSib h0 root
  rw [treeCode_eval, lastState3_run]
  have hcongr : rightSiblingsCode x payload (fun i => answerAt (PVSim.Causal.zero :: c1Tail) i) h =
      rightSiblingsCode x (input attempt ready).payload (input attempt ready).salt h := by
    apply rightSiblingsCode_congr_right
    intro j hj
    cases j with
    | zero => omega
    | succ j' => rfl
  have hleaf0 : h0 = PModel.foldRow x H (input attempt ready) 0 0 := rfl
  have hroot : root = PModel.foldRow x H (input attempt ready) (0 + h) 0 := by
    dsimp only [root, rightSib]
    rw [hcongr]
    exact leftSpineCode_eval x H (input attempt ready)
      (eval H (rightSiblingsCode x (input attempt ready).payload (input attempt ready).salt h)).2
      h 0 h0 hleaf0 (fun j hj => by
        simpa using rightSiblingsCode_eval x H (input attempt ready) h j hj)
  rw [Nat.zero_add] at hroot
  exact congrArg (fun rt => H (frameAddress x (.start rt))) hroot

private def semanticSuccessOf (x : AspisRR.Public) (H : Hash) (a : Nat) (r : Ready) (s : State)
    (enc : PVSim.Semantic.EncodeC2) (mask : PVSim.Semantic.MaskSum)
    (hs : List PVSim.Semantic.Q) : PVSim.Semantic.Success :=
  let h0 := H (frameAddress x (.semantic s 0 0 []))
  let lam0 := PVSim.Semantic.sample (H (bytes h0 ++ [1]))
  let st0 := H (bytes h0 ++ [2])
  let h1 := H (frameAddress x (.semantic st0 1 0 []))
  let chi0 := PVSim.Semantic.sample (H (bytes h1 ++ [1]))
  let st1 := H (bytes h1 ++ [2])
  let c2 := (eval H (c2Code3 x (PVSim.Semantic.c2Input a r hs (fun _ => enc (restrictReady r))) 18)).2
  let rows := (eval H (rowsCode3 x (PVSim.Semantic.payloads c2.1 (mask (restrictReady r) hs)) 2 13 st1)).2
  ⟨lam0, chi0, rows.values, hs, c2.1, rows.state, rows.nextRow⟩

private theorem semanticSuccessOf_eq (x : AspisRR.Public) (H : Hash) (a : Nat) (r : Ready) (s : State)
    (enc : PVSim.Semantic.EncodeC2) (mask : PVSim.Semantic.MaskSum)
    (hs : List PVSim.Semantic.Q) :
    (⟨PVSim.Semantic.sample (H (bytes (H (frameAddress x (.semantic s 0 0 []))) ++ [1])),
      PVSim.Semantic.sample (H (bytes (H (frameAddress x (.semantic (H (bytes (H (frameAddress x (.semantic s 0 0 []))) ++ [2])) 1 0 []))) ++ [1])),
      (eval H (rowsCode3 x (PVSim.Semantic.payloads (eval H (c2Code3 x (PVSim.Semantic.c2Input a r hs (fun _ => enc (restrictReady r))) 18)).2.1 (mask (restrictReady r) hs)) 2 13 (H (bytes (H (frameAddress x (.semantic (H (bytes (H (frameAddress x (.semantic s 0 0 []))) ++ [2])) 1 0 []))) ++ [2])))).2.values,
      hs,
      (eval H (c2Code3 x (PVSim.Semantic.c2Input a r hs (fun _ => enc (restrictReady r))) 18)).2.1,
      (eval H (rowsCode3 x (PVSim.Semantic.payloads (eval H (c2Code3 x (PVSim.Semantic.c2Input a r hs (fun _ => enc (restrictReady r))) 18)).2.1 (mask (restrictReady r) hs)) 2 13 (H (bytes (H (frameAddress x (.semantic (H (bytes (H (frameAddress x (.semantic s 0 0 []))) ++ [2])) 1 0 []))) ++ [2])))).2.state,
      (eval H (rowsCode3 x (PVSim.Semantic.payloads (eval H (c2Code3 x (PVSim.Semantic.c2Input a r hs (fun _ => enc (restrictReady r))) 18)).2.1 (mask (restrictReady r) hs)) 2 13 (H (bytes (H (frameAddress x (.semantic (H (bytes (H (frameAddress x (.semantic s 0 0 []))) ++ [2])) 1 0 []))) ++ [2])))).2.nextRow⟩ : PVSim.Semantic.Success) =
    semanticSuccessOf x H a r s enc mask hs := rfl

private theorem semanticCode_eval_success (x : AspisRR.Public) (H : Hash)
    (a : Nat) (c : Coins) (store : Store) (r : Ready) (s : State) (prior : List EEvent)
    (helper : PVSim.Semantic.Helper) (pad : PVSim.Semantic.Pad)
    (enc : PVSim.Semantic.EncodeC2) (mask : PVSim.Semantic.MaskSum)
    (raw : List PVSim.Semantic.Q) (hs : List PVSim.Semantic.Q)
    (hhlp : helper (PVSim.Semantic.sample (H (bytes (H (frameAddress x (.semantic s 0 0 []))) ++ [1])))
      (PVSim.Semantic.sample (H (bytes (H (frameAddress x (.semantic (H (bytes (H (frameAddress x (.semantic s 0 0 []))) ++ [2])) 1 0 []))) ++ [1]))) = .ok raw)
    (hpd : pad raw = .ok hs) (hlen : ¬ hs.length ≠ 1024) (hsum : ¬ PVSim.Semantic.sum hs ≠ PVSim.Semantic.zero) :
    (eval H (semanticCode x a c store r s prior helper pad enc mask)).2.outcome =
      .success (semanticSuccessOf x H a r s enc mask hs) := by
  have hfa_ch : ∀ u : State, frameAddress x (.challenge u) = bytes u ++ [1] := fun _ => rfl
  have hfa_ad : ∀ u : State, frameAddress x (.advance u) = bytes u ++ [2] := fun _ => rfl
  unfold semanticCode semanticSuccessOf
  simp only [stepCode3, eval_bind, eval, hfa_ch, hfa_ad, hhlp, hpd, hlen, hsum, ↓reduceIte]

/-- Post-semantic pointwise correspondence between `sumcheckStaged` + circle + `openingStaged` and
the real `afterPrefix4` + `afterPrefix6` evaluation, with `sem` and `d` kept as explicit parameters
so all intermediate terms stay tiny and syntactic. -/
private theorem afterSemanticStaged_eval_core {C D O : Type} (H : Hash) (s : CallInputs21 C D)
    (d : AttemptData) (sec : Secrets) (ready : Ready) (ctx : Context)
    (sem : PVSim.Semantic.Success)
    (hd_var : d.variant = s.variant)
    (hsec : getSecrets d.coins d.available = .ok sec)
    (hctx : ctx = ⟨H s.publicInput.pubBytes,
      H (ExtraFrame.precommit s.publicInput.pubBytes s.variant (H s.publicInput.pubBytes) sec.nonce).address,
      sec.nonce⟩)
    (hpf_r : ((ExtraFrame.statement s.publicInput.pubBytes).address, H s.publicInput.pubBytes) ∈
      (eval H (preludeProgram14m d s.publicInput)).1)
    (hbf_r : ((ExtraFrame.precommit s.publicInput.pubBytes s.variant (H s.publicInput.pubBytes) sec.nonce).address,
      H (ExtraFrame.precommit s.publicInput.pubBytes s.variant (H s.publicInput.pubBytes) sec.nonce).address) ∈
      (eval H (preludeProgram14m d s.publicInput)).1)
    (h3eq :
      let r := eval H (preludeProgram14m d s.publicInput)
      let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
      r.1 ++ (eval H (afterPrelude314m d s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum r)).1 =
        (eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum)).1)
    (h3snd :
      let r := eval H (preludeProgram14m d s.publicInput)
      let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
      (eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum)).2 =
        (eval H (afterPrelude314m d s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum r)).2)
    (hpm4_some :
      let r := eval H (preludeProgram14m d s.publicInput)
      let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
      prefixMaterial4 d s.publicInput
        (r.1 ++ (eval H (afterPrelude314m d s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum r)).1)
        s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum =
        some (restrictMaterial4 ⟨s.publicInput, s.variant, d.witness, ready, sem⟩))
    (hpm4_4 :
      let r := eval H (preludeProgram14m d s.publicInput)
      let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
      prefixMaterial4 d s.publicInput
        (eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4)).1
        s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum =
        some (restrictMaterial4 ⟨s.publicInput, s.variant, d.witness, ready, sem⟩))
    (onTerminal : Program Bytes State O)
    (onExtra : QM31 → QM31 → List Q4 → Program Bytes State O)
    (onEq : QM31 → QM31 → (Fin 10 → QM31) → QM31 → QM31 → Program Bytes State O)
    (onQEx : Program Bytes State O)
    (onChal : AttemptChallenge → Program Bytes State O) :
    let r := eval H (preludeProgram14m d s.publicInput)
    let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
    let q := eval H (afterPrelude614m d s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4 (backbone21 s).arith5 r)
    let m4 : Material4 := restrictMaterial4 ⟨s.publicInput, s.variant, d.witness, ready, sem⟩
    let cols4 := (backbone21 s).arith4.columns m4
    let cur0 := initialCursor4 (backbone21 s).arith4 cols4 sem
    (eval H (sumcheckStaged (backbone21 s).arith4 cols4 sem s.publicInput
      (fun why al _ => match why with | .extraMask _ => onExtra (realRep sem.lambda) (realRep sem.chi) al | _ => onTerminal)
      (fun curSc =>
        let alphaVec : Fin 10 → QM31 := fun i => realRep (curSc.alpha.getD i.val PVSim.Semantic.zero)
        let p25 := ((backbone21 s).arith4.encodeClaims ((backbone21 s).arith4.claimsRecord cols4 curSc.alpha)).1
        .ask (AspisRR.Repaired.frameAddress s.publicInput (.semantic curSc.state 25 4 p25)) fun a25 =>
        .ask (bytes a25 ++ [1]) fun b25 =>
        .ask (bytes a25 ++ [2]) fun c25 =>
        let t0 := realRep (PVSim.Semantic.sample b25)
        let z0 := circleSample4 false b25
        let p26 := ((backbone21 s).arith4.encodeEndpoint ((backbone21 s).arith4.endpointRecord cols4 z0)).1
        .ask (AspisRR.Repaired.frameAddress s.publicInput (.semantic c25 26 5 p26)) fun a26 =>
        .ask (bytes a26 ++ [1]) fun b26 =>
        .ask (bytes a26 ++ [2]) fun c26 =>
        let t1 := realRep (PVSim.Semantic.sample b26)
        let z1 := circleSample4 true b26
        if decide (z0 = z1) then onEq (realRep sem.lambda) (realRep sem.chi) alphaVec t0 t1
        else
          let mat5 : Material5 := restrictMaterial5 ⟨m4, curSc.alpha, z0, z1⟩
          openingStaged (backbone21 s).arith5 mat5 s.publicInput s.variant c26 (nonceId d.coins.1) ctx sec.saltSeed
            onTerminal onQEx
            (fun g k al0 al1 pos =>
              let qEmb : Fin 22 ↪ Fin (4 * 65536) :=
                if h : pos.length = 22 ∧ pos.Nodup ∧ (∀ v ∈ pos, v < 4 * 65536) then
                  { toFun := fun i => ⟨pos[i.val]'(by omega), h.2.2 _ (List.getElem_mem _)⟩
                    inj' := fun i j hij => by
                      apply Fin.ext
                      exact (List.Nodup.getElem_inj_iff h.2.1).mp (congrArg Fin.val hij) }
                else defaultQueries
              onChal ⟨realRep sem.lambda, realRep sem.chi, alphaVec, t0, t1, g, k, al0, al1, qEmb⟩))
      10 0 cur0)).2 =
      match q.2.priorResult.cut with
      | .sumcheck (.extraMask _) =>
        match q.2.priorResult.sumcheck with
        | some sc => (eval H (onExtra (realRep sem.lambda) (realRep sem.chi) sc.cursor.alpha)).2
        | none => (eval H onTerminal).2
      | .equalCirclePoints =>
        match q.2.priorResult.sumcheck, q.2.priorResult.circle with
        | some sc, some circ =>
          match circ.rows[0]?, circ.rows[1]? with
          | some r25, some r26 =>
            (eval H (onEq (realRep sem.lambda) (realRep sem.chi)
              (fun i => realRep (sc.cursor.alpha.getD i.val PVSim.Semantic.zero))
              (realRep (PVSim.Semantic.sample r25.squeezed))
              (realRep (PVSim.Semantic.sample r26.squeezed)))).2
          | _, _ => (eval H onTerminal).2
        | _, _ => (eval H onTerminal).2
      | .success =>
        match q.2.opening with
        | some op =>
          match op.cut with
          | .queryExhausted => (eval H onQEx).2
          | .success =>
            match q.2.priorResult.sumcheck, q.2.priorResult.circle with
            | some sc, some circ =>
              match extractChallenge21 sem sc circ op with
              | some ch => (eval H (onChal ch)).2
              | none => (eval H onTerminal).2
            | _, _ => (eval H onTerminal).2
          | _ => (eval H onTerminal).2
        | none => (eval H onTerminal).2
      | _ => (eval H onTerminal).2 := by
  intro r pad q m4 cols4 cur0
  have hfa_ch : ∀ a : State, frameAddress s.publicInput (.challenge a) = bytes a ++ [1] := fun _ => rfl
  have hfa_ad : ∀ a : State, frameAddress s.publicInput (.advance a) = bytes a ++ [2] := fun _ => rfl
  let p3 := (r.1 ++ (eval H (afterPrelude314m d s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum r)).1,
    (eval H (afterPrelude314m d s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum r)).2)
  change prefixMaterial4 d s.publicInput p3.1 s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum = some m4 at hpm4_some
  change prefixMaterial4 d s.publicInput
    (eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4)).1
    s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum = some m4 at hpm4_4
  change r.1 ++ (eval H (afterPrelude314m d s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum r)).1 =
    (eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum)).1 at h3eq
  change (eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum)).2 =
    (eval H (afterPrelude314m d s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum r)).2 at h3snd
  have hq_unfold : q.2 =
      (eval H (afterPrefix6 (backbone21 s).arith5 d s.publicInput s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum
        (p3.1 ++ (eval H (afterPrefix4 (backbone21 s).arith4 d s.publicInput s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum p3)).1,
         (eval H (afterPrefix4 (backbone21 s).arith4 d s.publicInput s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum p3)).2))).2 := by
    simp [q, afterPrelude614m, eval_bind, record_eval, p3]
  have hq4_eq : (eval H (afterPrefix4 (backbone21 s).arith4 d s.publicInput s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum p3)).2 =
      (eval H (suffixCode4 (backbone21 s).arith4 cols4 sem s.publicInput p3.2)).2 := by
    unfold afterPrefix4; rw [hpm4_some]; rfl
  have hsc_cut_eq : ∀ (r4 : Result4),
      (eval H (afterPrefix6 (backbone21 s).arith5 d s.publicInput s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum
        (p3.1 ++ (eval H (afterPrefix4 (backbone21 s).arith4 d s.publicInput s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum p3)).1, r4))).2.priorResult = r4 := by
    intro r4; unfold afterPrefix6; split <;> simp [eval_bind, eval]
  dsimp only [cur0]
  rw [sumcheckStaged_eval_eq, hq_unfold, hsc_cut_eq, hq4_eq]
  unfold suffixCode4
  simp only [eval_bind]
  let sc4 := (eval H (sumcheckCode (backbone21 s).arith4 cols4 sem s.publicInput 10 0 (initialCursor4 (backbone21 s).arith4 cols4 sem))).2
  cases hcut : sc4.cut with
  | some why =>
    cases why <;> simp [finishSum4, eval]
  | none =>
    simp only [eval_bind, eval, finishCircle4, circleCode, rowCode4, hfa_ch, hfa_ad, decide_eq_true_eq]
    split_ifs with h1 h2 h3
    · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ]
    · exact absurd (@decide_eq_true _ _ h1) h2
    · exact absurd (of_decide_eq_true h3) h1
    · let p25 := ((backbone21 s).arith4.encodeClaims ((backbone21 s).arith4.claimsRecord cols4 sc4.cursor.alpha)).1
      let a25 := H (frameAddress s.publicInput (.semantic sc4.cursor.state 25 4 p25))
      let b25 := H (bytes a25 ++ [1])
      let c25 := H (bytes a25 ++ [2])
      let z0_4 := circleSample4 false b25
      let p26 := ((backbone21 s).arith4.encodeEndpoint ((backbone21 s).arith4.endpointRecord cols4 z0_4)).1
      let a26 := H (frameAddress s.publicInput (.semantic c25 26 5 p26))
      let b26 := H (bytes a26 ++ [1])
      let c26 := H (bytes a26 ++ [2])
      let z1_4 := circleSample4 true b26
      let m5 : Material5 := restrictMaterial5 ⟨m4, sc4.cursor.alpha, z0_4, z1_4⟩
      have hom_eq : ∀ (circ : CircleResult4),
          openingMaterial6 d s.publicInput
            (p3.1 ++ (eval H (afterPrefix4 (backbone21 s).arith4 d s.publicInput s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum p3)).1)
            s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum
            { priorCall := p3.2, sumcheck := some sc4, circle := some circ, cut := .success } =
            some (restrictMaterial5 ⟨m4, sc4.cursor.alpha, circ.z0, circ.z1⟩, ctx, sec.saltSeed, circ.state) := by
        intro circ
        have h4eq : p3.1 ++ (eval H (afterPrefix4 (backbone21 s).arith4 d s.publicInput s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum p3)).1 =
            (eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4)).1 := by
          simp only [honestCode4, eval_bind, record_eval]
          dsimp only [p3]
          rw [h3eq, ← h3snd]
        unfold openingMaterial6
        simp only [hsec, h4eq, hpm4_4]
        have hpf_mem : ((ExtraFrame.statement s.publicInput.pubBytes).address, H s.publicInput.pubBytes) ∈
            (eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4)).1 := by
          rw [← h4eq]
          exact List.mem_append_left _ (List.mem_append_left _ hpf_r)
        have hbf_mem : ((ExtraFrame.precommit s.publicInput.pubBytes s.variant (H s.publicInput.pubBytes) sec.nonce).address,
            H (ExtraFrame.precommit s.publicInput.pubBytes s.variant (H s.publicInput.pubBytes) sec.nonce).address) ∈
            (eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4)).1 := by
          rw [← h4eq]
          exact List.mem_append_left _ (List.mem_append_left _ hbf_r)
        have hpf_ans := received_answer8 H _ _ hpf_mem
        have hbf_ans := received_answer8 H _ _ hbf_mem
        simp only [hd_var, hpf_ans, hbf_ans, hctx]
      unfold afterPrefix6
      dsimp only [sc4] at hom_eq
      rw [hom_eq]
      dsimp only
      simp only [eval_bind, eval, hd_var]
      rw [openingStaged_eval_eq]
      cases hop : (eval H (openingCode (backbone21 s).arith5 m5 s.publicInput s.variant c26 (nonceId d.coins.1) ctx sec.saltSeed)).2.cut with
      | queryExhausted => rfl
      | variant => rfl
      | weightsAllocation => rfl
      | evaluationAllocation => rfl
      | success =>
        have hop_eq := openingCode_eval (backbone21 s).arith5 m5 s.publicInput H s.variant c26 (nonceId d.coins.1) ctx sec.saltSeed
        have hop_snd := congrArg Prod.snd hop_eq
        dsimp only [m5, z0_4, z1_4, b25, c25, a25, p25, b26, c26, a26, p26, sc4] at hop hop_snd
        rw [hop_snd] at hop ⊢
        unfold closedOpening6 at hop ⊢
        split_ifs at hop ⊢
        · simp [emptyOpening6] at hop
        · dsimp only at hop ⊢
          cases hwa : (backbone21 s).arith5.weights _ _ with
          | none => rw [hwa] at hop; simp [emptyOpening6] at hop
          | some w5 =>
            rw [hwa] at hop; dsimp only at hop ⊢
            cases hev5 : (backbone21 s).arith5.evaluate _ with
            | none => rw [hev5] at hop; simp [emptyOpening6] at hop
            | some word5 =>
              rw [hev5] at hop; dsimp only at hop ⊢
              cases hqo : (queryAnswers5 H _ _).outcome with
              | exhausted pos => rw [hqo] at hop; simp at hop
              | accepted pos st =>
                rw [hqo] at hop
                dsimp only at hop ⊢
                have hprops := queryAnswers5_accepted_props H _ _ pos st hqo
                simp only [extractChallenge21, List.cons_append, List.nil_append,
                  List.getElem?_cons_zero, List.getElem?_cons_succ, hqo, dif_pos hprops]

/-- Post-prelude pointwise correspondence between `postPreludeStaged` and the real `attemptCode21`
evaluation, with `d`, `ready`, `ctx`, `sec` kept as explicit parameters so `treeCode ... 18` and
`c2Code3 ... 18` match syntactically without kernel unfolding. -/
private theorem postPreludeStaged_eval_core {C D O : Type} (H : Hash) (s : CallInputs21 C D)
    (d : AttemptData) (sec : Secrets) (ready : Ready) (ctx : Context)
    (hd_var : d.variant = s.variant)
    (hsec : getSecrets d.coins d.available = .ok sec)
    (hr2_acc : (eval H (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome = .Accepted ready)
    (hctx : ctx = ⟨H s.publicInput.pubBytes,
      H (ExtraFrame.precommit s.publicInput.pubBytes s.variant (H s.publicInput.pubBytes) sec.nonce).address,
      sec.nonce⟩)
    (hpf_r : ((ExtraFrame.statement s.publicInput.pubBytes).address, H s.publicInput.pubBytes) ∈
      (eval H (preludeProgram14m d s.publicInput)).1)
    (hbf_r : ((ExtraFrame.precommit s.publicInput.pubBytes s.variant (H s.publicInput.pubBytes) sec.nonce).address,
      H (ExtraFrame.precommit s.publicInput.pubBytes s.variant (H s.publicInput.pubBytes) sec.nonce).address) ∈
      (eval H (preludeProgram14m d s.publicInput)).1)
    (onTerminal : Program Bytes State O)
    (onPole : QM31 → QM31 → Program Bytes State O)
    (onExtra : QM31 → QM31 → List Q4 → Program Bytes State O)
    (onEq : QM31 → QM31 → (Fin 10 → QM31) → QM31 → QM31 → Program Bytes State O)
    (onQEx : Program Bytes State O)
    (onChal : AttemptChallenge → Program Bytes State O) :
    let r := eval H (preludeProgram14m d s.publicInput)
    let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
    let q := eval H (afterPrelude614m d s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4 (backbone21 s).arith5 r)
    let p := (eval H (prefixExecution9 d s.publicInput s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum)).2
    (eval H (postPreludeStaged s d.witness ready (nonceId d.coins.1) ctx sec.saltSeed
      (lastState3 (eval H (treeCode s.publicInput (input (nonceId d.coins.1) ready) 18)).2) pad
      onTerminal onPole onExtra onEq onQEx onChal)).2 =
      match p.1.outcome, p.2 with
      | .Rejected _, _ => (eval H onTerminal).2
      | .Accepted _, none => (eval H onTerminal).2
      | .Accepted _, some run =>
        match run.outcome with
        | .stopped (.helper .activePole) =>
          let tree := (eval H (treeCode s.publicInput (input (nonceId d.coins.1) (match p.1.outcome with | .Accepted rd => rd | _ => ⟨fun _ => [], fun _ => zero, fun _ => zero, [], []⟩)) 18)).2
          let z0 := (eval H (stepCode3 s.publicInput (lastState3 tree) 0 0 [])).2
          let z1 := (eval H (stepCode3 s.publicInput z0.state 1 0 [])).2
          (eval H (onPole (realRep z0.value) (realRep z1.value))).2
        | .stopped _ => (eval H onTerminal).2
        | .success sem =>
          match q.2.priorResult.cut with
          | .sumcheck (.extraMask _) =>
            match q.2.priorResult.sumcheck with
            | some sc => (eval H (onExtra (realRep sem.lambda) (realRep sem.chi) sc.cursor.alpha)).2
            | none => (eval H onTerminal).2
          | .equalCirclePoints =>
            match q.2.priorResult.sumcheck, q.2.priorResult.circle with
            | some sc, some circ =>
              match circ.rows[0]?, circ.rows[1]? with
              | some r25, some r26 =>
                (eval H (onEq (realRep sem.lambda) (realRep sem.chi)
                  (fun i => realRep (sc.cursor.alpha.getD i.val PVSim.Semantic.zero))
                  (realRep (PVSim.Semantic.sample r25.squeezed))
                  (realRep (PVSim.Semantic.sample r26.squeezed)))).2
              | _, _ => (eval H onTerminal).2
            | _, _ => (eval H onTerminal).2
          | .success =>
            match q.2.opening with
            | some op =>
              match op.cut with
              | .queryExhausted => (eval H onQEx).2
              | .success =>
                match q.2.priorResult.sumcheck, q.2.priorResult.circle with
                | some sc, some circ =>
                  match extractChallenge21 sem sc circ op with
                  | some ch => (eval H (onChal ch)).2
                  | none => (eval H onTerminal).2
                | _, _ => (eval H onTerminal).2
              | _ => (eval H onTerminal).2
            | none => (eval H onTerminal).2
          | _ => (eval H onTerminal).2 := by
  intro r pad q p
  have h3eq : r.1 ++ (eval H (afterPrelude314m d s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum r)).1 =
      (eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum)).1 := by
    simp only [honestCode3, preludeProgram14m, afterPrelude314m, eval_bind, record_eval, r]
    cases (eval H (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome <;>
      simp [eval_bind, eval]
  have hpm4_eq : prefixMaterial4 d s.publicInput
      (r.1 ++ (eval H (afterPrelude314m d s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum r)).1)
      s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum =
      match (eval H (semanticCode s.publicInput (nonceId d.coins.1) d.coins r.2.store ready
        (lastState3 (eval H (treeCode s.publicInput (input (nonceId d.coins.1) ready) 18)).2)
        (r.2.trace.map EEvent.read ++ (eval H (treeCode s.publicInput (input (nonceId d.coins.1) ready) 18)).2.events.map
          (fun e => .structured (relocate r.2.trace.length e)))
        s.helper (PVSim.Semantic.applyPadding pad) (backbone21 s).encodeC2 (backbone21 s).maskSum)).2.outcome with
      | .stopped _ => none
      | .success sem => some (restrictMaterial4 ⟨s.publicInput, s.variant, d.witness, ready, sem⟩) := by
    rw [h3eq]
    have hrec := received_subprogram9 H (prefixExecution9 d s.publicInput s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum)
      (honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum)
      (fun av hav => by rw [← prefixExecution9_trace d s.publicInput s.history H s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum]; exact hav)
    have h1 : (eval (received (eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum)).1)
        (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2 =
        (eval H (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2 :=
      congrArg Prod.snd (received_subprogram9 H
        (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store)
        (honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum)
        (fun av hav => by simp only [honestCode3, preludeProgram14m, eval_bind, record_eval]; exact List.mem_append_left _ hav))
    have hpe := congrArg Prod.snd hrec
    simp only [prefixExecution9, eval_bind, h1, hr2_acc, eval, Prod.mk.injEq, Option.some.injEq] at hpe
    have h2 := hpe.2
    unfold prefixMaterial4
    simp only [h1, hr2_acc, h2, r, preludeProgram14m]
    simp only [hd_var]
    rfl
  have hfa_ch : ∀ a : State, frameAddress s.publicInput (.challenge a) = bytes a ++ [1] := fun _ => rfl
  have hfa_ad : ∀ a : State, frameAddress s.publicInput (.advance a) = bytes a ++ [2] := fun _ => rfl
  dsimp only [p]
  simp only [prefixExecution9, eval_bind, hr2_acc]
  unfold postPreludeStaged
  dsimp only
  simp only [eval, eval_bind, semanticCode, stepCode3, hfa_ch, hfa_ad, hr2_acc]
  cases hhlp : s.helper _ _ with
  | error err =>
    cases err with
    | activePole => simp [eval, eval_bind, stepCode3, hfa_ch, hfa_ad, hr2_acc]
    | publicError => simp [eval, eval_bind, stepCode3, hfa_ch, hfa_ad, hr2_acc]
  | ok raw =>
    dsimp only
    cases hpd : PVSim.Semantic.applyPadding pad raw with
    | error _ => simp [eval, eval_bind, stepCode3, hfa_ch, hfa_ad, hr2_acc]
    | ok hs =>
      dsimp only
      by_cases hlen : hs.length ≠ 1024
      · simp [hlen, eval, eval_bind, stepCode3, hfa_ch, hfa_ad, hr2_acc]
      · by_cases hsum : PVSim.Semantic.sum hs ≠ PVSim.Semantic.zero
        · simp [hlen, hsum, eval, eval_bind, stepCode3, hfa_ch, hfa_ad, hr2_acc]
        · simp only [hlen, hsum, ↓reduceIte, eval_bind, eval]
          let s0 := lastState3 (eval H (treeCode s.publicInput (input (nonceId d.coins.1) ready) 18)).2
          let sem := semanticSuccessOf s.publicInput H (nonceId d.coins.1) ready s0 (backbone21 s).encodeC2 (backbone21 s).maskSum hs
          have h3snd : (eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum)).2 =
              (eval H (afterPrelude314m d s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum r)).2 := by
            simp only [honestCode3, preludeProgram14m, afterPrelude314m, eval_bind, record_eval, r]
            cases (eval H (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome <;>
              simp [eval_bind, eval]
          have hpm4_some : prefixMaterial4 d s.publicInput
              (r.1 ++ (eval H (afterPrelude314m d s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum r)).1)
              s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum =
              some (restrictMaterial4 ⟨s.publicInput, s.variant, d.witness, ready, sem⟩) := by
            rw [hpm4_eq, semanticCode_eval_success s.publicInput H (nonceId d.coins.1) d.coins r.2.store ready s0 _
              s.helper (PVSim.Semantic.applyPadding pad) (backbone21 s).encodeC2 (backbone21 s).maskSum raw hs hhlp hpd hlen hsum]
          have hpm4_4 : prefixMaterial4 d s.publicInput
              (eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4)).1
              s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum =
              some (restrictMaterial4 ⟨s.publicInput, s.variant, d.witness, ready, sem⟩) := by
            have hrec4 := received_subprogram9 H (prefixExecution9 d s.publicInput s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum)
              (honestCode4 (fun _ : Unit => d) () s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4)
              (fun av hav => by
                rw [prefixExecution9_trace d s.publicInput s.history H s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum] at hav
                simp only [honestCode4, eval_bind, record_eval]
                exact List.mem_append_left _ hav)
            have h1_4 : (eval (received (eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4)).1)
                (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2 =
                (eval H (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2 :=
              congrArg Prod.snd (received_subprogram9 H
                (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store)
                (honestCode4 (fun _ : Unit => d) () s.publicInput s.history s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4)
                (fun av hav => by
                  simp only [honestCode4, honestCode3, preludeProgram14m, eval_bind, record_eval]
                  exact List.mem_append_left _ (List.mem_append_left _ hav)))
            have hpe := congrArg Prod.snd hrec4
            simp only [prefixExecution9, eval_bind, h1_4, hr2_acc, eval, Prod.mk.injEq, Option.some.injEq] at hpe
            have h2 := hpe.2
            unfold prefixMaterial4
            simp only [h1_4, hr2_acc]
            rw [h2, semanticCode_eval_success s.publicInput H (nonceId d.coins.1) d.coins _ ready s0 _
              s.helper (PVSim.Semantic.applyPadding pad) (backbone21 s).encodeC2 (backbone21 s).maskSum raw hs hhlp hpd hlen hsum]
            simp only [hd_var]
            rfl
          rw [semanticSuccessOf_eq s.publicInput H (nonceId d.coins.1) ready s0 (backbone21 s).encodeC2 (backbone21 s).maskSum hs]
          exact afterSemanticStaged_eval_core H s d sec ready ctx sem hd_var hsec hctx hpf_r hbf_r
            h3eq h3snd hpm4_some hpm4_4 onTerminal onExtra onEq onQEx onChal

/-- Helper: shared pointwise correspondence between `attemptCode21` and `attemptStaged21`
for BOTH refusal (`attemptCode21_eval_refused_eq_staged`) and general event `B`
(`attemptDrawsIn21_eval_eq_staged`). -/
private theorem attempt_eval_core {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (store : Store) :
    let b := backbone21 s
    let d := attemptData7 b.data k store
    let r := eval H (preludeProgram14m d s.publicInput)
    let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
    let q := eval H (afterPrelude614m d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5 r)
    let p := prefixRun7 d s.publicInput (r.1 ++ q.1) s.helper pad b.encodeC2 b.maskSum
    (∀ (O : Type) (onTerminal onMask onD : Program Bytes State O)
      (onPole : QM31 → QM31 → Program Bytes State O)
      (onExtra : QM31 → QM31 → List Q4 → Program Bytes State O)
      (onEq : QM31 → QM31 → (Fin 10 → QM31) → QM31 → QM31 → Program Bytes State O)
      (onQEx : Program Bytes State O)
      (onChal : AttemptChallenge → Program Bytes State O),
      (eval H (attemptStaged21 s k store onTerminal onMask onD onPole onExtra onEq onQEx onChal)).2 =
        match p.1.outcome, p.2 with
        | .Rejected .maskExhausted, _ => (eval H onMask).2
        | .Rejected .dExhausted, _ => (eval H onD).2
        | .Rejected _, _ => (eval H onTerminal).2
        | .Accepted _, none => (eval H onTerminal).2
        | .Accepted _, some run =>
          match run.outcome with
          | .stopped (.helper .activePole) =>
            let tree := (eval H (treeCode s.publicInput (input (nonceId d.coins.1) (match p.1.outcome with | .Accepted rd => rd | _ => ⟨fun _ => [], fun _ => zero, fun _ => zero, [], []⟩)) 18)).2
            let z0 := (eval H (stepCode3 s.publicInput (lastState3 tree) 0 0 [])).2
            let z1 := (eval H (stepCode3 s.publicInput z0.state 1 0 [])).2
            (eval H (onPole (realRep z0.value) (realRep z1.value))).2
          | .stopped _ => (eval H onTerminal).2
          | .success sem =>
            match q.2.priorResult.cut with
            | .sumcheck (.extraMask _) =>
              match q.2.priorResult.sumcheck with
              | some sc => (eval H (onExtra (realRep sem.lambda) (realRep sem.chi) sc.cursor.alpha)).2
              | none => (eval H onTerminal).2
            | .equalCirclePoints =>
              match q.2.priorResult.sumcheck, q.2.priorResult.circle with
              | some sc, some circ =>
                match circ.rows[0]?, circ.rows[1]? with
                | some r25, some r26 =>
                  (eval H (onEq (realRep sem.lambda) (realRep sem.chi)
                    (fun i => realRep (sc.cursor.alpha.getD i.val PVSim.Semantic.zero))
                    (realRep (PVSim.Semantic.sample r25.squeezed))
                    (realRep (PVSim.Semantic.sample r26.squeezed)))).2
                | _, _ => (eval H onTerminal).2
              | _, _ => (eval H onTerminal).2
            | .success =>
              match q.2.opening with
              | some op =>
                match op.cut with
                | .queryExhausted => (eval H onQEx).2
                | .success =>
                  match q.2.priorResult.sumcheck, q.2.priorResult.circle with
                  | some sc, some circ =>
                    match extractChallenge21 sem sc circ op with
                    | some ch => (eval H (onChal ch)).2
                    | none => (eval H onTerminal).2
                  | _, _ => (eval H onTerminal).2
                | _ => (eval H onTerminal).2
              | none => (eval H onTerminal).2
            | _ => (eval H onTerminal).2) := by
  intro b d r pad q p O onTerminal onMask onD onPole onExtra onEq onQEx onChal
  -- Step 1: Identify `p = prefixRun7 ...` with `eval H (prefixExecution9 ...)` via `prefixRun7_identification9`!
  have hd_var : d.variant = s.variant := rfl
  have hd_store : d.store = store := rfl
  have hsix : (r.1 ++ q.1, q.2) = eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
      s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5) := by
    change (r.1 ++ q.1, q.2) = eval H (honestCode6 (fun _ : Unit => d) () b.publicInput b.history
      b.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5)
    rw [honestCode6_factor14m H b d pad]
    simp only [eval_bind, record_eval, r, q, b, d, backbone21]
  have hp_eq : p = (eval H (prefixExecution9 d s.publicInput s.helper pad b.encodeC2 b.maskSum)).2 := by
    have h1 : r.1 ++ q.1 = (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
        s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5)).1 := congrArg Prod.fst hsix
    dsimp only [p]; rw [h1]
    exact prefixRun7_identification9 d s.publicInput s.history H s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5
  -- Step 2: Unfold `preludeCode_eval` on `r` (passing `d.variant`, `d.store` directly so `r` matches syntactically!)
  have hr_eval : r = (reads H (prelude ⟨s.publicInput, s.variant⟩ d.witness d.coins H (eraseEncoder d.encoder) d.available store).trace,
      finiteResult (prelude ⟨s.publicInput, s.variant⟩ d.witness d.coins H (eraseEncoder d.encoder) d.available store)) := by
    have h0 := preludeCode_eval H ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store
    conv_rhs at h0 => rw [hd_var, hd_store]
    exact h0
  unfold attemptStaged21
  dsimp only
  rw [hp_eq]
  simp only [prefixExecution9, eval_bind, eval, preludeProgram14m] at hr_eval ⊢
  unfold prelude at hr_eval
  dsimp only at hr_eval
  cases hsec : getSecrets d.coins d.available with
  | error os =>
    simp only [hsec] at hr_eval
    have hr2 : (eval H (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome =
        .Rejected (if os then .entropyOS else .entropyZero) := by
      have h2 := congrArg Prod.snd hr_eval
      change (eval H (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2 = _ at h2
      rw [h2]; simp [finiteResult, finiteOutcome]
    simp only [hr2, eval]
    cases os <;> rfl
  | ok sec =>
    simp only [hsec] at hr_eval
    simp only [eval]
    have hst_addr : (ExtraFrame.statement s.publicInput.pubBytes).address = s.publicInput.pubBytes := rfl
    rw [hst_addr]
    cases hres : reserve (H s.publicInput.pubBytes) sec.nonce store with
    | none =>
      have hres' : reserve (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce store = none := hres
      simp only [hres'] at hr_eval
      have hr2 : (eval H (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome =
          .Rejected .reservation := by
        have h2 := congrArg Prod.snd hr_eval
        change (eval H (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2 = _ at h2
        rw [h2]; simp [finiteResult, finiteOutcome]
      simp only [hr2, eval]
    | some ns =>
      have hres' : reserve (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce store = some ns := hres
      simp only [hres'] at hr_eval
      simp only [eval_bind, streamCode_eval, eval]
      unfold material at hr_eval
      simp only [answer, hst_addr] at hr_eval
      cases hms : (PVSim.Prelude.stream H false (H (maskFrame ⟨H s.publicInput.pubBytes,
          H (ExtraFrame.precommit s.publicInput.pubBytes s.variant (H s.publicInput.pubBytes) sec.nonce).address,
          sec.nonce⟩ sec.root).address) 21345 initial).value with
      | none =>
        rw [hms] at hr_eval
        have hr2 : (eval H (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome =
            .Rejected .maskExhausted := by
          have h2 := congrArg (fun v => v.2.outcome) hr_eval
          simpa [r, preludeProgram14m, finiteResult, finiteOutcome] using h2
        simp only [hr2, eval]
      | some ms =>
        rw [hms] at hr_eval
        simp only [eval_bind, streamCode_eval, eval]
        cases hds : (PVSim.Prelude.stream H true (H (ExtraFrame.dSeed
            (H (bindingFrame ⟨H s.publicInput.pubBytes,
              H (ExtraFrame.precommit s.publicInput.pubBytes s.variant (H s.publicInput.pubBytes) sec.nonce).address,
              sec.nonce⟩).address)
            (H (PVSim.Prelude.sourceFrame ⟨H s.publicInput.pubBytes,
              H (ExtraFrame.precommit s.publicInput.pubBytes s.variant (H s.publicInput.pubBytes) sec.nonce).address,
              sec.nonce⟩ sec.root).address)).address) 4096 initial).value with
        | none =>
          rw [hds] at hr_eval
          have hr2 : (eval H (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome =
              .Rejected .dExhausted := by
            have h2 := congrArg (fun v => v.2.outcome) hr_eval
            simpa [r, preludeProgram14m, finiteResult, finiteOutcome] using h2
          simp only [hr2, eval]
        | some ds =>
          rw [hds] at hr_eval
          let ctx : Context := ⟨H s.publicInput.pubBytes,
            H (ExtraFrame.precommit s.publicInput.pubBytes s.variant (H s.publicInput.pubBytes) sec.nonce).address,
            sec.nonce⟩
          let payload := eraseEncoder d.encoder d.witness ⟨ms⟩ ds
          let ready : Ready := ⟨payload,
            finiteSalts (fun i => answer H (saltFrame H ctx sec.saltSeed 0x71 i)) (2 ^ 18),
            finiteSalts (fun i => answer H (saltFrame H ctx sec.saltSeed 0xf1 i)) (2 ^ 18), ms, ds⟩
          have hc1_eq : answerAt (H (ExtraFrame.salt (H (bindingFrame ctx).address) sec.nonce 0x71 0 sec.saltSeed).address ::
              ((List.range' 1 (2 ^ 18 - 1)).map fun i => answer H (saltFrame H ctx sec.saltSeed 0x71 i))) =
              finiteSalts (fun i => answer H (saltFrame H ctx sec.saltSeed 0x71 i)) (2 ^ 18) := by
            have h218 : (2 ^ 18 - 1) + 1 = 2 ^ 18 := by norm_num
            rw [← h218]
            exact finiteSalts_succ_eq_cons (fun i => answer H (saltFrame H ctx sec.saltSeed 0x71 i)) (2 ^ 18 - 1)
          have hc2_eq : answerAt ((List.range (2 ^ 18)).map fun i => answer H (saltFrame H ctx sec.saltSeed 0xf1 i)) =
              finiteSalts (fun i => answer H (saltFrame H ctx sec.saltSeed 0xf1 i)) (2 ^ 18) :=
            (finiteSalts_eq_answerAt (fun i => answer H (saltFrame H ctx sec.saltSeed 0xf1 i)) (2 ^ 18)).symm
          have hr2_acc : (eval H (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome =
              .Accepted ready := by
            have h2 := congrArg (fun v => v.2.outcome) hr_eval
            simpa [r, preludeProgram14m, finiteResult, finiteOutcome, finiteReady,
              ready, payload, ctx, answer] using h2
          have hpad_eq : pad = s.padding ⟨payload, ms, ds⟩ := by
            dsimp only [pad, selectPadding14m, padding21]
            have : r.2.outcome = .Accepted ready := hr2_acc
            rw [this]; rfl
          -- Rewrite staged prelude directly via `staged_c1_start_eq` (zero `rightSiblingsCode 18` unfolding!)
          have hpf_r : ((ExtraFrame.statement s.publicInput.pubBytes).address, H s.publicInput.pubBytes) ∈ r.1 := by
            rw [congrArg Prod.fst hr_eval]
            unfold reads
            rw [List.cons_append, List.map_cons]
            exact List.mem_cons_self ..
          have hbf_r : ((ExtraFrame.precommit s.publicInput.pubBytes s.variant (H s.publicInput.pubBytes) sec.nonce).address,
              H (ExtraFrame.precommit s.publicInput.pubBytes s.variant (H s.publicInput.pubBytes) sec.nonce).address) ∈ r.1 := by
            rw [congrArg Prod.fst hr_eval]
            unfold reads
            rw [List.cons_append, List.cons_append, List.map_cons, List.map_cons]
            exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          simp only [eval_bind, eval, saltsCode_eval]
          dsimp only [ctx] at hc1_eq hc2_eq
          rw [staged_c1_start_eq s.publicInput H (nonceId d.coins.1) _ ms ds
            (finiteSalts (fun i => answer H (saltFrame H ctx sec.saltSeed 0xf1 i)) (2 ^ 18))]
          rw [hc1_eq, hc2_eq, ← hpad_eq]
          have hpost := postPreludeStaged_eval_core H s d sec ready ctx hd_var hsec hr2_acc rfl hpf_r hbf_r
            onTerminal onPole onExtra onEq onQEx onChal
          dsimp only at hpost
          simp only [prefixExecution9, eval_bind, eval, hr2_acc] at hpost ⊢
          exact hpost

/-- **Exact Pointwise `eval H` Equivalence for `attemptCode21` Refusal**:
under `s.traceGuard = realModelTraceGuard`, `s.guard4 = realModelGuard4`, and
`s.publicCheck = realModelNonDegenerateCheck`, `attemptCode21 s k store` refuses iff
`attemptStaged21_refusal s k store` returns `true`, for EVERY oracle `H : Bytes → State`. -/
theorem attemptCode21_eval_refused_eq_staged {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (store : Store)
    (htg : s.traceGuard = ManySpend.Quick.realModelTraceGuard)
    (hg4 : s.guard4 = ManySpend.Quick.realModelGuard4)
    (hnd : s.publicCheck = ManySpend.Quick.realModelNonDegenerateCheck) :
    isRefused21 (eval H (attemptCode21 s k store)).2 =
      (eval H (attemptStaged21_refusal s k store)).2 := by
  have hcore := attempt_eval_core H s k store Bool
    (.done false) (.done true) (.done true)
    (fun _ _ => .done true) (fun _ _ _ => .done true) (fun _ _ _ _ _ => .done true) (.done true)
    (fun x =>
      let ch := toRealPublicChallenges7 x
      .done (decide (ManySpend.Quick.realModelTraceGuard ch = false ∨
                     ManySpend.Quick.realModelGuard4 ch = false ∨
                     ManySpend.Quick.realModelNonDegenerateCheck ch = false)))
  unfold attemptStaged21_refusal
  rw [hcore]
  simp only [attemptCode21, finishAttempt21, eval_bind, record_eval, eval, List.append_nil]
  set b := backbone21 s
  set d := attemptData7 b.data k store
  set r := eval H (preludeProgram14m d s.publicInput)
  set pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
  set q := eval H (afterPrelude614m d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5 r)
  set p := prefixRun7 d s.publicInput (r.1 ++ q.1) s.helper pad b.encodeC2 b.maskSum
  have hp_id : p = (eval H (prefixExecution9 d s.publicInput s.helper pad b.encodeC2 b.maskSum)).2 := by
    have hsix : (r.1 ++ q.1, q.2) = eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
        s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5) := by
      change (r.1 ++ q.1, q.2) = eval H (honestCode6 (fun _ : Unit => d) () b.publicInput b.history
        b.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5)
      rw [honestCode6_factor14m H b d pad]
      simp only [eval_bind, record_eval, r, q, b, d, backbone21]
    have h1 : r.1 ++ q.1 = (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
        s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5)).1 := congrArg Prod.fst hsix
    change prefixRun7 d s.publicInput (r.1 ++ q.1) s.helper pad b.encodeC2 b.maskSum = _
    rw [h1]
    exact prefixRun7_identification9 d s.publicInput s.history H s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5
  change isRefused21 ⟨p.1.store, _⟩ = _
  cases hpo : p.1.outcome with
  | Rejected why =>
    cases why <;> simp [preludeFailure21, isRefused21, eval]
  | Accepted ready =>
    cases hp2 : p.2 with
    | none => simp [isRefused21, eval]
    | some run =>
      dsimp only
      cases hro : run.outcome with
      | stopped why =>
        dsimp only
        cases why with
        | prelude w =>
          exfalso
          have hpe2 : (eval H (prefixExecution9 d s.publicInput s.helper pad b.encodeC2 b.maskSum)).2.2 = some run :=
            hp_id ▸ hp2
          have hpe1 : (eval H (prefixExecution9 d s.publicInput s.helper pad b.encodeC2 b.maskSum)).2.1.outcome = .Accepted ready :=
            hp_id ▸ hpo
          simp only [prefixExecution9, eval_bind] at hpe1 hpe2
          cases hpr : (eval H (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome with
          | Rejected _ => simp [hpr, eval] at hpe1
          | Accepted rd =>
            simp only [hpr, eval_bind, eval, Option.some.injEq] at hpe2
            rw [← hpe2] at hro
            unfold semanticCode at hro
            simp only [eval_bind] at hro
            cases hhlp : s.helper _ _ with
            | error err =>
              rw [hhlp] at hro
              cases err <;> simp [eval] at hro
            | ok raw =>
              rw [hhlp] at hro
              dsimp only at hro
              cases hpd : PVSim.Semantic.applyPadding pad raw with
              | error _ => rw [hpd] at hro; simp [eval] at hro
              | ok hs =>
                rw [hpd] at hro
                dsimp only at hro
                split_ifs at hro <;> simp [eval_bind, eval] at hro
        | helper w => cases w <;> simp [semanticFailure21, isRefused21, eval]
        | padding => simp [semanticFailure21, isRefused21, eval]
        | helperLength => simp [semanticFailure21, isRefused21, eval]
        | helperSum => simp [semanticFailure21, isRefused21, eval]
      | success sem =>
        dsimp only
        cases hcut : q.2.priorResult.cut with
        | «prefix» => simp [isRefused21, eval]
        | sumcheck why =>
          cases why with
          | boundary _ => simp [isRefused21, eval]
          | terminal => simp [isRefused21, eval]
          | extraMask _ =>
            -- On `cut = .sumcheck (.extraMask _)`, `q.2.priorResult.sumcheck` is `some _`!
            have hsc_some : q.2.priorResult.sumcheck.isSome = true := by
              have hpr : q.2.priorResult =
                  (eval H (afterPrefix4 b.arith4 d s.publicInput s.helper pad b.encodeC2 b.maskSum
                    (r.1 ++ (eval H (afterPrelude314m d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum r)).1,
                     (eval H (afterPrelude314m d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum r)).2))).2 := by
                simp only [q, afterPrelude614m, afterPrefix6, eval_bind, record_eval]
                cases openingMaterial6 d s.publicInput _ s.helper pad b.encodeC2 b.maskSum _ <;>
                  simp [eval_bind, eval]
              rw [hpr] at hcut ⊢
              unfold afterPrefix4 at hcut ⊢
              cases hpm : prefixMaterial4 d s.publicInput _ s.helper pad b.encodeC2 b.maskSum with
              | none => rw [hpm] at hcut; simp [eval] at hcut
              | some m4 =>
                rw [hpm] at hcut
                dsimp only at hcut ⊢
                unfold suffixCode4 at hcut ⊢; simp only [eval_bind] at hcut ⊢
                cases hcu : (eval H (sumcheckCode b.arith4 _ _ s.publicInput 10 0 _)).2.cut <;>
                  (rw [hcu] at hcut; simp [finishSum4, finishCircle4, eval, eval_bind] at hcut ⊢)
            cases hsc : q.2.priorResult.sumcheck with
            | none => simp [hsc] at hsc_some
            | some sc => simp [isRefused21, eval]
        | equalCirclePoints =>
          dsimp only
          -- On `cut = .equalCirclePoints`, `sumcheck = some sc` and `circle = some circ` with `circ.rows.length = 2`!
          have hcirc_some : ∃ sc circ r25 r26,
              q.2.priorResult.sumcheck = some sc ∧ q.2.priorResult.circle = some circ ∧
              circ.rows[0]? = some r25 ∧ circ.rows[1]? = some r26 := by
            have hpr : q.2.priorResult =
                (eval H (afterPrefix4 b.arith4 d s.publicInput s.helper pad b.encodeC2 b.maskSum
                  (r.1 ++ (eval H (afterPrelude314m d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum r)).1,
                   (eval H (afterPrelude314m d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum r)).2))).2 := by
              simp only [q, afterPrelude614m, afterPrefix6, eval_bind, record_eval]
              cases openingMaterial6 d s.publicInput _ s.helper pad b.encodeC2 b.maskSum _ <;>
                simp [eval_bind, eval]
            rw [hpr] at hcut ⊢
            unfold afterPrefix4 at hcut ⊢
            cases hpm : prefixMaterial4 d s.publicInput _ s.helper pad b.encodeC2 b.maskSum with
            | none => rw [hpm] at hcut; simp [eval] at hcut
            | some m4 =>
              rw [hpm] at hcut
              dsimp only at hcut ⊢
              unfold suffixCode4 at hcut ⊢; simp only [eval_bind] at hcut ⊢
              cases hcu : (eval H (sumcheckCode b.arith4 _ _ s.publicInput 10 0 _)).2.cut with
              | some _ => rw [hcu] at hcut; simp [finishSum4, eval] at hcut
              | none =>
                rw [hcu] at hcut
                simp only [eval_bind, eval, finishCircle4, circleCode] at hcut ⊢
                exact ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
          obtain ⟨sc, circ, r25, r26, hsc, hcirc, hr0, hr1⟩ := hcirc_some
          simp [hsc, hcirc, hr0, hr1, isRefused21, eval]
        | success =>
          dsimp only
          cases hop : q.2.opening with
          | none => simp [isRefused21, eval]
          | some op =>
            dsimp only
            cases hoc : op.cut with
            | variant => simp [isRefused21, eval]
            | weightsAllocation => simp [isRefused21, eval]
            | evaluationAllocation => simp [isRefused21, eval]
            | queryExhausted => simp [isRefused21, eval]
            | success =>
              dsimp only
              -- Extract the exact shape of `sc`, `circ`, and `op` when `q.2.opening = some op` and `op.cut = .success`!
              have hshape : ∃ sc circ r25 r26 g k0 a0 a1 qr rho0 pos st,
                  q.2.priorResult.sumcheck = some sc ∧
                  q.2.priorResult.circle = some circ ∧
                  circ.rows[0]? = some r25 ∧ circ.rows[1]? = some r26 ∧
                  circ.z0 = circleSample4 false r25.squeezed ∧
                  circ.z1 = circleSample4 true r26.squeezed ∧
                  op.first = [g, k0, a0] ∧ op.second = some a1 ∧ op.queries = some qr ∧
                  op.rho = some rho0 ∧ qr.outcome = .accepted pos st ∧
                  pos.length = 22 ∧ pos.Nodup ∧ (∀ v ∈ pos, v < 4 * 65536) := by
                simp only [q, afterPrelude614m, afterPrefix6, eval_bind, record_eval] at hop hoc hcut ⊢
                cases hom : openingMaterial6 d s.publicInput _ s.helper pad b.encodeC2 b.maskSum _ with
                | none => rw [hom] at hop; simp [eval] at hop
                | some tup =>
                  rcases tup with ⟨m5, ctx, seed, st5⟩
                  rw [hom] at hop
                  simp only [eval_bind, eval, Option.some.injEq] at hop ⊢
                  subst hop
                  let p3 := (r.1 ++ (eval H (afterPrelude314m d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum r)).1,
                    (eval H (afterPrelude314m d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum r)).2)
                  have hres4 : ∃ sc circ r25 r26,
                      (eval H (afterPrefix4 b.arith4 d s.publicInput s.helper pad b.encodeC2 b.maskSum p3)).2.sumcheck = some sc ∧
                      (eval H (afterPrefix4 b.arith4 d s.publicInput s.helper pad b.encodeC2 b.maskSum p3)).2.circle = some circ ∧
                      circ.rows[0]? = some r25 ∧ circ.rows[1]? = some r26 ∧
                      circ.z0 = circleSample4 false r25.squeezed ∧
                      circ.z1 = circleSample4 true r26.squeezed := by
                    rw [hom] at hcut
                    simp only [eval_bind, eval] at hcut
                    unfold afterPrefix4 at hcut ⊢
                    cases hpm : prefixMaterial4 d s.publicInput _ s.helper pad b.encodeC2 b.maskSum with
                    | none => rw [hpm] at hcut; simp [eval] at hcut
                    | some m4 =>
                      rw [hpm] at hcut
                      dsimp only at hcut ⊢
                      unfold suffixCode4 at hcut ⊢
                      simp only [eval_bind] at hcut ⊢
                      cases hcu : (eval H (sumcheckCode b.arith4 _ _ s.publicInput 10 0 _)).2.cut with
                      | some _ => rw [hcu] at hcut; simp [finishSum4, eval] at hcut
                      | none =>
                        rw [hcu] at hcut
                        simp only [eval_bind, eval, finishCircle4, circleCode] at hcut ⊢
                        exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
                  obtain ⟨sc, circ, r25, r26, hsc, hcirc, hr0, hr1, hz0, hz1⟩ := hres4
                  have hop_ev := congrArg Prod.snd (openingCode_eval b.arith5 m5 s.publicInput H d.variant st5 (nonceId d.coins.1) ctx seed)
                  rw [hop_ev] at hoc ⊢
                  unfold closedOpening6 at hoc ⊢
                  split_ifs at hoc ⊢
                  · simp [emptyOpening6] at hoc
                  · dsimp only at hoc ⊢
                    cases hwa : b.arith5.weights _ _ with
                    | none => rw [hwa] at hoc; simp [emptyOpening6] at hoc
                    | some w5 =>
                      rw [hwa] at hoc; dsimp only at hoc ⊢
                      cases hev5 : b.arith5.evaluate _ with
                      | none => rw [hev5] at hoc; simp [emptyOpening6] at hoc
                      | some word5 =>
                        rw [hev5] at hoc; dsimp only at hoc ⊢
                        cases hqo : (queryAnswers5 H _ _).outcome with
                        | exhausted _ => rw [hqo] at hoc; simp at hoc
                        | accepted pos st =>
                          rw [hqo] at hoc
                          dsimp only at hoc ⊢
                          obtain ⟨h1, h2, h3⟩ := queryAnswers5_accepted_props H _ _ pos st hqo
                          exact ⟨sc, circ, r25, r26, _, _, _, _, _, _, pos, st,
                            hsc, hcirc, hr0, hr1, hz0, hz1, rfl, rfl, rfl, rfl, hqo, h1, h2, h3⟩
              obtain ⟨sc, circ, r25, r26, g, k0, a0, a1, qr, rho0, pos, st,
                hsc, hcirc, hr0, hr1, hz0, hz1, hf, hsec, hqr, hrho, hqo, hlen, hndp, hlt⟩ := hshape
              rw [hsc, hcirc]
              dsimp only
              have hch7 : challenges7 sem sc circ op = some
                  ⟨sem.lambda, sem.chi, sem.later, sc.cursor.alpha, circ.z0, circ.z1,
                   gammaSample5 g.squeezed, ordinarySample5 k0.squeezed,
                   ordinarySample5 a0.squeezed, ordinarySample5 a1.squeezed,
                   pos, PVSim.Semantic.sample rho0.squeezed⟩ := by
                unfold challenges7
                simp [hf, hsec, hqr, hrho, hqo, QueryOutcome5.positions]
              have hextr : extractChallenge21 sem sc circ op = some
                  { lam := realRep sem.lambda
                    chi := realRep sem.chi
                    alpha := fun i => realRep (sc.cursor.alpha.getD i.val PVSim.Semantic.zero)
                    t0 := realRep (PVSim.Semantic.sample r25.squeezed)
                    t1 := realRep (PVSim.Semantic.sample r26.squeezed)
                    gamma := PTOP.Satisfier.ext (gammaSample5 g.squeezed)
                    kappa := PTOP.Satisfier.ext (ordinarySample5 k0.squeezed)
                    alpha0 := PTOP.Satisfier.ext (ordinarySample5 a0.squeezed)
                    alpha1 := PTOP.Satisfier.ext (ordinarySample5 a1.squeezed)
                    queries :=
                      { toFun := fun i => ⟨pos[i.val]'(by omega), hlt _ (List.getElem_mem _)⟩
                        inj' := fun i j hij => by
                          apply Fin.ext
                          exact (List.Nodup.getElem_inj_iff hndp).mp (congrArg Fin.val hij) } } := by
                unfold extractChallenge21
                simp only [hr0, hr1, hf, hsec, hqr, hqo, List.getElem?_cons_zero, List.getElem?_cons_succ]
                rw [dif_pos ⟨hlen, hndp, hlt⟩]
              rw [hch7, hextr]
              dsimp only
              -- Apply `Circle.realModelGuards_irrel_later_rho` (since `alpha` has length 10!)
              have hal_len : sc.cursor.alpha.length = 10 := by
                have hlen_sc : ∀ (cols : C) (sem4 : PVSim.Semantic.Success) (cnt r0 : Nat) (cur : Cursor4),
                    (eval H (sumcheckCode b.arith4 cols sem4 s.publicInput cnt r0 cur)).2.cut = none →
                    (eval H (sumcheckCode b.arith4 cols sem4 s.publicInput cnt r0 cur)).2.cursor.alpha.length =
                      cur.alpha.length + cnt := by
                  intro cols sem4 cnt
                  induction cnt with
                  | zero => intro r0 cur _; simp [sumcheckCode, eval]
                  | succ cnt ih =>
                    intro r0 cur hc
                    unfold sumcheckCode at hc ⊢; dsimp only at hc ⊢
                    split_ifs at hc ⊢ with hb1
                    · simp only [eval_bind] at hc ⊢
                      split_ifs at hc ⊢ with hb2
                      · simp only [eval_bind, eval, prepend4] at hc ⊢
                        rw [ih (r0 + 1) _ hc]
                        simp [acceptedRound4, challenged4]; omega
                      · simp [eval] at hc
                    · simp [eval] at hc
                -- Pull `sc` from `afterPrefix4`
                have hpr : q.2.priorResult =
                    (eval H (afterPrefix4 b.arith4 d s.publicInput s.helper pad b.encodeC2 b.maskSum
                      (r.1 ++ (eval H (afterPrelude314m d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum r)).1,
                       (eval H (afterPrelude314m d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum r)).2))).2 := by
                  simp only [q, afterPrelude614m, afterPrefix6, eval_bind, record_eval]
                  cases openingMaterial6 d s.publicInput _ s.helper pad b.encodeC2 b.maskSum _ <;>
                    simp [eval_bind, eval]
                rw [hpr] at hsc hcut
                unfold afterPrefix4 at hsc hcut
                cases hpm : prefixMaterial4 d s.publicInput _ s.helper pad b.encodeC2 b.maskSum with
                | none => rw [hpm] at hcut; simp [eval] at hcut
                | some m4 =>
                  rw [hpm] at hsc hcut
                  dsimp only at hsc hcut
                  unfold suffixCode4 at hsc hcut
                  simp only [eval_bind] at hsc hcut
                  cases hcu : (eval H (sumcheckCode b.arith4 _ _ s.publicInput 10 0 _)).2.cut with
                  | some _ => rw [hcu] at hcut; simp [finishSum4, eval] at hcut
                  | none =>
                    rw [hcu] at hsc
                    simp only [eval_bind, eval, finishCircle4, Option.some.injEq] at hsc
                    rw [← hsc, hlen_sc _ _ 10 0 _ hcu]
                    simp [initialCursor4]
              let xCh : AttemptChallenge :=
                { lam := realRep sem.lambda
                  chi := realRep sem.chi
                  alpha := fun i => realRep (sc.cursor.alpha.getD i.val PVSim.Semantic.zero)
                  t0 := realRep (PVSim.Semantic.sample r25.squeezed)
                  t1 := realRep (PVSim.Semantic.sample r26.squeezed)
                  gamma := PTOP.Satisfier.ext (gammaSample5 g.squeezed)
                  kappa := PTOP.Satisfier.ext (ordinarySample5 k0.squeezed)
                  alpha0 := PTOP.Satisfier.ext (ordinarySample5 a0.squeezed)
                  alpha1 := PTOP.Satisfier.ext (ordinarySample5 a1.squeezed)
                  queries :=
                    { toFun := fun i => ⟨pos[i.val]'(by omega), hlt _ (List.getElem_mem _)⟩
                      inj' := fun i j hij => by
                        apply Fin.ext
                        exact (List.Nodup.getElem_inj_iff hndp).mp (congrArg Fin.val hij) } }
              have hirrel := realModelGuards_irrel_later_rho
                ⟨sem.lambda, sem.chi, sem.later, sc.cursor.alpha, circ.z0, circ.z1,
                 gammaSample5 g.squeezed, ordinarySample5 k0.squeezed,
                 ordinarySample5 a0.squeezed, ordinarySample5 a1.squeezed,
                 pos, PVSim.Semantic.sample rho0.squeezed⟩
                (toRealPublicChallenges7 xCh)
                (by
                  simp only [toRealPublicChallenges7, xCh]
                  apply List.ext_getElem
                  · simp [hal_len]
                  · intro i h1 h2
                    simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem h1, Option.getD_some, realRep.symm_apply_apply])
                (by
                  simp only [toRealPublicChallenges7, xCh, hz0, realRep.symm_apply_apply]
                  exact circleSample4_eq_ofQ false r25.squeezed)
                (by
                  simp only [toRealPublicChallenges7, xCh, hz1, realRep.symm_apply_apply]
                  exact circleSample4_eq_ofQ true r26.squeezed)
                (by simp [toRealPublicChallenges7, xCh])
                (by simp [toRealPublicChallenges7, xCh])
                (by simp [toRealPublicChallenges7, xCh])
                (by simp [toRealPublicChallenges7, xCh])
                (by
                  simp only [toRealPublicChallenges7, xCh]
                  apply List.ext_getElem
                  · simp [hlen]
                  · intro i h1 h2; simp only [List.getElem_ofFn]; rfl)
              simp only [postQuery21, htg, hg4, hnd, hirrel.1, hirrel.2.1, hirrel.2.2, eval]
              cases ManySpend.Quick.realModelTraceGuard (toRealPublicChallenges7 xCh) <;>
                cases ManySpend.Quick.realModelGuard4 (toRealPublicChallenges7 xCh) <;>
                cases ManySpend.Quick.realModelNonDegenerateCheck (toRealPublicChallenges7 xCh) <;>
                simp [isRefused21]

/-- **Exact Pointwise `eval H` Equivalence for General Event `B` (`attemptDrawsIn21`)**. -/
theorem attemptDrawsIn21_eval_eq_staged {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (store : Store) (B : AttemptChallenge → Prop) :
    (eval H (attemptDrawsIn21 s k store B)).2 =
      (eval H (attemptStaged21_event s k store B)).2 := by
  have hcore := attempt_eval_core H s k store Bool
    (.done false) (.done false) (.done false)
    (fun _ _ => .done false) (fun _ _ _ => .done false) (fun _ _ _ _ _ => .done false) (.done false)
    (fun x => .done (decide (B x)))
  unfold attemptStaged21_event
  rw [hcore]
  simp only [attemptDrawsIn21, eval_bind, record_eval, eval, List.append_nil]
  set b := backbone21 s
  set d := attemptData7 b.data k store
  set r := eval H (preludeProgram14m d s.publicInput)
  set pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
  set q := eval H (afterPrelude614m d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5 r)
  set p := prefixRun7 d s.publicInput (r.1 ++ q.1) s.helper pad b.encodeC2 b.maskSum
  cases p.1.outcome with
  | Rejected why => cases why <;> rfl
  | Accepted ready =>
    cases p.2 with
    | none => rfl
    | some run =>
      dsimp only
      cases run.outcome with
      | stopped why =>
        dsimp only
        cases why with
        | helper w => cases w <;> rfl
        | _ => rfl
      | success sem =>
        dsimp only
        cases q.2.priorResult.cut with
        | «prefix» => rfl
        | sumcheck why =>
          dsimp only
          cases why with
          | extraMask _ => cases q.2.priorResult.sumcheck <;> rfl
          | _ => rfl
        | equalCirclePoints =>
          dsimp only
          cases q.2.priorResult.sumcheck with
          | none => rfl
          | some sc =>
            cases q.2.priorResult.circle with
            | none => rfl
            | some circ =>
              dsimp only
              cases circ.rows[0]? <;> cases circ.rows[1]? <;> rfl
        | success =>
          dsimp only
          cases q.2.opening with
          | none => cases q.2.priorResult.sumcheck <;> cases q.2.priorResult.circle <;> rfl
          | some op =>
            dsimp only
            cases hoc : op.cut with
            | success =>
              dsimp only
              cases q.2.priorResult.sumcheck with
              | none => rfl
              | some sc =>
                cases q.2.priorResult.circle with
                | none => rfl
                | some circ =>
                  dsimp only
                  cases extractChallenge21 sem sc circ op <;> simp [hoc, eval]
            | _ => cases q.2.priorResult.sumcheck <;> cases q.2.priorResult.circle <;> simp [hoc, eval]

/-! ## 4. Full One-Attempt Adaptive Transport (`attemptStaged21_master_transport_le`) -/

/-- Explicit per-attempt collision budget starting from an initial table of size `≤ M`:
covers all prelude fresh draws (precommit, maskSeed, maskStream, sourceSeed, attemptBinding, dSeed,
dStream, C1/C2 salts, C1 right subtrees, 21-step C1 left spine) plus `deltaColl_transcript`. -/
def deltaColl_attempt (M : ℕ) : ℚ :=
  ((150 * (M + 4500000) : ℕ) : ℚ) / (2 : ℚ) ^ 256

private theorem streamCode_reads_bound (src : Bool) (seed : State) (n : ℕ) (H : Hash) :
    (eval H (streamCode src seed n initial)).1.length ≤ 16 * n ∧
    (∀ av ∈ (eval H (streamCode src seed n initial)).1, ∃ c : Nat, av.1 = (ExtraFrame.expand src seed c).address) := by
  have hev := streamCode_eval H src seed n initial
  have hlen : (PVSim.Prelude.stream H src seed n initial).trace.length ≤ 16 * n := by
    have hsm : ∀ (k : Nat) (cur : Cursor), (PVSim.Prelude.sample H src seed k cur).trace.length ≤ k := by
      intro k; induction k with
      | zero => intro _; simp [PVSim.Prelude.sample]
      | succ k ih =>
        intro cur; unfold PVSim.Prelude.sample; dsimp only
        have hnx : (PVSim.Prelude.next H src seed cur).2.2.length ≤ 1 := by
          unfold PVSim.Prelude.next; split <;> simp
        split
        · exact hnx.trans (by omega)
        · rw [List.length_append]
          exact (Nat.add_le_add hnx (ih (PVSim.Prelude.next H src seed cur).2.1)).trans (by omega)
    have hst : ∀ (m : Nat) (cur : Cursor), (PVSim.Prelude.stream H src seed m cur).trace.length ≤ 16 * m := by
      intro m; induction m with
      | zero => intro _; simp [PVSim.Prelude.stream]
      | succ m ih =>
        intro cur; unfold PVSim.Prelude.stream; dsimp only
        cases (PVSim.Prelude.sample H src seed 16 cur).value with
        | none => exact (hsm 16 cur).trans (by omega)
        | some _ => rw [List.length_append]; have := hsm 16 cur; have := ih (PVSim.Prelude.sample H src seed 16 cur).cursor; omega
    exact hst n initial
  refine ⟨by rw [congrArg Prod.fst hev, reads, List.length_map]; exact hlen, ?_⟩
  intro av hav
  rw [congrArg Prod.fst hev, reads, List.mem_map] at hav
  obtain ⟨f, hf, rfl⟩ := hav
  -- `stream_trace_material` gives `∃ src' s' c, f = .expand src' s' c`, refine directly to `(src, seed)`
  have hsm_ex : ∀ (k : Nat) (cur : Cursor) (f' : ExtraFrame),
      f' ∈ (PVSim.Prelude.sample H src seed k cur).trace → ∃ c, f' = .expand src seed c := by
    intro k; induction k with
    | zero => intro _ _ h; simp [PVSim.Prelude.sample] at h
    | succ k ih =>
      intro cur f' h; unfold PVSim.Prelude.sample at h; dsimp only at h
      have hnx : ∀ f'' ∈ (PVSim.Prelude.next H src seed cur).2.2, ∃ c, f'' = .expand src seed c := by
        intro f'' hf''; unfold PVSim.Prelude.next at hf''; split at hf''
        · simp at hf''; subst hf''; exact ⟨cur.counter, rfl⟩
        · simp at hf''
      split at h
      · exact hnx f' h
      · rcases List.mem_append.mp h with h1 | h2
        · exact hnx f' h1
        · exact ih _ f' h2
  have hst_ex : ∀ (m : Nat) (cur : Cursor) (f' : ExtraFrame),
      f' ∈ (PVSim.Prelude.stream H src seed m cur).trace → ∃ c, f' = .expand src seed c := by
    intro m; induction m with
    | zero => intro _ _ h; simp [PVSim.Prelude.stream] at h
    | succ m ih =>
      intro cur f' h; unfold PVSim.Prelude.stream at h; dsimp only at h
      cases hval : (PVSim.Prelude.sample H src seed 16 cur).value with
      | none => rw [hval] at h; exact hsm_ex 16 cur f' h
      | some _ =>
        rw [hval] at h
        rcases List.mem_append.mp h with h1 | h2
        · exact hsm_ex 16 cur f' h1
        · exact ih _ f' h2
  obtain ⟨c, rfl⟩ := hst_ex n initial f hf
  exact ⟨c, rfl⟩

private theorem maskFrame_inj_binding (d n r : State) :
    Function.Injective (fun b : State => (maskFrame ⟨d, b, n⟩ r).address) := by
  intro b₁ b₂ h
  simp only [maskFrame, ExtraFrame.address, List.append_assoc] at h
  have h1 := List.append_cancel_left h
  have h2 := congrArg (fun l : Bytes => l.take 32) h1
  rw [bytes_append_take32, bytes_append_take32] at h2
  exact bytes_injective h2

private theorem sourceFrame_inj_binding (d n r : State) :
    Function.Injective (fun b : State => (PVSim.Prelude.sourceFrame ⟨d, b, n⟩ r).address) := by
  intro b₁ b₂ h
  simp only [PVSim.Prelude.sourceFrame, ExtraFrame.address, List.append_assoc] at h
  have h1 := List.append_cancel_left h
  have h2 := congrArg (fun l : Bytes => l.take 32) h1
  rw [bytes_append_take32, bytes_append_take32] at h2
  exact bytes_injective h2

private theorem bindingFrame_inj_binding (d n : State) :
    Function.Injective (fun b : State => (bindingFrame ⟨d, b, n⟩).address) := by
  intro b₁ b₂ h
  simp only [bindingFrame, ExtraFrame.address, List.append_assoc] at h
  have h1 := List.append_cancel_left h
  have h2 := congrArg (fun l : Bytes => l.take 32) h1
  rw [bytes_append_take32, bytes_append_take32] at h2
  exact bytes_injective h2

private theorem dSeed_inj_aBind (s : State) :
    Function.Injective (fun a : State => (ExtraFrame.dSeed a s).address) := by
  intro a₁ a₂ h
  simp only [ExtraFrame.address, List.append_assoc] at h
  have h1 := List.append_cancel_left h
  have h2 := congrArg (fun l : Bytes => l.take 32) h1
  rw [bytes_append_take32, bytes_append_take32] at h2
  exact bytes_injective h2

private theorem salt_inj_aBind (n : State) (tag : Fin 256) (i : Nat) (seed : State) :
    Function.Injective (fun a : State => (ExtraFrame.salt a n tag i seed).address) := by
  intro a₁ a₂ h
  simp only [ExtraFrame.address, List.append_assoc] at h
  have h1 := List.append_cancel_left h
  have h2 := congrArg (fun l : Bytes => l.take 32) h1
  rw [bytes_append_take32, bytes_append_take32] at h2
  exact bytes_injective h2

private theorem expand_drop40_take32 (src : Bool) (seed : State) (j : Nat) :
    ((ExtraFrame.expand src seed j).address.drop ((ExtraFrame.expand src seed j).address.length - 40)).take 32 =
      bytes seed := by
  have hlen : (bytes seed ++ le j 8).length = 40 := by simp [bytes_length, le]
  have heq : (ExtraFrame.expand src seed j).address =
      ascii (if src then "aspis:state-only:profile21:source-expand:v1" else "aspis:state-only:private-mask-expand:v1") ++
      (bytes seed ++ le j 8) := by
    simp [ExtraFrame.address, List.append_assoc]
  rw [heq, List.length_append, hlen, Nat.add_sub_cancel, List.drop_left]
  exact bytes_append_take32 seed (le j 8)

private theorem expand_collision_prob_le (S : Finset Bytes) :
    uMean (fun seed : State => ind (∃ addr ∈ S, (addr.drop (addr.length - 40)).take 32 = bytes seed)) ≤
      (S.card : ℚ) / (2 : ℚ) ^ 256 := by
  rw [uMean_ind_eq_card_div, state_card]
  have hpow : ((2 ^ 256 : ℕ) : ℚ) = (2 : ℚ) ^ 256 := by norm_num
  rw [hpow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : (Finset.univ.filter (fun s : State => ∃ addr ∈ S, (addr.drop (addr.length - 40)).take 32 = bytes s)).image bytes ⊆
      S.image (fun addr => (addr.drop (addr.length - 40)).take 32) := by
    intro b hb
    rw [Finset.mem_image] at hb
    obtain ⟨s, hs, rfl⟩ := hb
    rw [Finset.mem_filter] at hs
    obtain ⟨addr, had, heq⟩ := hs.2
    exact Finset.mem_image.mpr ⟨addr, had, heq⟩
  have hc : (Finset.univ.filter (fun s : State => ∃ addr ∈ S, (addr.drop (addr.length - 40)).take 32 = bytes s)).card ≤ S.card :=
    calc _ = ((Finset.univ.filter (fun s : State => ∃ addr ∈ S, (addr.drop (addr.length - 40)).take 32 = bytes s)).image bytes).card :=
            (Finset.card_image_of_injective _ bytes_injective).symm
      _ ≤ (S.image (fun addr => (addr.drop (addr.length - 40)).take 32)).card := Finset.card_le_card hsub
      _ ≤ S.card := Finset.card_image_le
  exact_mod_cast filter_card_le_irrel_f Finset.univ _ hc

/-- Generic `lazyMean_bind` invariant propagation for subprograms with bounded trace length and a
read predicate `P : Bytes → Prop`. -/
private theorem lazyMean_bind_pred {O₁ O₂ : Type} (p : Program Bytes State O₁)
    (k : O₁ → Program Bytes State O₂) (t : Table Bytes State) (S : Finset Bytes)
    (ht : TableBounded t S) (Q_p : ℕ) (P : Bytes → Prop)
    (hlen_p : ∀ H : Hash, (eval H p).1.length ≤ Q_p)
    (hpred_p : ∀ (H : Hash) (av : Bytes × State), av ∈ (eval H p).1 → P av.1)
    (obs : O₂ → ℚ) (B : ℚ)
    (hk : ∀ (r₁ : View Bytes State O₁) (S' : Finset Bytes),
      TableBounded (putReads t r₁.1) S' →
      S'.card ≤ S.card + Q_p →
      (∀ av ∈ r₁.1, P av.1) →
      lazyMean (k r₁.2) (putReads t r₁.1) (fun v => obs v.2) ≤ B) :
    lazyMean (bind p k) t (fun v => obs v.2) ≤ B := by
  rw [lazyMean_bind, lazyMean_eq_finite_mean]
  change uMean _ ≤ B
  have hpt : ∀ H : {i // i ∈ support p} → State,
      let H' := complete t (extend (support p) H PVSim.Causal.zero)
      let r₁ := eval H' p
      lazyMean (k r₁.2) (putReads t r₁.1) (fun v => obs v.2) ≤ B := by
    intro H
    let H' := complete t (extend (support p) H PVSim.Causal.zero)
    obtain ⟨S', hS', _, hcard⟩ := tableBounded_putReads ht (eval H' p).1
    have hlen := hlen_p H'
    exact hk (eval H' p) S' hS' (by omega) (hpred_p H')
  calc uMean _ ≤ uMean (fun _ : {i // i ∈ support p} → State => B) := uMean_mono hpt
    _ = B := uMean_const B

/-- Generic `lazyMean_bind` split for `streamCode`: handles the `.none` exhaustion branch via
`lazyMean p t (fun v => ind (v.2.value = none))` and the `.some vs` branch only on reached views
satisfying `hlen_p` and `hpred_p` (no unreachable views!). -/
private theorem lazyMean_bind_stream_le {O : Type}
    (p : Program Bytes State StreamResult)
    (onNone : Program Bytes State O)
    (k : List Nat → Program Bytes State O)
    (t : Table Bytes State) (S : Finset Bytes) (ht : TableBounded t S)
    (Q_p : ℕ) (P : Bytes → Prop)
    (hlen_p : ∀ H : Hash, (eval H p).1.length ≤ Q_p)
    (hpred_p : ∀ (H : Hash) (av : Bytes × State), av ∈ (eval H p).1 → P av.1)
    (obs : O → ℚ) (cNone B : ℚ) (hc0 : 0 ≤ cNone) (hB0 : 0 ≤ B)
    (hnone : ∀ t', lazyMean onNone t' (fun v => obs v.2) ≤ cNone)
    (hsome : ∀ (r₁ : View Bytes State StreamResult) (vs : List Nat) (S' : Finset Bytes),
      r₁.2.value = some vs →
      TableBounded (putReads t r₁.1) S' →
      S'.card ≤ S.card + Q_p →
      (∀ av ∈ r₁.1, P av.1) →
      lazyMean (k vs) (putReads t r₁.1) (fun v => obs v.2) ≤ B) :
    lazyMean (bind p (fun r => match r.value with | none => onNone | some vs => k vs)) t (fun v => obs v.2) ≤
      cNone * lazyMean p t (fun v => ind (v.2.value = none)) + B := by
  rw [lazyMean_bind, lazyMean_eq_finite_mean, lazyMean_eq_finite_mean]
  change uMean _ ≤ cNone * uMean _ + B
  have hpt : ∀ H : {i // i ∈ support p} → State,
      let H' := complete t (extend (support p) H PVSim.Causal.zero)
      let r₁ := eval H' p
      lazyMean (match r₁.2.value with | none => onNone | some vs => k vs)
        (putReads t r₁.1) (fun v => obs v.2) ≤
        cNone * ind (r₁.2.value = none) + B := by
    intro H
    dsimp only
    let H' := complete t (extend (support p) H PVSim.Causal.zero)
    let r₁ := eval H' p
    change lazyMean (match r₁.2.value with | none => onNone | some vs => k vs)
        (putReads t r₁.1) (fun v => obs v.2) ≤
        cNone * ind (r₁.2.value = none) + B
    cases hval : r₁.2.value with
    | none =>
      simp only [ind, ite_true, mul_one]
      exact (hnone (putReads t r₁.1)).trans (le_add_of_nonneg_right hB0)
    | some vs =>
      simp only [ind, reduceCtorEq, ite_false, mul_zero, zero_add]
      obtain ⟨S', hS', _, hcard⟩ := tableBounded_putReads ht r₁.1
      have hlen : r₁.1.length ≤ Q_p := hlen_p H'
      exact hsome r₁ vs S' hval hS' (by omega) (hpred_p H')
  refine (uMean_mono hpt).trans ?_
  rw [uMean_add, uMean_const_mul, uMean_const]

private theorem sourceFrame_ne_maskFrame (ctx : Context) (r : State) :
    (PVSim.Prelude.sourceFrame ctx r).address ≠ (maskFrame ctx r).address := by
  intro h
  have hl := congrArg List.length h
  have h1 := sourceSeed_addr_len ctx.binding ctx.digest ctx.nonce r
  have h2 := maskSeed_addr_len ctx.binding ctx.digest ctx.nonce r
  change (ExtraFrame.sourceSeed ctx.binding ctx.digest ctx.nonce r).address.length =
    (ExtraFrame.maskSeed ctx.binding ctx.digest ctx.nonce r).address.length at hl
  omega

private theorem bindingFrame_ne_maskFrame (ctx : Context) (r : State) :
    (bindingFrame ctx).address ≠ (maskFrame ctx r).address := by
  intro h
  have h18 := congrArg (fun l : Bytes => l[18]?) h
  simp only [bindingFrame, maskFrame, ExtraFrame.address, ascii_attemptBinding_eq,
    ascii_maskSeed_eq, List.append_assoc] at h18
  rw [List.getElem?_append_left (by decide), List.getElem?_append_left (by decide)] at h18
  exact absurd h18 (by decide)

private theorem bindingFrame_ne_sourceFrame (ctx : Context) (r : State) :
    (bindingFrame ctx).address ≠ (PVSim.Prelude.sourceFrame ctx r).address := by
  intro h
  have h25 := congrArg (fun l : Bytes => l[25]?) h
  simp only [bindingFrame, PVSim.Prelude.sourceFrame, ExtraFrame.address, ascii_attemptBinding_eq,
    ascii_sourceSeed_eq, List.append_assoc] at h25
  rw [List.getElem?_append_left (by decide), List.getElem?_append_left (by decide)] at h25
  exact absurd h25 (by decide)

private theorem salt_addr_byte0 (a n : State) (tag : Fin 256) (i : Nat) (s : State) :
    (ExtraFrame.salt a n tag i s).address[0]? = some 97 := by
  simp [ExtraFrame.address, ascii_salt_eq]

/-- Clean version of `saltsCode_ne_salt0` with `1 ≤ i ∧ i < 2^32` (zero `sorry`!). -/
private theorem saltsCode_ne_salt0_clean (c : Context) (seed : State) (tag : Fin 256)
    (aBind n : State) :
    ∀ (is : List ℕ), (tag ≠ 0x71 ∨ ∀ i ∈ is, 1 ≤ i ∧ i < 2 ^ 32) →
      ∀ (H : Hash) (av : Bytes × State),
        av ∈ (eval H (saltsCode c seed tag is)).1 →
        av.1 ≠ (ExtraFrame.salt aBind n 0x71 0 seed).address
  | [], _, _, _, hav => by simp [saltsCode, eval] at hav
  | i :: rest, h, H, av, hav => by
    simp only [saltsCode, eval_bind, askAll_eval, eval, List.mem_append, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hav
    rcases hav with rfl | rfl | hrest
    · intro heq
      have hl := congrArg List.length heq
      have h1 := attemptBinding_addr_len_ge c.binding c.digest c.nonce
      have h2 := salt_addr_len aBind n 0x71 0 seed
      change (ExtraFrame.attemptBinding c.binding c.digest c.nonce).address.length =
        (ExtraFrame.salt aBind n 0x71 0 seed).address.length at hl
      omega
    · intro heq
      simp only [ExtraFrame.address, List.append_assoc] at heq
      have h1 := List.append_cancel_left heq
      have hlen64 : ∀ x y : State, (bytes x ++ bytes y).length = 64 := fun x y => by simp [bytes_length]
      have hdrop_any : ∀ (x y : State) (rest : Bytes), (bytes x ++ (bytes y ++ rest)).drop 64 = rest := fun x y rest => by
        rw [← List.append_assoc, List.drop_append_of_le_length (by rw [hlen64]),
            List.drop_eq_nil_of_le (by rw [hlen64]), List.nil_append]
      have hdrop := congrArg (fun l : Bytes => l.drop 64) h1
      rw [hdrop_any, hdrop_any] at hdrop
      rcases h with htag | hi
      · have h0 := congrArg (fun l : Bytes => l[0]?) hdrop
        simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at h0
        exact htag h0
      · obtain ⟨hi1, hi32⟩ := hi i (List.mem_cons_self ..)
        have hle_eq : le i 4 = le 0 4 := by
          have htl := congrArg List.tail hdrop
          simp only [List.cons_append, List.tail_cons] at htl
          exact List.append_cancel_right htl
        have hzero : ∀ j < 4, i / 256 ^ j % 256 = 0 := by
          intro j hj
          have hget := congrArg (fun l : Bytes => l[j]?) hle_eq
          simp only [le, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at hget
          have hval := congrArg Fin.val hget
          simpa using hval
        have hdiv : ∀ k ≤ 4, 256 ^ k ∣ i := by
          intro k; induction k with
          | zero => intro _; exact one_dvd i
          | succ k ih =>
            intro hk
            obtain ⟨q, hq⟩ := ih (by omega)
            have hmod : q % 256 = 0 := by
              have hz := hzero k (by omega)
              rw [hq, Nat.mul_div_cancel_left _ (pow_pos (by decide) k)] at hz
              exact hz
            obtain ⟨q', hq'⟩ := Nat.dvd_of_mod_eq_zero hmod
            refine ⟨q', ?_⟩
            rw [hq, hq', pow_succ]; ring
        obtain ⟨q, hq⟩ := hdiv 4 le_rfl
        have hpow : 256 ^ 4 = 2 ^ 32 := by norm_num
        rw [hpow] at hq
        have hq0 : q = 0 := by
          by_contra hne
          have h1 : 1 ≤ q := Nat.pos_of_ne_zero hne
          have := Nat.mul_le_mul_left (2 ^ 32) h1
          omega
        omega
    · exact saltsCode_ne_salt0_clean c seed tag aBind n rest
        (h.imp id (fun hall j hj => hall j (List.mem_cons_of_mem _ hj))) H av hrest

/-- **MASTER ONE-ATTEMPT RANDOM-ORACLE TRANSPORT THEOREM** (including prelude, `.maskExhausted`,
`.dExhausted`, C1 left-spine chain, and `postPrelude_master_transport_le`). -/
theorem attemptStaged21_master_transport_le {C D O : Type}
    (s : CallInputs21 C D) (k : Nat) (store : Store)
    (onTerminal onMaskExhaust onDExhaust : Program Bytes State O)
    (onPole : QM31 → QM31 → Program Bytes State O)
    (onExtraMask : QM31 → QM31 → List Q4 → Program Bytes State O)
    (onEqCircle : QM31 → QM31 → (Fin 10 → QM31) → QM31 → QM31 → Program Bytes State O)
    (onQueryExhaust : Program Bytes State O)
    (onChallenge : AttemptChallenge → Program Bytes State O)
    (t : Table Bytes State) (S : Finset Bytes) (M : ℕ)
    (ht : TableBounded t S) (hSM : S.card ≤ M)
    (hpre : NoUnreservedPrecommit s.publicInput.pubBytes s.variant store S)
    (obs : O → ℚ) (hobs1 : ∀ o, obs o ≤ 1)
    (B : AttemptChallenge → Prop) (countStreams countExhaust : Bool)
    (hterm : ∀ t', lazyMean onTerminal t' (fun v => obs v.2) ≤ 0)
    (hmask : ∀ t', lazyMean onMaskExhaust t' (fun v => obs v.2) ≤ if countStreams then 1 else 0)
    (hdexh : ∀ t', lazyMean onDExhaust t' (fun v => obs v.2) ≤ if countStreams then 1 else 0)
    (hpole : ∀ lam chi t',
      s.helper (realRep.symm lam) (realRep.symm chi) = .error .activePole →
      lazyMean (onPole lam chi) t' (fun v => obs v.2) ≤
        uMean (fun alpha : Fin 10 → QM31 => uMean fun t0 => uMean fun t1 =>
          uMean fun g => uMean fun k => uMean fun a0 => uMean fun a1 => uMean fun q =>
            ind (B ⟨lam, chi, alpha, t0, t1, g, k, a0, a1, q⟩)))
    (hextra : ∀ lam chi (alpha : Fin 10 → QM31) t',
      s.arith4.extraMaskOk (List.ofFn (fun i : Fin 10 => realRep.symm (alpha i))) = false →
      lazyMean (onExtraMask lam chi (List.ofFn (fun i : Fin 10 => realRep.symm (alpha i)))) t' (fun v => obs v.2) ≤
        uMean (fun t0 => uMean fun t1 =>
          uMean fun g => uMean fun k => uMean fun a0 => uMean fun a1 => uMean fun q =>
            ind (B ⟨lam, chi, alpha, t0, t1, g, k, a0, a1, q⟩)))
    (heqcirc : ∀ lam chi alpha t0 t1 t',
      realCircle false t0 = realCircle true t1 →
      lazyMean (onEqCircle lam chi alpha t0 t1) t' (fun v => obs v.2) ≤
        uMean (fun g => uMean fun k => uMean fun a0 => uMean fun a1 => uMean fun q =>
          ind (B ⟨lam, chi, alpha, t0, t1, g, k, a0, a1, q⟩)))
    (hexh : ∀ t', lazyMean onQueryExhaust t' (fun v => obs v.2) ≤ if countExhaust then 1 else 0)
    (hchal : ∀ x t', lazyMean (onChallenge x) t' (fun v => obs v.2) ≤ ind (B x)) :
    lazyMean (attemptStaged21 s k store onTerminal onMaskExhaust onDExhaust
      onPole onExtraMask onEqCircle onQueryExhaust onChallenge) t (fun v => obs v.2) ≤
      transportC_pin3 * (failFrac B : ℚ) +
        (if countStreams then (21345 : ℚ) / (2 : ℚ) ^ 496 + (4096 : ℚ) / (2 : ℚ) ^ 496 else 0) +
        (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
        deltaColl_attempt M := by
  have hc0 : 0 ≤ transportC_pin3 := by
    unfold transportC_pin3
    exact mul_nonneg (pow_nonneg (le_trans zero_le_one one_le_cQ_pin3) 14)
      (pow_nonneg (le_trans zero_le_one one_le_cE_pin3) 4)
  have hB_nn : 0 ≤ transportC_pin3 * (failFrac B : ℚ) := mul_nonneg hc0 (NNRat.cast_nonneg _)
  have hstr0 : (0 : ℚ) ≤ if countStreams then (21345 : ℚ) / (2 : ℚ) ^ 496 + (4096 : ℚ) / (2 : ℚ) ^ 496 else 0 := by
    cases countStreams <;> positivity
  have hcStr0 : (0 : ℚ) ≤ if countStreams then 1 else 0 := by cases countStreams <;> positivity
  have hexh0 : (0 : ℚ) ≤ if countExhaust then 1 / (2 : ℚ) ^ 454 else 0 := by
    cases countExhaust <;> positivity
  have hM_tot0 : 0 ≤ transportC_pin3 * (failFrac B : ℚ) +
      (if countStreams then (21345 : ℚ) / (2 : ℚ) ^ 496 + (4096 : ℚ) / (2 : ℚ) ^ 496 else 0) +
      (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) + deltaColl_attempt M := by
    unfold deltaColl_attempt
    exact add_nonneg (add_nonneg (add_nonneg hB_nn hstr0) hexh0)
      (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) 256))
  unfold attemptStaged21
  dsimp only
  let b := backbone21 s
  let d := attemptData7 b.data k store
  let x := s.publicInput
  cases hsec : getSecrets d.coins d.available with
  | error _ => exact (hterm t).trans hM_tot0
  | ok sec =>
    -- Step 1: statement ask (`pf = ExtraFrame.statement x.pubBytes`)
    have hstep_digest : ∀ (digest : State) (t1 : Table Bytes State) (S1 : Finset Bytes),
        TableBounded t1 S1 → S1.card ≤ M + 1 →
        NoUnreservedPrecommit x.pubBytes s.variant store S1 →
        lazyMean (match reserve digest sec.nonce store with
          | none => onTerminal
          | some _ =>
            .ask (ExtraFrame.precommit x.pubBytes s.variant digest sec.nonce).address fun bHash =>
            let ctx : Context := ⟨digest, bHash, sec.nonce⟩
            .ask (maskFrame ctx sec.root).address fun mSeed =>
            AspisV8R19.OracleProgramOps.bind (streamCode false mSeed 21345 initial) fun mRes =>
            match mRes.value with
            | none => onMaskExhaust
            | some ms =>
              .ask (PVSim.Prelude.sourceFrame ctx sec.root).address fun sSeed =>
              .ask (bindingFrame ctx).address fun aBind =>
              .ask (ExtraFrame.dSeed aBind sSeed).address fun dSeed =>
              AspisV8R19.OracleProgramOps.bind (streamCode true dSeed 4096 initial) fun dRes =>
              match dRes.value with
              | none => onDExhaust
              | some ds =>
                let payload := eraseEncoder d.encoder d.witness ⟨ms⟩ ds
                let pad := s.padding ⟨payload, ms, ds⟩
                AspisV8R19.OracleProgramOps.bind (saltsCode ctx sec.saltSeed 0x71 (List.range' 1 (2 ^ 18 - 1))) fun c1Rest =>
                AspisV8R19.OracleProgramOps.bind (saltsCode ctx sec.saltSeed 0xf1 (List.range (2 ^ 18))) fun c2 =>
                AspisV8R19.OracleProgramOps.bind (rightSiblingsCode x payload (fun i => answerAt (PVSim.Causal.zero :: c1Rest.1) i) 18) fun rightSib =>
                .ask (ExtraFrame.salt aBind sec.nonce 0x71 0 sec.saltSeed).address fun salt0 =>
                .ask (frameAddress x (.leaf 0x71 (payload 0) salt0)) fun h0 =>
                AspisV8R19.OracleProgramOps.bind (leftSpineCode x rightSib 0 18 h0) fun root =>
                .ask (frameAddress x (.start root)) fun s0 =>
                let ready : Ready := ⟨payload, answerAt (salt0 :: c1Rest.1), answerAt c2.1, ms, ds⟩
                postPreludeStaged s d.witness ready (nonceId d.coins.1) ctx sec.saltSeed s0 pad
                  onTerminal onPole onExtraMask onEqCircle onQueryExhaust onChallenge) t1 (fun v => obs v.2) ≤
        transportC_pin3 * (failFrac B : ℚ) +
          (if countStreams then (21345 : ℚ) / (2 : ℚ) ^ 496 + (4096 : ℚ) / (2 : ℚ) ^ 496 else 0) +
          (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) + deltaColl_attempt M := by
      intro digest t1 S1 ht1 hS1M hpre1
      cases hres : reserve digest sec.nonce store with
      | none => exact (hterm t1).trans hM_tot0
      | some _ =>
        have hnot_old : ¬ ∃ old ∈ store, old.2 = sec.nonce := by
          unfold reserve at hres; split_ifs at hres with h
          exact h
        have hbf_fresh : t1 (ExtraFrame.precommit x.pubBytes s.variant digest sec.nonce).address = none := by
          by_contra hne
          exact hnot_old (hpre1 _ (ht1 _ hne) digest sec.nonce rfl)
        -- Step 2: fresh `precommit` ask → uniform `bHash`
        rw [lazyMean_ask_none _ _ _ _ hbf_fresh]
        let B_post_b : ℚ := transportC_pin3 * (failFrac B : ℚ) +
          (if countStreams then (21345 : ℚ) / (2 : ℚ) ^ 496 + (4096 : ℚ) / (2 : ℚ) ^ 496 else 0) +
          (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
          ((147 * (M + 4500000) : ℕ) : ℚ) / (2 : ℚ) ^ 256
        have hBpb0 : 0 ≤ B_post_b :=
          add_nonneg (add_nonneg (add_nonneg hB_nn hstr0) hexh0)
            (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) 256))
        let badB : State → Prop := fun bHash =>
          let ctx : Context := ⟨digest, bHash, sec.nonce⟩
          t1 (maskFrame ctx sec.root).address ≠ none ∨
          t1 (PVSim.Prelude.sourceFrame ctx sec.root).address ≠ none ∨
          t1 (bindingFrame ctx).address ≠ none
        have hbadB_prob : uMean (fun bHash : State => ind (badB bHash)) ≤
            ((3 * (M + 1) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
          have hle : ∀ bHash, ind (badB bHash) ≤
              ind (t1 (maskFrame ⟨digest, bHash, sec.nonce⟩ sec.root).address ≠ none) +
              ind (t1 (PVSim.Prelude.sourceFrame ⟨digest, bHash, sec.nonce⟩ sec.root).address ≠ none) +
              ind (t1 (bindingFrame ⟨digest, bHash, sec.nonce⟩).address ≠ none) := fun bHash => by
            have h1 := ind_or_le (t1 (maskFrame ⟨digest, bHash, sec.nonce⟩ sec.root).address ≠ none)
              (t1 (PVSim.Prelude.sourceFrame ⟨digest, bHash, sec.nonce⟩ sec.root).address ≠ none ∨
               t1 (bindingFrame ⟨digest, bHash, sec.nonce⟩).address ≠ none)
            have h2 := ind_or_le (t1 (PVSim.Prelude.sourceFrame ⟨digest, bHash, sec.nonce⟩ sec.root).address ≠ none)
              (t1 (bindingFrame ⟨digest, bHash, sec.nonce⟩).address ≠ none)
            dsimp only [badB]; linarith
          refine (uMean_mono hle).trans ?_
          rw [uMean_add, uMean_add]
          have c1 := collision_prob_le_of_inj ht1 _ (maskFrame_inj_binding digest sec.nonce sec.root)
          have c2 := collision_prob_le_of_inj ht1 _ (sourceFrame_inj_binding digest sec.nonce sec.root)
          have c3 := collision_prob_le_of_inj ht1 _ (bindingFrame_inj_binding digest sec.nonce)
          have hnum : S1.card + S1.card + S1.card ≤ 3 * (M + 1) := by omega
          have hsum : (S1.card : ℚ) / (2 : ℚ) ^ 256 + (S1.card : ℚ) / (2 : ℚ) ^ 256 + (S1.card : ℚ) / (2 : ℚ) ^ 256 ≤
              ((3 * (M + 1) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
            rw [← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add]
            exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
          linarith
        refine (uMean_mono (g := fun bHash => B_post_b + ind (badB bHash)) (fun bHash => ?_)).trans (by
          rw [uMean_add, uMean_const]
          dsimp only [B_post_b, deltaColl_attempt]
          have hnum : 147 * (M + 4500000) + 3 * (M + 1) ≤ 150 * (M + 4500000) := by omega
          have hcoll : ((147 * (M + 4500000) : ℕ) : ℚ) / (2 : ℚ) ^ 256 +
              ((3 * (M + 1) : ℕ) : ℚ) / (2 : ℚ) ^ 256 ≤
              ((150 * (M + 4500000) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
            rw [← add_div, ← Nat.cast_add]
            exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
          linarith)
        by_cases hb : badB bHash
        · simp only [hb, ind, ite_true]
          refine ((lazyMean_mono _ _ (fun v => hobs1 v.2)).trans (le_of_eq (lazyMean_const _ _ 1))).trans ?_
          linarith
        · simp only [hb, ind, ite_false, add_zero]
          let ctx : Context := ⟨digest, bHash, sec.nonce⟩
          let t2 := put t1 (ExtraFrame.precommit x.pubBytes s.variant digest sec.nonce).address bHash
          let S2 := insert (ExtraFrame.precommit x.pubBytes s.variant digest sec.nonce).address S1
          have ht2 : TableBounded t2 S2 := tableBounded_put ht1 _ bHash
          have hS2M : S2.card ≤ M + 2 := by
            dsimp only [S2]; have := Finset.card_insert_le (ExtraFrame.precommit x.pubBytes s.variant digest sec.nonce).address S1; omega
          have hnb1 : t1 (maskFrame ctx sec.root).address = none := Classical.not_not.mp (fun h => hb (Or.inl h))
          have hnb2 : t1 (PVSim.Prelude.sourceFrame ctx sec.root).address = none := Classical.not_not.mp (fun h => hb (Or.inr (Or.inl h)))
          have hnb3 : t1 (bindingFrame ctx).address = none := Classical.not_not.mp (fun h => hb (Or.inr (Or.inr h)))
          have hmf_ne_bf : (maskFrame ctx sec.root).address ≠ (ExtraFrame.precommit x.pubBytes s.variant digest sec.nonce).address :=
            extraFrame_ne_precommit_of_material (Or.inl ⟨_, _, _, _, rfl⟩) _ _ _ _
          have hsf_ne_bf : (PVSim.Prelude.sourceFrame ctx sec.root).address ≠ (ExtraFrame.precommit x.pubBytes s.variant digest sec.nonce).address :=
            extraFrame_ne_precommit_of_material (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩)) _ _ _ _
          have haf_ne_bf : (bindingFrame ctx).address ≠ (ExtraFrame.precommit x.pubBytes s.variant digest sec.nonce).address :=
            extraFrame_ne_precommit_of_material (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩))) _ _ _ _
          have hmf_fresh : t2 (maskFrame ctx sec.root).address = none := by simp [t2, put, hmf_ne_bf, hnb1]
          have hsf_fresh2 : t2 (PVSim.Prelude.sourceFrame ctx sec.root).address = none := by simp [t2, put, hsf_ne_bf, hnb2]
          have haf_fresh2 : t2 (bindingFrame ctx).address = none := by simp [t2, put, haf_ne_bf, hnb3]
          -- Step 3: fresh `maskSeed` ask → uniform `mSeed`
          rw [lazyMean_ask_none _ _ _ _ hmf_fresh]
          let B_after_m : ℚ := transportC_pin3 * (failFrac B : ℚ) +
            (if countStreams then (4096 : ℚ) / (2 : ℚ) ^ 496 else 0) +
            (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
            ((146 * (M + 4500000) : ℕ) : ℚ) / (2 : ℚ) ^ 256
          have hBam0 : 0 ≤ B_after_m := by
            have h1 : (0 : ℚ) ≤ if countStreams then (4096 : ℚ) / (2 : ℚ) ^ 496 else 0 := by cases countStreams <;> positivity
            exact add_nonneg (add_nonneg (add_nonneg hB_nn h1) hexh0)
              (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) 256))
          let S3 : Finset Bytes := insert (maskFrame ctx sec.root).address S2
          have hS3M : S3.card ≤ M + 3 := by
            dsimp only [S3]; have := Finset.card_insert_le (maskFrame ctx sec.root).address S2; omega
          have hexpM_prob : uMean (fun mSeed : State => ind (∃ addr ∈ S3, (addr.drop (addr.length - 40)).take 32 = bytes mSeed)) ≤
              (S3.card : ℚ) / (2 : ℚ) ^ 256 := expand_collision_prob_le S3
          refine (uMean_mono (g := fun mSeed =>
            B_after_m + (if countStreams then (21345 : ℚ) / (2 : ℚ) ^ 496 else 0) +
            ind (∃ addr ∈ S3, (addr.drop (addr.length - 40)).take 32 = bytes mSeed)) (fun mSeed => ?_)).trans (by
            rw [uMean_add, uMean_const]
            dsimp only [B_after_m, B_post_b]
            have hstr_split : (if countStreams then (4096 : ℚ) / (2 : ℚ) ^ 496 else 0) +
                (if countStreams then (21345 : ℚ) / (2 : ℚ) ^ 496 else 0) =
                (if countStreams then (21345 : ℚ) / (2 : ℚ) ^ 496 + (4096 : ℚ) / (2 : ℚ) ^ 496 else 0) := by
              cases countStreams <;> simp [add_comm]
            have hnum : 146 * (M + 4500000) + S3.card ≤ 147 * (M + 4500000) := by omega
            have hcoll : ((146 * (M + 4500000) : ℕ) : ℚ) / (2 : ℚ) ^ 256 + (S3.card : ℚ) / (2 : ℚ) ^ 256 ≤
                ((147 * (M + 4500000) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
              rw [← add_div, ← Nat.cast_add]
              exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
            linarith)
          by_cases hbm : ∃ addr ∈ S3, (addr.drop (addr.length - 40)).take 32 = bytes mSeed
          · simp only [hbm, ind, ite_true]
            refine ((lazyMean_mono _ _ (fun v => hobs1 v.2)).trans (le_of_eq (lazyMean_const _ _ 1))).trans ?_
            have h1 : (0 : ℚ) ≤ if countStreams then (21345 : ℚ) / (2 : ℚ) ^ 496 else 0 := by cases countStreams <;> positivity
            linarith
          · simp only [hbm, ind, ite_false, add_zero]
            let t3 := put t2 (maskFrame ctx sec.root).address mSeed
            have ht3 : TableBounded t3 S3 := tableBounded_put ht2 _ mSeed
            have hm_fresh : ∀ j < 2 * 21345, t3 (ExtraFrame.expand false mSeed j).address = none := by
              intro j _
              by_contra hne
              exact hbm ⟨_, ht3 _ hne, expand_drop40_take32 false mSeed j⟩
            have hsf_fresh3 : t3 (PVSim.Prelude.sourceFrame ctx sec.root).address = none := by
              simp [t3, put, sourceFrame_ne_maskFrame ctx sec.root, hsf_fresh2]
            have haf_fresh3 : t3 (bindingFrame ctx).address = none := by
              simp [t3, put, bindingFrame_ne_maskFrame ctx sec.root, haf_fresh2]
            -- Step 4: `streamCode false mSeed 21345` (`.maskExhausted ≤ 21345 / 2^496`)
            have hmask_exh := lazyMean_maskStream_exhaust_le mSeed t3 hm_fresh
            refine (lazyMean_bind_stream_le (streamCode false mSeed 21345 initial) onMaskExhaust _
              t3 S3 ht3 (16 * 21345) (fun addr => ∃ c, addr = (ExtraFrame.expand false mSeed c).address)
              (fun H => (streamCode_reads_bound false mSeed 21345 H).1)
              (fun H => (streamCode_reads_bound false mSeed 21345 H).2)
              obs (if countStreams then 1 else 0) B_after_m hcStr0 hBam0 hmask
              (fun rM ms S4 _ ht4 hS4c hpredM => by
                let t4 := putReads t3 rM.1
                have hS4M : S4.card ≤ M + 341523 := by omega
                have hsf_fresh4 : t4 (PVSim.Prelude.sourceFrame ctx sec.root).address = none :=
                  putReads_none_of_forall_ne hsf_fresh3 rM.1 (fun av hav heq => by
                    obtain ⟨c, hc⟩ := hpredM av hav
                    have hl := congrArg List.length (hc.symm.trans heq)
                    have h1 := expand_false_addr_len mSeed c
                    have h2 := sourceSeed_addr_len ctx.binding ctx.digest ctx.nonce sec.root
                    change (ExtraFrame.expand false mSeed c).address.length =
                      (ExtraFrame.sourceSeed ctx.binding ctx.digest ctx.nonce sec.root).address.length at hl
                    omega)
                have haf_fresh4 : t4 (bindingFrame ctx).address = none :=
                  putReads_none_of_forall_ne haf_fresh3 rM.1 (fun av hav heq => by
                    obtain ⟨c, hc⟩ := hpredM av hav
                    have hl := congrArg List.length (hc.symm.trans heq)
                    have h1 := expand_false_addr_len mSeed c
                    have h2 := attemptBinding_addr_len_ge ctx.binding ctx.digest ctx.nonce
                    change (ExtraFrame.expand false mSeed c).address.length =
                      (ExtraFrame.attemptBinding ctx.binding ctx.digest ctx.nonce).address.length at hl
                    omega)
                -- Step 5a: fresh `sourceSeed` ask → uniform `sSeed`
                rw [lazyMean_ask_none _ _ _ _ hsf_fresh4]
                refine (uMean_mono (g := fun _ => B_after_m) (fun sSeed => ?_)).trans (le_of_eq (uMean_const _))
                let t5a := put t4 (PVSim.Prelude.sourceFrame ctx sec.root).address sSeed
                let S5a := insert (PVSim.Prelude.sourceFrame ctx sec.root).address S4
                have ht5a : TableBounded t5a S5a := tableBounded_put ht4 _ sSeed
                have hS5aM : S5a.card ≤ M + 341524 := by
                  dsimp only [S5a]; have := Finset.card_insert_le (PVSim.Prelude.sourceFrame ctx sec.root).address S4; omega
                have haf_fresh5a : t5a (bindingFrame ctx).address = none := by
                  simp [t5a, put, bindingFrame_ne_sourceFrame ctx sec.root, haf_fresh4]
                -- Step 5b: fresh `attemptBinding` ask → uniform `aBind` (avoiding `dSeed` and `salt0`)
                rw [lazyMean_ask_none _ _ _ _ haf_fresh5a]
                let B_after_a : ℚ := transportC_pin3 * (failFrac B : ℚ) +
                  (if countStreams then (4096 : ℚ) / (2 : ℚ) ^ 496 else 0) +
                  (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
                  ((144 * (M + 4500000) : ℕ) : ℚ) / (2 : ℚ) ^ 256
                have hBaa0 : 0 ≤ B_after_a := by
                  have h1 : (0 : ℚ) ≤ if countStreams then (4096 : ℚ) / (2 : ℚ) ^ 496 else 0 := by cases countStreams <;> positivity
                  exact add_nonneg (add_nonneg (add_nonneg hB_nn h1) hexh0)
                    (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) 256))
                let badA : State → Prop := fun aBind =>
                  t5a (ExtraFrame.dSeed aBind sSeed).address ≠ none ∨
                  t5a (ExtraFrame.salt aBind sec.nonce 0x71 0 sec.saltSeed).address ≠ none
                have hbadA_prob : uMean (fun aBind : State => ind (badA aBind)) ≤
                    ((2 * S5a.card : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
                  have hle : ∀ aBind, ind (badA aBind) ≤
                      ind (t5a (ExtraFrame.dSeed aBind sSeed).address ≠ none) +
                      ind (t5a (ExtraFrame.salt aBind sec.nonce 0x71 0 sec.saltSeed).address ≠ none) :=
                    fun aBind => ind_or_le _ _
                  refine (uMean_mono hle).trans ?_
                  rw [uMean_add]
                  have c1 := collision_prob_le_of_inj ht5a _ (dSeed_inj_aBind sSeed)
                  have c2 := collision_prob_le_of_inj ht5a _ (salt_inj_aBind sec.nonce 0x71 0 sec.saltSeed)
                  have hsum : (S5a.card : ℚ) / (2 : ℚ) ^ 256 + (S5a.card : ℚ) / (2 : ℚ) ^ 256 =
                      ((2 * S5a.card : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
                    rw [← add_div]; push_cast; ring
                  linarith
                refine (uMean_mono (g := fun aBind => B_after_a + ind (badA aBind)) (fun aBind => ?_)).trans (by
                  rw [uMean_add, uMean_const]
                  dsimp only [B_after_a, B_after_m]
                  have hnum : 144 * (M + 4500000) + 2 * S5a.card ≤ 146 * (M + 4500000) := by omega
                  have hcoll : ((144 * (M + 4500000) : ℕ) : ℚ) / (2 : ℚ) ^ 256 +
                      ((2 * S5a.card : ℕ) : ℚ) / (2 : ℚ) ^ 256 ≤
                      ((146 * (M + 4500000) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
                    rw [← add_div, ← Nat.cast_add]
                    exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
                  linarith)
                by_cases hba : badA aBind
                · simp only [hba, ind, ite_true]
                  refine ((lazyMean_mono _ _ (fun v => hobs1 v.2)).trans (le_of_eq (lazyMean_const _ _ 1))).trans ?_
                  linarith
                · simp only [hba, ind, ite_false, add_zero]
                  have hds_fresh5a : t5a (ExtraFrame.dSeed aBind sSeed).address = none :=
                    Classical.not_not.mp (fun h => hba (Or.inl h))
                  have hsalt0_fresh5a : t5a (ExtraFrame.salt aBind sec.nonce 0x71 0 sec.saltSeed).address = none :=
                    Classical.not_not.mp (fun h => hba (Or.inr h))
                  let t5b := put t5a (bindingFrame ctx).address aBind
                  let S5b := insert (bindingFrame ctx).address S5a
                  have ht5b : TableBounded t5b S5b := tableBounded_put ht5a _ aBind
                  have hS5bM : S5b.card ≤ M + 341525 := by
                    dsimp only [S5b]; have := Finset.card_insert_le (bindingFrame ctx).address S5a; omega
                  have hds_ne_af : (ExtraFrame.dSeed aBind sSeed).address ≠ (bindingFrame ctx).address := by
                    intro heq; have hl := congrArg List.length heq
                    have h1 := dSeed_addr_len aBind sSeed
                    have h2 := attemptBinding_addr_len_ge ctx.binding ctx.digest ctx.nonce
                    change (ExtraFrame.dSeed aBind sSeed).address.length =
                      (ExtraFrame.attemptBinding ctx.binding ctx.digest ctx.nonce).address.length at hl
                    omega
                  have hsalt0_ne_af : (ExtraFrame.salt aBind sec.nonce 0x71 0 sec.saltSeed).address ≠ (bindingFrame ctx).address := by
                    intro heq; have hl := congrArg List.length heq
                    have h1 := salt_addr_len aBind sec.nonce 0x71 0 sec.saltSeed
                    have h2 := attemptBinding_addr_len_ge ctx.binding ctx.digest ctx.nonce
                    change (ExtraFrame.salt aBind sec.nonce 0x71 0 sec.saltSeed).address.length =
                      (ExtraFrame.attemptBinding ctx.binding ctx.digest ctx.nonce).address.length at hl
                    omega
                  have hds_fresh5b : t5b (ExtraFrame.dSeed aBind sSeed).address = none := by
                    simp [t5b, put, hds_ne_af, hds_fresh5a]
                  have hsalt0_fresh5b : t5b (ExtraFrame.salt aBind sec.nonce 0x71 0 sec.saltSeed).address = none := by
                    simp [t5b, put, hsalt0_ne_af, hsalt0_fresh5a]
                  -- Step 5c: fresh `dSeed` ask → uniform `dSeed` (avoiding `expand true dSeed j`)
                  rw [lazyMean_ask_none _ _ _ _ hds_fresh5b]
                  let B_after_d : ℚ := transportC_pin3 * (failFrac B : ℚ) +
                    (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
                    ((143 * (M + 4500000) : ℕ) : ℚ) / (2 : ℚ) ^ 256
                  have hBad0 : 0 ≤ B_after_d :=
                    add_nonneg (add_nonneg hB_nn hexh0)
                      (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) 256))
                  let S5c := insert (ExtraFrame.dSeed aBind sSeed).address S5b
                  have hS5cM : S5c.card ≤ M + 341526 := by
                    dsimp only [S5c]; have := Finset.card_insert_le (ExtraFrame.dSeed aBind sSeed).address S5b; omega
                  have hexpD_prob : uMean (fun dSeed : State => ind (∃ addr ∈ S5c, (addr.drop (addr.length - 40)).take 32 = bytes dSeed)) ≤
                      (S5c.card : ℚ) / (2 : ℚ) ^ 256 := expand_collision_prob_le S5c
                  refine (uMean_mono (g := fun dSeed =>
                    B_after_d + (if countStreams then (4096 : ℚ) / (2 : ℚ) ^ 496 else 0) +
                    ind (∃ addr ∈ S5c, (addr.drop (addr.length - 40)).take 32 = bytes dSeed)) (fun dSeed => ?_)).trans (by
                    rw [uMean_add, uMean_const]
                    dsimp only [B_after_d, B_after_a]
                    have hnum : 143 * (M + 4500000) + S5c.card ≤ 144 * (M + 4500000) := by omega
                    have hcoll : ((143 * (M + 4500000) : ℕ) : ℚ) / (2 : ℚ) ^ 256 + (S5c.card : ℚ) / (2 : ℚ) ^ 256 ≤
                        ((144 * (M + 4500000) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
                      rw [← add_div, ← Nat.cast_add]
                      exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
                    linarith)
                  by_cases hbd : ∃ addr ∈ S5c, (addr.drop (addr.length - 40)).take 32 = bytes dSeed
                  · simp only [hbd, ind, ite_true]
                    refine ((lazyMean_mono _ _ (fun v => hobs1 v.2)).trans (le_of_eq (lazyMean_const _ _ 1))).trans ?_
                    have h1 : (0 : ℚ) ≤ if countStreams then (4096 : ℚ) / (2 : ℚ) ^ 496 else 0 := by cases countStreams <;> positivity
                    linarith
                  · simp only [hbd, ind, ite_false, add_zero]
                    let t5c := put t5b (ExtraFrame.dSeed aBind sSeed).address dSeed
                    have ht5c : TableBounded t5c S5c := tableBounded_put ht5b _ dSeed
                    have hd_fresh : ∀ j < 2 * 4096, t5c (ExtraFrame.expand true dSeed j).address = none := by
                      intro j _
                      by_contra hne
                      exact hbd ⟨_, ht5c _ hne, expand_drop40_take32 true dSeed j⟩
                    have hsalt0_ne_ds : (ExtraFrame.salt aBind sec.nonce 0x71 0 sec.saltSeed).address ≠
                        (ExtraFrame.dSeed aBind sSeed).address := by
                      intro heq; have hl := congrArg List.length heq
                      have h1 := salt_addr_len aBind sec.nonce 0x71 0 sec.saltSeed
                      have h2 := dSeed_addr_len aBind sSeed
                      omega
                    have hsalt0_fresh5c : t5c (ExtraFrame.salt aBind sec.nonce 0x71 0 sec.saltSeed).address = none := by
                      simp [t5c, put, hsalt0_ne_ds, hsalt0_fresh5b]
                    -- Step 6: `streamCode true dSeed 4096` (`.dExhausted ≤ 4096 / 2^496`)
                    have hd_exh := lazyMean_dStream_exhaust_le dSeed t5c hd_fresh
                    refine (lazyMean_bind_stream_le (streamCode true dSeed 4096 initial) onDExhaust _
                      t5c S5c ht5c (16 * 4096) (fun addr => ∃ c, addr = (ExtraFrame.expand true dSeed c).address)
                      (fun H => (streamCode_reads_bound true dSeed 4096 H).1)
                      (fun H => (streamCode_reads_bound true dSeed 4096 H).2)
                      obs (if countStreams then 1 else 0) B_after_d hcStr0 hBad0 hdexh
                      (fun rD ds S6 _ ht6 hS6c hpredD => by
                        let t6 := putReads t5c rD.1
                        have hS6M : S6.card ≤ M + 407062 := by omega
                        let salt0Addr := (ExtraFrame.salt aBind sec.nonce 0x71 0 sec.saltSeed).address
                        have hsalt0_fresh6 : t6 salt0Addr = none :=
                          putReads_none_of_forall_ne hsalt0_fresh5c rD.1 (fun av hav heq => by
                            obtain ⟨c, hc⟩ := hpredD av hav
                            have hl := congrArg List.length (hc.symm.trans heq)
                            have h1 := expand_true_addr_len dSeed c
                            have h2 := salt_addr_len aBind sec.nonce 0x71 0 sec.saltSeed
                            omega)
                        let payload := eraseEncoder d.encoder d.witness ⟨ms⟩ ds
                        let pad := s.padding ⟨payload, ms, ds⟩
                        -- Step 7a: `saltsCode ctx sec.saltSeed 0x71 (range' 1 (2^18 - 1))`
                        refine lazyMean_bind_pred (saltsCode ctx sec.saltSeed 0x71 (List.range' 1 (2 ^ 18 - 1))) _
                          t6 S6 ht6 524288 (fun addr => addr ≠ salt0Addr)
                          (fun H => by rw [saltsCode_reads_length, List.length_range']; norm_num)
                          (fun H av hav => saltsCode_ne_salt0_clean ctx sec.saltSeed 0x71 aBind sec.nonce
                            (List.range' 1 (2 ^ 18 - 1))
                            (Or.inr (fun i hi => by rw [List.mem_range'] at hi; omega)) H av hav)
                          obs B_after_d (fun rC1 S7a ht7a hS7ac hne7a => by
                            let t7a := putReads t6 rC1.1
                            have hS7aM : S7a.card ≤ M + 931350 := by omega
                            have hsalt0_fresh7a : t7a salt0Addr = none :=
                              putReads_none_of_forall_ne hsalt0_fresh6 rC1.1 (fun av hav heq => hne7a av hav heq)
                            -- Step 7b: `saltsCode ctx sec.saltSeed 0xf1 (range (2^18))`
                            refine lazyMean_bind_pred (saltsCode ctx sec.saltSeed 0xf1 (List.range (2 ^ 18))) _
                              t7a S7a ht7a 524288 (fun addr => addr ≠ salt0Addr)
                              (fun H => by rw [saltsCode_reads_length, List.length_range]; norm_num)
                              (fun H av hav => saltsCode_ne_salt0_clean ctx sec.saltSeed 0xf1 aBind sec.nonce
                                (List.range (2 ^ 18)) (Or.inl (by decide)) H av hav)
                              obs B_after_d (fun rC2 S7b ht7b hS7bc hne7b => by
                                let t7b := putReads t7a rC2.1
                                have hS7bM : S7b.card ≤ M + 1455638 := by omega
                                have hsalt0_fresh7b : t7b salt0Addr = none :=
                                  putReads_none_of_forall_ne hsalt0_fresh7a rC2.1 (fun av hav heq => hne7b av hav heq)
                                -- Step 7c: `rightSiblingsCode 18`
                                refine lazyMean_bind_pred
                                  (rightSiblingsCode x payload (fun i => answerAt (PVSim.Causal.zero :: rC1.2.1) i) 18) _
                                  t7b S7b ht7b 524288 (fun addr => addr ≠ salt0Addr)
                                  (fun H => by
                                    have hl := rightSiblingsCode_reads_len x payload (fun i => answerAt (PVSim.Causal.zero :: rC1.2.1) i) H 18
                                    omega)
                                  (fun H av hav heq => by
                                    have hh := rightSiblingsCode_reads_head x payload (fun i => answerAt (PVSim.Causal.zero :: rC1.2.1) i) H 18 av hav
                                    have h97 : salt0Addr[0]? = some 97 := salt_addr_byte0 aBind sec.nonce 0x71 0 sec.saltSeed
                                    rw [heq, h97] at hh
                                    rcases hh with h16 | h18
                                    · exact absurd h16 (by decide)
                                    · exact absurd h18 (by decide))
                                  obs B_after_d (fun rSib S7c ht7c hS7cc hne7c => by
                                    let t7c := putReads t7b rSib.1
                                    let rightSib := rSib.2
                                    have hS7cM : S7c.card ≤ M + 1979926 := by omega
                                    have hsalt0_fresh7c : t7c salt0Addr = none :=
                                      putReads_none_of_forall_ne hsalt0_fresh7b rSib.1 (fun av hav heq => hne7c av hav heq)
                                    -- Step 8a: fresh `salt0` ask → uniform `salt0` (avoiding `leaf 0`)
                                    rw [lazyMean_ask_none _ _ _ _ hsalt0_fresh7c]
                                    let B_after_s0 : ℚ := transportC_pin3 * (failFrac B : ℚ) +
                                      (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
                                      ((142 * (M + 4500000) : ℕ) : ℚ) / (2 : ℚ) ^ 256
                                    have hBas0 : 0 ≤ B_after_s0 :=
                                      add_nonneg (add_nonneg hB_nn hexh0)
                                        (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) 256))
                                    have hbadSalt0 : uMean (fun salt0 : State =>
                                        ind (t7c (frameAddress x (.leaf 0x71 (payload 0) salt0)) ≠ none)) ≤
                                        (S7c.card : ℚ) / (2 : ℚ) ^ 256 :=
                                      collision_prob_le_of_inj ht7c _ (saltedLeafAddress_inj_salt 0x71 (payload 0))
                                    refine (uMean_mono (g := fun salt0 => B_after_s0 +
                                      ind (t7c (frameAddress x (.leaf 0x71 (payload 0) salt0)) ≠ none)) (fun salt0 => ?_)).trans (by
                                      rw [uMean_add, uMean_const]
                                      dsimp only [B_after_s0, B_after_d]
                                      have hnum : 142 * (M + 4500000) + S7c.card ≤ 143 * (M + 4500000) := by omega
                                      have hcoll : ((142 * (M + 4500000) : ℕ) : ℚ) / (2 : ℚ) ^ 256 + (S7c.card : ℚ) / (2 : ℚ) ^ 256 ≤
                                          ((143 * (M + 4500000) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
                                        rw [← add_div, ← Nat.cast_add]
                                        exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
                                      linarith)
                                    by_cases hbs0 : t7c (frameAddress x (.leaf 0x71 (payload 0) salt0)) ≠ none
                                    · rw [ind, if_pos hbs0]
                                      refine ((lazyMean_mono _ _ (fun v => hobs1 v.2)).trans (le_of_eq (lazyMean_const _ _ 1))).trans ?_
                                      linarith
                                    · rw [ind, if_neg hbs0, add_zero]
                                      have hleaf_fresh7c : t7c (frameAddress x (.leaf 0x71 (payload 0) salt0)) = none :=
                                        Classical.not_not.mp hbs0
                                      let t8a := put t7c salt0Addr salt0
                                      let S8a := insert salt0Addr S7c
                                      have ht8a : TableBounded t8a S8a := tableBounded_put ht7c _ salt0
                                      have hS8aM : S8a.card ≤ M + 1979927 := by
                                        dsimp only [S8a]; have := Finset.card_insert_le salt0Addr S7c; omega
                                      have hleaf_ne_salt0 : frameAddress x (.leaf 0x71 (payload 0) salt0) ≠ salt0Addr := by
                                        intro heq
                                        have h0 := congrArg (fun l : Bytes => l[0]?) heq
                                        have h16 : (frameAddress x (.leaf 0x71 (payload 0) salt0))[0]? = some 16 :=
                                          leaf_byte0_16 0x71 (payload 0) salt0
                                        have h97 : salt0Addr[0]? = some 97 := salt_addr_byte0 aBind sec.nonce 0x71 0 sec.saltSeed
                                        rw [h16, h97] at h0; exact absurd h0 (by decide)
                                      have hleaf_fresh8a : t8a (frameAddress x (.leaf 0x71 (payload 0) salt0)) = none := by
                                        simp [t8a, put, hleaf_ne_salt0, hleaf_fresh7c]
                                      -- Step 8b: fresh `h0` (leaf 0) ask → uniform `h0` (avoiding `node 0`)
                                      rw [lazyMean_ask_none _ _ _ _ hleaf_fresh8a]
                                      let B_after_h0 : ℚ := transportC_pin3 * (failFrac B : ℚ) +
                                        (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
                                        ((141 * (M + 4500000) : ℕ) : ℚ) / (2 : ℚ) ^ 256
                                      have hBah0 : 0 ≤ B_after_h0 :=
                                        add_nonneg (add_nonneg hB_nn hexh0)
                                          (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) 256))
                                      have hbadH0 : uMean (fun h0 : State =>
                                          ind (t8a (AspisRR.Fixed.nodeAddress h0 (rightSib 0)) ≠ none)) ≤
                                          (S8a.card : ℚ) / (2 : ℚ) ^ 256 :=
                                        collision_prob_le_of_inj ht8a _ (nodeAddress_inj_left (rightSib 0))
                                      refine (uMean_mono (g := fun h0 => B_after_h0 +
                                        ind (t8a (AspisRR.Fixed.nodeAddress h0 (rightSib 0)) ≠ none)) (fun h0 => ?_)).trans (by
                                        rw [uMean_add, uMean_const]
                                        dsimp only [B_after_h0, B_after_s0]
                                        have hnum : 141 * (M + 4500000) + S8a.card ≤ 142 * (M + 4500000) := by omega
                                        have hcoll : ((141 * (M + 4500000) : ℕ) : ℚ) / (2 : ℚ) ^ 256 + (S8a.card : ℚ) / (2 : ℚ) ^ 256 ≤
                                            ((142 * (M + 4500000) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
                                          rw [← add_div, ← Nat.cast_add]
                                          exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
                                        linarith)
                                      by_cases hbh0 : t8a (AspisRR.Fixed.nodeAddress h0 (rightSib 0)) ≠ none
                                      · rw [ind, if_pos hbh0]
                                        refine ((lazyMean_mono _ _ (fun v => hobs1 v.2)).trans (le_of_eq (lazyMean_const _ _ 1))).trans ?_
                                        linarith
                                      · rw [ind, if_neg hbh0, add_zero]
                                        have hnode_fresh8a : t8a (AspisRR.Fixed.nodeAddress h0 (rightSib 0)) = none :=
                                          Classical.not_not.mp hbh0
                                        let t8b := put t8a (frameAddress x (.leaf 0x71 (payload 0) salt0)) h0
                                        let S8b := insert (frameAddress x (.leaf 0x71 (payload 0) salt0)) S8a
                                        have ht8b : TableBounded t8b S8b := tableBounded_put ht8a _ h0
                                        have hS8bM : S8b.card ≤ M + 1979928 := by
                                          dsimp only [S8b]; have := Finset.card_insert_le (frameAddress x (.leaf 0x71 (payload 0) salt0)) S8a; omega
                                        have hnode_ne_leaf : AspisRR.Fixed.nodeAddress h0 (rightSib 0) ≠
                                            frameAddress x (.leaf 0x71 (payload 0) salt0) := by
                                          intro heq
                                          have h0' := congrArg (fun l : Bytes => l[0]?) heq
                                          have h18 : (AspisRR.Fixed.nodeAddress h0 (rightSib 0))[0]? = some 18 :=
                                            node_byte0_18 h0 (rightSib 0)
                                          have h16 : (frameAddress x (.leaf 0x71 (payload 0) salt0))[0]? = some 16 :=
                                            leaf_byte0_16 0x71 (payload 0) salt0
                                          rw [h18, h16] at h0'; exact absurd h0' (by decide)
                                        have hnode_fresh8b : t8b (AspisRR.Fixed.nodeAddress h0 (rightSib 0)) = none := by
                                          simp [t8b, put, hnode_ne_leaf, hnode_fresh8a]
                                        -- Step 8c: 18-step C1 left-spine chain (`lazyMean_leftSpine_le`)
                                        let B_after_spine : ℚ := transportC_pin3 * (failFrac B : ℚ) +
                                          (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
                                          ((122 * (M + 4500000) : ℕ) : ℚ) / (2 : ℚ) ^ 256
                                        have hBsp0 : 0 ≤ B_after_spine :=
                                          add_nonneg (add_nonneg hB_nn hexh0)
                                            (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) 256))
                                        refine (lazyMean_leftSpine_le x rightSib obs hobs1 18 0 h0 _ t8b S8b ht8b
                                          (by omega) (fun _ => hnode_fresh8b) B_after_spine hBsp0
                                          (fun root t8c S8c ht8c hS8cc hstart_fresh => by
                                            have hS8cM : S8c.card ≤ M + 1979946 := by omega
                                            -- Step 8d: fresh `start` ask → uniform `s0` with `FreshPrefix`
                                            let B_post_s0 : ℚ := transportC_pin3 * (failFrac B : ℚ) +
                                              (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) +
                                              ((120 * (M + 4500000) : ℕ) : ℚ) / (2 : ℚ) ^ 256
                                            have hBps0 : 0 ≤ B_post_s0 :=
                                              add_nonneg (add_nonneg hB_nn hexh0)
                                                (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) 256))
                                            refine (lazyMean_fresh_ask_le (frameAddress x (.start root)) _ t8c S8c ht8c
                                              hstart_fresh (fun v => obs v.2) (fun v => hobs1 v.2) B_post_s0 hBps0
                                              (fun s0 hfs0 => by
                                                -- Step 8e: `postPrelude_master_transport_le`!
                                                let t8d := put t8c (frameAddress x (.start root)) s0
                                                let S8d := insert (frameAddress x (.start root)) S8c
                                                have ht8d : TableBounded t8d S8d := tableBounded_put ht8c _ s0
                                                have hS8dM : S8d.card ≤ M + 1979947 := by
                                                  dsimp only [S8d]; have := Finset.card_insert_le (frameAddress x (.start root)) S8c; omega
                                                let ready : Ready := ⟨payload, answerAt (salt0 :: rC1.2.1), answerAt rC2.2.1, ms, ds⟩
                                                refine (postPrelude_master_transport_le s d.witness ready (nonceId d.coins.1) ctx sec.saltSeed s0 pad
                                                  onTerminal onPole onExtraMask onEqCircle onQueryExhaust onChallenge
                                                  t8d S8d (M + 1979947) ht8d hS8dM hfs0 obs hobs1 B countExhaust
                                                  hterm hpole hextra heqcirc hexh hchal).trans ?_
                                                dsimp only [B_post_s0, deltaColl_transcript, Q_fold]
                                                have hnum : 120 * (M + 1979947 + 2 * 1048576 + 200) ≤ 120 * (M + 4500000) := by omega
                                                have hcoll : ((120 * (M + 1979947 + 2 * 1048576 + 200) : ℕ) : ℚ) / (2 : ℚ) ^ 256 ≤
                                                    ((120 * (M + 4500000) : ℕ) : ℚ) / (2 : ℚ) ^ 256 :=
                                                  div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
                                                linarith)).trans ?_
                                            dsimp only [B_post_s0, B_after_spine]
                                            have hnum : 120 * (M + 4500000) + 2 * (S8c.card + 1) ≤ 122 * (M + 4500000) := by omega
                                            have hcoll : ((120 * (M + 4500000) : ℕ) : ℚ) / (2 : ℚ) ^ 256 +
                                                ((2 * (S8c.card + 1) : ℕ) : ℚ) / (2 : ℚ) ^ 256 ≤
                                                ((122 * (M + 4500000) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
                                              rw [← add_div, ← Nat.cast_add]
                                              exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
                                            linarith)).trans ?_
                                        dsimp only [B_after_spine, B_after_h0]
                                        have hnum : 122 * (M + 4500000) + 18 * (S8b.card + 18) ≤ 141 * (M + 4500000) := by omega
                                        have hcoll : ((122 * (M + 4500000) : ℕ) : ℚ) / (2 : ℚ) ^ 256 +
                                            ((18 * (S8b.card + 18) : ℕ) : ℚ) / (2 : ℚ) ^ 256 ≤
                                            ((141 * (M + 4500000) : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by
                                          rw [← add_div, ← Nat.cast_add]
                                          exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
                                        linarith))))).trans ?_
                    have hmul : (if countStreams then (1 : ℚ) else 0) *
                        lazyMean (streamCode true dSeed 4096 initial) t5c (fun v => ind (v.2.value = none)) ≤
                        (if countStreams then (4096 : ℚ) / (2 : ℚ) ^ 496 else 0) := by
                      cases countStreams
                      · simp
                      · simp only [↓reduceIte, one_mul]; exact hd_exh
                    linarith)).trans ?_
            have hmul : (if countStreams then (1 : ℚ) else 0) *
                lazyMean (streamCode false mSeed 21345 initial) t3 (fun v => ind (v.2.value = none)) ≤
                (if countStreams then (21345 : ℚ) / (2 : ℚ) ^ 496 else 0) := by
              cases countStreams
              · simp
              · simp only [↓reduceIte, one_mul]; exact hmask_exh
            linarith
    -- Discharge the initial `statement` ask (whether cached or fresh in `t`)
    have lazyMean_ask_some : ∀ {Q A O : Type} [Fintype A] [DecidableEq Q]
        (q : Q) (k : A → Program Q A O) (t' : Table Q A) (a : A) (obs' : View Q A O → ℚ),
        t' q = some a →
        lazyMean (.ask q k) t' obs' = lazyMean (k a) t' (fun r => obs' ((q, a) :: r.1, r.2)) := by
      intro _ _ _ _ _ q k t' a obs' h
      simp only [lazyMean, h]
    cases hpf : t (ExtraFrame.statement x.pubBytes).address with
    | some digest =>
      rw [lazyMean_ask_some _ _ _ _ _ hpf]
      exact hstep_digest digest t S ht (by omega) hpre
    | none =>
      rw [lazyMean_ask_none _ _ _ _ hpf]
      refine (uMean_mono (g := fun _ => transportC_pin3 * (failFrac B : ℚ) +
          (if countStreams then (21345 : ℚ) / (2 : ℚ) ^ 496 + (4096 : ℚ) / (2 : ℚ) ^ 496 else 0) +
          (if countExhaust then 1 / (2 : ℚ) ^ 454 else 0) + deltaColl_attempt M) (fun digest => ?_)).trans (le_of_eq (uMean_const _))
      have hpre1 : NoUnreservedPrecommit x.pubBytes s.variant store (insert (ExtraFrame.statement x.pubBytes).address S) := by
        intro addr had dig n heq
        rw [Finset.mem_insert] at had
        rcases had with rfl | had
        · exact absurd heq (statement_ne_precommit x.pubBytes s.variant dig n)
        · exact hpre addr had dig n heq
      exact hstep_digest digest (put t (ExtraFrame.statement x.pubBytes).address digest)
        (insert (ExtraFrame.statement x.pubBytes).address S) (tableBounded_put ht _ digest)
        (by have := Finset.card_insert_le (ExtraFrame.statement x.pubBytes).address S; omega) hpre1

/-! ## 5. Headline Theorems: General Event `B`, One-Attempt Refusal, G35 Application, and 8-Attempt `honestCall21` -/

/-- **GENERAL ONE-ATTEMPT RANDOM-ORACLE TRANSPORT FOR ANY SET `B : AttemptChallenge → Prop`**:
for fixed payment `s`, attempt index `k`, and `store`, over a uniformly random oracle starting from
any table `t` (`TableBounded t S`, `S.card ≤ M`, `NoUnreservedPrecommit`), the probability that the
real prover `attemptCode21` draws a challenge tuple `x ∈ B` is at most
`transportC_pin3 * failFrac B + deltaColl_attempt M`, with `transportC_pin3 ≤ 127 / 125`. -/
theorem attemptDrawsIn21_transport_le {C D : Type}
    (s : CallInputs21 C D) (k : Nat) (store : Store)
    (t : Table Bytes State) (S : Finset Bytes) (M : ℕ)
    (ht : TableBounded t S) (hSM : S.card ≤ M)
    (hpre : NoUnreservedPrecommit s.publicInput.pubBytes s.variant store S)
    (B : AttemptChallenge → Prop) :
    lazyMean (attemptDrawsIn21 s k store B) t (fun v => ind (v.2 = true)) ≤
      transportC_pin3 * (failFrac B : ℚ) + deltaColl_attempt M := by
  rw [lazyMean_outcome_eq_of_eval_eq (attemptDrawsIn21 s k store B) (attemptStaged21_event s k store B) t
    (fun b => ind (b = true)) (fun H => attemptDrawsIn21_eval_eq_staged H s k store B)]
  have h := attemptStaged21_master_transport_le s k store
    (.done false) (.done false) (.done false)
    (fun _ _ => .done false) (fun _ _ _ => .done false) (fun _ _ _ _ _ => .done false) (.done false)
    (fun x => .done (decide (B x)))
    t S M ht hSM hpre (fun b => ind (b = true)) (fun _ => ind_le_one _) B false false
    (fun _ => by simp [lazyMean, ind])
    (fun _ => by simp [lazyMean, ind])
    (fun _ => by simp [lazyMean, ind])
    (fun lam chi _ _ => by
      simp only [lazyMean, ind, Bool.false_eq_true, ↓reduceIte]
      exact uMean_nonneg fun _ => uMean_nonneg fun _ => uMean_nonneg fun _ =>
        uMean_nonneg fun _ => uMean_nonneg fun _ => uMean_nonneg fun _ =>
        uMean_nonneg fun _ => uMean_nonneg fun _ => ind_nonneg _)
    (fun lam chi alpha _ _ => by
      simp only [lazyMean, ind, Bool.false_eq_true, ↓reduceIte]
      exact uMean_nonneg fun _ => uMean_nonneg fun _ => uMean_nonneg fun _ =>
        uMean_nonneg fun _ => uMean_nonneg fun _ => uMean_nonneg fun _ => uMean_nonneg fun _ => ind_nonneg _)
    (fun lam chi alpha t0 t1 _ _ => by
      simp only [lazyMean, ind, Bool.false_eq_true, ↓reduceIte]
      exact uMean_nonneg fun _ => uMean_nonneg fun _ => uMean_nonneg fun _ =>
        uMean_nonneg fun _ => uMean_nonneg fun _ => ind_nonneg _)
    (fun _ => by simp [lazyMean, ind])
    (fun x _ => by simp only [lazyMean, ind, decide_eq_true_eq]; exact le_rfl)
  simpa [attemptStaged21_event] using h

/-- Empty-table corollary of `attemptDrawsIn21_transport_le` (uniform random oracle from scratch). -/
theorem attemptDrawsIn21_transport_empty_le {C D : Type}
    (s : CallInputs21 C D) (k : Nat) (B : AttemptChallenge → Prop) :
    lazyMean (attemptDrawsIn21 s k [] B) (fun _ => none) (fun v => ind (v.2 = true)) ≤
      transportC_pin3 * (failFrac B : ℚ) + deltaColl_attempt 0 :=
  attemptDrawsIn21_transport_le s k [] (fun _ => none) ∅ 0
    tableBounded_empty le_rfl (noUnreservedPrecommit_empty s.publicInput.pubBytes s.variant) B

/-- **ONE-ATTEMPT REAL REFUSAL PROBABILITY BOUND (directly on `ComposeInterface21P.attemptCode21`)**:
for fixed payment `s` wired to the real prover guards (`realModelTraceGuard`, `realModelGuard4`,
`realModelNonDegenerateCheck`), any `fallback : QM31 × QM31`, and any `badPole`,
over a uniformly random oracle starting from `t` (`TableBounded t S`, `S.card ≤ M`, `NoUnreservedPrecommit`):
`Pr[attemptCode21 s k store refuses] ≤`
`  transportC_pin3 * failFrac (Refused fallback badPole)`
`+ transportC_pin3 * (2 * P^2 / P^4)` (Circle Coupling Lemma)
`+ 21345 / 2^496` (`.maskExhausted`)
`+ 4096 / 2^496` (`.dExhausted`)
`+ 1 / 2^454` (`.queryExhausted`)
`+ deltaColl_attempt M` (transcript/prelude collision budget). -/
theorem attemptCode21_refusal_prob_le {C D : Type}
    (s : CallInputs21 C D) (k : Nat) (store : Store)
    (htg : s.traceGuard = ManySpend.Quick.realModelTraceGuard)
    (hg4 : s.guard4 = ManySpend.Quick.realModelGuard4)
    (hnd : s.publicCheck = ManySpend.Quick.realModelNonDegenerateCheck)
    (fallback : QM31 × QM31) (badPole : QM31 → Finset QM31)
    (hpole_imp : ∀ lam chi : QM31,
      s.helper (realRep.symm lam) (realRep.symm chi) = .error .activePole → chi ∈ badPole lam)
    (hextra_imp : ∀ x : AttemptChallenge,
      s.arith4.extraMaskOk (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i))) = false →
      ¬ AspisG34.Pin3.ExtraFullRank (x.alpha 8) (x.alpha 9) ∨
      ¬ PTOP.GuardModel.early16 (issuedOf fallback x) ∨
      ¬ PTOP.GuardModel.earlySearch (issuedOf fallback x))
    (t : Table Bytes State) (S : Finset Bytes) (M : ℕ)
    (ht : TableBounded t S) (hSM : S.card ≤ M)
    (hpre : NoUnreservedPrecommit s.publicInput.pubBytes s.variant store S) :
    lazyMean (attemptCode21 s k store) t (fun v => ind (isRefused21 v.2 = true)) ≤
      transportC_pin3 * (failFrac (AspisG34.Pin3.Refused fallback badPole) : ℚ) +
        transportC_pin3 * ((2 * (P : ℚ) ^ 2) / ((P : ℚ) ^ 4)) +
        (21345 : ℚ) / (2 : ℚ) ^ 496 + (4096 : ℚ) / (2 : ℚ) ^ 496 +
        1 / (2 : ℚ) ^ 454 + deltaColl_attempt M := by
  let pBool : Program Bytes State Bool := bind (attemptCode21 s k store) (fun r => .done (isRefused21 r))
  have hp_eq : lazyMean (attemptCode21 s k store) t (fun v => ind (isRefused21 v.2 = true)) =
      lazyMean pBool t (fun v => ind (v.2 = true)) := by
    rw [lazyMean_bind]; apply lazyMean_congr; intro r; rfl
  rw [hp_eq, lazyMean_outcome_eq_of_eval_eq pBool (attemptStaged21_refusal s k store) t
    (fun b => ind (b = true)) (fun H => by
      simp only [pBool, eval_bind, eval]
      exact attemptCode21_eval_refused_eq_staged H s k store htg hg4 hnd)]
  have h := attemptStaged21_master_transport_le s k store
    (.done false) (.done true) (.done true)
    (fun _ _ => .done true) (fun _ _ _ => .done true) (fun _ _ _ _ _ => .done true) (.done true)
    (fun x =>
      let ch := toRealPublicChallenges7 x
      .done (decide (ManySpend.Quick.realModelTraceGuard ch = false ∨
                     ManySpend.Quick.realModelGuard4 ch = false ∨
                     ManySpend.Quick.realModelNonDegenerateCheck ch = false)))
    t S M ht hSM hpre (fun b => ind (b = true)) (fun _ => ind_le_one _)
    (RefusedReal badPole) true true
    (fun _ => by simp [lazyMean, ind])
    (fun _ => by simp [lazyMean, ind])
    (fun _ => by simp [lazyMean, ind])
    (fun lam chi _ hh => by
      have hp : chi ∈ badPole lam := hpole_imp lam chi hh
      have hall : ∀ (alpha : Fin 10 → QM31) t0 t1 g k a0 a1 q,
          ind (RefusedReal badPole ⟨lam, chi, alpha, t0, t1, g, k, a0, a1, q⟩) = 1 := by
        intro alpha t0 t1 g k a0 a1 q
        simp only [ind, RefusedReal, hp, true_or, ↓reduceIte]
      simp_rw [hall, uMean_const]
      simp [lazyMean, ind])
    (fun lam chi alpha _ hem => by
      have hall : ∀ t0 t1 g k a0 a1 q,
          ind (RefusedReal badPole ⟨lam, chi, alpha, t0, t1, g, k, a0, a1, q⟩) = 1 := by
        intro t0 t1 g k a0 a1 q
        let x : AttemptChallenge := ⟨lam, chi, alpha, t0, t1, g, k, a0, a1, q⟩
        have ⟨h16, hs⟩ := realIssuedOf_early_iff fallback x
        have hmem : RefusedReal badPole x := by
          rcases hextra_imp x hem with he | he16 | hes
          · exact Or.inr (Or.inr (Or.inl he))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (mt h16.mp he16))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mt hs.mp hes)))))
        change ind (RefusedReal badPole x) = 1
        simp [ind, hmem]
      simp_rw [hall, uMean_const]
      simp [lazyMean, ind])
    (fun lam chi alpha t0 t1 _ heq => by
      have hall : ∀ g k a0 a1 q,
          ind (RefusedReal badPole ⟨lam, chi, alpha, t0, t1, g, k, a0, a1, q⟩) = 1 := by
        intro g k a0 a1 q
        have hmem : RefusedReal badPole ⟨lam, chi, alpha, t0, t1, g, k, a0, a1, q⟩ :=
          Or.inr (Or.inl heq)
        simp [ind, hmem]
      simp_rw [hall, uMean_const]
      simp [lazyMean, ind])
    (fun _ => by simp [lazyMean, ind])
    (fun x _ => by
      simp only [lazyMean, decide_eq_true_eq]
      apply ind_mono
      rintro (htg' | hg4' | hnd')
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl htg')))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hg4'))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hnd')))))))
  have hreal : lazyMean (attemptStaged21_refusal s k store) t (fun v => ind (v.2 = true)) ≤
      transportC_pin3 * (failFrac (RefusedReal badPole) : ℚ) +
        ((21345 : ℚ) / (2 : ℚ) ^ 496 + (4096 : ℚ) / (2 : ℚ) ^ 496) +
        1 / (2 : ℚ) ^ 454 + deltaColl_attempt M := by
    simpa [attemptStaged21_refusal] using h
  have hcoup : (failFrac (RefusedReal badPole) : ℚ) ≤
      (failFrac (AspisG34.Pin3.Refused fallback badPole) : ℚ) +
        (2 * (P : ℚ) ^ 2) / ((P : ℚ) ^ 4) := by
    have hnn := Circle.failFrac_refusedReal_le_exact fallback badPole
    exact_mod_cast hnn
  have hc0 : 0 ≤ transportC_pin3 := by
    unfold transportC_pin3
    exact mul_nonneg (pow_nonneg (le_trans zero_le_one one_le_cQ_pin3) 14)
      (pow_nonneg (le_trans zero_le_one one_le_cE_pin3) 4)
  have hmul : transportC_pin3 * (failFrac (RefusedReal badPole) : ℚ) ≤
      transportC_pin3 * ((failFrac (AspisG34.Pin3.Refused fallback badPole) : ℚ) +
        (2 * (P : ℚ) ^ 2) / ((P : ℚ) ^ 4)) :=
    mul_le_mul_of_nonneg_left hcoup hc0
  linarith

/-- Numeric absorption helper for `M ≤ 7 * 3552902`: all transport/circle/exhaustion/collision
overhead plus `transportC_pin3 * (83/1000)` fits inside `85 / 1000`. -/
theorem oneAttempt_numeric_overhead_le {M : ℕ} (hM : M ≤ 7 * 3552902) :
    transportC_pin3 * (83 / 1000 : ℚ) +
      transportC_pin3 * ((2 * (P : ℚ) ^ 2) / ((P : ℚ) ^ 4)) +
      (21345 : ℚ) / (2 : ℚ) ^ 496 + (4096 : ℚ) / (2 : ℚ) ^ 496 +
      1 / (2 : ℚ) ^ 454 + deltaColl_attempt M ≤ 85 / 1000 := by
  have hc_le : transportC_pin3 ≤ 127 / 125 := transportC_pin3_le
  have hcoll_le : deltaColl_attempt M ≤ deltaColl_attempt (7 * 3552902) := by
    unfold deltaColl_attempt
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.mul_le_mul_left 150 (Nat.add_le_add_right hM 4500000)
  have h1 : transportC_pin3 * (83 / 1000 : ℚ) ≤ (127 / 125 : ℚ) * (83 / 1000) :=
    mul_le_mul_of_nonneg_right hc_le (by norm_num)
  have h2 : transportC_pin3 * ((2 * (P : ℚ) ^ 2) / ((P : ℚ) ^ 4)) ≤
      (127 / 125 : ℚ) * ((2 * (P : ℚ) ^ 2) / ((P : ℚ) ^ 4)) :=
    mul_le_mul_of_nonneg_right hc_le (by positivity)
  have hpow496 : (2 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 496 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow454 : (2 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 454 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow256 : (2 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 256 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hm_le : (21345 : ℚ) / (2 : ℚ) ^ 496 ≤ 21345 / (2 : ℚ) ^ 64 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow496
  have hd_le : (4096 : ℚ) / (2 : ℚ) ^ 496 ≤ 4096 / (2 : ℚ) ^ 64 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow496
  have hq_le : (1 : ℚ) / (2 : ℚ) ^ 454 ≤ 1 / (2 : ℚ) ^ 64 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow454
  have hc_coll_le : deltaColl_attempt (7 * 3552902) ≤
      ((150 * (7 * 3552902 + 4500000) : ℕ) : ℚ) / (2 : ℚ) ^ 64 := by
    unfold deltaColl_attempt
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow256
  have hnum : (127 / 125 : ℚ) * (83 / 1000) +
      (127 / 125 : ℚ) * ((2 * (P : ℚ) ^ 2) / ((P : ℚ) ^ 4)) +
      (21345 : ℚ) / (2 : ℚ) ^ 64 + (4096 : ℚ) / (2 : ℚ) ^ 64 +
      1 / (2 : ℚ) ^ 64 + ((150 * (7 * 3552902 + 4500000) : ℕ) : ℚ) / (2 : ℚ) ^ 64 ≤ 85 / 1000 := by
    unfold FieldInstance54.P
    norm_num
  linarith

/-- **ONE-ATTEMPT REFUSAL PROBABILITY VIA G35 THREE OPEN GUARDS** (exact + numeric):
applies `AspisG35.Trace.real_perAttempt_refusal_bound_of_three_open_guards` keeping the three open
guards `earlySearch` (`pGuard3`), `G4d` (`pG4d`), and `G4eTailPass` (`pG4eTail`) as named terms.
For any `M ≤ 7 * 3552902`, `Pr[attempt refuses] ≤ 85 / 1000 + (127 / 125) * (pGuard3 + pG4d + pG4eTail)`. -/
theorem attemptCode21_refusal_prob_of_three_open_guards {C D : Type}
    (s : CallInputs21 C D) (k : Nat) (store : Store)
    (htg : s.traceGuard = ManySpend.Quick.realModelTraceGuard)
    (hg4 : s.guard4 = ManySpend.Quick.realModelGuard4)
    (hnd : s.publicCheck = ManySpend.Quick.realModelNonDegenerateCheck)
    (fallback : QM31 × QM31) (badPole : QM31 → Finset QM31)
    (hpole_imp : ∀ lam chi : QM31,
      s.helper (realRep.symm lam) (realRep.symm chi) = .error .activePole → chi ∈ badPole lam)
    (hextra_imp : ∀ x : AttemptChallenge,
      s.arith4.extraMaskOk (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i))) = false →
      ¬ AspisG34.Pin3.ExtraFullRank (x.alpha 8) (x.alpha 9) ∨
      ¬ PTOP.GuardModel.early16 (issuedOf fallback x) ∨
      ¬ PTOP.GuardModel.earlySearch (issuedOf fallback x))
    (hpole : ∀ lam : QM31, (badPole lam).card ≤ 4096)
    (pGuard3 pG4d pG4eTail : NNRat)
    (hGuard3 : failFrac (fun x : AttemptChallenge =>
      ¬ PTOP.GuardModel.earlySearch (issuedOf fallback x)) ≤ pGuard3)
    (hG4d : failFrac (fun x : AttemptChallenge =>
      ¬ PTOP.EndLink.G4d (matricesFixed (issuedOf fallback x))) ≤ pG4d)
    (hG4eTail : failFrac (fun x : AttemptChallenge =>
      ¬ G4eTailPass (matricesFixed (issuedOf fallback x))) ≤ pG4eTail)
    (t : Table Bytes State) (S : Finset Bytes) (M : ℕ)
    (ht : TableBounded t S) (hSM : S.card ≤ M) (hM : M ≤ 7 * 3552902)
    (hpre : NoUnreservedPrecommit s.publicInput.pubBytes s.variant store S) :
    lazyMean (attemptCode21 s k store) t (fun v => ind (isRefused21 v.2 = true)) ≤
      85 / 1000 + (127 / 125 : ℚ) * ((pGuard3 : ℚ) + (pG4d : ℚ) + (pG4eTail : ℚ)) := by
  have h1 := attemptCode21_refusal_prob_le s k store htg hg4 hnd fallback badPole
    hpole_imp hextra_imp t S M ht hSM hpre
  have hg35 : (failFrac (AspisG34.Pin3.Refused fallback badPole) : ℚ) ≤
      (83 / 1000 : ℚ) + (pGuard3 : ℚ) + (pG4d : ℚ) + (pG4eTail : ℚ) := by
    have hnn := AspisG35.Trace.real_perAttempt_refusal_bound_of_three_open_guards
      fallback badPole hpole pGuard3 pG4d pG4eTail hGuard3 hG4d hG4eTail
    exact_mod_cast hnn
  have hc0 : 0 ≤ transportC_pin3 := by
    unfold transportC_pin3
    exact mul_nonneg (pow_nonneg (le_trans zero_le_one one_le_cQ_pin3) 14)
      (pow_nonneg (le_trans zero_le_one one_le_cE_pin3) 4)
  have hmul : transportC_pin3 * (failFrac (AspisG34.Pin3.Refused fallback badPole) : ℚ) ≤
      transportC_pin3 * (83 / 1000 : ℚ) +
        transportC_pin3 * ((pGuard3 : ℚ) + (pG4d : ℚ) + (pG4eTail : ℚ)) := by
    calc _ ≤ transportC_pin3 * ((83 / 1000 : ℚ) + (pGuard3 : ℚ) + (pG4d : ℚ) + (pG4eTail : ℚ)) :=
            mul_le_mul_of_nonneg_left hg35 hc0
      _ = _ := by ring
  have hopen_nn : (0 : ℚ) ≤ (pGuard3 : ℚ) + (pG4d : ℚ) + (pG4eTail : ℚ) :=
    add_nonneg (add_nonneg (NNRat.cast_nonneg _) (NNRat.cast_nonneg _)) (NNRat.cast_nonneg _)
  have hopen_le : transportC_pin3 * ((pGuard3 : ℚ) + (pG4d : ℚ) + (pG4eTail : ℚ)) ≤
      (127 / 125 : ℚ) * ((pGuard3 : ℚ) + (pG4d : ℚ) + (pG4eTail : ℚ)) :=
    mul_le_mul_of_nonneg_right transportC_pin3_le hopen_nn
  have hov := oneAttempt_numeric_overhead_le hM
  linarith

/-- **INDUCTIVE SHARED-ORACLE PRODUCT BOUND FOR `callCode21` (`n` REMAINING ATTEMPTS)**:
if every single attempt `k'` from any valid table of size `≤ M_max` refuses with probability
`≤ pAttempt`, then the probability that `callCode21 s n k store` exhausts all `n` attempts over
the SINGLE shared random oracle is at most `pAttempt ^ n + (n * 3552902) / 2^240`. -/
theorem callCode21_exhausted_prob_le {C D : Type} (s : CallInputs21 C D)
    (M_max : ℕ) (pAttempt : ℚ) (hp0 : 0 ≤ pAttempt)
    (hattempt : ∀ (k' : Nat) (store' : Store) (t' : Table Bytes State) (S' : Finset Bytes),
      TableBounded t' S' → S'.card ≤ M_max →
      NoUnreservedPrecommit s.publicInput.pubBytes s.variant store' S' →
      lazyMean (attemptCode21 s k' store') t' (fun v => ind (isRefused21 v.2 = true)) ≤ pAttempt) :
    ∀ (n k : Nat) (store : Store) (t : Table Bytes State) (S : Finset Bytes),
      TableBounded t S → NoBadTable t →
      NoUnreservedPrecommit s.publicInput.pubBytes s.variant store S →
      S.card + n * 3552902 ≤ M_max + 3552902 →
      lazyMean (callCode21 s n k store) t (fun v => ind (v.2.outcome = .exhausted)) ≤
        pAttempt ^ n + ((n * 3552902 : ℕ) : ℚ) / (2 : ℚ) ^ 240
  | 0, k, store, t, S, _, _, _, _ => by
    simp [callCode21, lazyMean, ind]
  | n + 1, k, store, t, S, ht, hnb, hpre, hcap => by
    simp only [callCode21]
    rw [lazyMean_bind, lazyMean_eq_finite_mean]
    change uMean _ ≤ pAttempt ^ (n + 1) + (((n + 1) * 3552902 : ℕ) : ℚ) / (2 : ℚ) ^ 240
    have hpt : ∀ H : {i // i ∈ support (record (attemptCode21 s k store))} → State,
        let H' := complete t (extend (support (record (attemptCode21 s k store))) H PVSim.Causal.zero)
        let r₁ := eval H' (record (attemptCode21 s k store))
        lazyMean (match r₁.2.2.outcome with
          | .refused _ => bind (callCode21 s n (k + 1) r₁.2.2.store) fun tail =>
              .done (prependAttempt21 k r₁.2.1 r₁.2.2 tail)
          | _ => .done (terminalCall21 k r₁.2.1 r₁.2.2))
          (putReads t r₁.1) (fun v => ind (v.2.outcome = .exhausted)) ≤
        pAttempt ^ n * ind (isRefused21 r₁.2.2 = true) +
          ((n * 3552902 : ℕ) : ℚ) / (2 : ℚ) ^ 240 + ind (HasBadAnswer r₁.1) := by
      intro H
      dsimp only
      let H' := complete t (extend (support (record (attemptCode21 s k store))) H PVSim.Causal.zero)
      let r₁ := eval H' (record (attemptCode21 s k store))
      change lazyMean (match r₁.2.2.outcome with
          | .refused _ => AspisV8R19.OracleProgramOps.bind (callCode21 s n (k + 1) r₁.2.2.store) fun tail =>
              .done (prependAttempt21 k r₁.2.1 r₁.2.2 tail)
          | _ => .done (terminalCall21 k r₁.2.1 r₁.2.2))
          (putReads t r₁.1) (fun v => ind (v.2.outcome = .exhausted)) ≤
        pAttempt ^ n * ind (isRefused21 r₁.2.2 = true) +
          ((n * 3552902 : ℕ) : ℚ) / (2 : ℚ) ^ 240 + ind (HasBadAnswer r₁.1)
      have hr₁_eq : r₁ = ((eval H' (attemptCode21 s k store)).1, eval H' (attemptCode21 s k store)) :=
        record_eval H' (attemptCode21 s k store)
      have hbad_nn : (0 : ℚ) ≤ if HasBadAnswer r₁.1 then 1 else 0 := by
        split_ifs <;> norm_num
      have hrem_nn : (0 : ℚ) ≤ ((n * 3552902 : ℕ) : ℚ) / (2 : ℚ) ^ 240 :=
        div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) 240)
      have hp_nn : 0 ≤ pAttempt ^ n := pow_nonneg hp0 n
      cases hout : r₁.2.2.outcome with
      | terminal why =>
        simp only [terminalCall21, terminalOutcome21, hout, lazyMean, ind, reduceCtorEq, ite_false]
        have hisf : isRefused21 r₁.2.2 = false := by simp [isRefused21, hout]
        simp only [hisf, Bool.false_eq_true, ite_false, mul_zero, zero_add]
        linarith
      | published pub =>
        simp only [terminalCall21, terminalOutcome21, hout, lazyMean, ind, reduceCtorEq, ite_false]
        have hisf : isRefused21 r₁.2.2 = false := by simp [isRefused21, hout]
        simp only [hisf, Bool.false_eq_true, ite_false, mul_zero, zero_add]
        linarith
      | refused why =>
        have hist : isRefused21 r₁.2.2 = true := by simp [isRefused21, hout]
        simp only [hist, ind, ite_true, mul_one]
        by_cases hba : HasBadAnswer r₁.1
        · rw [if_pos hba]
          have hle1 : lazyMean (AspisV8R19.OracleProgramOps.bind (callCode21 s n (k + 1) r₁.2.2.store) fun tail =>
              .done (prependAttempt21 k r₁.2.1 r₁.2.2 tail))
              (putReads t r₁.1) (fun v => if v.2.outcome = .exhausted then (1 : ℚ) else 0) ≤ 1 :=
            (lazyMean_mono _ _ (fun _ => ind_le_one _)).trans (le_of_eq (lazyMean_const _ _ 1))
          linarith
        · rw [if_neg hba, add_zero]
          have heq_tail : lazyMean (AspisV8R19.OracleProgramOps.bind (callCode21 s n (k + 1) r₁.2.2.store) fun tail =>
              .done (prependAttempt21 k r₁.2.1 r₁.2.2 tail))
              (putReads t r₁.1) (fun v => if v.2.outcome = .exhausted then (1 : ℚ) else 0) =
              lazyMean (callCode21 s n (k + 1) r₁.2.2.store) (putReads t r₁.1)
                (fun v => ind (v.2.outcome = .exhausted)) := by
            rw [lazyMean_bind]
            apply lazyMean_congr
            intro tail
            rfl
          rw [heq_tail]
          obtain ⟨hS', hcard'⟩ := tableBounded_putReads_exact ht r₁.1
          let S' := S ∪ (r₁.1.map Prod.fst).toFinset
          have hr₁_reads : r₁.1 = (eval H' (attemptCode21 s k store)).1 := congrArg Prod.fst hr₁_eq
          have hr₁_res : r₁.2.2 = (eval H' (attemptCode21 s k store)).2 :=
            congrArg (fun p => p.2.2) hr₁_eq
          have hlen_r₁ : r₁.1.length ≤ 3552902 := by
            rw [hr₁_reads]; exact attempt_slots21 H' s k store
          have hpres := attemptCode21_preserves_noUnreserved H' s k store
            (by rw [← hr₁_res]; exact hist)
            (by rw [← hr₁_reads]; exact hba)
          have hpre' : NoUnreservedPrecommit s.publicInput.pubBytes s.variant r₁.2.2.store S' := by
            intro addr had dig nn heq
            dsimp only [S'] at had
            rw [Finset.mem_union] at had
            rcases had with hS_mem | hnew_mem
            · obtain ⟨old, hold, rfl⟩ := hpre addr hS_mem dig nn heq
              exact ⟨old, by rw [hr₁_res]; exact hpres.1 old hold, rfl⟩
            · rw [List.mem_toFinset, List.mem_map] at hnew_mem
              obtain ⟨av, hav, rfl⟩ := hnew_mem
              rw [hr₁_reads] at hav
              rw [hr₁_res]
              exact hpres.2 av hav dig nn heq
          have hnb' : NoBadTable (putReads t r₁.1) := noBadTable_putReads hnb hba
          exact callCode21_exhausted_prob_le s M_max pAttempt hp0 hattempt n (k + 1) r₁.2.2.store
            (putReads t r₁.1) S' hS' hnb' hpre' (by dsimp only [S']; omega)
    refine (uMean_mono hpt).trans ?_
    rw [uMean_add, uMean_add, uMean_const_mul, uMean_const]
    have hmean_ref : uMean (fun H : {i // i ∈ support (record (attemptCode21 s k store))} → State =>
        ind (isRefused21 (eval (complete t (extend (support (record (attemptCode21 s k store))) H PVSim.Causal.zero))
          (record (attemptCode21 s k store))).2.2 = true)) ≤ pAttempt := by
      have h1 : lazyMean (record (attemptCode21 s k store)) t (fun v => ind (isRefused21 v.2.2 = true)) =
          lazyMean (attemptCode21 s k store) t (fun v => ind (isRefused21 v.2 = true)) := by
        let p1 : Program Bytes State Bool := AspisV8R19.OracleProgramOps.bind (record (attemptCode21 s k store)) (fun r => .done (isRefused21 r.2))
        let p2 : Program Bytes State Bool := AspisV8R19.OracleProgramOps.bind (attemptCode21 s k store) (fun r => .done (isRefused21 r))
        have he1 : lazyMean (record (attemptCode21 s k store)) t (fun v => ind (isRefused21 v.2.2 = true)) =
            lazyMean p1 t (fun v => ind (v.2 = true)) := by
          rw [lazyMean_bind]; apply lazyMean_congr; intro _; rfl
        have he2 : lazyMean (attemptCode21 s k store) t (fun v => ind (isRefused21 v.2 = true)) =
            lazyMean p2 t (fun v => ind (v.2 = true)) := by
          rw [lazyMean_bind]; apply lazyMean_congr; intro _; rfl
        rw [he1, he2]
        exact lazyMean_outcome_eq_of_eval_eq p1 p2 t (fun b => ind (b = true)) (fun H => by
          simp [p1, p2, eval_bind, record_eval, eval])
      change mean _ ≤ pAttempt
      rw [← lazyMean_eq_finite_mean (record (attemptCode21 s k store)) t (fun v => ind (isRefused21 v.2.2 = true))]
      rw [h1]
      exact hattempt k store t S ht (by omega) hpre
    have hmean_bad : uMean (fun H : {i // i ∈ support (record (attemptCode21 s k store))} → State =>
        ind (HasBadAnswer (eval (complete t (extend (support (record (attemptCode21 s k store))) H PVSim.Causal.zero))
          (record (attemptCode21 s k store))).1)) ≤ (3552902 : ℚ) / (2 : ℚ) ^ 240 := by
      change mean _ ≤ (3552902 : ℚ) / (2 : ℚ) ^ 240
      rw [← lazyMean_eq_finite_mean (record (attemptCode21 s k store)) t (fun v => ind (HasBadAnswer v.1))]
      exact lazyMean_hasBadAnswer_le (record (attemptCode21 s k store)) 3552902 t hnb (fun H => by
        rw [congrArg Prod.fst (record_eval (complete t H) (attemptCode21 s k store))]
        exact attempt_slots21 (complete t H) s k store)
    have hmul_ref : pAttempt ^ n * uMean (fun H : {i // i ∈ support (record (attemptCode21 s k store))} → State =>
        ind (isRefused21 (eval (complete t (extend (support (record (attemptCode21 s k store))) H PVSim.Causal.zero))
          (record (attemptCode21 s k store))).2.2 = true)) ≤ pAttempt ^ (n + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left hmean_ref (pow_nonneg hp0 n)
    have hbad_sum : ((n * 3552902 : ℕ) : ℚ) / (2 : ℚ) ^ 240 + (3552902 : ℚ) / (2 : ℚ) ^ 240 =
        (((n + 1) * 3552902 : ℕ) : ℚ) / (2 : ℚ) ^ 240 := by
      rw [← add_div]; push_cast; ring
    linarith

/-- **8-ATTEMPT SHARED-ORACLE EXHAUSTION BOUND ON `ComposeInterface21P.honestCall21 s []`**
(general `failFrac (Refused fallback badPole)` form):
over a single uniformly random oracle (`t = fun _ => none`), the probability that all 8 attempts
refuse (`.exhausted`) is at most `pAttempt ^ 8 + (8 * 3552902) / 2^240`, where `pAttempt` is the
single-attempt refusal bound evaluated at maximum prior-query budget `M = 7 * 3552902`. -/
theorem honestCall21_exhausted_prob_le {C D : Type}
    (s : CallInputs21 C D)
    (htg : s.traceGuard = ManySpend.Quick.realModelTraceGuard)
    (hg4 : s.guard4 = ManySpend.Quick.realModelGuard4)
    (hnd : s.publicCheck = ManySpend.Quick.realModelNonDegenerateCheck)
    (fallback : QM31 × QM31) (badPole : QM31 → Finset QM31)
    (hpole_imp : ∀ lam chi : QM31,
      s.helper (realRep.symm lam) (realRep.symm chi) = .error .activePole → chi ∈ badPole lam)
    (hextra_imp : ∀ x : AttemptChallenge,
      s.arith4.extraMaskOk (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i))) = false →
      ¬ AspisG34.Pin3.ExtraFullRank (x.alpha 8) (x.alpha 9) ∨
      ¬ PTOP.GuardModel.early16 (issuedOf fallback x) ∨
      ¬ PTOP.GuardModel.earlySearch (issuedOf fallback x)) :
    lazyMean (honestCall21 s []) (fun _ => none) (fun v => ind (v.2.outcome = .exhausted)) ≤
      (transportC_pin3 * (failFrac (AspisG34.Pin3.Refused fallback badPole) : ℚ) +
        transportC_pin3 * ((2 * (P : ℚ) ^ 2) / ((P : ℚ) ^ 4)) +
        (21345 : ℚ) / (2 : ℚ) ^ 496 + (4096 : ℚ) / (2 : ℚ) ^ 496 +
        1 / (2 : ℚ) ^ 454 + deltaColl_attempt (7 * 3552902)) ^ 8 +
      ((8 * 3552902 : ℕ) : ℚ) / (2 : ℚ) ^ 240 := by
  have hc0 : 0 ≤ transportC_pin3 := by
    unfold transportC_pin3
    exact mul_nonneg (pow_nonneg (le_trans zero_le_one one_le_cQ_pin3) 14)
      (pow_nonneg (le_trans zero_le_one one_le_cE_pin3) 4)
  have hp0 : 0 ≤ transportC_pin3 * (failFrac (AspisG34.Pin3.Refused fallback badPole) : ℚ) +
      transportC_pin3 * ((2 * (P : ℚ) ^ 2) / ((P : ℚ) ^ 4)) +
      (21345 : ℚ) / (2 : ℚ) ^ 496 + (4096 : ℚ) / (2 : ℚ) ^ 496 +
      1 / (2 : ℚ) ^ 454 + deltaColl_attempt (7 * 3552902) := by
    unfold deltaColl_attempt
    have h1 := mul_nonneg hc0 (NNRat.cast_nonneg (failFrac (AspisG34.Pin3.Refused fallback badPole)))
    have h2 : 0 ≤ transportC_pin3 * ((2 * (P : ℚ) ^ 2) / ((P : ℚ) ^ 4)) := mul_nonneg hc0 (by positivity)
    positivity
  exact callCode21_exhausted_prob_le s (7 * 3552902) _ hp0
    (fun k' store' t' S' ht' hS' hpre' =>
      attemptCode21_refusal_prob_le s k' store' htg hg4 hnd fallback badPole
        hpole_imp hextra_imp t' S' (7 * 3552902) ht' hS' hpre')
    8 0 [] (fun _ => none) ∅ tableBounded_empty noBadTable_empty
    (noUnreservedPrecommit_empty s.publicInput.pubBytes s.variant) (by simp)

/-- **8-ATTEMPT SHARED-ORACLE EXHAUSTION BOUND VIA G35 THREE OPEN GUARDS**:
applies `AspisG35.Trace.real_perAttempt_refusal_bound_of_three_open_guards` to `honestCall21 s []`:
`Pr[honestCall21 s [] = .exhausted] ≤`
`  (85 / 1000 + (127 / 125) * (pGuard3 + pG4d + pG4eTail)) ^ 8 + (8 * 3552902) / 2^240`. -/
theorem honestCall21_exhausted_prob_of_three_open_guards {C D : Type}
    (s : CallInputs21 C D)
    (htg : s.traceGuard = ManySpend.Quick.realModelTraceGuard)
    (hg4 : s.guard4 = ManySpend.Quick.realModelGuard4)
    (hnd : s.publicCheck = ManySpend.Quick.realModelNonDegenerateCheck)
    (fallback : QM31 × QM31) (badPole : QM31 → Finset QM31)
    (hpole_imp : ∀ lam chi : QM31,
      s.helper (realRep.symm lam) (realRep.symm chi) = .error .activePole → chi ∈ badPole lam)
    (hextra_imp : ∀ x : AttemptChallenge,
      s.arith4.extraMaskOk (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i))) = false →
      ¬ AspisG34.Pin3.ExtraFullRank (x.alpha 8) (x.alpha 9) ∨
      ¬ PTOP.GuardModel.early16 (issuedOf fallback x) ∨
      ¬ PTOP.GuardModel.earlySearch (issuedOf fallback x))
    (hpole : ∀ lam : QM31, (badPole lam).card ≤ 4096)
    (pGuard3 pG4d pG4eTail : NNRat)
    (hGuard3 : failFrac (fun x : AttemptChallenge =>
      ¬ PTOP.GuardModel.earlySearch (issuedOf fallback x)) ≤ pGuard3)
    (hG4d : failFrac (fun x : AttemptChallenge =>
      ¬ PTOP.EndLink.G4d (matricesFixed (issuedOf fallback x))) ≤ pG4d)
    (hG4eTail : failFrac (fun x : AttemptChallenge =>
      ¬ G4eTailPass (matricesFixed (issuedOf fallback x))) ≤ pG4eTail) :
    lazyMean (honestCall21 s []) (fun _ => none) (fun v => ind (v.2.outcome = .exhausted)) ≤
      (85 / 1000 + (127 / 125 : ℚ) * ((pGuard3 : ℚ) + (pG4d : ℚ) + (pG4eTail : ℚ))) ^ 8 +
      ((8 * 3552902 : ℕ) : ℚ) / (2 : ℚ) ^ 240 := by
  have hp0 : (0 : ℚ) ≤ 85 / 1000 + (127 / 125 : ℚ) * ((pGuard3 : ℚ) + (pG4d : ℚ) + (pG4eTail : ℚ)) := by
    have hopen_nn : (0 : ℚ) ≤ (pGuard3 : ℚ) + (pG4d : ℚ) + (pG4eTail : ℚ) :=
      add_nonneg (add_nonneg (NNRat.cast_nonneg _) (NNRat.cast_nonneg _)) (NNRat.cast_nonneg _)
    linarith
  exact callCode21_exhausted_prob_le s (7 * 3552902) _ hp0
    (fun k' store' t' S' ht' hS' hpre' =>
      attemptCode21_refusal_prob_of_three_open_guards s k' store' htg hg4 hnd fallback badPole
        hpole_imp hextra_imp hpole pGuard3 pG4d pG4eTail hGuard3 hG4d hG4eTail
        t' S' (7 * 3552902) ht' hS' le_rfl hpre')
    8 0 [] (fun _ => none) ∅ tableBounded_empty noBadTable_empty
    (noUnreservedPrecommit_empty s.publicInput.pubBytes s.variant) (by simp)

#print axioms attemptCode21_preserves_noUnreserved
#print axioms attemptCode21_eval_refused_eq_staged
#print axioms attemptDrawsIn21_eval_eq_staged
#print axioms attemptStaged21_master_transport_le
#print axioms attemptDrawsIn21_transport_le
#print axioms attemptDrawsIn21_transport_empty_le
#print axioms attemptCode21_refusal_prob_le
#print axioms attemptCode21_refusal_prob_of_three_open_guards
#print axioms callCode21_exhausted_prob_le
#print axioms honestCall21_exhausted_prob_le
#print axioms honestCall21_exhausted_prob_of_three_open_guards

end AspisCPT.Final
