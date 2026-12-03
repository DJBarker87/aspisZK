import RplSwapClose
import RplJointBelowLaw
import SimFreshBound
import SimConsBound

/-! Repaired bounded-state whole-call SWAP theorem (`SimSwapCloseBelowBounded`)
for `RP` vs `RP_L` under `jlawInd` and `callSwap`, with explicit conditional
mass bound `swapDelta B = (B + 1) * (2^-186 + 107080/2^256) + 28676024/2^256`
(where `B ≥ s.reads.length + s.patches.length`). -/
noncomputable section
open Classical
namespace ManySpend.RplSwapBoundFinal
open V1Close PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P
open PTOP.ComposeArithmetic23P PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P
open PTOP.ComposeObligations26P PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate56aP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.AspisPrivacyCertificate62 PTOP.ComposeWidths35P
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRR.Fixed HonestCall HonestCall.Rev2 HonestCall.RevPublic AspisRR.RealSwap
open ManySpend.Rpl ManySpend.RplCoupling ManySpend.RplOrdered ManySpend.FiniteTree ManySpend.TraceFold
open ManySpend.PublicSampler ManySpend.PublicProvider ManySpend.FiniteLaw
open ManySpend.RplSwapStateEq ManySpend.RplSwapReplayDecomp ManySpend.RplSwapClose
open ManySpend.SimFresh ManySpend.SimCons
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

attribute [local irreducible] callDraw callStore tapeExpect simLaw
attribute [local irreducible] publicTRPositions treeTasks taskAddressCarrier generatedAddressCarrier
attribute [local irreducible] publicTCReader Finset.univ attemptAddressCarrier PModel.offset

/-- Repaired bounded-state swap premise: identical to `SimSwapCloseBelow` except
that the prior oracle state `s` is bounded by `s.reads.length + s.patches.length ≤ B`
(necessary by `RplSwapCounterexample.not_simSwapCloseBelow`). -/
noncomputable def SimSwapCloseBelowBounded
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    [DecidableEq Q]
    (RP RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (n : Nat) (jlaw : Nat → Law (CallDraw Q A Seed)) (B : Nat) (delta : ℚ) : Prop :=
  RPL.base = RP.base ∧
  ∀ (i : Nat), i < n → ∀ (c : Ctx) (r : Request) (x : Public) (ss : SimStore) (s : OracleState Q A),
    s.reads.length + s.patches.length ≤ B →
    ∃ φ : CallDraw Q A Seed → CallDraw Q A Seed,
      (∀ u q o, (q, o) ∈ s.reads → (φ u).1 q = u.1 q) ∧
      (∀ ev : CallDraw Q A Seed → Prop, (jlaw i).mass (fun u => ev (φ u)) = (jlaw i).mass ev) ∧
      ∀ G : CallDraw Q A Seed → Prop, ReadDetermined s G →
        (jlaw i).mass (fun u => G u ∧ ¬ SwapClose RP RPL i c r x ss s u (φ u)) ≤ delta * (jlaw i).mass G

/-- Explicit per-call swap loss as a function of the prior history size `B ≥ |s.reads| + |s.patches|`. -/
def swapDelta (B : Nat) : ℚ :=
  ((B + 1 : Nat) : ℚ) * ManySpend.SimFresh.epsPProved + ManySpend.SimCons.epsCProved

theorem swapDelta_nonneg (B : Nat) : 0 ≤ swapDelta B := by
  unfold swapDelta
  have h1 : (0 : ℚ) ≤ ManySpend.SimFresh.epsPProved := by
    rw [ManySpend.SimFresh.epsPProved_eq]; positivity
  have h2 : (0 : ℚ) ≤ ManySpend.SimCons.epsCProved := ManySpend.SimCons.epsCProved_nonneg
  positivity

theorem swapDelta_formula (B : Nat) :
    swapDelta B = ((B + 1 : Nat) : ℚ) * (1 / (2 : ℚ)^186 + 107080 / (2 : ℚ)^256) + 28676024 / (2 : ℚ)^256 := by
  unfold swapDelta
  rw [ManySpend.SimFresh.epsPProved_eq, ManySpend.SimCons.epsCProved_eq]

/-- Value for a campaign with `2^40` prior reads/patches, in units of `2^-100`:
strictly below `2^-45 * 2^-100` (approx `1.42e-14` units of `2^-100`). -/
theorem swapDelta_campaign_2_40 :
    swapDelta (2^40) ≤ (1 / (2 : ℚ)^45) * (1 / (2 : ℚ)^100) := by
  rw [swapDelta_formula]
  norm_num

private theorem callBlocked_card_le (D : Finset Bytes) (s : OracleState Bytes State) (q0 : Bytes) :
    ((callBlocked D s q0).image Subtype.val).card ≤ s.reads.length + s.patches.length + 1 := by
  let L : List Bytes := s.reads.map Prod.fst ++ s.patches.map Prod.fst ++ [q0]
  have hsub : (callBlocked D s q0).image Subtype.val ⊆ L.toFinset := by
    intro q hq
    obtain ⟨⟨q', hD⟩, hm, rfl⟩ := Finset.mem_image.mp hq
    have hf := (Finset.mem_filter.mp hm).2
    rw [List.mem_toFinset]
    simp only [L, List.mem_append, List.mem_singleton]
    rcases hf with ⟨o, ho⟩ | ⟨a, ow, hp⟩ | rfl
    · exact Or.inl (Or.inl (List.mem_map.mpr ⟨(q', o), ho, rfl⟩))
    · exact Or.inl (Or.inr (List.mem_map.mpr ⟨(q', a, ow), hp, rfl⟩))
    · exact Or.inr rfl
  calc ((callBlocked D s q0).image Subtype.val).card
      ≤ L.toFinset.card := Finset.card_le_card hsub
    _ ≤ L.length := List.toFinset_card_le L
    _ = s.reads.length + s.patches.length + 1 := by
      simp [L, List.length_append, List.length_map, Nat.add_assoc]

private theorem seedBad_of_distinct_keys {qs : List Nat} (t : ReplayTC → State) (trv : PublicTR qs → State)
    (w : State) (hNoBad : ¬ SeedBad qs t trv w)
    (k1 k2 : Key) (o1 : KeyOK qs k1) (o2 : KeyOK qs k2)
    (heq : valOf (publicTCReader t) (finiteReader (publicTRPositions qs) trv) k1 =
           valOf (publicTCReader t) (finiteReader (publicTRPositions qs) trv) k2) :
    k1 = k2 := by
  by_contra hne
  apply hNoBad
  left
  refine ⟨coordOf qs k1 o1, coordOf qs k2 o2, fun e => hne (coord_inj qs k1 k2 o1 o2 e), ?_⟩
  rw [← coord_val t qs trv k1 o1, ← coord_val t qs trv k2 o2]
  exact heq

private theorem seedBad_of_pre_hit {qs : List Nat} (t : ReplayTC → State) (trv : PublicTR qs → State)
    (w : State) (hNoBad : ¬ SeedBad qs t trv w)
    (k1 : Key) (o1 : KeyOK qs k1)
    (heq : valOf (publicTCReader t) (finiteReader (publicTRPositions qs) trv) k1 = w) :
    False := by
  apply hNoBad
  right
  rw [coord_val t qs trv k1 o1] at heq
  unfold SeedVals
  cases hc : coordOf qs k1 o1 with
  | inl c => left; rw [hc] at heq; exact ⟨c, heq⟩
  | inr c => right; rw [hc] at heq; exact ⟨c, heq⟩

private theorem treeSlot_eq0_local (l pos : Nat) :
    treeSlot 0 l pos = (.prefixTranscript, PModel.offset 18 l + pos) := by
  have h18 : PModel.offset 18 18 = 524286 := by have := off_closed 18 (le_refl 18); omega
  simp [treeSlot, rootValueSlots, treeHeightX, h18]

private theorem treeSlot_eq1_local (l pos : Nat) :
    treeSlot 1 l pos = (.prefixTranscript, 2 * 2^18 + 6 + (PModel.offset 18 l + pos)) := by
  have h18 : PModel.offset 18 18 = 524286 := by have := off_closed 18 (le_refl 18); omega
  simp [treeSlot, rootValueSlots, treeHeightX, h18, Nat.add_assoc]

private theorem treeSlot_eq2_local (l pos : Nat) :
    treeSlot 2 l pos = (.opening, 10 + 2 * 2^18 + (PModel.offset 18 l + pos)) := by
  have h18 : PModel.offset 18 18 = 524286 := by have := off_closed 18 (le_refl 18); omega
  simp [treeSlot, rootValueSlots, treeHeightX, h18, Nat.add_assoc]

private theorem treeSlot_val_ne_root0 (t : Fin 3) (l pos : Nat) (hl : l < 18) (hp : pos < 2^(18 - l)) :
    treeSlot t l pos ≠ (.prefixTranscript, PModel.offset 18 18 + 0) := by
  intro heq
  have hr0 : (.prefixTranscript, PModel.offset 18 18 + 0) = treeSlot 0 18 0 := (treeSlot_eq0_local 18 0).symm
  rw [hr0] at heq
  have hlv := treeSlot_levels_eq t 0 l 18 pos 0 (by unfold treeHeightX; omega) (by unfold treeHeightX; omega)
    (by unfold PModel.width treeHeightX; exact hp) (by unfold PModel.width treeHeightX; decide) heq
  omega

private theorem saltSlot_ne_root0 (t : Fin 3) (pos : Nat) :
    saltSlot t pos ≠ (.prefixTranscript, PModel.offset 18 18 + 0) := by
  fin_cases t <;> simp [saltSlot]

private theorem saltSlot_inj_local {t1 t2 : Fin 3} {p1 p2 : Nat}
    (h : saltSlot t1 p1 = saltSlot t2 p2) : t1 = t2 ∧ p1 = p2 := by
  fin_cases t1 <;> fin_cases t2 <;> simp [saltSlot] at h <;> try omega

private theorem nodeAddress_inj_left_local {l1 r1 l2 r2 : State}
    (h : nodeAddress l1 r1 = nodeAddress l2 r2) : l1 = l2 := by
  have h1 := congrArg (fun a => stateAt56 a parentLeftOff56) h
  simpa only [parent_left_read56] using h1

private theorem saltedLeafAddress_inj_salt_local {t1 t2 : Fin 256} {p1 p2 : Bytes} {s1 s2 : State}
    (h : saltedLeafAddress t1 p1 s1 = saltedLeafAddress t2 p2 s2) : s1 = s2 := by
  have hlen : p1.length = p2.length := by
    have hl := congrArg List.length h
    simp only [saltedLeafAddress, AspisR1.BinMerkle32Leaf.leafInput, List.length_append,
      List.length_cons, List.length_nil, bytes_length] at hl
    omega
  have h1 := congrArg (fun a => stateAt56 a (leafSaltOff56 p1.length)) h
  rw [leaf_salt_read56, hlen, leaf_salt_read56] at h1
  exact h1

private theorem saltedLeafAddress_ne_nodeAddress_local (t : Fin 256) (p : Bytes) (s l r : State) :
    saltedLeafAddress t p s ≠ nodeAddress l r := by
  intro h
  have h0 := congrArg (fun bs => bs.getD 0 0) h
  simp [saltedLeafAddress, nodeAddress, AspisR1.BinMerkle32Leaf.leafInput] at h0

private theorem path_left_mem_full (qs : List Nat) (i : Fin 22) (t : Fin 3) (l : Nat) (hl : l < 18) :
    let p := if t = 2 then qs.getD i.val 0 / 4 else qs.getD i.val 0
    treeSlot t l (2 * (p / 2^(l + 1))) ∈ fullPublicationSlots qs := by
  intro p
  have hdiv : p / 2^(l + 1) = (p / 2^l) / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have hmem_head : treeSlot t l (p / 2^l) ∈ fullPublicationSlots qs := by
    cases l with
    | zero =>
      have h0 : PModel.offset 18 0 = 0 := by unfold PModel.offset; rfl
      have ht : t = 0 ∨ t = 1 ∨ t = 2 := by fin_cases t <;> simp
      rcases ht with rfl | rfl | rfl
      · rw [treeSlot_eq0_local, h0]
        exact query_slot qs i _ (mem_q1 _ _ (by
          simpa only [p, Fin.reduceEq, ↓reduceIte, pow_zero, Nat.div_one, Nat.zero_add] using
            mem_path_head .prefixTranscript 0 (qs.getD i.val 0)))
      · rw [treeSlot_eq1_local, h0]
        exact query_slot qs i _ (mem_q2 _ _ (by
          simpa only [p, Fin.reduceEq, ↓reduceIte, pow_zero, Nat.div_one, Nat.zero_add] using
            mem_path_head .prefixTranscript (2 * 2^18 + 6) (qs.getD i.val 0)))
      · rw [treeSlot_eq2_local, h0]
        exact query_slot qs i _ (mem_q3 _ _ (by
          simpa only [p, ↓reduceIte, pow_zero, Nat.div_one, Nat.zero_add] using
            mem_path_head .opening (10 + 2 * 2^18) (qs.getD i.val 0 / 4)))
    | succ k =>
      have ht : t = 0 ∨ t = 1 ∨ t = 2 := by fin_cases t <;> simp
      have hpar := par_mem qs i
      have hmem_par : ∀ b base q0,
          (b, base + (PModel.offset 18 (k + 1) + q0 / 2^(k + 1))) ∈ parentSlots b base 0 q0 18 := by
        intro b base q0
        have aux : ∀ m l0, l0 + m = 18 → ∀ j < m,
            (b, base + (PModel.offset 18 (l0 + j + 1) + q0 / 2^(l0 + j + 1))) ∈ parentSlots b base l0 (q0 / 2^l0) m := by
          intro m
          induction m with
          | zero => intro _ _ j hj; omega
          | succ m ih =>
            intro l0 hlm j hj
            simp only [parentSlots, List.mem_cons]
            cases j with
            | zero =>
              left
              have hd : q0 / 2^l0 / 2 = q0 / 2^(l0 + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
              simp only [Nat.add_zero, hd, treeHeightX, Nat.add_assoc]
            | succ j' =>
              right
              have hd : q0 / 2^l0 / 2 = q0 / 2^(l0 + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
              rw [hd]
              have hrec := ih (l0 + 1) (by omega) j' (by omega)
              have hadd : l0 + 1 + j' + 1 = l0 + (j' + 1) + 1 := by omega
              simpa only [hadd] using hrec
        have h0 := aux 18 0 rfl k (by omega)
        simpa only [Nat.zero_add, pow_zero, Nat.div_one] using h0
      rcases ht with rfl | rfl | rfl
      · rw [treeSlot_eq0_local]
        exact hpar.1 _ (by simpa only [p, Fin.reduceEq, ↓reduceIte, Nat.zero_add] using hmem_par .prefixTranscript 0 (qs.getD i.val 0))
      · rw [treeSlot_eq1_local]
        exact hpar.2.1 _ (by simpa only [p, Fin.reduceEq, ↓reduceIte] using hmem_par .prefixTranscript (2 * 2^18 + 6) (qs.getD i.val 0))
      · rw [treeSlot_eq2_local]
        exact hpar.2.2 _ (by simpa only [p, ↓reduceIte] using hmem_par .opening (10 + 2 * 2^18) (qs.getD i.val 0 / 4))
  have hmem_sib : treeSlot t l (siblingIndex8 (p / 2^l)) ∈ fullPublicationSlots qs := by
    have hl' : l ∈ List.range 18 := List.mem_range.mpr hl
    have ht : t = 0 ∨ t = 1 ∨ t = 2 := by fin_cases t <;> simp
    rcases ht with rfl | rfl | rfl
    · rw [treeSlot_eq0_local]
      exact query_slot qs i _ (mem_q1 _ _ (by
        simpa only [p, Fin.reduceEq, ↓reduceIte, Nat.zero_add] using
          mem_path_sib .prefixTranscript 0 (qs.getD i.val 0) l hl'))
    · rw [treeSlot_eq1_local]
      exact query_slot qs i _ (mem_q2 _ _ (by
        simpa only [p, Fin.reduceEq, ↓reduceIte] using
          mem_path_sib .prefixTranscript (2 * 2^18 + 6) (qs.getD i.val 0) l hl'))
    · rw [treeSlot_eq2_local]
      exact query_slot qs i _ (mem_q3 _ _ (by
        simpa only [p, ↓reduceIte] using
          mem_path_sib .opening (10 + 2 * 2^18) (qs.getD i.val 0 / 4) l hl'))
  by_cases hev : (p / 2^l) % 2 = 0
  · have h2 : 2 * (p / 2^(l + 1)) = p / 2^l := by rw [hdiv]; omega
    rw [h2]; exact hmem_head
  · have h2 : 2 * (p / 2^(l + 1)) = siblingIndex8 (p / 2^l) := by
      rw [hdiv]; unfold siblingIndex8; simp [hev]; omega
    rw [h2]; exact hmem_sib

private theorem top_left_mem_full (qs : List Nat) (h0 : qs.getD 0 0 < 2^18) (t : Fin 3) :
    treeSlot t 17 0 ∈ fullPublicationSlots qs := by
  have hm := path_left_mem_full qs ⟨0, by decide⟩ t 17 (by omega)
  dsimp only at hm
  have hdiv : (if t = 2 then qs.getD 0 0 / 4 else qs.getD 0 0) / 2^18 = 0 := by
    split_ifs <;> exact Nat.div_eq_of_lt (by omega)
  simpa only [hdiv, Nat.mul_zero] using hm

private theorem treeTask_keySlot_mem_full {F E : Type} [Field F] [Field E]
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (qs : List Nat) (old : TreeReader) (full : Full F E 10 64 22)
    (hqs : ∀ k, qs.getD k 0 < 2^18)
    (a : Task) (ha : a ∈ treeTasks (pubOf50 g rep ext qs old full)) :
    (∃ t : Fin 3, ∃ pos tag payload,
      a = .leaf (treeSlot t 0 pos) tag payload (old (saltSlot t pos).1 (saltSlot t pos).2) ∧
      saltSlot t pos ∈ fullPublicationSlots qs ∧ pos < 2^18) ∨
    (∃ t : Fin 3, ∃ l pos, l < 17 ∧ pos < 2^(18 - (l + 1)) ∧
      a = .node (treeSlot t (l + 1) pos) (treeSlot t l (2 * pos)) (treeSlot t l (2 * pos + 1)) ∧
      treeSlot t l (2 * pos) ∈ fullPublicationSlots qs) := by
  unfold treeTasks at ha
  rw [List.mem_append] at ha
  rcases ha with hl | hn
  · left
    obtain ⟨q, hq, hl⟩ := List.mem_flatMap.mp hl
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hl
    simp only [pubOf50, openingsOf50] at hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    have hi := hqs i.val
    obtain ⟨m1, m2, m3⟩ := mem_qsalt (qs.getD i.val 0)
    have ht : t = 0 ∨ t = 1 ∨ t = 2 := by fin_cases t <;> simp
    rcases ht with rfl | rfl | rfl
    · refine ⟨0, qs.getD i.val 0, _, _, rfl, query_slot qs i _ (by simpa [saltSlot] using m1), hi⟩
    · refine ⟨1, qs.getD i.val 0, _, _, rfl, query_slot qs i _ (by simpa [saltSlot] using m2), hi⟩
    · refine ⟨2, qs.getD i.val 0 / 4, _, _, rfl, query_slot qs i _ (by simpa [saltSlot] using m3),
        lt_of_le_of_lt (Nat.div_le_self _ _) hi⟩
  · right
    obtain ⟨l, hl, hn⟩ := List.mem_flatMap.mp hn
    have hl17 : l < 17 := by have := List.mem_range.mp hl; unfold treeHeightX at this; omega
    obtain ⟨q, hq, hn⟩ := List.mem_flatMap.mp hn
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hn
    simp only [pubOf50, openingsOf50] at hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    have hi := hqs i.val
    have hmem := path_left_mem_full qs i t l (by omega)
    have ht : t = 0 ∨ t = 1 ∨ t = 2 := by fin_cases t <;> simp
    rcases ht with rfl | rfl | rfl
    · refine ⟨0, l, qs.getD i.val 0 / 2^(l + 1), hl17, pos_lt _ (l + 1) hi (by omega), rfl, ?_⟩
      simpa using hmem
    · refine ⟨1, l, qs.getD i.val 0 / 2^(l + 1), hl17, pos_lt _ (l + 1) hi (by omega), rfl, ?_⟩
      simpa using hmem
    · refine ⟨2, l, qs.getD i.val 0 / 4 / 2^(l + 1), hl17,
        pos_lt _ (l + 1) (lt_of_le_of_lt (Nat.div_le_self _ _) hi) (by omega), rfl, ?_⟩
      simpa using hmem

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

variable (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)

variable (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)

variable (family : Nat → Witness F) (policy : Request → Prop)
  (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
  (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
  (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
  (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)

variable (D : Finset Bytes)
    (cover : attemptAddressCarrier pivot g base words tower ext terminal queryPoint foldPoint ⊆ D)

set_option hygiene false in
local notation "RP" => ManySpend.PublicProvider.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges

set_option hygiene false in
local notation "RPL" => ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges

set_option hygiene false in
local notation "Seed" => ManySpend.PublicProvider.S pivot g base words layout tower ext terminal queryPoint foldPoint

/-- `SwapBad` implies either a prior-history hit (`FreshHit`) on `outputReads62`
or an intra-attempt coordinate collision (`AttemptBad`) on some attempt `k : Fin 8`. -/
theorem swapBad_implies_fresh_or_attemptBad
    (x : AspisRR.Public) (ss : WalletStore) (s : OracleState Bytes State) (dig : State) (seed : Seed)
    (hBad : SwapBad pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available D x ss s dig seed) :
    (∃ z ∈ outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 (adapterView variant available x ss)
        seed.simCoins dig id seed.publicTape),
      z.1 ∈ ((callBlocked D s x.pubBytes).image Subtype.val).toList) ∨
    (∃ k : Fin PTOP.CallLawPivot.K,
      AttemptBad pivot g base words layout tower ext terminal queryPoint foldPoint
        (seed.publicTape k) (preWord (adapterView variant available x ss) dig (publicCoins seed.simCoins k.val).1)) := by
  obtain ⟨j, pub, replay, hObs, hCases⟩ := hBad
  let tc := publicTCReader (seed.publicTape j).tc
  let qs := (decodePublic40 tc).queries
  let old := finiteReader (publicTRPositions qs) (seed.publicTape j).tr
  let nonce := (publicCoins seed.simCoins j.val).1
  let v := adapterView variant available x ss
  -- Extract attemptDraw, pub = pubOf50 ..., replay = replayLogX ...
  have hAtt : attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v seed.simCoins dig id j.val (seed.publicTape j) = .inr (some (pub, replay)) := by
    unfold callDraw callOutcome at hObs
    cases ho : runRetry (attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 v seed.simCoins dig id) retry31 PTOP.CallLawPivot.K 0 seed.publicTape with
    | none => rw [ho] at hObs; simp [modelOutput31] at hObs
    | some r =>
      obtain ⟨i0, out⟩ := r
      rw [ho] at hObs
      have hs := SimFresh.runRetry_at _ _ _ _ _ i0 out ho
      rw [Nat.zero_add] at hs
      cases out with
      | inl tag => simp [modelOutput31] at hObs
      | inr opt =>
        cases opt with
        | none => simp [modelOutput31] at hObs
        | some o =>
          simp only [modelOutput31] at hObs
          have hpair : (i0, o) = (j, (pub, replay)) := Option.some.inj (Sum.inr.inj hObs)
          have hi : i0 = j := congrArg Prod.fst hpair
          have ho' : o = (pub, replay) := congrArg Prod.snd hpair
          subst hi ho'
          exact hs
  have hAtt' := hAtt
  unfold attemptDraw at hAtt'
  obtain ⟨hacc, _, _⟩ := SimFresh.render_published _ _ _ _ _ _ _ (pub, replay) hAtt'
  obtain ⟨y, hys, hy⟩ := render_published_sampled _ _ _ _ _ _ _ (pub, replay) hAtt'
  have hyEq := attemptSample_fields pivot g base words layout tower ext terminal queryPoint foldPoint
    (seed.publicTape j) y hys
  rw [hyEq] at hy
  let full := seedFieldsFull pivot g base words tower ext terminal queryPoint foldPoint
    (seed.publicTape j).tc (seed.publicTape j).fields
  have hpub : pub = pubOf50 g (canonicalRep22 base words tower) ext qs old full := by
    have hp := congrArg Prod.fst hy
    dsimp only [publicPublication, publicPublish, id] at hp
    exact hp
  have hrep : replay = replayLogX x pub (variant x) dig nonce tc old := by
    have hr := congrArg Prod.snd hy
    dsimp only [publicPublication, publicPublish, adapterView, id] at hr
    rw [hpub]; exact hr
  have hqsBnd : ∀ k, qs.getD k 0 < 2^18 := fun k => decoded_query_bounds tc k
  have hDecomp := replay_tree_entries g (canonicalRep22 base words tower) ext x qs old full tc hqsBnd
  rw [← hpub] at hDecomp
  -- Check if AttemptBad holds at j; if so we are done!
  by_cases hAB : AttemptBad pivot g base words layout tower ext terminal queryPoint foldPoint
      (seed.publicTape j) (preWord v dig nonce)
  · exact Or.inr ⟨j, hAB⟩
  -- Otherwise, rule out disjuncts 1, 3, 4, 5 and prove disjunct 2 gives FreshHit!
  have hNoBad : ¬ SeedBad qs (seed.publicTape j).tc (seed.publicTape j).tr (preWord v dig nonce) := hAB
  have hBnd : OpeningPositionsBounded pub :=
    hpub ▸ pubOf_positions_bounded g base words tower ext qs old full (fun i0 : Fin 22 => hqsBnd i0.val)
  have hCoh : TargetCoherent (treeTasks pub) :=
    treeTasks_targetCoherent pub hBnd
      (hpub ▸ sampled_pub_leaves_coherent pivot g base words tower ext terminal queryPoint foldPoint
        tc old (seed.publicTape j).fields)
  rcases hCases with hNotNodup | hHitBlocked | hHitNonTree | hHeadTop | hTopNotNodup
  · -- Disjunct 1: impossible under ¬ SeedBad!
    exfalso
    apply hNotNodup
    rw [List.nodup_map_iff_inj_on (List.nodup_dedup (treeTasks pub))]
    intro a1 ha1 a2 ha2 haddr
    have ha1' := List.mem_dedup.mp ha1
    have ha2' := List.mem_dedup.mp ha2
    have hk1 := treeTask_keySlot_mem_full g (canonicalRep22 base words tower) ext qs old full hqsBnd a1 (hpub ▸ ha1')
    have hk2 := treeTask_keySlot_mem_full g (canonicalRep22 base words tower) ext qs old full hqsBnd a2 (hpub ▸ ha2')
    rcases hk1 with ⟨t1, p1, tag1, pl1, rfl, hm1, hp1⟩ | ⟨t1, l1, p1, hl1, hp1, rfl, hm1⟩ <;>
    rcases hk2 with ⟨t2, p2, tag2, pl2, rfl, hm2, hp2⟩ | ⟨t2, l2, p2, hl2, hp2, rfl, hm2⟩
    · have hs := saltedLeafAddress_inj_salt_local haddr
      have heq := seedBad_of_distinct_keys _ _ _ hNoBad (.inr (saltSlot t1 p1)) (.inr (saltSlot t2 p2)) hm1 hm2 hs
      have hss := Sum.inr.inj heq
      obtain ⟨rfl, rfl⟩ := saltSlot_inj_local hss
      exact hCoh _ ha1' _ ha2' rfl
    · exact absurd haddr (saltedLeafAddress_ne_nodeAddress_local _ _ _ _ _)
    · exact absurd haddr.symm (saltedLeafAddress_ne_nodeAddress_local _ _ _ _ _)
    · have hl := nodeAddress_inj_left_local haddr
      have heq := seedBad_of_distinct_keys _ _ _ hNoBad (.inr (treeSlot t1 l1 (2 * p1))) (.inr (treeSlot t2 l2 (2 * p2))) hm1 hm2 hl
      have hts := Sum.inr.inj heq
      have h2p1 : 2 * p1 < PModel.width treeHeightX l1 := by
        unfold PModel.width treeHeightX
        have : 2^(18 - l1) = 2 * 2^(18 - (l1 + 1)) := by
          rw [show 18 - l1 = (18 - (l1 + 1)) + 1 by omega, pow_succ]; ring
        omega
      have h2p2 : 2 * p2 < PModel.width treeHeightX l2 := by
        unfold PModel.width treeHeightX
        have : 2^(18 - l2) = 2 * 2^(18 - (l2 + 1)) := by
          rw [show 18 - l2 = (18 - (l2 + 1)) + 1 by omega, pow_succ]; ring
        omega
      obtain ⟨rfl, rfl, h2eq⟩ := treeSlot_coordinates_eq t1 t2 l1 l2 (2 * p1) (2 * p2)
        (by unfold treeHeightX; omega) (by unfold treeHeightX; omega) h2p1 h2p2 hts
      have hpEq : p1 = p2 := by omega
      subst hpEq
      exact hCoh _ ha1' _ ha2' rfl
  · -- Disjunct 2: FreshHit!
    left
    obtain ⟨a, ha, hmem⟩ := hHitBlocked
    refine ⟨(a.address old, old a.target.1 a.target.2), ?_, Finset.mem_toList.mpr hmem⟩
    rw [hObs]
    dsimp only [outputReads62]
    rw [hrep]
    simp only [replayLogX, List.mem_append]
    rcases List.mem_append.mp (hDecomp.2.1 a ha) with hl | hf
    · exact Or.inl (Or.inl (Or.inr hl))
    · exact Or.inl (Or.inr hf)
  · -- Disjunct 3: treeTasks vs nonTree = transcriptLogX ++ headReadsX ++ topPatches, impossible under ¬ SeedBad!
    exfalso
    obtain ⟨a, ha, hmem⟩ := hHitNonTree
    obtain ⟨e, he, hqe⟩ := List.mem_map.mp hmem
    have hka := treeTask_keySlot_mem_full g (canonicalRep22 base words tower) ext qs old full hqsBnd a (hpub ▸ ha)
    -- Every tree task has Ann with Good kA, kA ∈ {.c1, .c2, .folded, .parent}, and keyA ≠ .inl _ and keyA ≠ root0
    have hAnnA : ∃ kA keyA, Good kA ∧ Shape35 x.pubBytes.length kA (a.address old) ∧
        stateAt56 (a.address old) (wnd x.pubBytes.length kA) = valOf tc old keyA ∧ KeyOK qs keyA ∧
        (kA = .c1 ∨ kA = .c2 ∨ kA = .folded ∨ kA = .parent) ∧
        (∀ idx, keyA ≠ .inl idx) ∧ keyA ≠ .inr (.prefixTranscript, PModel.offset 18 18 + 0) := by
      rcases hka with ⟨t1, p1, tag1, pl1, rfl, hm1, hp1⟩ | ⟨t1, l1, p1, hl1, hp1, rfl, hm1⟩
      · -- a is a leaf task: construct Shape35 & stateAt56 directly for t = 0, 1, 2!
        unfold treeTasks at ha
        rw [List.mem_append] at ha
        rcases ha with hl | hn
        · obtain ⟨q, hq, hl⟩ := List.mem_flatMap.mp hl
          obtain ⟨t, _, heqT⟩ := List.mem_map.mp hl
          rw [hpub] at hq
          simp only [pubOf50, openingsOf50] at hq
          obtain ⟨i0, rfl⟩ := List.mem_ofFn.mp hq
          have haddrEq : (Task.leaf (treeSlot t 0 (opening _ t).position) (opening _ t).leaf.tag
              (opening _ t).leaf.payload (opening _ t).leaf.salt).address old =
              saltedLeafAddress tag1 pl1 (old (saltSlot t1 p1).1 (saltSlot t1 p1).2) :=
            congrArg (fun tk => tk.address old) heqT
          obtain ⟨m1, m2, m3⟩ := mem_qsalt (qs.getD i0.val 0)
          have ht : t = 0 ∨ t = 1 ∨ t = 2 := by fin_cases t <;> simp
          rcases ht with rfl | rfl | rfl
          · have hsh : Shape35 x.pubBytes.length .c1 (saltedLeafAddress 0x71 (c1fromOrig50 (canonicalRep22 base words tower) full.2.2.2.1 i0) (old .c1Salts (2 * qs.getD i0.val 0 + 1))) := by
              have hlen : (c1fromOrig50 (canonicalRep22 base words tower) full.2.2.2.1 i0).length + 34 = length35 x.pubBytes.length .c1 := by
                rw [c1_width] <;> rfl
              exact leaf_shape35 x.pubBytes.length .c1 _ _ (Or.inl rfl) hlen
            have hval : stateAt56 (saltedLeafAddress 0x71 (c1fromOrig50 (canonicalRep22 base words tower) full.2.2.2.1 i0) (old .c1Salts (2 * qs.getD i0.val 0 + 1))) (wnd x.pubBytes.length .c1) =
                valOf tc old (.inr (saltSlot 0 (qs.getD i0.val 0))) := by
              have hw : wnd x.pubBytes.length .c1 = leafSaltOff56 (c1fromOrig50 (canonicalRep22 base words tower) full.2.2.2.1 i0).length := by
                rw [c1_width] <;> rfl
              rw [hw, leaf_salt_read56]; rfl
            simp only [Task.address, opening, ↓reduceIte] at haddrEq
            rw [haddrEq] at hsh hval
            exact ⟨.c1, .inr (saltSlot 0 (qs.getD i0.val 0)), ⟨by decide, by decide⟩, hsh, hval,
              query_slot qs i0 _ (by simpa [saltSlot] using m1), Or.inl rfl,
              (fun _ h => by cases h), fun h => saltSlot_ne_root0 0 _ (Sum.inr.inj h)⟩
          · have hsh : Shape35 x.pubBytes.length .c2 (saltedLeafAddress 0xf1 (c2fromOrig50 (canonicalRep22 base words tower) full.2.2.2.1 i0) (old .c2Salts (2 * qs.getD i0.val 0 + 1))) := by
              have hlen : (c2fromOrig50 (canonicalRep22 base words tower) full.2.2.2.1 i0).length + 34 = length35 x.pubBytes.length .c2 := by
                rw [c2_width] <;> rfl
              exact leaf_shape35 x.pubBytes.length .c2 _ _ (Or.inr (Or.inl rfl)) hlen
            have hval : stateAt56 (saltedLeafAddress 0xf1 (c2fromOrig50 (canonicalRep22 base words tower) full.2.2.2.1 i0) (old .c2Salts (2 * qs.getD i0.val 0 + 1))) (wnd x.pubBytes.length .c2) =
                valOf tc old (.inr (saltSlot 1 (qs.getD i0.val 0))) := by
              have hw : wnd x.pubBytes.length .c2 = leafSaltOff56 (c2fromOrig50 (canonicalRep22 base words tower) full.2.2.2.1 i0).length := by
                rw [c2_width] <;> rfl
              rw [hw, leaf_salt_read56]; rfl
            simp only [Task.address, opening, Fin.reduceEq, ↓reduceIte] at haddrEq
            rw [haddrEq] at hsh hval
            exact ⟨.c2, .inr (saltSlot 1 (qs.getD i0.val 0)), ⟨by decide, by decide⟩, hsh, hval,
              query_slot qs i0 _ (by simpa [saltSlot] using m2), Or.inr (Or.inl rfl),
              (fun _ h => by cases h), fun h => saltSlot_ne_root0 1 _ (Sum.inr.inj h)⟩
          · simp only [Task.address, opening, Fin.reduceEq, ↓reduceIte] at haddrEq
            refine ⟨.folded, .inr (saltSlot 2 (qs.getD i0.val 0 / 4)), ⟨by decide, by decide⟩, ?_, ?_,
              query_slot qs i0 _ (by simpa [saltSlot] using m3), Or.inr (Or.inr (Or.inl rfl)),
              (fun _ h => by cases h), fun h => saltSlot_ne_root0 2 _ (Sum.inr.inj h)⟩
            · dsimp only [Task.address]
              rw [← haddrEq]
              exact leaf_shape35 x.pubBytes.length .folded _ _ (Or.inr (Or.inr rfl))
                (by rw [opening_encoder_width35] <;> rfl)
            · dsimp only [Task.address]
              rw [← haddrEq]
              have hval : ∀ pl : Bytes, wnd x.pubBytes.length .folded = leafSaltOff56 pl.length →
                  stateAt56 (saltedLeafAddress 0x72 pl (old .opening (10 + (2 * (qs.getD i0.val 0 / 4) + 1))))
                    (wnd x.pubBytes.length .folded) = valOf tc old (.inr (saltSlot 2 (qs.getD i0.val 0 / 4))) := by
                intro pl hw
                rw [hw, leaf_salt_read56]; rfl
              exact hval _ (by rw [opening_encoder_width35] <;> rfl)
        · obtain ⟨_, _, hn⟩ := List.mem_flatMap.mp hn
          obtain ⟨_, _, hn⟩ := List.mem_flatMap.mp hn
          obtain ⟨_, _, heq⟩ := List.mem_map.mp hn
          cases heq
      · refine ⟨.parent, .inr (treeSlot t1 l1 (2 * p1)), ⟨by decide, by decide⟩, parent_shape35 _ _ _,
          parent_left_read56 _ _, hm1, Or.inr (Or.inr (Or.inr rfl)), (fun _ h => by cases h), ?_⟩
        intro h
        have h2p1 : 2 * p1 < 2^(18 - l1) := by
          have : 2^(18 - l1) = 2 * 2^(18 - (l1 + 1)) := by
            rw [show 18 - l1 = (18 - (l1 + 1)) + 1 by omega, pow_succ]; ring
          omega
        exact treeSlot_val_ne_root0 t1 l1 (2 * p1) (by omega) h2p1 (Sum.inr.inj h)
    obtain ⟨kA, keyA, hgA, hshA, hvalA, hokA, hkKind, hneInl, hneRoot⟩ := hAnnA
    simp only [List.mem_append] at he
    rcases he with (htr | hhd) | htop
    · -- e ∈ transcriptLogX: call transcript_ann with restricted ok predicate!
      let okTr : Key → Prop := fun key => KeyOK qs key ∧
        ((∃ idx, key = .inl idx) ∨ key = .inr (.prefixTranscript, PModel.offset 18 18 + 0))
      have hAnnTr := transcript_ann x ⟨pub, transcriptAnswersX tc⟩ (valOf tc old) okTr
        (fun idx hidx => by rw [hpub]; exact answer_eq _ tc idx hidx)
        (fun idx hidx => ⟨hidx, Or.inl ⟨idx, rfl⟩⟩)
        (.inr (.prefixTranscript, PModel.offset 18 18 + 0))
        (by rw [hpub]; rfl)
        ⟨pub_slot qs _ (List.mem_append_left _ (by simp [rootValueSlots])), Or.inr rfl⟩
        (by rw [hpub]; exact sem_widths g (canonicalRep22 base words tower) ext qs old full _)
        (by rw [hpub]; exact open_widths g (canonicalRep22 base words tower) ext qs old full _)
        (by rw [scanner_outcome]; exact accepted_some tc hacc) e htr
      obtain ⟨kE, keyE, hgE, hshE, hvalE, _, hokE⟩ := hAnnTr
      rw [hqe] at hshE hvalE
      have hkEq : kA = kE := kind_unique x.pubBytes.length kA kE (a.address old) hgA hgE hshA hshE
      subst hkEq
      have hvalEq : valOf tc old keyA = valOf tc old keyE := hvalA.symm.trans hvalE
      have hkeyEq : keyA = keyE := seedBad_of_distinct_keys _ _ _ hNoBad keyA keyE hokA hokE.1 hvalEq
      rw [← hkeyEq] at hokE
      rcases hokE.2 with ⟨idx, h⟩ | h
      · exact hneInl idx h
      · exact hneRoot h
    · -- e ∈ headReadsX
      simp only [headReadsX, List.mem_cons, List.not_mem_nil, or_false] at hhd
      rcases hhd with rfl | rfl
      · dsimp only at hqe
        rw [← hqe] at hshA hvalA
        have hsep := pre_sep x.pubBytes.length kA _ (pre_len x.pubBytes (variant x) dig nonce)
          (pre_head x.pubBytes (variant x) dig nonce) hgA hshA
        rw [wnd_stateFirst x.pubBytes.length kA hsep] at hvalA
        exact seedBad_of_pre_hit _ _ _ hNoBad keyA hokA hvalA.symm
      · dsimp only at hqe
        have hshB : Shape35 x.pubBytes.length .binding (a.address old) := by
          rw [← hqe]; exact binding_shape x.pubBytes.length _ _ _
        have hkEq := kind_unique x.pubBytes.length kA .binding (a.address old) hgA ⟨by decide, by decide⟩ hshA hshB
        rcases hkKind with rfl | rfl | rfl | rfl <;> cases hkEq
    · -- e ∈ topPatches old
      obtain ⟨t2, _, rfl⟩ := List.mem_map.mp htop
      dsimp only at hqe
      rcases hka with ⟨t1, p1, tag1, pl1, rfl, hm1, hp1⟩ | ⟨t1, l1, p1, hl1, hp1, rfl, hm1⟩
      · exact absurd hqe.symm (saltedLeafAddress_ne_nodeAddress_local _ _ _ _ _)
      · have hl := nodeAddress_inj_left_local hqe
        have hm2 := top_left_mem_full qs (hqsBnd 0) t2
        have heq := seedBad_of_distinct_keys _ _ _ hNoBad (.inr (treeSlot t2 17 0)) (.inr (treeSlot t1 l1 (2 * p1))) hm2 hm1 hl
        have hts := Sum.inr.inj heq
        have h2p1 : 2 * p1 < PModel.width treeHeightX l1 := by
          unfold PModel.width treeHeightX
          have : 2^(18 - l1) = 2 * 2^(18 - (l1 + 1)) := by
            rw [show 18 - l1 = (18 - (l1 + 1)) + 1 by omega, pow_succ]; ring
          omega
        have hlv := treeSlot_levels_eq t2 t1 17 l1 0 (2 * p1) (by unfold treeHeightX; omega) (by unfold treeHeightX; omega)
          (by unfold PModel.width treeHeightX; decide) h2p1 hts
        omega
  · -- Disjunct 4: headReadsX vs topPatches, impossible under ¬ SeedBad!
    exfalso
    obtain ⟨e, he, hmem⟩ := hHeadTop
    obtain ⟨e2, he2, hqe⟩ := List.mem_map.mp hmem
    obtain ⟨t2, _, rfl⟩ := List.mem_map.mp he2
    dsimp only at hqe
    simp only [headReadsX, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · -- precommit vs topPatches
      dsimp only at hqe
      have hsh : Shape35 x.pubBytes.length .parent (ExtraFrame.precommit x.pubBytes (variant x) dig nonce).address := by
        rw [← hqe]; exact parent_shape35 _ _ _
      have hsep := pre_sep x.pubBytes.length .parent _ (pre_len x.pubBytes (variant x) dig nonce)
        (pre_head x.pubBytes (variant x) dig nonce) ⟨by decide, by decide⟩ hsh
      have hread : stateAt56 (ExtraFrame.precommit x.pubBytes (variant x) dig nonce).address (wnd x.pubBytes.length .parent) =
          valOf tc old (.inr (treeSlot t2 17 0)) := by
        rw [← hqe]; exact parent_left_read56 _ _
      rw [wnd_stateFirst x.pubBytes.length .parent hsep] at hread
      exact seedBad_of_pre_hit _ _ _ hNoBad (.inr (treeSlot t2 17 0)) (top_left_mem_full qs (hqsBnd 0) t2) hread.symm
    · -- attemptBinding vs topPatches
      dsimp only at hqe
      have hshB : Shape35 x.pubBytes.length .binding (ExtraFrame.attemptBinding (old .precommit 0) dig nonce).address :=
        binding_shape x.pubBytes.length _ _ _
      have hshP : Shape35 x.pubBytes.length .parent (ExtraFrame.attemptBinding (old .precommit 0) dig nonce).address := by
        rw [← hqe]; exact parent_shape35 _ _ _
      have hkeq := kind_unique x.pubBytes.length .binding .parent _ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hshB hshP
      cases hkeq
  · -- Disjunct 5: topPatches not Nodup, impossible under ¬ SeedBad!
    exfalso
    apply hTopNotNodup
    have hSlotInj : ∀ t1 t2 : Fin 3, treeSlot t1 17 0 = treeSlot t2 17 0 → t1 = t2 := by
      intro t1 t2 hts
      have ht1 : t1 = 0 ∨ t1 = 1 ∨ t1 = 2 := by fin_cases t1 <;> simp
      have ht2 : t2 = 0 ∨ t2 = 1 ∨ t2 = 2 := by fin_cases t2 <;> simp
      rcases ht1 with rfl | rfl | rfl <;> rcases ht2 with rfl | rfl | rfl <;>
        simp [treeSlot_eq0_local, treeSlot_eq1_local, treeSlot_eq2_local] at hts ⊢
    rw [List.nodup_map_iff_inj_on (by
      unfold topPatches
      rw [List.nodup_map_iff_inj_on (List.nodup_finRange 3)]
      intro t1 _ t2 _ heq
      have h1 := congrArg Prod.fst heq
      dsimp only at h1
      have hl := nodeAddress_inj_left_local h1
      have hke := seedBad_of_distinct_keys _ _ _ hNoBad (.inr (treeSlot t1 17 0)) (.inr (treeSlot t2 17 0))
        (top_left_mem_full qs (hqsBnd 0) t1) (top_left_mem_full qs (hqsBnd 0) t2) hl
      exact hSlotInj t1 t2 (Sum.inr.inj hke))]
    intro e1 he1 e2 he2 hqe
    obtain ⟨t1, _, rfl⟩ := List.mem_map.mp he1
    obtain ⟨t2, _, rfl⟩ := List.mem_map.mp he2
    dsimp only at hqe
    have hl := nodeAddress_inj_left_local hqe
    have hke := seedBad_of_distinct_keys _ _ _ hNoBad (.inr (treeSlot t1 17 0)) (.inr (treeSlot t2 17 0))
      (top_left_mem_full qs (hqsBnd 0) t1) (top_left_mem_full qs (hqsBnd 0) t2) hl
    have ht := hSlotInj t1 t2 (Sum.inr.inj hke)
    subst ht
    rfl

/-- Unconditional seed-law bound on `SwapBad` for any fixed anchor `dig` and
prior oracle state `s`: at most `swapDelta (s.reads.length + s.patches.length)`. -/
theorem swapBad_seedLaw_bound (wallet : Law PC50) (hN : NonceAtom wallet)
    (x : AspisRR.Public) (ss : WalletStore) (s : OracleState Bytes State) (dig : State) :
    expectation (ManySpend.PublicCampaign.seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
      (fun seed => indicator (SwapBad pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 variant available D x ss s dig seed)) ≤
      swapDelta (s.reads.length + s.patches.length) := by
  let SL := ManySpend.PublicCampaign.seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet
  let R := ((callBlocked D s x.pubBytes).image Subtype.val).toList
  let v := adapterView variant available x ss
  have ind_nn : ∀ P : Prop, (0 : ℚ) ≤ indicator P := fun P => by by_cases h : P <;> simp [indicator, h]
  have hPt : ∀ seed : Seed,
      indicator (SwapBad pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 variant available D x ss s dig seed) ≤
      indicator (∃ z ∈ outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 v seed.simCoins dig id seed.publicTape), z.1 ∈ R) +
      ∑ k : Fin PTOP.CallLawPivot.K,
        indicator (AttemptBad pivot g base words layout tower ext terminal queryPoint foldPoint
          (seed.publicTape k) (preWord v dig (publicCoins seed.simCoins k.val).1)) := by
    intro seed
    by_cases hb : SwapBad pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 variant available D x ss s dig seed
    · rw [indicator, if_pos hb]
      rcases swapBad_implies_fresh_or_attemptBad pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 variant available D x ss s dig seed hb with hf | ⟨k, hk⟩
      · have h1 : indicator (∃ z ∈ outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 v seed.simCoins dig id seed.publicTape), z.1 ∈ R) = 1 :=
          if_pos hf
        have h2 : (0 : ℚ) ≤ ∑ k : Fin PTOP.CallLawPivot.K,
            indicator (AttemptBad pivot g base words layout tower ext terminal queryPoint foldPoint
              (seed.publicTape k) (preWord v dig (publicCoins seed.simCoins k.val).1)) :=
          Finset.sum_nonneg (fun k _ => ind_nn _)
        linarith
      · have h1 : (0 : ℚ) ≤ indicator (∃ z ∈ outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 v seed.simCoins dig id seed.publicTape), z.1 ∈ R) := ind_nn _
        have h2 : (1 : ℚ) ≤ ∑ k' : Fin PTOP.CallLawPivot.K,
            indicator (AttemptBad pivot g base words layout tower ext terminal queryPoint foldPoint
              (seed.publicTape k') (preWord v dig (publicCoins seed.simCoins k'.val).1)) := by
          calc (1 : ℚ) = indicator (AttemptBad pivot g base words layout tower ext terminal queryPoint foldPoint
                  (seed.publicTape k) (preWord v dig (publicCoins seed.simCoins k.val).1)) :=
                (if_pos hk).symm
            _ ≤ _ := Finset.single_le_sum (f := fun k' : Fin PTOP.CallLawPivot.K =>
                indicator (AttemptBad pivot g base words layout tower ext terminal queryPoint foldPoint
                  (seed.publicTape k') (preWord v dig (publicCoins seed.simCoins k'.val).1)))
                (fun k' _ => ind_nn _) (Finset.mem_univ k)
        linarith
    · rw [indicator, if_neg hb]
      have h1 : (0 : ℚ) ≤ indicator (∃ z ∈ outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 v seed.simCoins dig id seed.publicTape), z.1 ∈ R) := ind_nn _
      have h2 : (0 : ℚ) ≤ ∑ k : Fin PTOP.CallLawPivot.K,
          indicator (AttemptBad pivot g base words layout tower ext terminal queryPoint foldPoint
            (seed.publicTape k) (preWord v dig (publicCoins seed.simCoins k.val).1)) :=
        Finset.sum_nonneg (fun k _ => ind_nn _)
      linarith
  have hFresh := simFresh_raw pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 wallet hN v dig R
  have hRlen : (R.length : ℚ) ≤ ((s.reads.length + s.patches.length + 1 : Nat) : ℚ) := by
    have hl : R.length = ((callBlocked D s x.pubBytes).image Subtype.val).card := Finset.length_toList _
    rw [hl]
    exact_mod_cast callBlocked_card_le D s x.pubBytes
  have hEpsNN : (0 : ℚ) ≤ ManySpend.SimFresh.epsPProved := by
    rw [ManySpend.SimFresh.epsPProved_eq]; positivity
  have hFresh' : expectation SL (fun seed => indicator (∃ z ∈ outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 v seed.simCoins dig id seed.publicTape), z.1 ∈ R)) ≤
      ((s.reads.length + s.patches.length + 1 : Nat) : ℚ) * ManySpend.SimFresh.epsPProved :=
    hFresh.trans (mul_le_mul_of_nonneg_right hRlen hEpsNN)
  have hCons : expectation SL (fun seed => ∑ k : Fin PTOP.CallLawPivot.K,
        indicator (AttemptBad pivot g base words layout tower ext terminal queryPoint foldPoint
          (seed.publicTape k) (preWord v dig (publicCoins seed.simCoins k.val).1))) ≤
      ManySpend.SimCons.epsCProved := by
    have hK : ∀ k : Fin PTOP.CallLawPivot.K,
        expectation SL (fun seed => indicator (AttemptBad pivot g base words layout tower ext terminal queryPoint foldPoint
          (seed.publicTape k) (preWord v dig (publicCoins seed.simCoins k.val).1))) ≤
        ManySpend.SimCons.attemptNumer / (Fintype.card State : ℚ) := by
      intro k
      rw [ManySpend.PublicCampaign.seedLaw_expectation]
      calc _ ≤ expectation wallet (fun _ => expectation wallet (fun _ =>
            ManySpend.SimCons.attemptNumer / (Fintype.card State : ℚ))) := by
            apply ManySpend.FiniteLaw.expectation_mono
            intro real
            apply ManySpend.FiniteLaw.expectation_mono
            intro sim
            simp only [tapeExpect_coord _ (seedExpect_const pivot g base words layout tower ext terminal
              queryPoint foldPoint) _ k (fun s0 => indicator (AttemptBad pivot g base words layout tower ext
                terminal queryPoint foldPoint s0 (preWord v dig (publicCoins sim k.val).1)))]
            exact attempt_bad_bound pivot g base words layout tower ext terminal queryPoint foldPoint _
        _ = ManySpend.SimCons.attemptNumer / (Fintype.card State : ℚ) := by simp only [expectation_const]
    have hExpFinSum : ∀ (f : Fin PTOP.CallLawPivot.K → Seed → ℚ),
        expectation SL (fun seed => ∑ k : Fin PTOP.CallLawPivot.K, f k seed) =
        ∑ k : Fin PTOP.CallLawPivot.K, expectation SL (fun seed => f k seed) := by
      intro f
      unfold expectation
      have hmap : ∀ l : List (Seed × ℚ),
          (l.map fun z => z.2 * ∑ k : Fin PTOP.CallLawPivot.K, f k z.1).sum =
          ∑ k : Fin PTOP.CallLawPivot.K, (l.map fun z => z.2 * f k z.1).sum := by
        intro l
        induction l with
        | nil => simp
        | cons z rest ih =>
          rw [List.map_cons, List.sum_cons, ih, Finset.mul_sum]
          symm
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [List.map_cons, List.sum_cons]
      exact hmap SL.weights
    rw [hExpFinSum]
    calc ∑ k : Fin PTOP.CallLawPivot.K,
            expectation SL (fun seed => indicator (AttemptBad pivot g base words layout tower ext terminal queryPoint foldPoint
              (seed.publicTape k) (preWord v dig (publicCoins seed.simCoins k.val).1)))
        ≤ ∑ _k : Fin PTOP.CallLawPivot.K, ManySpend.SimCons.attemptNumer / (Fintype.card State : ℚ) :=
          Finset.sum_le_sum (fun k _ => hK k)
      _ = ManySpend.SimCons.epsCProved := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          unfold ManySpend.SimCons.epsCProved
          have hK8 : (PTOP.CallLawPivot.K : ℚ) = 8 := by norm_num [PTOP.CallLawPivot.K]
          rw [hK8]
  calc expectation SL (fun seed => indicator (SwapBad pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 variant available D x ss s dig seed))
      ≤ expectation SL (fun seed =>
          indicator (∃ z ∈ outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 v seed.simCoins dig id seed.publicTape), z.1 ∈ R) +
          ∑ k : Fin PTOP.CallLawPivot.K,
            indicator (AttemptBad pivot g base words layout tower ext terminal queryPoint foldPoint
              (seed.publicTape k) (preWord v dig (publicCoins seed.simCoins k.val).1))) :=
        ManySpend.FiniteLaw.expectation_mono SL _ _ hPt
    _ = expectation SL (fun seed =>
          indicator (∃ z ∈ outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 v seed.simCoins dig id seed.publicTape), z.1 ∈ R)) +
        expectation SL (fun seed => ∑ k : Fin PTOP.CallLawPivot.K,
          indicator (AttemptBad pivot g base words layout tower ext terminal queryPoint foldPoint
            (seed.publicTape k) (preWord v dig (publicCoins seed.simCoins k.val).1))) :=
        expectation_add SL _ _
    _ ≤ swapDelta (s.reads.length + s.patches.length) := by
        unfold swapDelta
        linarith

/-- MAIN THEOREM: Whole-call bounded-state SWAP premise `SimSwapCloseBelowBounded`
for `RP` vs `RP_L` under `jlawInd` and `callSwap`, with explicit loss `swapDelta B`. -/
theorem aspis_simSwapCloseBelowBounded
    (cover : attemptAddressCarrier pivot g base words tower ext terminal queryPoint foldPoint ⊆ D)
    (exposed : Wire → List Bytes)
    (n B : Nat)
    (rest : ManySpend.PublicCampaign.Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : Law PC50) (hN : NonceAtom wallet) :
    SimSwapCloseBelowBounded (RP exposed) (RPL exposed) n
      (ManySpend.PublicCampaign.jlawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet)
      B (swapDelta B) := by
  refine ⟨rfl, fun i hi c r x ss s hB => ?_⟩
  let φ := callSwap pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 D cover (adapterView variant available x ss) rest.outside s x.pubBytes
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro u q o hread
    exact callSwap_preserves_reads pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 D cover (adapterView variant available x ss) rest.outside s x.pubBytes u q o hread
  · intro ev
    exact callSwap_mass pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 D cover (adapterView variant available x ss) s x.pubBytes n rest wallet ⟨i, hi⟩ ev
  · intro G hG
    rw [ManySpend.FiniteLaw.mass_expectation, ManySpend.FiniteLaw.mass_expectation]
    rw [ManySpend.PublicCampaign.jlawInd_below_expectation pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet ⟨i, hi⟩]
    rw [ManySpend.PublicCampaign.jlawInd_below_expectation pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet ⟨i, hi⟩]
    have hDeltaMono : swapDelta (s.reads.length + s.patches.length) ≤ swapDelta B := by
      unfold swapDelta
      have hEpsNN : (0 : ℚ) ≤ ManySpend.SimFresh.epsPProved := by
        rw [ManySpend.SimFresh.epsPProved_eq]; positivity
      have hle : ((s.reads.length + s.patches.length + 1 : Nat) : ℚ) ≤ ((B + 1 : Nat) : ℚ) := by
        exact_mod_cast Nat.add_le_add_right hB 1
      linarith [mul_le_mul_of_nonneg_right hle hEpsNN]
    have hOuter : ∀ H : ↥D → State,
        expectation (ManySpend.PublicCampaign.seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
          (fun seed => indicator (G (extendTable D rest.outside H, (seed, seed)) ∧
            ¬ SwapClose (RP exposed) (RPL exposed) i c r x ss s
              (extendTable D rest.outside H, (seed, seed))
              (φ (extendTable D rest.outside H, (seed, seed))))) ≤
        swapDelta B *
        expectation (ManySpend.PublicCampaign.seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
          (fun seed => indicator (G (extendTable D rest.outside H, (seed, seed)))) := by
      intro H
      by_cases hGH : ∃ seed0 : Seed, G (extendTable D rest.outside H, (seed0, seed0))
      · obtain ⟨seed0, hG0⟩ := hGH
        have hGall : ∀ seed : Seed, G (extendTable D rest.outside H, (seed, seed)) := fun seed =>
          (hG (extendTable D rest.outside H, (seed0, seed0)) (extendTable D rest.outside H, (seed, seed))
            (fun _ _ _ => rfl)).mp hG0
        have hRHS : expectation (ManySpend.PublicCampaign.seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
            (fun seed => indicator (G (extendTable D rest.outside H, (seed, seed)))) = 1 := by
          have h1 : (fun seed : Seed => indicator (G (extendTable D rest.outside H, (seed, seed)))) = fun _ => 1 := by
            funext seed; simp [indicator, hGall seed]
          rw [h1, expectation_const]
        rw [hRHS, mul_one]
        calc expectation (ManySpend.PublicCampaign.seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
              (fun seed => indicator (G (extendTable D rest.outside H, (seed, seed)) ∧
                ¬ SwapClose (RP exposed) (RPL exposed) i c r x ss s
                  (extendTable D rest.outside H, (seed, seed))
                  (φ (extendTable D rest.outside H, (seed, seed)))))
            ≤ expectation (ManySpend.PublicCampaign.seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
              (fun seed => indicator (SwapBad pivot g base words layout tower ext terminal queryPoint foldPoint
                earlyGuard traceGuard guard4 variant available D x ss s (callAnchor D rest.outside s x.pubBytes H) seed)) := by
              apply ManySpend.FiniteLaw.expectation_mono
              intro seed
              by_cases hb : SwapBad pivot g base words layout tower ext terminal queryPoint foldPoint
                  earlyGuard traceGuard guard4 variant available D x ss s (callAnchor D rest.outside s x.pubBytes H) seed
              · simp [indicator, hb]; split_ifs <;> norm_num
              · have hCl := swapClose_off_bad pivot g base words layout tower ext terminal queryPoint foldPoint
                  earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
                  family policy familyTyped familyValid allocation initial simInitial cost charges D cover exposed
                  rest.outside i c r x ss s H seed hb
                have hNeg : ¬ (G (extendTable D rest.outside H, (seed, seed)) ∧
                    ¬ SwapClose (RP exposed) (RPL exposed) i c r x ss s
                      (extendTable D rest.outside H, (seed, seed))
                      (φ (extendTable D rest.outside H, (seed, seed)))) := fun h => h.2 hCl
                simp [indicator, hb, hNeg]
          _ ≤ swapDelta (s.reads.length + s.patches.length) :=
              swapBad_seedLaw_bound pivot g base words layout tower ext terminal queryPoint foldPoint
                earlyGuard traceGuard guard4 variant available D wallet hN x ss s
                (callAnchor D rest.outside s x.pubBytes H)
          _ ≤ swapDelta B := hDeltaMono
      · push_neg at hGH
        have hLHS0 : expectation (ManySpend.PublicCampaign.seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
            (fun seed => indicator (G (extendTable D rest.outside H, (seed, seed)) ∧
              ¬ SwapClose (RP exposed) (RPL exposed) i c r x ss s
                (extendTable D rest.outside H, (seed, seed))
                (φ (extendTable D rest.outside H, (seed, seed))))) = 0 := by
          have h0 : (fun seed : Seed => indicator (G (extendTable D rest.outside H, (seed, seed)) ∧
              ¬ SwapClose (RP exposed) (RPL exposed) i c r x ss s
                (extendTable D rest.outside H, (seed, seed))
                (φ (extendTable D rest.outside H, (seed, seed))))) = fun _ => 0 := by
            funext seed; simp [indicator, hGH seed]
          rw [h0, expectation_const]
        have hRHS0 : expectation (ManySpend.PublicCampaign.seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
            (fun seed => indicator (G (extendTable D rest.outside H, (seed, seed)))) = 0 := by
          have h0 : (fun seed : Seed => indicator (G (extendTable D rest.outside H, (seed, seed)))) = fun _ => 0 := by
            funext seed; simp [indicator, hGH seed]
          rw [h0, expectation_const]
        rw [hLHS0, hRHS0, mul_zero]
    calc expectation (uniformLaw (↥D → State)) _
        ≤ expectation (uniformLaw (↥D → State)) (fun H =>
            swapDelta B * expectation (ManySpend.PublicCampaign.seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
              (fun seed => indicator (G (extendTable D rest.outside H, (seed, seed))))) :=
          ManySpend.FiniteLaw.expectation_mono (uniformLaw (↥D → State)) _ _ hOuter
      _ = swapDelta B * expectation (uniformLaw (↥D → State)) _ := by
          unfold expectation
          have hmul : ∀ (l : List ((↥D → State) × ℚ)) (c : ℚ) (f : (↥D → State) → ℚ),
              (l.map fun z => z.2 * (c * f z.1)).sum = c * (l.map fun z => z.2 * f z.1).sum := by
            intro l c f
            induction l with
            | nil => simp
            | cons z rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
          exact hmul (uniformLaw (↥D → State)).weights (swapDelta B)
            (fun H => expectation (ManySpend.PublicCampaign.seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
              (fun seed => indicator (G (extendTable D rest.outside H, (seed, seed)))))

end Simulator
end ManySpend.RplSwapBoundFinal
end
#print axioms ManySpend.RplSwapBoundFinal.swapDelta_formula
#print axioms ManySpend.RplSwapBoundFinal.swapDelta_campaign_2_40
#print axioms ManySpend.RplSwapBoundFinal.swapBad_implies_fresh_or_attemptBad
#print axioms ManySpend.RplSwapBoundFinal.swapBad_seedLaw_bound
#print axioms ManySpend.RplSwapBoundFinal.aspis_simSwapCloseBelowBounded


