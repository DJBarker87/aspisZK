import complete9.HonestTraceNK9

/-!
# Honest Prover Execution Record (`Run.Recorded`, `parseProof`, `StopsMinimal`, `readCoins`, `ordOf`)

Builds on `HonestTrace` to prove that for any honest non-aborting attempt `i : Fin 8`
under `Set.InjOn (H8 H) {k | k ∈ honestKeys L i}`:

1. `honestRecorded : Run.Recorded (honestTrace H L i) basisF (honestChain L i)`
   together with exact `(script honestRecorded stage k).pos` and root digests.
2. `honest_format : format (Wire.encode L i)` and exact wire-segment extraction
   (`slice` of `Wire.encode L i` at every semantic/folding/opening/sibling/cert/hint offset).
3. `honest_parseProof_some : parseProof ... = some (replies L i 244)`.
4. `honest_stopsMinimal : StopsMinimal basisF (honestTrace H L i) (script honestRecorded) st`.
5. `honest_success : ∀ t, (Online.readCoins basisF v2Geometry pack₀ (honestTrace H L i) honestRecorded t).isSome`
   (via `V2.Refine.OnlineProof.reservations_read`).
6. `honest_ordOf_eq : ∀ k : Fin 21, (OnlineV2.ordOf (honestTrace H L i) honestRecorded q k).val = Wire.indices L i k`.
7. Exact coin agreement between `(Online.attempt ...).w` and `replies L i` for every `Test`.
-/

noncomputable section
namespace V2.Complete9.HonestNK

open Aeneas Aeneas.Std
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev V2.Refine.Fwd8
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Honest.Trial V2.ZK3.Hybrid.Lazy V2.ZK3.Concrete
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire
open V2.Coupling.Fifteen.Arith V2.Coupling.NK.R3 V2.Coupling.NK.R3.Stop12
open V2.NKWallet.Mask V2.NKWallet.Mask.GuardSZ V2.NKWallet.Mask.HeaderTransport V2.NKWallet.Mask.CausalNK
open V2.NKWallet.Join V2.NKWallet.Join.Normal12NK V2.NKWallet.Join.Helper3NK
open V2.NKWallet.Join.RealArithInstanceNK V2.NKWallet.Join.FieldOrderNK
open V2.NKWallet.Join.OnlineNK V2.NKWallet.Join.ReorderNK V2.NKWallet.Join.ArithLogNK
open V2.MultiRho3
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

local notation "e₀" => V2.Cost2.v2EquivF_comp
local notation "bF" => V2.Refine.OnlineProof.basisF
local notation "D₀" => v2Geometry
local notation "pack₀" => V2.Refine.OnlineProof.v2Packing v2Geometry
local instance : NeZero (2 * V2.Sound.N - 1) := ⟨by decide⟩

attribute [local irreducible] V2.Cost2.v2EquivF_comp V2.Refine.OnlineProof.basisF
  ReorderNK.logOfNK V2.Coupling.NK.R3.Stop12.log12 RealArithInstanceNK.realArithNK Online.stops
  Wire.Attempted.coeffWitness Helper3NK.rustActOfNK V2.Coupling.NK.Fifteen.bundle
  honestReq honestW honestL honestMerkleKeys honestTranscriptKeys honestKeys honestTrace


/-! ### 0. Kernel-safe `Exchange.Strict.input` / `output` / `guard` helpers -/

private theorem input_of_entry {Q : ℕ} {t : Exchange.Trace} {a : Fin Q} {k : Bytes} {d : Digest}
    (h : Exchange.entry t a = some (k, d)) :
    Exchange.Strict.input t a = k := by
  unfold Exchange.Strict.input; rw [h]; rfl

private theorem output_of_entry {Q : ℕ} {t : Exchange.Trace} {a : Fin Q} {k : Bytes} {d : Digest}
    (h : Exchange.entry t a = some (k, d)) :
    output t a = d := by
  unfold output; rw [h]; rfl

theorem honestTrace_input (H : MultiRho3.Hash) (L : Online.Log) (i : Fin 8)
    (a : Fin (honestKeys L i).length) :
    Exchange.Strict.input (honestTrace H L i) a = (honestKeys L i)[a.val] :=
  input_of_entry (honestTrace_entry H L i a)

theorem honestTrace_input_slot (H : MultiRho3.Hash) (L : Online.Log) (i : Fin 8)
    (j : Fin 245) (ha : slotActive (Online.stops e₀ (replies L i)) j = true) :
    Exchange.Strict.input (honestTrace H L i) (slotPos L i j ha) = Wire.keyAt L (.inr (i, j)) :=
  (honestTrace_input H L i (slotPos L i j ha)).trans (honestKeys_slotPos L i j ha)

theorem honestTrace_output_slot (H : MultiRho3.Hash) (L : Online.Log) (i : Fin 8)
    (j : Fin 245) (ha : slotActive (Online.stops e₀ (replies L i)) j = true) :
    output (honestTrace H L i) (slotPos L i j ha) = H8 H (Wire.keyAt L (.inr (i, j))) :=
  (output_of_entry (honestTrace_entry H L i (slotPos L i j ha))).trans
    (congrArg (H8 H) (honestKeys_slotPos L i j ha))

theorem guard_option_of_true {P : Prop} [Decidable P] (h : P) :
    _root_.guard (f := Option) P = some () := by
  simp [_root_.guard, h]

/-! ### 1. Producer chain `producerSlotList` and `honestRecorded` -/

/-- The fixed prefix of producer slots in `0..204` (68 entries, in chronological order). -/
def producerPrefix : List (Fin 245) :=
  ⟨0, by decide⟩ ::
  ((List.finRange 27).flatMap fun r =>
    [⟨1 + 3 * r.val, by omega⟩, ⟨3 + 3 * r.val, by omega⟩]) ++
  [⟨82, by decide⟩, ⟨131, by decide⟩, ⟨132, by decide⟩, ⟨133, by decide⟩, ⟨192, by decide⟩,
   ⟨193, by decide⟩, ⟨195, by decide⟩, ⟨196, by decide⟩, ⟨199, by decide⟩, ⟨200, by decide⟩,
   ⟨203, by decide⟩, ⟨204, by decide⟩]

/-- The scan-advance producer slots `206, 208, ..., 206 + 2 * scan.val`. -/
def producerScan (scan : Fin 8) : List (Fin 245) :=
  (List.finRange (scan.val + 1)).map fun k =>
    ⟨206 + 2 * k.val, by have := scan.isLt; have := k.isLt; omega⟩

/-- The fixed suffix of producer slots in `221..244` (16 entries, in chronological order). -/
def producerSuffix : List (Fin 245) :=
  [⟨221, by decide⟩, ⟨223, by decide⟩] ++
  ((List.finRange 7).flatMap fun r =>
    [⟨224 + 3 * r.val, by omega⟩, ⟨226 + 3 * r.val, by omega⟩])

/-- Complete chronological list of producer slots for a given `scan : Fin 8`. -/
def producerSlotList (scan : Fin 8) : List (Fin 245) :=
  producerPrefix ++ producerScan scan ++ producerSuffix

theorem producerSlotList_length (scan : Fin 8) :
    (producerSlotList scan).length = 84 + scan.val := by
  have h1 : producerPrefix.length = 67 := by decide
  have h2 : (producerScan scan).length = scan.val + 1 := by simp [producerScan]
  have h3 : producerSuffix.length = 16 := by decide
  unfold producerSlotList
  rw [List.length_append, List.length_append, h1, h2, h3]
  omega

private def dummyStops : Stops := ⟨fun _ => 0, 0⟩

private theorem op_indep_of_not_dyn (st : Stops) {n : ℕ}
    (h1 : ¬ (83 ≤ n ∧ n < 131)) (h2 : ¬ (205 ≤ n ∧ n < 221)) (h3 : n ≠ 131) :
    operation st n = operation dummyStops n := by
  unfold operation
  by_cases c0 : n = 0; · rw [ite_eq_left c0, ite_eq_left c0]
  rw [ite_eq_right c0, ite_eq_right c0]
  by_cases c1 : n < 82; · rw [ite_eq_left c1, ite_eq_left c1]
  rw [ite_eq_right c1, ite_eq_right c1]
  by_cases c2 : n = 82; · rw [ite_eq_left c2, ite_eq_left c2]
  rw [ite_eq_right c2, ite_eq_right c2]
  have c3 : ¬ n < 131 := by omega
  rw [dite_eq_right c3, dite_eq_right c3, ite_eq_right h3, ite_eq_right h3]
  by_cases c4 : n = 132; · rw [ite_eq_left c4, ite_eq_left c4]
  rw [ite_eq_right c4, ite_eq_right c4]
  by_cases c5 : n = 133; · rw [ite_eq_left c5, ite_eq_left c5]
  rw [ite_eq_right c5, ite_eq_right c5]
  by_cases c6 : n < 192; · rw [ite_eq_left c6, ite_eq_left c6]
  rw [ite_eq_right c6, ite_eq_right c6]
  by_cases c7 : n = 192; · rw [ite_eq_left c7, ite_eq_left c7]
  rw [ite_eq_right c7, ite_eq_right c7]
  by_cases c8 : n < 196; · rw [ite_eq_left c8, ite_eq_left c8]
  rw [ite_eq_right c8, ite_eq_right c8]
  by_cases c9 : n < 200; · rw [ite_eq_left c9, ite_eq_left c9]
  rw [ite_eq_right c9, ite_eq_right c9]
  by_cases c10 : n < 204; · rw [ite_eq_left c10, ite_eq_left c10]
  rw [ite_eq_right c10, ite_eq_right c10]
  by_cases c11 : n = 204; · rw [ite_eq_left c11, ite_eq_left c11]
  rw [ite_eq_right c11, ite_eq_right c11]
  have c12 : ¬ n < 221 := by omega
  rw [ite_eq_right c12, ite_eq_right c12]

private theorem parent_indep_of_ne_221 (st : Stops) {n : ℕ} (h : n ≠ 221) :
    parentAt st n = parentAt dummyStops n := by
  unfold parentAt
  by_cases c1 : n ≤ 192; · rw [ite_eq_left c1, ite_eq_left c1]
  rw [ite_eq_right c1, ite_eq_right c1]
  by_cases c2 : n < 204; · rw [ite_eq_left c2, ite_eq_left c2]
  rw [ite_eq_right c2, ite_eq_right c2]
  unfold endAt
  by_cases c3 : n = 204; · rw [ite_eq_left c3, ite_eq_left c3]
  rw [ite_eq_right c3, ite_eq_right c3]
  by_cases c4 : n < 221; · rw [ite_eq_left c4, ite_eq_left c4]
  rw [ite_eq_right c4, ite_eq_right c4, ite_eq_right h, ite_eq_right h]

private theorem op_triple_lo (st : Stops) {n : ℕ} (h1 : 1 ≤ n) (h2 : n < 82) :
    operation st n = tripleAt ((n - 1) % 3) ((n - 1) / 3) := by
  unfold operation; rw [ite_eq_right (by omega), ite_eq_left h2]

abbrev CleanTrace (Q : ℕ) (t : Exchange.Trace) : Prop :=
  OrderedStates t Q ∧ Uncontested bF t Q

abbrev honestTrace_cleanTrace := @honestTrace_ordered_uncontested

theorem cleanTrace_ordered {Q : ℕ} {t : Exchange.Trace} (h : CleanTrace Q t) :
    OrderedStates t Q := h.1

theorem cleanTrace_uncontested {Q : ℕ} {t : Exchange.Trace} (h : CleanTrace Q t) :
    Uncontested bF t Q := h.2

theorem ask_inj {stg₁ stg₂ : Test} {k₁ k₂ : ℕ} {d₁ d₂ : Bytes} {p₁ p₂ r₁ r₂ : Digest}
    (h : Key.ask stg₁ k₁ d₁ p₁ r₁ = Key.ask stg₂ k₂ d₂ p₂ r₂) :
    stg₁ = stg₂ ∧ k₁ = k₂ ∧ d₁ = d₂ ∧ p₁ = p₂ ∧ r₁ = r₂ := by
  cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem script_found {Q : ℕ} {t : Exchange.Trace} {e : Fin orderF ≃ F} {l : List (Fin Q)}
    (log : Run.Recorded t e l) (stg : Test) (k : ℕ) (hk : k < arity stg) :
    findSlot t stg k l = some (script log stg k) := by
  unfold script
  have hc := log.complete stg k hk
  cases hf : findSlot t stg k l with
  | none => rw [hf] at hc; cases hc
  | some _ => rfl

theorem script_eq_of_findSlot {Q : ℕ} {t : Exchange.Trace} {e : Fin orderF ≃ F} {l : List (Fin Q)}
    (log : Run.Recorded t e l) (stg : Test) (k : ℕ) {rec : SlotRecord Q}
    (h : findSlot t stg k l = some rec) :
    script log stg k = rec := by
  unfold script; rw [h]; rfl

theorem findSlot_isSome_of_mem {Q : ℕ} (t : Exchange.Trace) (stg : Test) (k : ℕ)
    (a : Fin Q) (hkey : ∃ d r, key t a = .ask stg k (Exchange.Strict.input t a) d r) :
    ∀ l : List (Fin Q), a ∈ l → (findSlot t stg k l).isSome := by
  intro l hl
  induction l with
  | nil => cases hl
  | cons z rest ih =>
    unfold findSlot
    cases hz : key t z with
    | ask j n data d r =>
      dsimp only
      split_ifs with hcond
      · rfl
      · rcases List.mem_cons.mp hl with rfl | hrest
        · obtain ⟨d', r', hkm⟩ := hkey
          rw [hkm] at hz; obtain ⟨h1, h2, h3, _⟩ := ask_inj hz
          exact absurd ⟨h1, h2, h3.symm⟩ hcond
        · exact ih hrest
    | _ =>
      dsimp only
      rcases List.mem_cons.mp hl with rfl | hrest
      · obtain ⟨_, _, hkm⟩ := hkey; rw [hkm] at hz; cases hz
      · exact ih hrest

private theorem previousState_ask (stg : Test) (k : ℕ) (data : Bytes) (prev rt : Digest)
    (hne : ¬ (stg = .copy ∧ k = 0)) :
    previousState (.ask stg k data prev rt) = some prev := by
  cases stg with
  | copy =>
    cases k with
    | zero => exact absurd ⟨rfl, rfl⟩ hne
    | succ k' => rfl
  | theta | equality | mu | eta | masked | ood | affineBatch | kappa
  | fold₀ | fold₁ | queries | residual | finalBatch | finalRounds => rfl

theorem stageOf_ne_copy0 {r : ℕ} (hr : r < 56) :
    ¬ ((stageOf r).1 = .copy ∧ (stageOf r).2 = 0) := by
  have hall : (List.finRange 56).all (fun m =>
      !((stageOf m.val).1 == .copy && (stageOf m.val).2 == 0)) = true := by decide
  have hm := List.all_eq_true.mp hall ⟨r, hr⟩ (List.mem_finRange _)
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hm
  rintro ⟨h1, h2⟩
  rcases hm with hm | hm
  · exact hm h1
  · exact hm h2

theorem stageOf_inj_on_shape {r₁ r₂ : ℕ}
    (h1 : (Exchange.shape r₁).isSome = true) (h2 : (Exchange.shape r₂).isSome = true)
    (heq : stageOf r₁ = stageOf r₂) : r₁ = r₂ := by
  have hmem : ∀ r, (Exchange.shape r).isSome = true →
      r ≤ 3 ∨ r = 4 ∨ (5 ≤ r ∧ r ≤ 14) ∨ r = 15 ∨ r = 16 ∨ (17 ≤ r ∧ r ≤ 26) ∨ r = 27 ∨
      r = 30 ∨ r = 31 ∨ r = 32 ∨ r = 33 ∨ r = 34 ∨ r = 35 ∨ r = 49 ∨ (50 ≤ r ∧ r ≤ 55) := by
    intro r hr; unfold Exchange.shape at hr
    by_cases c1 : r ≤ 3 ∨ 5 ≤ r ∧ r ≤ 15; · omega
    rw [ite_eq_right c1] at hr
    by_cases c2 : r = 4; · omega
    rw [ite_eq_right c2] at hr
    by_cases c3 : r = 16; · omega
    rw [ite_eq_right c3] at hr
    by_cases c4 : 17 ≤ r ∧ r ≤ 26; · omega
    rw [ite_eq_right c4] at hr
    by_cases c5 : r = 27; · omega
    rw [ite_eq_right c5] at hr
    by_cases c6 : 50 ≤ r ∧ r ≤ 55; · omega
    rw [ite_eq_right c6] at hr
    split at hr <;> first | omega | cases hr
  have hval : ∀ r, (Exchange.shape r).isSome = true →
      (if r ≤ 3 then (.copy, 1 + r)
       else if 5 ≤ r ∧ r ≤ 14 then (.equality, r - 5)
       else if 17 ≤ r ∧ r ≤ 26 then (.masked, r - 17)
       else if 50 ≤ r ∧ r ≤ 55 then (.finalRounds, r - 50)
       else if r = 4 then (.theta, 0)
       else if r = 15 then (.mu, 0)
       else if r = 16 then (.eta, 0)
       else if r = 27 then (.ood, 0)
       else if r = 30 then (.affineBatch, 0)
       else if r = 31 then (.kappa, 0)
       else if r = 32 then (.fold₀, 0)
       else if r = 33 then (.fold₁, 0)
       else if r = 34 then (.queries, 0)
       else if r = 35 then (.residual, 0)
       else (.finalBatch, 0)) = stageOf r := fun r hr => by
    have hm := hmem r hr
    unfold stageOf
    rcases hm with h | rfl | ⟨h, h'⟩ | rfl | rfl | ⟨h, h'⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h, h'⟩ <;>
      first | rfl | (rw [ite_eq_left (by omega), ite_eq_left (by omega)]) |
      (rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]) |
      (rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]) |
      (rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)])
  have hst : ∀ r, (Exchange.shape r).isSome = true →
      (r ≤ 3 ∧ stageOf r = (.copy, 1 + r)) ∨
      (r = 4 ∧ stageOf r = (.theta, 0)) ∨
      ((5 ≤ r ∧ r ≤ 14) ∧ stageOf r = (.equality, r - 5)) ∨
      (r = 15 ∧ stageOf r = (.mu, 0)) ∨
      (r = 16 ∧ stageOf r = (.eta, 0)) ∨
      ((17 ≤ r ∧ r ≤ 26) ∧ stageOf r = (.masked, r - 17)) ∨
      (r = 27 ∧ stageOf r = (.ood, 0)) ∨
      (r = 30 ∧ stageOf r = (.affineBatch, 0)) ∨
      (r = 31 ∧ stageOf r = (.kappa, 0)) ∨
      (r = 32 ∧ stageOf r = (.fold₀, 0)) ∨
      (r = 33 ∧ stageOf r = (.fold₁, 0)) ∨
      (r = 34 ∧ stageOf r = (.queries, 0)) ∨
      (r = 35 ∧ stageOf r = (.residual, 0)) ∨
      (r = 49 ∧ stageOf r = (.finalBatch, 0)) ∨
      ((50 ≤ r ∧ r ≤ 55) ∧ stageOf r = (.finalRounds, r - 50)) := by
    intro r hr
    rcases hmem r hr with h | rfl | ⟨h, h'⟩ | rfl | rfl | ⟨h, h'⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h, h'⟩
    · exact Or.inl ⟨h, by unfold stageOf; rw [ite_eq_left h]⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨h, h'⟩, by unfold stageOf; rw [ite_eq_right (by omega), ite_eq_left ⟨h, h'⟩]⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨h, h'⟩, by unfold stageOf; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨h, h'⟩]⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨h, h'⟩, by unfold stageOf; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨h, h'⟩]⟩)))))))))))))
  have hinv : ∀ r, (Exchange.shape r).isSome = true →
      r = match (stageOf r).1 with
          | .copy => (stageOf r).2 - 1
          | .theta => 4
          | .equality => 5 + (stageOf r).2
          | .mu => 15
          | .eta => 16
          | .masked => 17 + (stageOf r).2
          | .ood => 27
          | .affineBatch => 30
          | .kappa => 31
          | .fold₀ => 32
          | .fold₁ => 33
          | .queries => 34
          | .residual => 35
          | .finalBatch => 49
          | .finalRounds => 50 + (stageOf r).2 := by
    intro r hr
    rcases hst r hr with ⟨h, hs⟩ | ⟨rfl, hs⟩ | ⟨⟨h, h'⟩, hs⟩ | ⟨rfl, hs⟩ | ⟨rfl, hs⟩ | ⟨⟨h, h'⟩, hs⟩ |
      ⟨rfl, hs⟩ | ⟨rfl, hs⟩ | ⟨rfl, hs⟩ | ⟨rfl, hs⟩ | ⟨rfl, hs⟩ | ⟨rfl, hs⟩ | ⟨rfl, hs⟩ | ⟨rfl, hs⟩ | ⟨⟨h, h'⟩, hs⟩ <;>
      (rw [hs]; try (dsimp only; first | exact (Nat.add_sub_cancel_left _ _).symm | exact (Nat.add_sub_of_le (by omega)).symm))
  rw [hinv r₁ h1, hinv r₂ h2, heq]

theorem op_ood (st : Stops) {k : Fin 3} {j : Fin 16} (hle : j.val ≤ (st.outside k).val) :
    operation st (83 + 16 * k.val + j.val) = .readAt [1, k.val.toUInt8, j.val.toUInt8] := by
  have hk := k.isLt; have hj := j.isLt
  unfold operation
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      dite_eq_left (by omega)]
  dsimp only
  have hk_eq : (⟨(83 + 16 * k.val + j.val - 83) / 16, by omega⟩ : Fin 3) = k := Fin.ext (by dsimp; omega)
  have hk_val : (83 + 16 * k.val + j.val - 83) / 16 = k.val := by omega
  have hj_eq : (83 + 16 * k.val + j.val - 83) % 16 = j.val := by omega
  rw [hk_eq, hj_eq, hk_val, ite_eq_left hle]

theorem op_affine (st : Stops) {k : Fin 29} {b : Fin 2} :
    operation st (134 + 2 * k.val + b.val) = .readAt [1, (k.val + 1).toUInt8, b.val.toUInt8] := by
  have hk := k.isLt; have hb := b.isLt
  unfold operation
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1; congr 1; congr 1
  · congr 1; omega
  · congr 1; congr 1; omega

theorem op_scan1 (st : Stops) {m : ℕ} (hm : m ≤ st.scan.val) :
    operation st (205 + 2 * m) = .readAt [1] := by
  have hsc := st.scan.isLt
  unfold operation
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega)]

theorem op_scan2 (st : Stops) {m : ℕ} (hm : m ≤ st.scan.val) :
    operation st (206 + 2 * m) = .readAt [2] := by
  have hsc := st.scan.isLt
  unfold operation
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega)]

theorem op_final (st : Stops) {n : ℕ} (h1 : 224 ≤ n) :
    operation st n = tripleAt ((n - 224) % 3) (49 + (n - 224) / 3) := by
  unfold operation
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem op_final_absorb (st : Stops) (m : ℕ) :
    operation st (224 + 3 * m) = .absorb (49 + m) := by
  rw [op_final st (by omega)]; unfold tripleAt; rw [ite_eq_left (by omega)]; congr 1; omega

theorem op_final_read1 (st : Stops) (m : ℕ) :
    operation st (225 + 3 * m) = .readAt [1] := by
  rw [op_final st (by omega)]; unfold tripleAt; rw [ite_eq_right (by omega), ite_eq_left (by omega)]

theorem op_final_read2 (st : Stops) (m : ℕ) :
    operation st (226 + 3 * m) = .readAt [2] := by
  rw [op_final st (by omega)]; unfold tripleAt; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem op_lo_absorb (st : Stops) {m : ℕ} (hm : m < 27) :
    operation st (1 + 3 * m) = .absorb m := by
  unfold operation; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; unfold tripleAt; rw [ite_eq_left (by omega)]; congr 1; omega

theorem op_lo_read1 (st : Stops) {m : ℕ} (hm : m < 27) :
    operation st (2 + 3 * m) = .readAt [1] := by
  unfold operation; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; unfold tripleAt; rw [ite_eq_right (by omega), ite_eq_left (by omega)]

theorem op_lo_read2 (st : Stops) {m : ℕ} (hm : m < 27) :
    operation st (3 + 3 * m) = .readAt [2] := by
  unfold operation; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; unfold tripleAt; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem mem_rows_lt27 {m : ℕ} (hm : m < 27) : m ∈ Sequential.rows := by
  unfold Sequential.rows; simp; left; omega

theorem mem_rows_final {m : ℕ} (hm : m < 7) : 49 + m ∈ Sequential.rows := by
  unfold Sequential.rows; simp; right; omega

private theorem op_eq_start_imp' (st : Stops) {n : ℕ} (h : operation st n = .start) : n = 0 := by
  by_contra h0; unfold operation at h; rw [ite_eq_right h0] at h
  by_cases h1 : n < 82; · rw [ite_eq_left h1] at h; unfold tripleAt at h; split_ifs at h
  rw [ite_eq_right h1] at h
  by_cases h2 : n = 82; · rw [ite_eq_left h2] at h; cases h
  rw [ite_eq_right h2] at h
  by_cases h3 : n < 131; · rw [dite_eq_left h3] at h; dsimp only at h; split_ifs at h
  rw [dite_eq_right h3] at h
  by_cases h4 : n = 131; · rw [ite_eq_left h4] at h; cases h
  rw [ite_eq_right h4] at h
  by_cases h5 : n = 132; · rw [ite_eq_left h5] at h; cases h
  rw [ite_eq_right h5] at h
  by_cases h6 : n = 133; · rw [ite_eq_left h6] at h; cases h
  rw [ite_eq_right h6] at h
  by_cases h7 : n < 192; · rw [ite_eq_left h7] at h; cases h
  rw [ite_eq_right h7] at h
  by_cases h8 : n = 192; · rw [ite_eq_left h8] at h; cases h
  rw [ite_eq_right h8] at h
  by_cases h9 : n < 196; · rw [ite_eq_left h9] at h; unfold tripleAt at h; split_ifs at h
  rw [ite_eq_right h9] at h
  by_cases h10 : n < 200; · rw [ite_eq_left h10] at h; unfold foldAt at h; split_ifs at h
  rw [ite_eq_right h10] at h
  by_cases h11 : n < 204; · rw [ite_eq_left h11] at h; unfold foldAt at h; split_ifs at h
  rw [ite_eq_right h11] at h
  by_cases h12 : n = 204; · rw [ite_eq_left h12] at h; cases h
  rw [ite_eq_right h12] at h
  by_cases h13 : n < 221; · rw [ite_eq_left h13] at h; split_ifs at h
  rw [ite_eq_right h13] at h
  by_cases h14 : n < 224; · rw [ite_eq_left h14] at h; unfold tripleAt at h; split_ifs at h
  rw [ite_eq_right h14] at h; unfold tripleAt at h; split_ifs at h

theorem op_absorb_slot_val (st : Stops) {n r : ℕ} (hn : n < 245) (h : operation st n = .absorb r) :
    n = if r < 27 then 1 + 3 * r
        else if r = 27 then 82
        else if r = 30 then 133
        else if r = 31 then 193
        else if r = 32 then 196
        else if r = 33 then 200
        else if r = 34 then 204
        else if r = 35 then 221
        else 224 + 3 * (r - 49) := by
  unfold operation at h
  by_cases c0 : n = 0; · rw [ite_eq_left c0] at h; cases h
  rw [ite_eq_right c0] at h
  by_cases c1 : n < 82
  · rw [ite_eq_left c1] at h; unfold tripleAt at h
    by_cases hm : (n - 1) % 3 = 0
    · rw [ite_eq_left hm] at h; cases h; rw [ite_eq_left (by omega)]; omega
    · rw [ite_eq_right hm] at h; split_ifs at h
  rw [ite_eq_right c1] at h
  by_cases c2 : n = 82; · rw [ite_eq_left c2] at h; cases h; simp [c2]
  rw [ite_eq_right c2] at h
  by_cases c3 : n < 131; · rw [dite_eq_left c3] at h; dsimp only at h; split_ifs at h
  rw [dite_eq_right c3] at h
  by_cases c4 : n = 131; · rw [ite_eq_left c4] at h; cases h
  rw [ite_eq_right c4] at h
  by_cases c5 : n = 132; · rw [ite_eq_left c5] at h; cases h
  rw [ite_eq_right c5] at h
  by_cases c6 : n = 133; · rw [ite_eq_left c6] at h; cases h; simp [c6]
  rw [ite_eq_right c6] at h
  by_cases c7 : n < 192; · rw [ite_eq_left c7] at h; cases h
  rw [ite_eq_right c7] at h
  by_cases c8 : n = 192; · rw [ite_eq_left c8] at h; cases h
  rw [ite_eq_right c8] at h
  by_cases c9 : n < 196
  · rw [ite_eq_left c9] at h; unfold tripleAt at h
    by_cases hm : n - 193 = 0
    · rw [ite_eq_left hm] at h; cases h; simp; omega
    · rw [ite_eq_right hm] at h; split_ifs at h
  rw [ite_eq_right c9] at h
  by_cases c10 : n < 200
  · rw [ite_eq_left c10] at h; unfold foldAt at h
    by_cases hm : n - 196 = 0
    · rw [ite_eq_left hm] at h; cases h; simp; omega
    · rw [ite_eq_right hm] at h; split_ifs at h
  rw [ite_eq_right c10] at h
  by_cases c11 : n < 204
  · rw [ite_eq_left c11] at h; unfold foldAt at h
    by_cases hm : n - 200 = 0
    · rw [ite_eq_left hm] at h; cases h; simp; omega
    · rw [ite_eq_right hm] at h; split_ifs at h
  rw [ite_eq_right c11] at h
  by_cases c12 : n = 204; · rw [ite_eq_left c12] at h; cases h; simp [c12]
  rw [ite_eq_right c12] at h
  by_cases c13 : n < 221; · rw [ite_eq_left c13] at h; split_ifs at h
  rw [ite_eq_right c13] at h
  by_cases c14 : n < 224
  · rw [ite_eq_left c14] at h; unfold tripleAt at h
    by_cases hm : n - 221 = 0
    · rw [ite_eq_left hm] at h; cases h; simp; omega
    · rw [ite_eq_right hm] at h; split_ifs at h
  rw [ite_eq_right c14] at h; unfold tripleAt at h
  by_cases hm : (n - 224) % 3 = 0
  · rw [ite_eq_left hm] at h; cases h
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    omega
  · rw [ite_eq_right hm] at h; split_ifs at h

theorem parent_lo (st : Stops) {n : ℕ} (h : n < 82) :
    parentAt st n = n - 1 - (if (n - 1) % 3 = 2 then 1 else 0) := by
  unfold parentAt beginAt; rw [ite_eq_left (by omega), ite_eq_left h]

theorem parent_ood (st : Stops) {n : ℕ} (h1 : 83 ≤ n) (h2 : n ≤ 131) :
    parentAt st n = 82 := by
  unfold parentAt beginAt
  rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]

theorem parent_affine (st : Stops) {n : ℕ} (h1 : 134 ≤ n) (h2 : n ≤ 192) :
    parentAt st n = 133 := by
  unfold parentAt beginAt
  rw [ite_eq_left h2, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]

theorem parent_scan (st : Stops) {n : ℕ} (h1 : 205 ≤ n) (h2 : n < 221) :
    parentAt st n = 204 + 2 * ((n - 205) / 2) := by
  unfold parentAt endAt
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]

theorem parent_final (st : Stops) {n : ℕ} (h : 224 ≤ n) :
    parentAt st n = n - 1 - (if (n - 224) % 3 = 2 then 1 else 0) := by
  unfold parentAt endAt
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem parent_final_0 (st : Stops) (m : ℕ) : parentAt st (224 + 3 * m) = 223 + 3 * m := by
  rw [parent_final st (by omega)]; split_ifs <;> omega

theorem parent_final_1 (st : Stops) (m : ℕ) : parentAt st (225 + 3 * m) = 224 + 3 * m := by
  rw [parent_final st (by omega)]; split_ifs <;> omega

theorem parent_final_2 (st : Stops) (m : ℕ) : parentAt st (226 + 3 * m) = 224 + 3 * m := by
  rw [parent_final st (by omega)]; split_ifs <;> omega

theorem parent_lo_0 (st : Stops) {m : ℕ} (hm : m < 27) : parentAt st (1 + 3 * m) = 3 * m := by
  rw [parent_lo st (by omega)]; split_ifs <;> omega

theorem parent_lo_1 (st : Stops) {m : ℕ} (hm : m < 27) : parentAt st (2 + 3 * m) = 1 + 3 * m := by
  rw [parent_lo st (by omega)]; split_ifs <;> omega

theorem parent_lo_2 (st : Stops) {m : ℕ} (hm : m < 27) : parentAt st (3 + 3 * m) = 1 + 3 * m := by
  rw [parent_lo st (by omega)]; split_ifs <;> omega

theorem location_lt_N (tr : Fin 3) (u : Line₁) : Online.location tr u < V2.Sound.N := by
  unfold Online.location
  fin_cases tr
  · exact (Exchange.line u).isLt
  · exact (Exchange.line u).isLt
  · change u.1.val < V2.Sound.N
    have := u.1.isLt; change u.1.val < 524288 at this; have : V2.Sound.N = 2097152 := rfl; omega

/-- Every element of `producerSlotList st.scan` is a producer slot (hence active). -/
theorem producerSlotList_isProducer (st : Stops) :
    ∀ j ∈ producerSlotList st.scan, slotIsProducer st j = true := by
  intro j hj
  unfold producerSlotList at hj
  simp only [List.mem_append] at hj
  rcases hj with (hpre | hsc) | hsuf
  · have hall : producerPrefix.all (fun x =>
        slotIsProducer dummyStops x && (!(83 ≤ x.val && x.val < 131)) && (!(205 ≤ x.val && x.val < 221))) = true := by
      decide
    have hx := List.all_eq_true.mp hall j hpre
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at hx
    by_cases h131 : j.val = 131
    · unfold slotIsProducer operation
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          dite_eq_right (by omega), ite_eq_left h131]; rfl
    · unfold slotIsProducer
      rw [op_indep_of_not_dyn st (by rintro ⟨a, b⟩; rcases hx.1.2 with h | h <;> omega)
          (by rintro ⟨a, b⟩; rcases hx.2 with h | h <;> omega) h131]
      exact hx.1.1
  · simp only [producerScan, List.mem_map, List.mem_finRange, true_and] at hsc
    obtain ⟨k, rfl⟩ := hsc
    unfold slotIsProducer
    dsimp only
    rw [op_scan2 st (by have := k.isLt; omega)]
    rfl
  · have hall : producerSuffix.all (fun x =>
        slotIsProducer dummyStops x && (221 ≤ x.val)) = true := by
      decide
    have hx := List.all_eq_true.mp hall j hsuf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    unfold slotIsProducer
    rw [op_indep_of_not_dyn st (by omega) (by omega) (by omega)]
    exact hx.1

/-- Clock value assigned to each producer slot in `0..244`. -/
def slotClock (n : ℕ) : ℕ :=
  if n = 0 then 1
  else if n < 13 then 1
  else if n < 16 then 11
  else if n < 46 then 21
  else if n < 49 then 31
  else if n < 52 then 41
  else if n < 82 then 51 + (n - 52) / 3
  else if n < 133 then 61
  else if n < 193 then 71
  else if n < 196 then 81
  else if n < 200 then 91
  else if n < 204 then 101
  else if n < 221 then 111
  else if n < 224 then 121
  else if n < 227 then 131
  else 141 + (n - 227) / 3

/-- Exact producer chain (newest-first, as required by `Run.Steps` and `Run.Recorded`). -/
def honestChain (L : Online.Log) (i : Fin 8) : List (Fin (honestKeys L i).length) :=
  ((producerSlotList (Online.stops e₀ (replies L i)).scan).attach.map fun ⟨j, hj⟩ =>
    slotPos L i j (producerSlots_sub_active _ j (producerSlotList_isProducer _ j hj))).reverse

theorem honestChain_length (L : Online.Log) (i : Fin 8) :
    (honestChain L i).length ≤ 246 := by
  unfold honestChain
  rw [List.length_reverse, List.length_map, List.length_attach, producerSlotList_length]
  have := (Online.stops e₀ (replies L i)).scan.isLt
  omega

/-- Exact `parse` result on every producer slot `j` in `producerSlotList st.scan`. -/
theorem parse_producer_slot
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : live12 e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : verdict12 e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (j : Fin 245) (hp : slotIsProducer (Online.stops e₀ (replies (honestL pay valid H s) i)) j = true) :
    let L := honestL pay valid H s
    let rawP := replies L i
    let st := Online.stops e₀ rawP
    let k := Wire.keyAt L (.inr (i, j))
    match operation st j.val with
    | .start => Exchange.parse k = .ask .copy 0 k 0 (root L i 0)
    | .reseedAt => Exchange.parse k = .ask .copy 5 k (rawP (Fin.ofNat 245 (parentAt st j.val))) 0
    | .absorb r => Exchange.parse k =
        .ask (stageOf r).1 (stageOf r).2 k
          (rawP (Fin.ofNat 245 (parentAt st j.val)))
          (if r = 4 then root L i 1 else if r = 33 then root L i 2 else 0)
    | .readAt _ => Exchange.parse k =
        .ask .copy 6 k (rawP (Fin.ofNat 245 (parentAt st j.val))) 0
    | .skip => False := by
  intro L rawP st k
  have ha := producerSlots_sub_active st j hp
  have hsh := transcript_key_shape pay valid H s i hlive hverd j ha
  dsimp only at hsh
  have hnot_branch : ∀ {x : Bytes}, x.take 2 ≠ [82, 2] → x ≠ branch (digest x 2) (digest x 34) := by
    intro x hne heq
    apply hne; rw [heq]; unfold branch; rfl
  have hnot_leaf : ∀ {x : Bytes}, x.length ∉ [546, 194] → ¬ Exchange.leaf x := by
    intro x hne hl; unfold Exchange.leaf at hl; rcases hl with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h] at hne
  have hfin_par : ∀ hjne : j.val ≠ 0,
      (⟨parentAt st j.val, (Forest.Derivation.Extended.Schedule.backwards st j.val hjne).trans j.isLt⟩ : Fin 245) =
        Fin.ofNat 245 (parentAt st j.val) := fun hjne =>
    Fin.ext (Nat.mod_eq_of_lt ((Forest.Derivation.Extended.Schedule.backwards st j.val hjne).trans j.isLt)).symm
  unfold slotIsProducer at hp
  cases hop : operation st j.val with
  | start =>
    rw [hop] at hsh
    obtain ⟨hk, hlen⟩ := hsh
    change k = _ at hk; change k.length = 2143 at hlen
    have hnb : k ≠ branch (digest k 2) (digest k 34) := by
      apply hnot_branch
      rw [hk, List.append_assoc, List.take_append_of_le_length (by rw [Pin3Wire.header_length]; decide)]
      decide
    have hnl : ¬ Exchange.leaf k := hnot_leaf (by rw [hlen]; decide)
    have hhdr : k.length = header.length + 2037 + 32 ∧ k.take header.length = header := by
      refine ⟨by rw [hlen, Pin3Wire.header_length], ?_⟩
      rw [hk, List.append_assoc, List.take_left]
    unfold Exchange.parse
    rw [ite_eq_right hnb, ite_eq_right hnl, ite_eq_left hhdr]
    have hd : digest k (header.length + 2037) = root L i 0 := by
      rw [hk]
      have hl : (header ++ publicBytes pay.data pay.envelope).length = header.length + 2037 := by
        rw [List.length_append, (Exchange.Strict.Run.sizes pay.data pay.envelope).2]
      rw [← hl]
      simpa only [List.append_nil] using Forest.recover (header ++ publicBytes pay.data pay.envelope) [] (root L i 0)
    rw [hd]
  | reseedAt =>
    rw [hop] at hsh
    obtain ⟨hjne, hk, hlen, htk2⟩ := hsh
    rw [hfin_par hjne] at hk
    change k = _ at hk; change k.length = 66 at hlen; change k.take 2 = reseed.take 2 at htk2
    have hnb : k ≠ branch (digest k 2) (digest k 34) := hnot_branch (by rw [htk2]; decide)
    have hnl : ¬ Exchange.leaf k := hnot_leaf (by rw [hlen]; decide)
    have hns : ¬ (k.length = header.length + 2037 + 32 ∧ k.take header.length = header) := by
      intro h; rw [hlen, Pin3Wire.header_length] at h; omega
    have hres : k.length = 66 ∧ k.take 34 = reseed := by
      refine ⟨hlen, ?_⟩
      rw [hk, show (34 : ℕ) = reseed.length from by decide, List.take_left]
    unfold Exchange.parse
    rw [ite_eq_right hnb, ite_eq_right hnl, ite_eq_right hns, ite_eq_left hres]
    have hd : digest k 34 = rawP (Fin.ofNat 245 (parentAt st j.val)) := by
      rw [hk, show (34 : ℕ) = reseed.length from by decide]
      simpa only [List.append_nil] using Forest.recover reseed [] _
    rw [hd]
  | absorb r =>
    rw [hop] at hsh
    obtain ⟨hjne, tag, n, hsh_r, hk, hfr⟩ := hsh
    rw [hfin_par hjne] at hk
    change k = _ at hk; change framed k r at hfr
    have hr56 : r < 56 := by
      by_contra hge
      unfold Exchange.shape at hsh_r
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at hsh_r
      split at hsh_r <;> first | omega | cases hsh_r
    have hrow_eq : Exchange.row k = r := by
      obtain ⟨tag', n', _, _, htake⟩ := hfr
      have hb33 : k[33]? = some (160 + r).toUInt8 := by
        have h1 : (k.drop 32)[1]? = (([0, (160 + r).toUInt8] ++ tag' ++ le32 n'))[1]? := by
          have ht := congrArg (fun l => l[1]?) htake
          rw [List.getElem?_take_of_lt (by omega)] at ht; exact ht
        rw [List.getElem?_drop] at h1; simpa using h1
      unfold Exchange.row; rw [hb33]; simp only [Option.getD_some, V2.Refine.nat8]; omega
    have hlen_not : k.length ∉ [2143, 546, 194, 66] := fun hm => not_framed_of_len_mem hm r hfr
    have hnb : k ≠ branch (digest k 2) (digest k 34) := fun heq => by
      have hl66 : k.length = 66 := by rw [heq]; unfold branch; simp [octets]
      exact hlen_not (by simp [hl66])
    have hnl : ¬ Exchange.leaf k := hnot_leaf (fun hm => hlen_not (by simp at hm ⊢; rcases hm with h | h <;> simp [h]))
    have hns : ¬ (k.length = header.length + 2037 + 32 ∧ k.take header.length = header) := fun h =>
      hlen_not (by rw [h.1, Pin3Wire.header_length]; decide)
    have hnr : ¬ (k.length = 66 ∧ k.take 34 = reseed) := fun h => hlen_not (by simp [h.1])
    unfold Exchange.parse
    rw [ite_eq_right hnb, ite_eq_right hnl, ite_eq_right hns, ite_eq_right hnr, hrow_eq, ite_eq_left hfr]
    have hd0 : digest k 0 = rawP (Fin.ofNat 245 (parentAt st j.val)) := by
      rw [hk]; simp only [List.append_assoc]; exact Forest.recover [] _ _
    have hroot_eq : (if r = 4 then digest k 39 else if r = 33 then digest k 38 else 0) =
        (if r = 4 then root L i 1 else if r = 33 then root L i 2 else 0) := by
      by_cases hr4 : r = 4
      · subst hr4; rw [ite_eq_left rfl, ite_eq_left rfl]
        have hsh4 : tag = [(1 : UInt8)] ∧ n = 32 := by unfold Exchange.shape at hsh_r; simp at hsh_r; exact ⟨hsh_r.1.symm, hsh_r.2⟩
        have hb4 : Online.body (honestReq pay valid) (honestW pay valid H s) L i 4 32 = octets (root L i 1) := by
          unfold Online.body; simp
        rw [hk, hsh4.1, hsh4.2, hb4]
        let pre4 : Bytes := octets (rawP (Fin.ofNat 245 (parentAt st j.val))) ++ [(0 : UInt8), (160 + 4).toUInt8] ++ [(1 : UInt8)] ++ le32 32
        have hpre39 : pre4.length = 39 := by simp [pre4, octets, le32]
        rw [← hpre39]
        simpa only [List.append_nil] using Forest.recover pre4 [] (root L i 1)
      · rw [ite_eq_right hr4, ite_eq_right hr4]
        by_cases hr33 : r = 33
        · subst hr33; rw [ite_eq_left rfl, ite_eq_left rfl]
          have hsh33 : tag = [] ∧ n = 272 := by unfold Exchange.shape at hsh_r; simp at hsh_r; exact hsh_r
          have hb33 : Online.body (honestReq pay valid) (honestW pay valid H s) L i 33 272 =
              octets (root L i 2) ++ Online.words (honestReq pay valid) (honestW pay valid H s) L i 33 60 := by
            unfold Online.body; simp
          rw [hk, hsh33.1, hsh33.2, hb33]
          let pre33 : Bytes := octets (rawP (Fin.ofNat 245 (parentAt st j.val))) ++ [(0 : UInt8), (160 + 33).toUInt8] ++ ([] : Bytes) ++ le32 272
          have hpre38 : pre33.length = 38 := by simp [pre33, octets, le32]
          rw [← hpre38, ← List.append_assoc]
          exact Forest.recover pre33
            (Online.words (honestReq pay valid) (honestW pay valid H s) L i 33 60) (root L i 2)
        · rw [ite_eq_right hr33, ite_eq_right hr33]
    rw [hd0, hroot_eq]
  | readAt tail =>
    rw [hop] at hsh hp
    obtain ⟨hjne, hk, hl1, hl4⟩ := hsh
    rw [hfin_par hjne] at hk
    change k = _ at hk
    have hlen : 33 ≤ k.length ∧ k.length ≤ 36 := by
      rw [hk, List.length_append]; simp [octets]; omega
    have hnb : k ≠ branch (digest k 2) (digest k 34) := fun heq => by
      have : k.length = 66 := by rw [heq]; unfold branch; simp [octets]
      omega
    have hnl : ¬ Exchange.leaf k := hnot_leaf (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; omega)
    have hns : ¬ (k.length = header.length + 2037 + 32 ∧ k.take header.length = header) := by
      intro h; rw [Pin3Wire.header_length] at h; omega
    have hnr : ¬ (k.length = 66 ∧ k.take 34 = reseed) := by intro h; omega
    have hnf : ¬ framed k (Exchange.row k) := fun ⟨tag, n, _, hlk, _⟩ => by omega
    have hb32 : k[32]? = some 2 := by
      rw [hk, List.getElem?_append_right (by simp [octets])]
      have ho : (octets (rawP (Fin.ofNat 245 (parentAt st j.val)))).length = 32 := by simp [octets]
      rw [ho, Nat.sub_self, ← List.head?_eq_getElem?]
      simpa using hp
    unfold Exchange.parse
    rw [ite_eq_right hnb, ite_eq_right hnl, ite_eq_right hns, ite_eq_right hnr, ite_eq_right hnf,
        ite_eq_left ⟨hlen.1, hlen.2, Or.inr hb32⟩]
    have hd0 : digest k 0 = rawP (Fin.ofNat 245 (parentAt st j.val)) := by rw [hk]; exact Forest.recover [] _ _
    rw [hd0]
  | skip => rw [hop] at hp; cases hp

private def stepCheck (p j : ℕ) : Bool :=
  (j != 0) && (j != 221) &&
  (!(83 ≤ j && j < 131)) && (!(205 ≤ j && j < 221)) &&
  (parentAt dummyStops j == p) &&
  (slotClock p ≤ slotClock j) &&
  (match operation dummyStops j with
   | .absorb r =>
     let stg := stageOf r
     if stg.2 < arity stg.1 then
       (slotClock p < tick stg.1 stg.2) && (tick stg.1 stg.2 ≤ slotClock j)
     else true
   | _ => true)

private theorem stepCheck_sound (st : Stops) (p j : Fin 245) (h : stepCheck p.val j.val = true) :
    j.val ≠ 0 ∧ parentAt st j.val = p.val ∧ slotClock p.val ≤ slotClock j.val ∧
    (∀ t m, m < arity t →
      (match operation st j.val with
       | .absorb r => t = (stageOf r).1 ∧ m = (stageOf r).2
       | _ => False) →
      slotClock p.val < tick t m ∧ tick t m ≤ slotClock j.val) := by
  unfold stepCheck at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, bne_iff_ne,
    beq_iff_eq, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨hj0, hj221⟩, hnot83⟩, hnot205⟩, hpar⟩, hclk⟩, hop_ok⟩ := h
  refine ⟨hj0, (parent_indep_of_ne_221 st hj221).trans hpar, hclk, ?_⟩
  intro t m hm hmatch
  by_cases h131 : j.val = 131
  · have : operation st j.val = .readAt (2 :: List.ofFn fun i => (st.outside i).val.toUInt8) := by
      unfold operation; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        dite_eq_right (by omega), ite_eq_left h131]
    rw [this] at hmatch; exact hmatch.elim
  · rw [op_indep_of_not_dyn st (by rintro ⟨a, b⟩; rcases hnot83 with h | h <;> omega)
        (by rintro ⟨a, b⟩; rcases hnot205 with h | h <;> omega) h131] at hmatch
    cases h0 : operation dummyStops j.val <;> rw [h0] at hmatch hop_ok
    · exact hmatch.elim
    · exact hmatch.elim
    · obtain ⟨rfl, rfl⟩ := hmatch
      dsimp only at hop_ok
      rw [ite_eq_left hm] at hop_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hop_ok
      exact hop_ok
    · exact hmatch.elim
    · exact hmatch.elim

private theorem slotClock_scan {n : ℕ} (h1 : 204 ≤ n) (h2 : n < 221) : slotClock n = 111 := by
  unfold slotClock
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left h2]

private theorem producerPrefix_len : producerPrefix.length = 67 := by decide
private theorem producerSuffix_len : producerSuffix.length = 16 := by decide

private theorem producerPrefix_steps_ok :
    (List.finRange 66).all (fun k =>
      stepCheck (producerPrefix[k.val]'(by have := producerPrefix_len; omega)).val
        (producerPrefix[k.val + 1]'(by have := producerPrefix_len; omega)).val) = true := by
  decide

private theorem producerSuffix_steps_ok :
    (List.finRange 15).all (fun k =>
      stepCheck (producerSuffix[k.val]'(by have := producerSuffix_len; omega)).val
        (producerSuffix[k.val + 1]'(by have := producerSuffix_len; omega)).val) = true := by
  decide

/-- Each adjacent pair `(p, j)` in `producerSlotList st.scan` satisfies `parentAt st j.val = p.val`
and `slotClock p.val ≤ slotClock j.val` and exact `tick` stamping. -/
theorem producerSlotList_chain_props (st : Stops) :
    let xs := producerSlotList st.scan
    (xs.head?.map Fin.val = some 0) ∧
    (∀ idx (h : idx + 1 < xs.length),
      let p := xs[idx]'(by omega)
      let j := xs[idx + 1]'h
      j.val ≠ 0 ∧ parentAt st j.val = p.val ∧ slotClock p.val ≤ slotClock j.val ∧
      (∀ t k, k < arity t →
        (match operation st j.val with
         | .absorb r => t = (stageOf r).1 ∧ k = (stageOf r).2
         | _ => False) →
        slotClock p.val < Run.tick t k ∧ Run.tick t k ≤ slotClock j.val)) := by
  refine ⟨?_, ?_⟩
  · unfold producerSlotList; simp [producerPrefix]
  · intro idx hlt
    have hpre_len : producerPrefix.length = 67 := producerPrefix_len
    have hsc_len : (producerScan st.scan).length = st.scan.val + 1 := by simp [producerScan]
    have hsuf_len : producerSuffix.length = 16 := producerSuffix_len
    have htot_len : (producerSlotList st.scan).length = 84 + st.scan.val := producerSlotList_length st.scan
    have hget_pre : ∀ n (hn : n < 67) (hlt' : n < (producerSlotList st.scan).length),
        (producerSlotList st.scan)[n]'hlt' = producerPrefix[n]'(by rw [hpre_len]; exact hn) := fun n hn hlt' => by
      unfold producerSlotList at hlt' ⊢
      rw [List.getElem_append_left (by rw [List.length_append, hpre_len, hsc_len]; omega),
          List.getElem_append_left (by rw [hpre_len]; exact hn)]
    have hget_scan : ∀ n (h1 : 67 ≤ n) (h2 : n < 68 + st.scan.val) (hlt' : n < (producerSlotList st.scan).length),
        (producerSlotList st.scan)[n]'hlt' = ⟨206 + 2 * (n - 67), by have := st.scan.isLt; omega⟩ := fun n h1 h2 hlt' => by
      unfold producerSlotList at hlt' ⊢
      rw [List.getElem_append_left (by rw [List.length_append, hpre_len, hsc_len]; omega),
          List.getElem_append_right (by rw [hpre_len]; omega)]
      simp [producerScan, hpre_len]
    have hget_suf : ∀ n (h1 : 68 + st.scan.val ≤ n) (hlt' : n < (producerSlotList st.scan).length),
        (producerSlotList st.scan)[n]'hlt' = producerSuffix[n - (68 + st.scan.val)]'(by rw [hsuf_len]; omega) := fun n h1 hlt' => by
      unfold producerSlotList at hlt' ⊢
      rw [List.getElem_append_right (by rw [List.length_append, hpre_len, hsc_len]; omega)]
      congr 1; rw [List.length_append, hpre_len, hsc_len]; omega
    -- Case 1: both `idx` and `idx + 1` in `producerPrefix` (`idx < 66`)
    by_cases h1 : idx + 1 < 67
    · dsimp only
      rw [hget_pre idx (by omega), hget_pre (idx + 1) h1]
      exact stepCheck_sound st _ _ (List.all_eq_true.mp producerPrefix_steps_ok ⟨idx, by omega⟩ (List.mem_finRange _))
    -- Case 2: boundary `idx = 66` (`204 -> 206`)
    · by_cases h2 : idx = 66
      · subst h2
        dsimp only
        rw [hget_pre 66 (by decide), hget_scan 67 (by decide) (by omega)]
        have hp204 : producerPrefix[66]'(by rw [producerPrefix_len]; decide) = ⟨204, by decide⟩ := by decide
        rw [hp204]
        dsimp only
        have hop206 : operation st 206 = .readAt [2] := op_scan2 st (Nat.zero_le _)
        refine ⟨by decide, by rw [parent_scan st (by decide) (by decide)], by decide, ?_⟩
        intro t m _ hmatch; rw [hop206] at hmatch; exact hmatch.elim
      -- Case 3: inside `producerScan` (`67 ≤ idx`, `idx + 1 < 68 + st.scan.val`)
      · by_cases h3 : idx + 1 < 68 + st.scan.val
        · dsimp only
          rw [hget_scan idx (by omega) (by omega), hget_scan (idx + 1) (by omega) h3]
          dsimp only
          have hsc8 := st.scan.isLt
          have hop_j : operation st (206 + 2 * (idx + 1 - 67)) = .readAt [2] := op_scan2 st (by omega)
          refine ⟨by omega, ?_, ?_, ?_⟩
          · rw [parent_scan st (by omega) (by omega)]; omega
          · rw [slotClock_scan (by omega) (by omega), slotClock_scan (by omega) (by omega)]
          · intro t m _ hmatch; rw [hop_j] at hmatch; exact hmatch.elim
        -- Case 4: boundary `idx = 67 + st.scan.val` (`206 + 2 * st.scan.val -> 221`)
        · by_cases h4 : idx = 67 + st.scan.val
          · subst h4
            dsimp only
            rw [hget_scan (67 + st.scan.val) (by omega) (by omega), hget_suf (67 + st.scan.val + 1) (by omega)]
            have h0 : 67 + st.scan.val + 1 - (68 + st.scan.val) = 0 := by omega
            have hs0 : producerSuffix[67 + st.scan.val + 1 - (68 + st.scan.val)]'(by rw [hsuf_len]; omega) = ⟨221, by decide⟩ := by
              simp [h0, producerSuffix]
            rw [hs0]; dsimp only
            have hsc8 := st.scan.isLt
            have hop221 : operation st 221 = .absorb 35 := by unfold operation; simp [tripleAt]
            refine ⟨by decide, ?_, ?_, ?_⟩
            · unfold parentAt endAt; simp
            · rw [slotClock_scan (by omega) (by omega)]; decide
            · intro t m _ hmatch
              rw [hop221] at hmatch; obtain ⟨rfl, rfl⟩ := hmatch
              rw [slotClock_scan (by omega) (by omega)]; decide
          -- Case 5: inside `producerSuffix` (`68 + st.scan.val ≤ idx`)
          · dsimp only
            rw [hget_suf idx (by omega), hget_suf (idx + 1) (by omega)]
            have hsidx_lt : idx - (68 + st.scan.val) < 15 := by omega
            have hidx1 : idx + 1 - (68 + st.scan.val) = idx - (68 + st.scan.val) + 1 := by omega
            have hstep := List.all_eq_true.mp producerSuffix_steps_ok ⟨idx - (68 + st.scan.val), hsidx_lt⟩ (List.mem_finRange _)
            simpa only [hidx1] using stepCheck_sound st _ _ hstep

/-- The canonical producer slot for each `(stage, k)` with `k < arity stage`. -/
def stageSlot : Test → ℕ → Fin 245
  | .copy, _ => ⟨0, by decide⟩
  | .theta, _ => ⟨13, by decide⟩
  | .equality, _ => ⟨16, by decide⟩
  | .mu, _ => ⟨46, by decide⟩
  | .eta, _ => ⟨49, by decide⟩
  | .masked, k => ⟨52 + 3 * (k % 10), by omega⟩
  | .ood, _ => ⟨82, by decide⟩
  | .affineBatch, _ => ⟨133, by decide⟩
  | .kappa, _ => ⟨193, by decide⟩
  | .fold₀, _ => ⟨196, by decide⟩
  | .fold₁, _ => ⟨200, by decide⟩
  | .queries, _ => ⟨204, by decide⟩
  | .residual, _ => ⟨221, by decide⟩
  | .finalBatch, _ => ⟨224, by decide⟩
  | .finalRounds, k => ⟨227 + 3 * (k % 6), by omega⟩

theorem stageSlot_mem_producerSlotList (st : Stops) (t : Test) (k : ℕ) (hk : k < arity t) :
    stageSlot t k ∈ producerSlotList st.scan := by
  unfold producerSlotList
  cases t <;> simp only [arity] at hk
  · simp only [stageSlot]; exact List.mem_append_left _ (List.mem_append_left _ (by decide))
  · simp only [stageSlot]; exact List.mem_append_left _ (List.mem_append_left _ (by decide))
  · simp only [stageSlot]; exact List.mem_append_left _ (List.mem_append_left _ (by decide))
  · simp only [stageSlot]; exact List.mem_append_left _ (List.mem_append_left _ (by decide))
  · simp only [stageSlot]; exact List.mem_append_left _ (List.mem_append_left _ (by decide))
  · exact List.mem_append_left _ (List.mem_append_left _ (by interval_cases k <;> decide))
  · simp only [stageSlot]; exact List.mem_append_left _ (List.mem_append_left _ (by decide))
  · simp only [stageSlot]; exact List.mem_append_left _ (List.mem_append_left _ (by decide))
  · simp only [stageSlot]; exact List.mem_append_left _ (List.mem_append_left _ (by decide))
  · simp only [stageSlot]; exact List.mem_append_left _ (List.mem_append_left _ (by decide))
  · simp only [stageSlot]; exact List.mem_append_left _ (List.mem_append_left _ (by decide))
  · simp only [stageSlot]; exact List.mem_append_left _ (List.mem_append_left _ (by decide))
  · simp only [stageSlot]; exact List.mem_append_right _ (by decide)
  · simp only [stageSlot]; exact List.mem_append_right _ (by decide)
  · exact List.mem_append_right _ (by interval_cases k <;> decide)

private theorem op_stageSlot (st : Stops) (stg : Test) (k : ℕ) (hk : k < arity stg) :
    (stg = .copy ∧ k = 0 ∧ operation st (stageSlot stg k).val = .start) ∨
    ∃ r, operation st (stageSlot stg k).val = .absorb r ∧ stageOf r = (stg, k) := by
  cases stg <;> simp only [arity] at hk
  · have hk0 : k = 0 := by omega
    subst hk0; left; exact ⟨rfl, rfl, rfl⟩
  · have hk0 : k = 0 := by omega
    subst hk0; right; exact ⟨4, by unfold stageSlot operation; simp [tripleAt], rfl⟩
  · have hk0 : k = 0 := by omega
    subst hk0; right; exact ⟨5, by unfold stageSlot operation; simp [tripleAt], rfl⟩
  · have hk0 : k = 0 := by omega
    subst hk0; right; exact ⟨15, by unfold stageSlot operation; simp [tripleAt], rfl⟩
  · have hk0 : k = 0 := by omega
    subst hk0; right; exact ⟨16, by unfold stageSlot operation; simp [tripleAt], rfl⟩
  · right; refine ⟨17 + k, ?_, ?_⟩
    · dsimp only [stageSlot]; rw [op_triple_lo st (by omega) (by omega)]; unfold tripleAt; rw [ite_eq_left (by omega)]; congr 1; omega
    · unfold stageOf; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
  · have hk0 : k = 0 := by omega
    subst hk0; right; exact ⟨27, by unfold stageSlot operation; simp, rfl⟩
  · have hk0 : k = 0 := by omega
    subst hk0; right; exact ⟨30, by unfold stageSlot operation; simp, rfl⟩
  · have hk0 : k = 0 := by omega
    subst hk0; right; exact ⟨31, by unfold stageSlot operation; simp [tripleAt], rfl⟩
  · have hk0 : k = 0 := by omega
    subst hk0; right; exact ⟨32, by unfold stageSlot operation; simp [foldAt], rfl⟩
  · have hk0 : k = 0 := by omega
    subst hk0; right; exact ⟨33, by unfold stageSlot operation; simp [foldAt], rfl⟩
  · have hk0 : k = 0 := by omega
    subst hk0; right; exact ⟨34, by unfold stageSlot operation; simp, rfl⟩
  · have hk0 : k = 0 := by omega
    subst hk0; right; exact ⟨35, by unfold stageSlot operation; simp [tripleAt], rfl⟩
  · have hk0 : k = 0 := by omega
    subst hk0; right; exact ⟨49, by unfold stageSlot operation; simp [tripleAt], rfl⟩
  · right; refine ⟨50 + k, ?_, ?_⟩
    · dsimp only [stageSlot]; rw [op_final st (by omega)]; unfold tripleAt; rw [ite_eq_left (by omega)]; congr 1; omega
    · unfold stageOf; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega

private theorem absorb_stageSlot_eq (st : Stops) {j : Fin 245} {r : ℕ}
    (hr : (Exchange.shape r).isSome = true) (hop : operation st j.val = .absorb r)
    (hk : (stageOf r).2 < arity (stageOf r).1) :
    j = stageSlot (stageOf r).1 (stageOf r).2 := by
  have hlt : r < 56 := by
    by_contra hge; unfold Exchange.shape at hr
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at hr
    split at hr <;> first | omega | cases hr
  have hu := op_absorb_slot_val st j.isLt hop
  have hall : (List.finRange 56).all (fun m =>
      !((Exchange.shape m.val).isSome && ((stageOf m.val).2 < arity (stageOf m.val).1)) ||
      ((if m.val < 27 then 1 + 3 * m.val
        else if m.val = 27 then 82
        else if m.val = 30 then 133
        else if m.val = 31 then 193
        else if m.val = 32 then 196
        else if m.val = 33 then 200
        else if m.val = 34 then 204
        else if m.val = 35 then 221
        else 224 + 3 * (m.val - 49)) == (stageSlot (stageOf m.val).1 (stageOf m.val).2).val)) = true := by
    decide
  have hchk := List.all_eq_true.mp hall ⟨r, hlt⟩ (List.mem_finRange _)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_iff_eq,
    decide_eq_false_iff_not, hr, hk, Bool.true_eq_false, not_true_eq_false, or_false,
    false_or] at hchk
  exact Fin.ext (hu.trans hchk)

private theorem mem_producerPrefix_triple_all :
    (List.finRange 28).all (fun m : Fin 28 =>
      decide ((⟨1 + 3 * m.val, by have := m.isLt; omega⟩ : Fin 245) ∈ producerPrefix)) = true := by
  decide

theorem mem_producerPrefix_triple {r : ℕ} (hr : r < 28) :
    (⟨1 + 3 * r, by omega⟩ : Fin 245) ∈ producerPrefix :=
  of_decide_eq_true (List.all_eq_true.mp mem_producerPrefix_triple_all ⟨r, hr⟩ (List.mem_finRange _))

private theorem mem_producerSuffix_final_all :
    (List.finRange 7).all (fun m : Fin 7 =>
      decide ((⟨224 + 3 * m.val, by have := m.isLt; omega⟩ : Fin 245) ∈ producerSuffix)) = true := by
  decide

theorem mem_producerSuffix_final {k : ℕ} (hk : k < 7) :
    (⟨224 + 3 * k, by omega⟩ : Fin 245) ∈ producerSuffix :=
  of_decide_eq_true (List.all_eq_true.mp mem_producerSuffix_final_all ⟨k, hk⟩ (List.mem_finRange _))

theorem stageOf_ne_copy5 {r : ℕ} (hr : r < 56) :
    ¬((stageOf r).1 = .copy ∧ (stageOf r).2 = 5) := by
  have hall : (List.finRange 56).all (fun m =>
      !((stageOf m.val).1 == .copy && (stageOf m.val).2 == 5)) = true := by decide
  have hm := List.all_eq_true.mp hall ⟨r, hr⟩ (List.mem_finRange _)
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hm
  rintro ⟨h1, h2⟩
  rcases hm with hm | hm <;> contradiction

theorem stageOf_ne_copy6 {r : ℕ} (hr : r < 56) :
    ¬((stageOf r).1 = .copy ∧ (stageOf r).2 = 6) := by
  have hall : (List.finRange 56).all (fun m =>
      !((stageOf m.val).1 == .copy && (stageOf m.val).2 == 6)) = true := by decide
  have hm := List.all_eq_true.mp hall ⟨r, hr⟩ (List.mem_finRange _)
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hm
  rintro ⟨h1, h2⟩
  rcases hm with hm | hm <;> contradiction

/-- `honestRecorded`: `honestChain L i` satisfies `Run.Recorded` on `honestTrace H L i`. -/
theorem honestRecorded
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : live12 e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : verdict12 e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn (H8 H) {k | k ∈ honestKeys (honestL pay valid H s) i}) :
    Run.Recorded (honestTrace H (honestL pay valid H s) i) bF
      (honestChain (honestL pay valid H s) i) := by
  let L := honestL pay valid H s
  let st := Online.stops e₀ (replies L i)
  let t := honestTrace H L i
  let ps := producerSlotList st.scan
  have hnd := honestKeys_nodup pay valid H s i hlive hverd hinj
  have hprops := producerSlotList_chain_props st
  have hprodAt : ∀ (j : Fin 245) (hp : slotIsProducer st j = true),
      producerAt bF t (slotPos L i j (producerSlots_sub_active st j hp)) := by
    intro j hp
    have ha := producerSlots_sub_active st j hp
    have hfr := honestTrace_fresh pay valid H s i hlive hverd hinj (slotPos L i j ha)
    refine ⟨?_, ?_, (route_none_of_producer pay valid H s i hlive hverd j hp).2⟩
    · intro b hlt heq
      rw [honestTrace_input, honestTrace_input] at heq
      have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
      exact absurd hidx (ne_of_lt hlt)
    · rw [honestTrace_input]; exact hfr.2
  -- Prove `Steps bF t (slotClock (ps[k - 1]).val) ((ps.take k).attach.map ...).reverse` by induction on `k`
  have hsteps : ∀ k (hk : k ≤ ps.length),
      Run.Steps bF t (if h0 : k = 0 then 0 else slotClock (ps[k - 1]'(by omega)).val)
        ((ps.take k).attach.map fun ⟨j, hj⟩ =>
          slotPos L i j (producerSlots_sub_active st j
            (producerSlotList_isProducer st j (List.mem_of_mem_take hj)))).reverse := by
    intro k
    induction k with
    | zero =>
      intro _; simp [Run.Steps.nil]
    | succ k ih =>
      intro hk
      have htake : ps.take (k + 1) = ps.take k ++ [ps[k]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
      let jk : Fin 245 := ps[k]'(by omega)
      have hjk_mem : jk ∈ ps := List.getElem_mem _
      have hjk_prod : slotIsProducer st jk = true := producerSlotList_isProducer st jk hjk_mem
      have hjk_act : slotActive st jk = true := producerSlots_sub_active st jk hjk_prod
      let ak : Fin (honestKeys L i).length := slotPos L i jk hjk_act
      have hlist_eq : ((ps.take (k + 1)).attach.map fun ⟨j, hj⟩ =>
            slotPos L i j (producerSlots_sub_active st j
              (producerSlotList_isProducer st j (List.mem_of_mem_take hj)))).reverse =
          ak :: ((ps.take k).attach.map fun ⟨j, hj⟩ =>
            slotPos L i j (producerSlots_sub_active st j
              (producerSlotList_isProducer st j (List.mem_of_mem_take hj)))).reverse := by
        have hl1 : (ps.take (k + 1)).length = k + 1 := List.length_take_of_le hk
        have hl2 : (ps.take k).length = k := List.length_take_of_le (by omega)
        apply List.ext_getElem
        · simp [hl1, hl2]
        · intro idx hi1 hi2
          cases idx with
          | zero =>
            simp only [List.getElem_reverse, List.getElem_map, List.getElem_attach, List.getElem_cons_zero, Nat.sub_zero]
            have hget0 : (ps.take (k + 1))[(ps.take (k + 1)).length - 1]'(by rw [hl1]; omega) = jk := by
              rw [List.getElem_take]; congr 1; omega
            have hpos_eq : ∀ (x y : Fin 245) (hx : slotActive st x = true) (hy : slotActive st y = true),
                x = y → slotPos L i x hx = slotPos L i y hy := by rintro x _ hx hy rfl; rfl
            exact hpos_eq _ _ _ _ (by simpa only [List.length_map, List.length_attach] using hget0)
          | succ idx =>
            simp only [List.getElem_reverse, List.getElem_map, List.getElem_attach, List.getElem_cons_succ]
            simp only [List.length_cons, List.length_reverse, List.length_map, List.length_attach, hl2] at hi2
            have hget : (ps.take (k + 1))[(ps.take (k + 1)).length - 1 - (idx + 1)]'(by rw [hl1]; omega) =
                (ps.take k)[(ps.take k).length - 1 - idx]'(by rw [hl2]; omega) := by
              rw [List.getElem_take, List.getElem_take]; congr 1; omega
            have hpos_eq : ∀ (x y : Fin 245) (hx : slotActive st x = true) (hy : slotActive st y = true),
                x = y → slotPos L i x hx = slotPos L i y hy := by rintro x _ hx hy rfl; rfl
            exact hpos_eq _ _ _ _ (by simpa only [List.length_map, List.length_attach] using hget)
      rw [hlist_eq, dite_eq_right (Nat.succ_ne_zero k)]
      have hparse_k := parse_producer_slot pay valid H s i hlive hverd jk hjk_prod
      dsimp only at hparse_k
      have hkey_k : key t ak = Exchange.parse (Wire.keyAt L (.inr (i, jk))) := by
        rw [key, honestTrace_input_slot]
      cases k with
      | zero =>
        have hjk0 : jk.val = 0 := by
          have hhd : ps.head?.map Fin.val = some 0 := hprops.1
          cases hps : ps with
          | nil => rw [hps] at hk; simp at hk
          | cons h0 _ =>
            rw [hps] at hhd; simp at hhd
            have hjk_eq : jk = h0 := by dsimp [jk]; simp [hps]
            rw [hjk_eq, hhd]; rfl
        have hop0 : operation st jk.val = .start := by rw [hjk0]; rfl
        rw [hop0] at hparse_k
        refine Run.Steps.push ak (ih (by omega)) (hprodAt jk hjk_prod) ?_ (by rw [dite_eq_left rfl]; unfold slotClock; rw [hjk0]; decide) ?_
        · rw [hkey_k, hparse_k]; rfl
        · intro stg m hm hlab
          rw [hkey_k, hparse_k] at hlab
          unfold label at hlab; simp only [decide_eq_true_eq] at hlab
          obtain ⟨rfl, rfl⟩ := hlab
          rw [dite_eq_left rfl]; unfold slotClock; rw [hjk0]; decide
      | succ k' =>
        have hpre := ih (by omega)
        rw [dite_eq_right (Nat.succ_ne_zero k')] at hpre
        let jp : Fin 245 := ps[k']'(by omega)
        have hjp_mem : jp ∈ ps := List.getElem_mem _
        have hjp_prod : slotIsProducer st jp = true := producerSlotList_isProducer st jp hjp_mem
        have hjp_act : slotActive st jp = true := producerSlots_sub_active st jp hjp_prod
        have htr := hprops.2 k' (by change k' + 1 < ps.length; omega)
        have hhead : ((ps.take (k' + 1)).attach.map fun ⟨j, hj⟩ =>
            slotPos L i j (producerSlots_sub_active st j
              (producerSlotList_isProducer st j (List.mem_of_mem_take hj)))).reverse.head? =
            some (slotPos L i jp hjp_act) := by
          rw [List.head?_reverse, List.getLast?_map]
          have hjp_take : jp ∈ ps.take (k' + 1) := by
            rw [List.mem_iff_getElem]
            exact ⟨k', by rw [List.length_take_of_le (by omega)]; omega, by rw [List.getElem_take]⟩
          have hgl : (ps.take (k' + 1)).attach.getLast? = some ⟨jp, hjp_take⟩ := by
            rw [List.getLast?_eq_getElem?]
            have hl : (ps.take (k' + 1)).attach.length = k' + 1 := by simp [List.length_take_of_le (by omega : k' + 1 ≤ ps.length)]
            rw [hl, List.getElem?_eq_getElem (by rw [hl]; omega)]
            congr 1; apply Subtype.ext; simp [jp]
          rw [hgl]; rfl
        have hout_p : output t (slotPos L i jp hjp_act) = replies L i jp := by
          rw [honestTrace_output_slot]
          exact (active_slot_key_and_reply pay valid H s i hlive hverd jp hjp_act).2.2.symm
        refine Run.Steps.push ak hpre (hprodAt jk hjk_prod) ?_ htr.2.2.1 ?_
        · rw [hhead, Option.map_some, hout_p, hkey_k]
          have hfin_jp : Fin.ofNat 245 (parentAt st jk.val) = jp :=
            Fin.ext (by rw [Fin.val_ofNat, htr.2.1, Nat.mod_eq_of_lt jp.isLt])
          cases hop : operation st jk.val <;> (rw [hop] at hparse_k; dsimp only at hparse_k)
          · exact absurd (op_eq_start_imp' st hop) htr.1
          · rw [hparse_k, previousState_ask _ _ _ _ _ (by decide), hfin_jp]
          · rename_i r
            rw [hparse_k]
            have hr_lt : r < 56 := by
              have hsh := transcript_key_shape pay valid H s i hlive hverd jk hjk_act
              dsimp only at hsh; rw [hop] at hsh
              obtain ⟨_, _, _, hshr, _, _⟩ := hsh
              by_contra hge; unfold Exchange.shape at hshr; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at hshr; split at hshr <;> first | omega | cases hshr
            rw [previousState_ask _ _ _ _ _ (stageOf_ne_copy0 hr_lt), hfin_jp]
          · rw [hparse_k, previousState_ask _ _ _ _ _ (by decide), hfin_jp]
        · intro stg m hm hlab
          rw [hkey_k] at hlab
          cases hop : operation st jk.val <;> (rw [hop] at hparse_k; dsimp only at hparse_k)
          · exact absurd (op_eq_start_imp' st hop) htr.1
          · rw [hparse_k] at hlab; unfold label at hlab; simp only [decide_eq_true_eq] at hlab
            obtain ⟨rfl, rfl⟩ := hlab; simp [arity] at hm
          · rename_i r
            rw [hparse_k] at hlab; unfold label at hlab; simp only [decide_eq_true_eq] at hlab
            have hmatch : match operation st jk.val with | .absorb r => stg = (stageOf r).1 ∧ m = (stageOf r).2 | _ => False := by
              rw [hop]; exact ⟨hlab.1.symm, hlab.2.symm⟩
            exact htr.2.2.2 stg m hm hmatch
          · rw [hparse_k] at hlab; unfold label at hlab; simp only [decide_eq_true_eq] at hlab
            obtain ⟨rfl, rfl⟩ := hlab; simp [arity] at hm
  have hsteps_full := hsteps ps.length le_rfl
  refine ⟨⟨if h0 : ps.length = 0 then 0 else slotClock (ps[ps.length - 1]'(by omega)).val, ?_⟩, honestChain_length L i, ?_⟩
  · have hchain_eq : ((ps.take ps.length).attach.map fun ⟨j, hj⟩ =>
        slotPos L i j (producerSlots_sub_active st j
          (producerSlotList_isProducer st j (List.mem_of_mem_take hj)))).reverse =
        honestChain L i := by
      unfold honestChain
      dsimp only [ps, st]
      apply List.ext_getElem
      · simp only [List.length_reverse, List.length_map, List.length_attach, List.length_take_of_le le_rfl]
      · intro idx hi1 hi2
        simp only [List.getElem_reverse, List.getElem_map, List.getElem_attach]
        have hpos_eq : ∀ (x y : Fin 245) (hx : slotActive (Online.stops e₀ (replies L i)) x = true)
            (hy : slotActive (Online.stops e₀ (replies L i)) y = true),
            x = y → slotPos L i x hx = slotPos L i y hy := by rintro x _ hx hy rfl; rfl
        apply hpos_eq
        have hlen1 : ((producerSlotList (Online.stops e₀ (replies L i)).scan).take
            (producerSlotList (Online.stops e₀ (replies L i)).scan).length).length =
            (producerSlotList (Online.stops e₀ (replies L i)).scan).length := List.length_take_of_le le_rfl
        rw [List.getElem_take]
        congr 1
        simp only [List.length_map, List.length_attach, hlen1]
    rw [← hchain_eq]; exact hsteps_full
  · -- complete: every `(stg, k)` with `k < arity stg` is found by `findSlot` in `honestChain L i`
    intro stg k hk
    have hmem_s := stageSlot_mem_producerSlotList st stg k hk
    have hprod_s := producerSlotList_isProducer st _ hmem_s
    have hact_s := producerSlots_sub_active st _ hprod_s
    let a_s : Fin (honestKeys L i).length := slotPos L i (stageSlot stg k) hact_s
    have ha_mem : a_s ∈ honestChain L i := by
      unfold honestChain
      rw [List.mem_reverse, List.mem_map]
      exact ⟨⟨stageSlot stg k, hmem_s⟩, List.mem_attach _ _, rfl⟩
    have hkey_match : ∃ d r, key t a_s = .ask stg k (Exchange.Strict.input t a_s) d r := by
      have hp := parse_producer_slot pay valid H s i hlive hverd (stageSlot stg k) hprod_s
      dsimp only at hp
      have hin : Exchange.Strict.input t a_s = Wire.keyAt L (.inr (i, stageSlot stg k)) :=
        honestTrace_input_slot H L i _ hact_s
      rw [key, hin]
      rcases op_stageSlot st stg k hk with ⟨rfl, rfl, hop⟩ | ⟨r, hop, hstg⟩
      · rw [hop] at hp; exact ⟨0, root L i 0, hp⟩
      · rw [hop] at hp; dsimp only at hp
        have h1 : (stageOf r).1 = stg := congrArg Prod.fst hstg
        have h2 : (stageOf r).2 = k := congrArg Prod.snd hstg
        rw [h1, h2] at hp
        exact ⟨_, _, hp⟩
    exact findSlot_isSome_of_mem t stg k a_s hkey_match (honestChain L i) ha_mem

/-- Exact `script` position for every `(stg, k)` with `k < arity stg`. -/
theorem honestRecorded_script_pos
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : live12 e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : verdict12 e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn (H8 H) {k | k ∈ honestKeys (honestL pay valid H s) i})
    (stg : Test) (k : ℕ) (hk : k < arity stg) :
    let L := honestL pay valid H s
    let log := honestRecorded pay valid H s i hlive hverd hinj
    let ha := producerSlots_sub_active _ (stageSlot stg k)
      (producerSlotList_isProducer _ _ (stageSlot_mem_producerSlotList _ stg k hk))
    (script log stg k).pos = slotPos L i (stageSlot stg k) ha ∧
    Exchange.Strict.input (honestTrace H L i) (script log stg k).pos = Wire.keyAt L (.inr (i, stageSlot stg k)) := by
  intro L log ha
  have hfound := Run.found (honestTrace H L i) stg k (script_found log stg k hk)
  have hpos_mem : (script log stg k).pos ∈ honestChain L i := by
    have hmem_of_eq : ∀ {α : Type} {a : α} {l₁ l₂ : List α}, l₁ = l₂ → a ∈ l₂ → a ∈ l₁ := by
      rintro _ _ _ _ rfl; exact id
    obtain ⟨pre, hpre⟩ := hfound.2; exact hmem_of_eq hpre (by simp)
  unfold honestChain at hpos_mem
  rw [List.mem_reverse, List.mem_map] at hpos_mem
  obtain ⟨⟨j, hj⟩, _, hpos_eq⟩ := hpos_mem
  have hprod_j := producerSlotList_isProducer _ j hj
  have hp_j := parse_producer_slot pay valid H s i hlive hverd j hprod_j
  dsimp only at hp_j
  have hpos_eq' : (script log stg k).pos = slotPos L i j (producerSlots_sub_active _ j hprod_j) := hpos_eq.symm
  have hkey_j : key (honestTrace H L i) (script log stg k).pos = Exchange.parse (Wire.keyAt L (.inr (i, j))) := by
    rw [key, hpos_eq', honestTrace_input_slot]
  rw [hkey_j] at hfound
  have hj_eq : j = stageSlot stg k := by
    cases hop : operation (Online.stops e₀ (replies L i)) j.val <;> (rw [hop] at hp_j; dsimp only at hp_j)
    · rw [hp_j] at hfound
      obtain ⟨hstg, hk0, _⟩ := ask_inj hfound.1
      subst hstg; subst hk0; exact Fin.ext (op_eq_start_imp' _ hop)
    · rw [hp_j] at hfound
      obtain ⟨hstg, hk5, _⟩ := ask_inj hfound.1
      subst hstg; subst hk5; simp [arity] at hk
    · rename_i r
      rw [hp_j] at hfound
      obtain ⟨hstg, hkr, _⟩ := ask_inj hfound.1
      subst hstg; subst hkr
      have hshr_isSome : (Exchange.shape r).isSome = true := by
        have hsh := transcript_key_shape pay valid H s i hlive hverd j (producerSlots_sub_active _ j hprod_j)
        dsimp only at hsh; rw [hop] at hsh
        obtain ⟨_, _, _, hshr, _, _⟩ := hsh
        rw [hshr]; rfl
      exact absorb_stageSlot_eq _ hshr_isSome hop hk
    · rw [hp_j] at hfound
      obtain ⟨hstg, hk6, _⟩ := ask_inj hfound.1
      subst hstg; subst hk6; simp [arity] at hk
  have hpos_final : (script log stg k).pos = slotPos L i (stageSlot stg k) ha := by
    rw [hpos_eq']; subst hj_eq; rfl
  refine ⟨hpos_final, ?_⟩
  rw [hpos_final]; exact honestTrace_input_slot H L i _ ha


end V2.Complete9.HonestNK
