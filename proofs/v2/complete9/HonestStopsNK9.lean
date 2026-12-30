import complete9.HonestParse1NK9
import complete9.HonestParse2NK9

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


/-! ### 3. `StopsMinimal`, `reservations_read`, and `OnlineV2.ordOf` alignment -/

/-- `Partial.scan` over a total stream `fun i => some (x i)` matches `RO.collect`. -/
theorem partial_scan_some_eq_collect {I : Type} :
    ∀ (n : ℕ) (x : Fin n → I) (s : Finset I),
      Partial.scan n (fun i => some (x i)) s = some (RO.collect n x s)
  | 0, _, _ => rfl
  | n + 1, x, s => by
    unfold Partial.scan RO.collect
    split_ifs with h
    · rfl
    · simp only [Option.bind_eq_bind, Option.bind_some]
      exact partial_scan_some_eq_collect n (Fin.tail x) (insert (x 0) s)

/-- `RO.collect n x s` when `s.card ≤ 21` has cardinality `min 21 ((s ∪ image x).card)`. -/
theorem collect_card_eq_min {I : Type} :
    ∀ (n : ℕ) (x : Fin n → I) (s : Finset I), s.card ≤ 21 →
      (RO.collect n x s).card = min 21 (s ∪ Finset.univ.image x).card
  | 0, x, s, hs => by
    simp [RO.collect, Nat.min_eq_right hs]
  | n + 1, x, s, hs => by
    unfold RO.collect
    split_ifs with h21
    · have hle : 21 ≤ (s ∪ Finset.univ.image x).card := by
        rw [← h21]; exact Finset.card_le_card Finset.subset_union_left
      rw [h21, Nat.min_eq_left hle]
    · have hs' : (insert (x 0) s).card ≤ 21 := (Finset.card_insert_le _ _).trans (by omega)
      rw [collect_card_eq_min n (Fin.tail x) (insert (x 0) s) hs']
      congr 2
      ext a
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ((rfl | ha) | ⟨k, rfl⟩)
        · exact Or.inr ⟨0, rfl⟩
        · exact Or.inl ha
        · exact Or.inr ⟨k.succ, rfl⟩
      · rintro (ha | ⟨k, rfl⟩)
        · exact Or.inl (Or.inr ha)
        · cases k using Fin.cases with
          | zero => exact Or.inl (Or.inl rfl)
          | succ k => exact Or.inr ⟨k, rfl⟩

/-- `scanList` matches `Trial.Lines.pick` in reverse order (`k.rev`). -/
theorem scanList_some_eq_pick {I : Type} [Inhabited I] :
    ∀ (n k : ℕ) (x : Fin n → I) (acc : List I),
      acc.Nodup → (hsum : acc.length + k = 21) → (RO.collect n x acc.toFinset).card = 21 →
      ∃ L, scanList n (fun i => some (x i)) acc = some L ∧
        ∃ hlen : L.length = 21,
          (∀ j : Fin acc.length, L[j.val]'(by omega) = acc[j.val]) ∧
          (∀ j : Fin k, L[acc.length + j.val]'(by omega) = Trial.Lines.pick n k acc.toFinset x j.rev)
  | 0, k, x, acc, hnd, hsum, hcard => by
    have hk0 : k = 0 := by
      rw [RO.collect] at hcard
      have := List.toFinset_card_of_nodup hnd
      omega
    subst hk0
    exact ⟨acc, rfl, by omega, fun j => rfl, fun j => Fin.elim0 j⟩
  | n + 1, 0, x, acc, _, hsum, _ => by
    have h21 : acc.length = 21 := by omega
    refine ⟨acc, ?_, h21, fun j => rfl, fun j => Fin.elim0 j⟩
    unfold scanList; rw [ite_eq_left h21]
  | n + 1, k + 1, x, acc, hnd, hsum, hcard => by
    have hne21 : acc.length ≠ 21 := by omega
    have hcard_acc : acc.toFinset.card = acc.length := List.toFinset_card_of_nodup hnd
    unfold RO.collect at hcard
    rw [ite_eq_right (by omega : acc.toFinset.card ≠ 21)] at hcard
    unfold scanList Trial.Lines.pick
    rw [ite_eq_right hne21]
    dsimp only
    by_cases hmem : x 0 ∈ acc
    · have hmem_fs : x 0 ∈ acc.toFinset := List.mem_toFinset.mpr hmem
      have hcard' : (RO.collect n (Fin.tail x) acc.toFinset).card = 21 := by
        convert hcard using 2; ext z; simp [hmem_fs]
      have hsp := Trial.Lines.space n (Fin.tail x) acc.toFinset
      have hne_nk : n ≠ k := by omega
      rw [ite_eq_left hmem, ite_eq_left ⟨hne_nk, hmem_fs⟩]
      exact scanList_some_eq_pick n (k + 1) (Fin.tail x) acc hnd hsum hcard'
    · have hmem_fs : x 0 ∉ acc.toFinset := fun h => hmem (List.mem_toFinset.mp h)
      rw [ite_eq_right hmem, ite_eq_right (fun hc => hmem_fs hc.2)]
      have hnd' : (acc ++ [x 0]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton _, fun a ha b hb => by
          simp at hb; subst hb; exact fun heq => hmem (heq ▸ ha)⟩
      have hfs' : (acc ++ [x 0]).toFinset = insert (x 0) acc.toFinset := by
        ext z; simp [or_comm]
      have hcard' : (RO.collect n (Fin.tail x) (acc ++ [x 0]).toFinset).card = 21 := by
        rw [hfs']; exact hcard
      obtain ⟨L, hscan, hlen, hpre, hpost⟩ :=
        scanList_some_eq_pick n k (Fin.tail x) (acc ++ [x 0]) hnd' (by simp; omega) hcard'
      refine ⟨L, hscan, hlen, fun j => ?_, fun j => ?_⟩
      · have h1 := hpre ⟨j.val, by simp⟩
        simpa [List.getElem_append_left j.isLt] using h1
      · cases j using Fin.cases with
        | zero =>
          have h1 := hpre ⟨acc.length, by simp⟩
          simp only [Fin.val_zero, Nat.add_zero, Fin.rev_zero, Fin.snoc_last]
          simpa [List.getElem_append_right le_rfl] using h1
        | succ j' =>
          have h1 := hpost j'
          have hrev : j'.succ.rev = j'.rev.castSucc := by apply Fin.ext; simp [Fin.rev]
          rw [hrev, Fin.snoc_castSucc]
          have hidx : acc.length + j'.succ.val = (acc ++ [x 0]).length + j'.val := by simp; omega
          have h1' : L[acc.length + j'.succ.val]'(by omega) = Trial.Lines.pick n k (acc ++ [x 0]).toFinset (Fin.tail x) j'.rev := by
            simpa only [hidx] using h1
          rw [h1']; congr 2 <;> (try (ext z; simp [or_comm]))

private theorem partial_scan_split_nat {I : Type} (m n : ℕ) (f : ℕ → Option I) (s0 : Finset I) :
    Partial.scan (m + n) (fun k : Fin (m + n) => f k.val) s0 =
      (Partial.scan m (fun k : Fin m => f k.val) s0).bind fun s1 =>
        Partial.scan n (fun k : Fin n => f (m + k.val)) s1 := by
  induction m generalizing f s0 with
  | zero =>
    have h0 : ∀ {a : ℕ} (_ : a = n),
        Partial.scan a (fun k : Fin a => f k.val) s0 = Partial.scan n (fun k : Fin n => f (0 + k.val)) s0 := by
      rintro _ rfl; congr 1; funext k; rw [Nat.zero_add]
    simpa only [Partial.scan, Option.bind_some] using h0 (Nat.zero_add n)
  | succ m ih =>
    have hsucc : ∀ (k : ℕ) (g : ℕ → Option I) (s : Finset I),
        Partial.scan (k + 1) (fun j : Fin (k + 1) => g j.val) s =
          if s.card = 21 then some s
          else (g 0).bind fun v => Partial.scan k (fun j : Fin k => g (j.val + 1)) (insert v s) := by
      intro k g s
      rw [Partial.scan]
      split_ifs <;> rfl
    have hadd : ∀ (a b : ℕ) (g : ℕ → Option I) (s : Finset I),
        Partial.scan ((a + 1) + b) (fun j : Fin ((a + 1) + b) => g j.val) s =
          if s.card = 21 then some s
          else (g 0).bind fun v => Partial.scan (a + b) (fun j : Fin (a + b) => g (j.val + 1)) (insert v s) := by
      intro a b g s
      have heq : (a + 1) + b = (a + b) + 1 := by omega
      have hcast : ∀ {p q : ℕ} (h : p = q),
          Partial.scan p (fun j : Fin p => g j.val) s = Partial.scan q (fun j : Fin q => g j.val) s := by
        rintro p _ rfl; rfl
      rw [hcast heq, hsucc]
    rw [hadd m n f s0, hsucc m f s0]
    split_ifs with h21
    · simp only [Option.bind_some]
      cases n with
      | zero => rfl
      | succ n' => unfold Partial.scan; rw [ite_eq_left h21]
    · cases hf0 : f 0 with
      | none => simp
      | some v =>
        simp only [Option.bind_some]
        have hih := ih (fun k => f (k + 1)) (insert v s0)
        simpa only [show ∀ k : ℕ, (m + k) + 1 = (m + 1) + k by intro k; omega] using hih

private theorem collect_split_nat {I : Type} (m n : ℕ) (f : ℕ → I) (s0 : Finset I) :
    RO.collect (m + n) (fun k : Fin (m + n) => f k.val) s0 =
      RO.collect n (fun k : Fin n => f (m + k.val))
        (RO.collect m (fun k : Fin m => f k.val) s0) := by
  have h1 := partial_scan_some_eq_collect (m + n) (fun k : Fin (m + n) => f k.val) s0
  rw [partial_scan_split_nat m n (fun k => some (f k)) s0, partial_scan_some_eq_collect, Option.bind_some, partial_scan_some_eq_collect] at h1
  exact Option.some.inj h1.symm

private theorem earliest_eq_min'_of_nonempty {n : ℕ} (p : Fin (n + 1) → Prop) (dp : DecidablePred p)
    (h : (@Finset.filter _ p dp Finset.univ).Nonempty) :
    Online.earliest p = (@Finset.filter _ p dp Finset.univ).min' h := by
  have mf1 : ∀ a, a ∈ @Finset.filter _ p dp Finset.univ ↔ p a := fun a => by
    rw [@Finset.mem_filter _ p dp]; simp
  have mf2 : ∀ a, a ∈ @Finset.filter _ p (fun a => Classical.propDecidable (p a)) Finset.univ ↔ p a := fun a => by
    rw [@Finset.mem_filter _ p (fun a => Classical.propDecidable (p a))]; simp
  unfold Online.earliest
  dsimp only
  split
  · next hh =>
    apply le_antisymm
    · apply Finset.min'_le
      exact (mf2 _).mpr ((mf1 _).mp (Finset.min'_mem _ h))
    · apply Finset.le_min'
      intro y hy
      exact Finset.min'_le _ y ((mf1 _).mpr ((mf2 _).mp hy))
  · next hh =>
    exfalso
    obtain ⟨a, ha⟩ := h
    exact hh ⟨a, (mf2 _).mpr ((mf1 _).mp ha)⟩

private theorem stops_outside_eq (e : Fin orderF ≃ F) (raw : Prefix) (k : Fin 3)
    (h : (Finset.univ.filter fun m : Fin 16 => RO.reduce e (raw (Forest.Derivation.Extended.Schedule.number (.inl (k, m)))) ∉ Record.excluded).Nonempty) :
    (Online.stops e raw).outside k =
      (Finset.univ.filter fun m : Fin 16 => RO.reduce e (raw (Forest.Derivation.Extended.Schedule.number (.inl (k, m)))) ∉ Record.excluded).min' h := by
  have h0 : (Online.stops e raw).outside k = Online.earliest
      (fun m : Fin 16 => RO.reduce e (raw (Forest.Derivation.Extended.Schedule.number (.inl (k, m)))) ∉ Record.excluded) := by
    unfold Online.stops; rfl
  rw [h0]
  exact earliest_eq_min'_of_nonempty _ _ h

private theorem stops_scan_eq (e : Fin orderF ≃ F) (raw : Prefix)
    (h : (Finset.univ.filter fun k : Fin 8 => 21 ≤ ((Finset.univ.filter (fun idx : Fin 64 => idx.val < 8 * k.val + 7)).image (challenges raw).1.2).card).Nonempty) :
    (Online.stops e raw).scan =
      (Finset.univ.filter fun k : Fin 8 => 21 ≤ ((Finset.univ.filter (fun idx : Fin 64 => idx.val < 8 * k.val + 7)).image (challenges raw).1.2).card).min' h := by
  have h0 : (Online.stops e raw).scan = Online.earliest
      (fun k : Fin 8 => 21 ≤ ((Finset.univ.filter (fun idx : Fin 64 => idx.val < 8 * k.val + 7)).image (challenges raw).1.2).card) := by
    unfold Online.stops; rfl
  rw [h0]
  exact earliest_eq_min'_of_nonempty _ _ h

private theorem stops_scan_lt7_ge21 (e : Fin orderF ≃ F) (raw : Prefix)
    (hlt : (Online.stops e raw).scan.val < 7) :
    21 ≤ ((Finset.univ.filter (fun idx : Fin 64 => idx.val < 8 * (Online.stops e raw).scan.val + 7)).image (challenges raw).1.2).card := by
  have h0 : (Online.stops e raw).scan = Online.earliest
      (fun k : Fin 8 => 21 ≤ ((Finset.univ.filter (fun idx : Fin 64 => idx.val < 8 * k.val + 7)).image (challenges raw).1.2).card) := by
    unfold Online.stops; rfl
  rw [h0] at hlt ⊢
  exact Wire.stoppedEarly
    (fun k : Fin 8 => 21 ≤ ((Finset.univ.filter (fun idx : Fin 64 => idx.val < 8 * k.val + 7)).image (challenges raw).1.2).card)
    (Fin.last 7) hlt

/-- Unfolding of the challenge words for an arbitrary prefix (generic `x`, so the kernel never
unfolds `replies`). -/
private theorem challenge_word_eq (x : Prefix) (idx : Fin 64) :
    (challenges x).1.2 idx =
      (word.symm ((finFunctionFinEquiv (m := 2 ^ 32) (n := 8)).symm
        (x (Forest.Derivation.Extended.Schedule.number
          (.inr (.inl ((finProdFinEquiv (m := 8) (n := 8)).symm idx).1))))
        ((finProdFinEquiv (m := 8) (n := 8)).symm idx).2)).1 := rfl

private theorem number_scan (k : Fin 8) :
    Forest.Derivation.Extended.Schedule.number (.inr (.inl k)) =
      (⟨205 + 2 * k.val, by have := k.isLt; omega⟩ : Fin 245) := rfl

private theorem stops_outside_eq_earliest (e : Fin orderF ≃ F) (raw : Prefix) (k : Fin 3) :
    (Online.stops e raw).outside k = Online.earliest
      (fun m : Fin 16 => RO.reduce e (raw (Forest.Derivation.Extended.Schedule.number (.inl (k, m)))) ∉ Record.excluded) := by
  unfold Online.stops; rfl

private theorem earliest_excluded_iff {n : ℕ} (p : Fin (n + 1) → Prop) (hex : ∃ m, p m)
    (j : Fin (n + 1)) (hj : j ≤ Online.earliest p) : ¬ p j ↔ j < Online.earliest p := by
  have hspec : p (Online.earliest p) := by
    obtain ⟨m, hm⟩ := hex
    unfold Online.earliest; dsimp only; split
    · next hne => exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    · next hne => exact absurd ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩ hne
  have hmin : ∀ y, p y → Online.earliest p ≤ y := by
    intro y hy
    unfold Online.earliest; dsimp only; split
    · next hne => exact Finset.min'_le _ y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
    · next hne => exact absurd ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩ hne
  constructor
  · intro hnp
    rcases lt_or_eq_of_le hj with h | h
    · exact h
    · exact absurd (h ▸ hspec) hnp
  · intro hlt hp
    exact absurd (hmin j hp) (not_le.mpr hlt)

private theorem challenge_circle_eq (x : Prefix) (k : Fin 3) (m : Fin 16) :
    (challenges x).1.1 k m = x (Forest.Derivation.Extended.Schedule.number (.inl (k, m))) := rfl

/-- Generic scan walk: if every block `204 + 2m` (`m < N`) advances to `206 + 2m` under suffix `[2]`,
then `scanState` reaches `R (204 + 2m)` after `m ≤ N` steps. -/
private theorem scanState_walk (t : Exchange.Trace) (R : ℕ → Digest) (N : ℕ)
    (h : ∀ m, m < N → t.lookup (octets (R (204 + 2 * m)) ++ [2]) = some (R (206 + 2 * m))) :
    ∀ m, m ≤ N → OnlineProof.scanState t (R 204) m = R (204 + 2 * m) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have h1 := h m (by omega)
    have h2 := ih (by omega)
    show (advance t (OnlineProof.scanState t (R 204) m) [2]).getD 0 = R (204 + 2 * (m + 1))
    rw [h2]
    unfold advance
    rw [h1]
    show R (206 + 2 * m) = R (204 + 2 * (m + 1))
    congr 1; omega

/-- Unpacked challenge words of `truncated` agree with the model words. -/
theorem honest_unpack_eq
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : live12 e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : verdict12 e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn (H8 H) {k | k ∈ honestKeys (honestL pay valid H s) i}) :
    let L := honestL pay valid H s
    let log := honestRecorded pay valid H s i hlive hverd hinj
    ∀ idx : Fin 64, idx.val / 8 ≤ (Online.stops e₀ (replies L i)).scan.val →
      Partial.unpack (OnlineProof.truncated (honestTrace H L i)
        (absorbed (honestTrace H L i) (script log) 34) (Online.stops e₀ (replies L i)).scan) idx =
        some ((challenges (replies L i)).1.2 idx) := by
  intro L log
  let st := Online.stops e₀ (replies L i)
  let t := honestTrace H L i
  obtain ⟨hcirc, q, hq⟩ := verdict_inr_some_parts L i hverd
  have hlu_slot : ∀ (sl : Fin 245) (ha : slotActive st sl = true),
      t.lookup (Wire.keyAt L (.inr (i, sl))) = some (replies L i sl) := by
    intro sl ha
    have hmem : Wire.keyAt L (.inr (i, sl)) ∈ honestKeys L i := by
      rw [← honestKeys_slotPos L i sl ha]; exact List.getElem_mem _
    rw [honestTrace_lookup H L i hmem]
    exact congrArg some (active_slot_key_and_reply pay valid H s i hlive hverd sl ha).2.2.symm
  -- Identify `absorbed t (script log) 27 = replies L i 82` and `absorbed t (script log) 34 = replies L i 204`
  have habs27 : absorbed t (script log) 27 = replies L i ⟨82, by decide⟩ := by
    unfold absorbed
    have hpos := (honestRecorded_script_pos pay valid H s i hlive hverd hinj .ood 0 (by simp [arity])).1
    dsimp only [stageSlot] at hpos
    change output (honestTrace H L i) (script log .ood 0).pos = _
    rw [hpos]
    exact (honestTrace_output_slot H L i ⟨82, by decide⟩ _).trans
      (active_slot_key_and_reply pay valid H s i hlive hverd ⟨82, by decide⟩ (by unfold slotActive operation; simp)).2.2.symm
  have habs34 : absorbed t (script log) 34 = replies L i ⟨204, by decide⟩ := by
    unfold absorbed
    have hpos := (honestRecorded_script_pos pay valid H s i hlive hverd hinj .queries 0 (by simp [arity])).1
    dsimp only [stageSlot] at hpos
    change output (honestTrace H L i) (script log .queries 0).pos = _
    rw [hpos]
    exact (honestTrace_output_slot H L i ⟨204, by decide⟩ _).trans
      (active_slot_key_and_reply pay valid H s i hlive hverd ⟨204, by decide⟩ (by unfold slotActive operation; simp)).2.2.symm
  -- Identify `truncated t (absorbed t (script log) 34) st.scan` with `replies L i (205 + 2*k)` for `k ≤ st.scan`
  have htrunc_eq : ∀ k : Fin 8, k ≤ st.scan →
      OnlineProof.truncated t (absorbed t (script log) 34) st.scan k =
        some (replies L i ⟨205 + 2 * k.val, by have := k.isLt; omega⟩) := by
    intro k hk
    unfold OnlineProof.truncated; rw [ite_eq_left hk, habs34]
    -- Show `scanState t (replies L i 204) k.val = replies L i (204 + 2*k.val)` by induction on `k.val`
    let R : ℕ → Digest := fun n => if hn : n < 245 then replies L i ⟨n, hn⟩ else 0
    have hR : ∀ (n : ℕ) (hn : n < 245), R n = replies L i ⟨n, hn⟩ := fun n hn => dif_pos hn
    have hstep : ∀ m, m < st.scan.val →
        t.lookup (octets (R (204 + 2 * m)) ++ [2]) = some (R (206 + 2 * m)) := by
      intro m hm
      have hsc := st.scan.isLt
      have hop2 : operation st (206 + 2 * m) = .readAt [2] := op_scan2 st (by omega)
      have ha2 : slotActive st ⟨206 + 2 * m, by omega⟩ = true := by unfold slotActive; rw [hop2]
      have hsh2 := transcript_key_shape pay valid H s i hlive hverd ⟨206 + 2 * m, by omega⟩ ha2
      dsimp only at hsh2; rw [hop2] at hsh2
      obtain ⟨_, hk2, _, _⟩ := hsh2
      have hp2 : parentAt st (206 + 2 * m) = 204 + 2 * m := by rw [parent_scan st (by omega) (by omega)]; omega
      rw [show (⟨parentAt st (206 + 2 * m), _⟩ : Fin 245) = ⟨204 + 2 * m, by omega⟩ from Fin.ext hp2] at hk2
      have hlu2 := hlu_slot ⟨206 + 2 * m, by omega⟩ ha2
      rw [hk2] at hlu2
      rw [hR (204 + 2 * m) (by omega), hR (206 + 2 * m) (by omega)]
      exact hlu2
    have hst_walk : ∀ m (hm : m ≤ st.scan.val) (idx : Fin 245), idx.val = 204 + 2 * m →
        OnlineProof.scanState t (replies L i ⟨204, by decide⟩) m = replies L i idx := by
      intro m hm idx hidx
      have hw := scanState_walk t R st.scan.val hstep m hm
      rw [hR 204 (by omega)] at hw
      rw [hw, hR (204 + 2 * m) (by omega)]
      exact congrArg (replies L i) (Fin.ext hidx.symm)
    unfold scanWord
    rw [hst_walk k.val hk ⟨204 + 2 * k.val, by have := k.isLt; omega⟩ rfl]
    have hop1 : operation st (205 + 2 * k.val) = .readAt [1] := op_scan1 st hk
    have ha1 : slotActive st ⟨205 + 2 * k.val, by have := k.isLt; omega⟩ = true := by unfold slotActive; rw [hop1]
    have hsh1 := transcript_key_shape pay valid H s i hlive hverd ⟨205 + 2 * k.val, by have := k.isLt; omega⟩ ha1
    dsimp only at hsh1; rw [hop1] at hsh1
    obtain ⟨_, hk1, _, _⟩ := hsh1
    have hp1 : parentAt st (205 + 2 * k.val) = 204 + 2 * k.val := by rw [parent_scan st (by omega) (by have := k.isLt; omega)]; omega
    rw [show (⟨parentAt st (205 + 2 * k.val), _⟩ : Fin 245) = ⟨204 + 2 * k.val, by have := k.isLt; omega⟩ from Fin.ext hp1] at hk1
    rw [← hk1]
    exact hlu_slot ⟨205 + 2 * k.val, by have := k.isLt; omega⟩ ha1
  -- Identify `Partial.unpack (truncated ... st.scan) idx = some ((challenges (replies L i)).1.2 idx)` whenever `idx.val / 8 ≤ st.scan.val`
  have hunpack_eq : ∀ idx : Fin 64, idx.val / 8 ≤ st.scan.val →
      Partial.unpack (OnlineProof.truncated t (absorbed t (script log) 34) st.scan) idx =
        some ((challenges (replies L i)).1.2 idx) := by
    intro idx hle
    unfold Partial.unpack; dsimp only
    have hfst : ((finProdFinEquiv (m := 8) (n := 8)).symm idx).1 = ⟨idx.val / 8, by omega⟩ := by
      apply Fin.ext; simp [finProdFinEquiv]
    rw [htrunc_eq _ (by rw [hfst]; exact hle), challenge_word_eq, number_scan]
    rfl
  exact hunpack_eq

/-- `StopsMinimal` holds for the honest stopping counts `Online.stops e₀ (replies L i)`. -/
theorem honest_stopsMinimal
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : live12 e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : verdict12 e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn (H8 H) {k | k ∈ honestKeys (honestL pay valid H s) i}) :
    let L := honestL pay valid H s
    let log := honestRecorded pay valid H s i hlive hverd hinj
    StopsMinimal bF (honestTrace H L i) (script log) (Online.stops e₀ (replies L i)) := by
  intro L log
  let st := Online.stops e₀ (replies L i)
  let t := honestTrace H L i
  obtain ⟨hcirc, q, hq⟩ := verdict_inr_some_parts L i hverd
  have hlu_slot : ∀ (sl : Fin 245) (ha : slotActive st sl = true),
      t.lookup (Wire.keyAt L (.inr (i, sl))) = some (replies L i sl) := by
    intro sl ha
    have hmem : Wire.keyAt L (.inr (i, sl)) ∈ honestKeys L i := by
      rw [← honestKeys_slotPos L i sl ha]; exact List.getElem_mem _
    rw [honestTrace_lookup H L i hmem]
    exact congrArg some (active_slot_key_and_reply pay valid H s i hlive hverd sl ha).2.2.symm
  -- Identify `absorbed t (script log) 27 = replies L i 82` and `absorbed t (script log) 34 = replies L i 204`
  have habs27 : absorbed t (script log) 27 = replies L i ⟨82, by decide⟩ := by
    unfold absorbed
    have hpos := (honestRecorded_script_pos pay valid H s i hlive hverd hinj .ood 0 (by simp [arity])).1
    dsimp only [stageSlot] at hpos
    change output (honestTrace H L i) (script log .ood 0).pos = _
    rw [hpos]
    exact (honestTrace_output_slot H L i ⟨82, by decide⟩ _).trans
      (active_slot_key_and_reply pay valid H s i hlive hverd ⟨82, by decide⟩ (by unfold slotActive operation; simp)).2.2.symm
  have habs34 : absorbed t (script log) 34 = replies L i ⟨204, by decide⟩ := by
    unfold absorbed
    have hpos := (honestRecorded_script_pos pay valid H s i hlive hverd hinj .queries 0 (by simp [arity])).1
    dsimp only [stageSlot] at hpos
    change output (honestTrace H L i) (script log .queries 0).pos = _
    rw [hpos]
    exact (honestTrace_output_slot H L i ⟨204, by decide⟩ _).trans
      (active_slot_key_and_reply pay valid H s i hlive hverd ⟨204, by decide⟩ (by unfold slotActive operation; simp)).2.2.symm
  have hunpack_eq := honest_unpack_eq pay valid H s i hlive hverd hinj
  -- Now prove `StopsValid`:
  have hretry : ∀ k j, j ≤ st.outside k → ∃ v, retryWord t (absorbed t (script log) 27) k j = some v ∧
      (RO.reduce bF v ∈ Record.excluded ↔ j < st.outside k) := by
    intro k j hj
    let sl : Fin 245 := ⟨83 + 16 * k.val + j.val, by have := k.isLt; have := j.isLt; omega⟩
    have hop : operation st sl.val = .readAt [1, k.val.toUInt8, j.val.toUInt8] := op_ood st hj
    have ha : slotActive st sl = true := by unfold slotActive; rw [hop]
    have hsh := transcript_key_shape pay valid H s i hlive hverd sl ha
    dsimp only at hsh; rw [hop] at hsh
    obtain ⟨_, hk_sl, _, _⟩ := hsh
    have hp82 : parentAt st sl.val = 82 := parent_ood st (by change 83 ≤ 83 + 16 * k.val + j.val; omega) (by change 83 + 16 * k.val + j.val ≤ 131; have := k.isLt; have := j.isLt; omega)
    rw [show (⟨parentAt st sl.val, _⟩ : Fin 245) = ⟨82, by decide⟩ from Fin.ext hp82] at hk_sl
    refine ⟨replies L i sl, ?_, ?_⟩
    · unfold retryWord; rw [habs27, ← hk_sl]; exact hlu_slot sl ha
    · rw [← reduce_e0_eq_basisF]
      have hnum : sl = Forest.Derivation.Extended.Schedule.number (.inl (k, j)) := by
        apply Fin.ext; unfold Forest.Derivation.Extended.Schedule.number; rfl
      rw [hnum]
      have hex : ∃ m : Fin 16, RO.reduce e₀ (replies L i (Forest.Derivation.Extended.Schedule.number (.inl (k, m)))) ∉ Record.excluded :=
        (by obtain ⟨m, hm⟩ := circles_ne_none_exists_outside hcirc k
            exact ⟨m, by rwa [challenge_circle_eq] at hm⟩)
      have hout := stops_outside_eq_earliest e₀ (replies L i) k
      have hj' : j ≤ Online.earliest
          (fun m : Fin 16 => RO.reduce e₀ (replies L i (Forest.Derivation.Extended.Schedule.number (.inl (k, m)))) ∉ Record.excluded) := by
        rw [← hout]; exact hj
      have hiff := earliest_excluded_iff _ hex j hj'
      rw [← hout] at hiff
      exact not_not.symm.trans hiff
  -- On any prefix `k ≤ 64` with `∀ j < k, j / 8 ≤ st.scan.val`, `Partial.scan` equals `some (RO.collect k ...)`
  have hprefix_scan : ∀ (k : ℕ) (hk : k ≤ 64), (∀ j < k, j / 8 ≤ st.scan.val) →
      Partial.scan k (fun j : Fin k => Partial.unpack (OnlineProof.truncated t (absorbed t (script log) 34) st.scan) ⟨j.val, by omega⟩) ∅ =
        some (RO.collect k (fun j : Fin k => (challenges (replies L i)).1.2 ⟨j.val, by omega⟩) ∅) := by
    intro k hk hbound
    have hfun : (fun j : Fin k => Partial.unpack (OnlineProof.truncated t (absorbed t (script log) 34) st.scan) ⟨j.val, by omega⟩) =
        (fun j : Fin k => some ((challenges (replies L i)).1.2 ⟨j.val, by omega⟩)) := by
      funext j; exact hunpack_eq ⟨j.val, by omega⟩ (hbound j.val j.isLt)
    rw [hfun, partial_scan_some_eq_collect]
  have hcard_col : ∀ (k : ℕ) (hk : k ≤ 64),
      (RO.collect k (fun idx : Fin k => (challenges (replies L i)).1.2 ⟨idx.val, by omega⟩) ∅).card =
        min 21 ((Finset.univ.filter (fun idx : Fin 64 => idx.val < k)).image (challenges (replies L i)).1.2).card := by
    intro k hk
    rw [collect_card_eq_min _ _ ∅ (by simp)]
    congr 2
    ext u
    simp only [Finset.mem_union, Finset.notMem_empty, false_or, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨j, hj⟩ => ⟨⟨j.val, by omega⟩, j.isLt, hj⟩, fun ⟨j, hj, hu⟩ => ⟨⟨j.val, hj⟩, hu⟩⟩
  have hscanBefore : ∀ j : Fin 8, j < st.scan →
      ∃ S, Partial.scan (8 * j.val + 7)
        (fun idx : Fin (8 * j.val + 7) =>
          Partial.unpack (OnlineProof.truncated t (absorbed t (script log) 34) st.scan) ⟨idx.val, by omega⟩)
        ∅ = some S ∧ S.card < 21 := by
    intro j hj
    have hlt64 : 8 * j.val + 7 ≤ 64 := by have := j.isLt; omega
    have hbd : ∀ m < 8 * j.val + 7, m / 8 ≤ st.scan.val := fun m hm => by
      have : j.val < st.scan.val := hj; omega
    refine ⟨RO.collect (8 * j.val + 7) (fun idx : Fin (8 * j.val + 7) => (challenges (replies L i)).1.2 ⟨idx.val, by omega⟩) ∅,
      hprefix_scan (8 * j.val + 7) hlt64 hbd, ?_⟩
    rw [hcard_col _ hlt64]
    -- By minimality of `st.scan` (`earliest`), `j < st.scan` implies `< 21`!
    have hlt21 : ((Finset.univ.filter (fun idx : Fin 64 => idx.val < 8 * j.val + 7)).image (challenges (replies L i)).1.2).card < 21 := by
      by_contra hge
      have h21 : 21 ≤ ((Finset.univ.filter (fun idx : Fin 64 => idx.val < 8 * j.val + 7)).image (challenges (replies L i)).1.2).card := by omega
      let P : Fin 8 → Prop := fun k => 21 ≤ ((Finset.univ.filter (fun idx : Fin 64 => idx.val < 8 * k.val + 7)).image (challenges (replies L i)).1.2).card
      let S := Finset.univ.filter P
      have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h21⟩
      have hne : S.Nonempty := ⟨j, hmem⟩
      have hst_eq : st.scan = S.min' hne :=
        stops_scan_eq e₀ (replies L i) hne
      have hle := Finset.min'_le S j hmem
      rw [← hst_eq] at hle
      exact not_le.mpr hj hle
    omega
  have hscanAt : st.scan.val < 7 →
      ∃ S, Partial.scan (8 * st.scan.val + 7)
        (fun idx : Fin (8 * st.scan.val + 7) =>
          Partial.unpack (OnlineProof.truncated t (absorbed t (script log) 34) st.scan) ⟨idx.val, by omega⟩)
        ∅ = some S ∧ S.card = 21 := by
    intro hlt7
    have hlt64 : 8 * st.scan.val + 7 ≤ 64 := by omega
    have hbd : ∀ m < 8 * st.scan.val + 7, m / 8 ≤ st.scan.val := fun m hm => by omega
    refine ⟨RO.collect (8 * st.scan.val + 7) (fun idx : Fin (8 * st.scan.val + 7) => (challenges (replies L i)).1.2 ⟨idx.val, by omega⟩) ∅,
      hprefix_scan (8 * st.scan.val + 7) hlt64 hbd, ?_⟩
    rw [hcard_col _ hlt64]
    have hge21 : 21 ≤ ((Finset.univ.filter (fun idx : Fin 64 => idx.val < 8 * st.scan.val + 7)).image (challenges (replies L i)).1.2).card :=
      stops_scan_lt7_ge21 e₀ (replies L i) hlt7
    omega
  have hlines : Partial.scan 64 (Partial.unpack (OnlineProof.truncated t (absorbed t (script log) 34) st.scan)) ∅ = some q.val := by
    have hcol : RO.collect 64 (challenges (replies L i)).1.2 ∅ = q.val := (RO.scan_event _ _).mp hq
    by_cases h7 : st.scan.val = 7
    · have hbd : ∀ m < 64, m / 8 ≤ st.scan.val := fun m hm => by omega
      have h1 := hprefix_scan 64 le_rfl hbd
      simpa only [hcol] using h1
    · have hlt7 : st.scan.val < 7 := by have := st.scan.isLt; omega
      let m := 8 * st.scan.val + 7
      have hm_le : m ≤ 64 := by omega
      let f_tr : ℕ → Option Line₁ := fun k =>
        if hk : k < 64 then Partial.unpack (OnlineProof.truncated t (absorbed t (script log) 34) st.scan) ⟨k, hk⟩ else none
      let f_ch : ℕ → Line₁ := fun k =>
        if hk : k < 64 then (challenges (replies L i)).1.2 ⟨k, hk⟩ else (challenges (replies L i)).1.2 ⟨0, by decide⟩
      have hsp := partial_scan_split_nat m (64 - m) f_tr ∅
      have hsp_c := collect_split_nat m (64 - m) f_ch ∅
      obtain ⟨S, hS_eq, hS_card⟩ := hscanAt hlt7
      have hS_col : S = RO.collect m (fun idx : Fin m => (challenges (replies L i)).1.2 ⟨idx.val, by omega⟩) ∅ :=
        Option.some.inj (hS_eq.symm.trans (hprefix_scan m hm_le (fun j hj => by omega)))
      have hrem_scan : ∀ (n : ℕ) (f : Fin n → Option Line₁), Partial.scan n f S = some S := fun n f => by
        cases n with | zero => rfl | succ n' => unfold Partial.scan; rw [ite_eq_left hS_card]
      have hrem_col : ∀ (n : ℕ) (f : Fin n → Line₁), RO.collect n f S = S := fun n f => by
        cases n with | zero => rfl | succ n' => unfold RO.collect; rw [ite_eq_left hS_card]
      have hm64 : m + (64 - m) = 64 := by omega
      have hf_tr_m : (fun k : Fin m => f_tr k.val) =
          (fun idx : Fin m => Partial.unpack (OnlineProof.truncated t (absorbed t (script log) 34) st.scan) ⟨idx.val, by omega⟩) := by
        funext k; dsimp only [f_tr]; rw [dite_eq_left (by omega)]
      have hf_ch_m : (fun k : Fin m => f_ch k.val) =
          (fun idx : Fin m => (challenges (replies L i)).1.2 ⟨idx.val, by omega⟩) := by
        funext k; dsimp only [f_ch]; rw [dite_eq_left (by omega)]
      have h1_mn : Partial.scan (m + (64 - m)) (fun k : Fin (m + (64 - m)) => f_tr k.val) ∅ = some S := by
        rw [hsp, hf_tr_m, hS_eq, Option.bind_some, hrem_scan]
      have h2_mn : RO.collect (m + (64 - m)) (fun k : Fin (m + (64 - m)) => f_ch k.val) ∅ = S := by
        rw [hsp_c, hf_ch_m, ← hS_col, hrem_col]
      have hcast_scan : ∀ {a b : ℕ} (hab : a = b) (g : ℕ → Option Line₁),
          Partial.scan a (fun k : Fin a => g k.val) ∅ = Partial.scan b (fun k : Fin b => g k.val) ∅ := by
        rintro a _ rfl _; rfl
      have hcast_col : ∀ {a b : ℕ} (hab : a = b) (g : ℕ → Line₁),
          RO.collect a (fun k : Fin a => g k.val) ∅ = RO.collect b (fun k : Fin b => g k.val) ∅ := by
        rintro a _ rfl _; rfl
      have h1 : Partial.scan 64 (Partial.unpack (OnlineProof.truncated t (absorbed t (script log) 34) st.scan)) ∅ = some S := by
        have hfn : (fun k : Fin 64 => f_tr k.val) = Partial.unpack (OnlineProof.truncated t (absorbed t (script log) 34) st.scan) := by
          funext k; dsimp only [f_tr]; rw [dite_eq_left k.isLt]
        rw [← hfn, ← hcast_scan hm64 f_tr]; exact h1_mn
      have h2 : RO.collect 64 (challenges (replies L i)).1.2 ∅ = S := by
        have hfn : (fun k : Fin 64 => f_ch k.val) = (challenges (replies L i)).1.2 := by
          funext k; dsimp only [f_ch]; rw [dite_eq_left k.isLt]
        rw [← hfn, ← hcast_col hm64 f_ch]; exact h2_mn
      rw [h1, ← h2, hcol]
  exact ⟨⟨hretry, ⟨q, hlines⟩⟩, hscanBefore, hscanAt⟩

/-- Every `Online.readCoins` call succeeds on `honestTrace H L i` and `honestRecorded`. -/
theorem honest_success
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : live12 e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : verdict12 e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn (H8 H) {k | k ∈ honestKeys (honestL pay valid H s) i}) :
    let L := honestL pay valid H s
    let log := honestRecorded pay valid H s i hlive hverd hinj
    ∀ t : Test, (Online.readCoins bF D₀ pack₀ (honestTrace H L i) log t).isSome := by
  intro L log
  have hClean := honestTrace_cleanTrace pay valid H s i hlive hverd hinj
  have hparse := honest_parseProof_some pay valid H s i hlive hverd hinj
  have hMin := honest_stopsMinimal pay valid H s i hlive hverd hinj
  exact V2.Refine.OnlineProof.reservations_read (cleanTrace_ordered hClean) (cleanTrace_uncontested hClean) hparse hMin.valid D₀ pack₀

/-- Every present unpacked word of `truncated` equals the corresponding model challenge word. -/
theorem honest_unpack_agree
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : live12 e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : verdict12 e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn (H8 H) {k | k ∈ honestKeys (honestL pay valid H s) i}) :
    let L := honestL pay valid H s
    let log := honestRecorded pay valid H s i hlive hverd hinj
    ∀ (idx : Fin 64) (v : Line₁),
      Partial.unpack (OnlineProof.truncated (honestTrace H L i)
        (absorbed (honestTrace H L i) (script log) 34) (Online.stops e₀ (replies L i)).scan) idx = some v →
      v = (challenges (replies L i)).1.2 idx := by
  intro L log
  let st := Online.stops e₀ (replies L i)
  let t := honestTrace H L i
  intro idx v hv
  have hfst : ((finProdFinEquiv (m := 8) (n := 8)).symm idx).1 = ⟨idx.val / 8, by omega⟩ := by
    apply Fin.ext; simp [finProdFinEquiv]
  by_cases hle : idx.val / 8 ≤ st.scan.val
  · have hu := honest_unpack_eq pay valid H s i hlive hverd hinj idx hle
    have hv' := hv
    change Partial.unpack (OnlineProof.truncated (honestTrace H L i)
      (absorbed (honestTrace H L i) (script log) 34) (Online.stops e₀ (replies L i)).scan) idx = some v at hv'
    rw [hu] at hv'
    exact (Option.some.inj hv').symm
  · exfalso
    unfold Partial.unpack at hv
    dsimp only at hv
    rw [hfst] at hv
    dsimp only [OnlineProof.truncated] at hv
    rw [ite_eq_right (by intro h; exact hle h)] at hv
    cases hv


/-- `OnlineV2.ordOf` matches `Wire.indices L i` on all 21 query positions. -/
theorem honest_ordOf_eq
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : live12 e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : verdict12 e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn (H8 H) {k | k ∈ honestKeys (honestL pay valid H s) i})
    (q : Sample) (hq : chooseSet (challenges (replies (honestL pay valid H s) i)).1.2 = some q)
    (k : Fin 21) :
    let L := honestL pay valid H s
    let log := honestRecorded pay valid H s i hlive hverd hinj
    (OnlineV2.ordOf (honestTrace H L i) log q k).val = Wire.indices L i k := by
  intro L log
  let t := honestTrace H L i
  let st := Online.stops e₀ (replies L i)
  have hClean := honestTrace_cleanTrace pay valid H s i hlive hverd hinj
  have hOrd := cleanTrace_ordered hClean
  have hUnc := cleanTrace_uncontested hClean
  have hparse := honest_parseProof_some pay valid H s i hlive hverd hinj
  have hMin := honest_stopsMinimal pay valid H s i hlive hverd hinj
  have hcol : RO.collect 64 (challenges (replies L i)).1.2 ∅ = q.val := (RO.scan_event _ _).mp hq
  -- `probe` agrees with `truncated` on every present word, and `Partial.scan` on `truncated` = `some q.val`!
  obtain ⟨q', hq'⟩ := hMin.valid.lines
  have hq_same := honest_unpack_agree pay valid H s i hlive hverd hinj
  have hq_eq : q' = q := by
    have hext := extend_scan (fun idx v hv => congrArg some (hq_same idx v hv).symm) hq'
    rw [partial_scan_some_eq_collect, hcol] at hext
    exact Subtype.ext (Option.some.inj hext).symm
  subst hq_eq
  -- Convert `Partial.scan 64 ... = some q'.val` to `scanList 64 ... [] = some L_list`
  obtain ⟨L_list, hscan_tr, hnd_L, hfs_L⟩ := partial_scan_implies_scanList 64 _ [] q'.val List.nodup_nil hq'
  -- Extend from `truncated` to `probe` (via `scan_slots`)
  have hscan_probe : scanOrderProbe (probe bF t (script log .queries 0).pos .queries (0 : Fin 1)) = some L_list := by
    apply scanList_extend 64 _ _ [] L_list _ hscan_tr
    intro idx v hv
    unfold Partial.unpack at hv ⊢
    generalize (finProdFinEquiv (m := 8) (n := 8)).symm idx = a at hv ⊢
    dsimp only [OnlineProof.truncated] at hv ⊢
    by_cases hle : a.1 ≤ st.scan
    · rw [ite_eq_left hle] at hv
      rw [scan_slots hOrd hUnc hparse a.1 hle]; exact hv
    · rw [ite_eq_right hle] at hv; cases hv
  -- Extend from `truncated` to total stream `(challenges (replies L i)).1.2`
  have hscan_stream : scanOrderStream (challenges (replies L i)).1.2 = some L_list :=
    scanList_extend 64 _ _ [] L_list (fun idx v hv => congrArg some (hq_same idx v hv).symm) hscan_tr
  -- Compare `L_list` with `scanList_some_eq_pick`!
  have hnil_fs : ([] : List Line₁).toFinset = ∅ := by ext a; simp
  obtain ⟨L_pick, hscan_pick, hlen_pick, _, hpost_pick⟩ :=
    scanList_some_eq_pick 64 21 (challenges (replies L i)).1.2 [] List.nodup_nil (by decide)
      (by simpa only [List.toFinset_nil, hcol] using sample_card q')
  have hL_eq : L_list = L_pick := by
    unfold scanOrderStream at hscan_stream
    exact Option.some.inj (hscan_stream.symm.trans (by convert hscan_pick))
  unfold OnlineV2.ordOf
  rw [scanOrderOrDefault_eq_list _ q' L_list hscan_probe hfs_L k]
  subst hL_eq
  have hp := hpost_pick k
  simp only [List.toFinset_nil] at hp
  simpa only [List.length_nil, Nat.zero_add, Wire.indices, Trial.Lines.sequence] using hp

end V2.Complete9.HonestNK
