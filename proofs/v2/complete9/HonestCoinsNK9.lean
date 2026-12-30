import complete9.HonestLeavesNK9

/-!
# Honest Merkle Authentication (`NodesOrd`) and Exact Coin Agreement

Builds on `HonestRun` to prove:
1. `honestLeaves L i : Leaves Bytes` and `honestLayer L i tr : Layers` satisfy
   `NodesOrd v2Geometry (honestTrace H L i) r ord (Wire.encode L i) (honestLayer L i 0) (honestLayer L i 1) (honestLayer L i 2)`
   for every honest non-aborting attempt `i : Fin 8` under `Set.InjOn (H8 H) {k | k ∈ honestKeys L i}`.
2. Exact coin agreement between `r.w` (`(Online.attempt bF D₀ pack₀ (honestTrace H L i) log success leaves).w`)
   and `replies L i` across all 15 `Test` stages (`copy`, `theta`, `equality`, `mu`, `eta`,
   `masked`, `ood`, `affineBatch`, `kappa`, `fold₀`, `fold₁`, `queries`, `residual`,
   `finalBatch`, `finalRounds`), plus exact `bodies` agreement for every absorbed row.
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
set_option maxHeartbeats 500000

local notation "e₀" => V2.Cost2.v2EquivF_comp
local notation "bF" => V2.Refine.OnlineProof.basisF
local notation "D₀" => v2Geometry
local notation "pack₀" => V2.Refine.OnlineProof.v2Packing v2Geometry
local notation "mEx" => Record.excluded
local instance : NeZero (2 * V2.Sound.N - 1) := ⟨by decide⟩

attribute [local irreducible] V2.Cost2.v2EquivF_comp V2.Refine.OnlineProof.basisF
  ReorderNK.logOfNK V2.Coupling.NK.R3.Stop12.log12 RealArithInstanceNK.realArithNK Online.stops
  Wire.Attempted.coeffWitness Helper3NK.rustActOfNK V2.Coupling.NK.Fifteen.bundle
  honestReq honestW honestL honestMerkleKeys honestTranscriptKeys honestKeys honestTrace

/-! ### 2. Exact coin and body agreement between `Online.attempt` and `replies L i` -/

/-- Table check: the length of a frame header equals the dropped prefix of `payload`. -/
private theorem prefix_len_aux :
    ∀ r : ℕ, r < 56 → ∀ (tag : Bytes) (n : ℕ), Exchange.shape r = some (tag, n) →
      32 + 2 + tag.length + 4 = if (stageOf r).1.ctorIdx ≤ Test.ood.ctorIdx then 39 else 38 := by
  intro r hr tag n hsh
  interval_cases r <;>
    (unfold Exchange.shape at hsh; simp at hsh; try (obtain ⟨rfl, rfl⟩ := hsh; simp [stageOf, Test.ctorIdx]))

private theorem prefix_len_of_shape (r : ℕ) (tag : Bytes) (n : ℕ)
    (hsh : Exchange.shape r = some (tag, n)) :
    32 + 2 + tag.length + 4 = if (stageOf r).1.ctorIdx ≤ Test.ood.ctorIdx then 39 else 38 := by
  have hr_lt : r < 56 := by
    by_contra hge
    unfold Exchange.shape at hsh
    split at hsh
    · omega
    · split at hsh
      · omega
      · split at hsh
        · omega
        · split at hsh
          · omega
          · split at hsh
            · omega
            · split at hsh
              · omega
              · split at hsh <;> first | omega | (cases hsh)
  exact prefix_len_aux r hr_lt tag n hsh

private theorem drop_frame (o tag body : Bytes) (r n d : ℕ) (ho : o.length = 32)
    (hd : 32 + 2 + tag.length + 4 = d) :
    List.drop d (o ++ [(0 : UInt8), (160 + r).toUInt8] ++ tag ++ le32 n ++ body) = body := by
  subst hd
  have hl : (o ++ [(0 : UInt8), (160 + r).toUInt8] ++ tag ++ le32 n).length = 32 + 2 + tag.length + 4 := by
    simp [ho, le32]; omega
  exact List.drop_left' hl

private theorem rawP_parent (R : Fin 245 → Digest) (n : ℕ) (a : Fin 245) (pf : n < 245) (h : n = a.val) :
    R ⟨n, pf⟩ = R a := congrArg R (Fin.ext h)

/-- Exact `bodies` agreement on every absorbed row `r ∈ Sequential.rows` with stage `(stg, k)`. -/
theorem honest_bodies_eq
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : live12 e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : verdict12 e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn (H8 H) {k | k ∈ honestKeys (honestL pay valid H s) i})
    (r : ℕ) (sl : Fin 245) (hsl_m : sl ∈ producerSlotList (Online.stops e₀ (replies (honestL pay valid H s) i)).scan)
    (hop : operation (Online.stops e₀ (replies (honestL pay valid H s) i)) sl.val = .absorb r)
    (tag : Bytes) (n : ℕ) (hsh : Exchange.shape r = some (tag, n))
    (har : (stageOf r).2 < arity (stageOf r).1) :
    let req := honestReq pay valid
    let W := honestW pay valid H s
    let L := honestL pay valid H s
    let log := honestRecorded pay valid H s i hlive hverd hinj
    bodies (honestTrace H L i) (script log) (stageOf r).1 (stageOf r).2 = Online.body req W L i r n := by
  intro req W L log
  have hsc := (honestRecorded_script_row pay valid H s i hlive hverd hinj r sl hsl_m hop).2.1
  have ha := producerSlots_sub_active _ sl (producerSlotList_isProducer _ sl hsl_m)
  have hts := transcript_key_shape pay valid H s i hlive hverd sl ha
  dsimp only at hts; rw [hop] at hts
  obtain ⟨_, tag', n', hsh', ek, _⟩ := hts
  rw [hsh] at hsh'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsh')
  unfold bodies payload
  rw [ite_eq_left har, hsc, ek]
  exact drop_frame _ tag _ r n _ (by simp [octets]) (prefix_len_of_shape r tag n hsh)

private theorem outsideDraw_eq : ∀ (n : ℕ) (f : Fin n → Digest) (lst : Fin n),
    (∀ j ≤ lst, RO.reduce e₀ (f j) ∈ mEx ↔ j < lst) →
    ∃ h : RO.reduce e₀ (f lst) ∉ mEx,
      RO.outsideDraw mEx (RO.reduce e₀) n f = some ⟨RO.reduce e₀ (f lst), h⟩
  | 0, _, lst, _ => Fin.elim0 lst
  | n + 1, f, lst, htest => by
    have h0 := htest 0 (Fin.zero_le _)
    rw [RO.outsideDraw]
    by_cases hm : RO.reduce e₀ (f 0) ∈ mEx
    · rw [dif_pos hm]
      cases lst using Fin.cases with
      | zero => exact absurd (h0.mp hm) (lt_irrefl _)
      | succ j =>
        exact outsideDraw_eq n (Fin.tail f) j (fun m hm' => by
          simpa [Fin.tail, Fin.succ_lt_succ_iff] using htest m.succ (Fin.succ_le_succ_iff.mpr hm'))
    · rw [dif_neg hm]
      have hl : lst = 0 := by
        by_contra hne; exact hm (h0.mpr (Fin.pos_iff_ne_zero.mpr hne))
      subst hl
      exact ⟨hm, rfl⟩

private theorem circles_val (c : Fin 3 → Fin 16 → Digest) (z : Fin 3 ↪ Outside mEx)
    (hz : circles e₀ c = some z) (k : Fin 3) (lst : Fin 16)
    (htest : ∀ j ≤ lst, RO.reduce e₀ (c k j) ∈ mEx ↔ j < lst) :
    (z k).val = RO.reduce e₀ (c k lst) := by
  obtain ⟨h, hd⟩ := outsideDraw_eq 16 (c k) lst htest
  unfold circles RO.triple at hz
  split at hz
  · rename_i hex
    have hzz := Option.some.inj hz
    have spec := hex.choose_spec k
    rw [hd, hzz] at spec
    exact (congrArg Subtype.val (Option.some.inj spec)).symm
  · cases hz

theorem points_t_eq (R : Prefix) (z : Fin 3 ↪ Outside mEx)
    (hz : circles e₀ (challenges R).1.1 = some z) (k : Fin 3) :
    (Wire.points e₀ (challenges R)).t k = (z k).val := by
  unfold Wire.points Trial.pointsOf; dsimp only
  show ((circles e₀ (challenges R).1.1).map (fun t => (t k).val)).getD 0 = (z k).val
  rw [hz]; rfl

private theorem ood_coord (R : Prefix) (z : Fin 3 ↪ Outside mEx)
    (hz : circles e₀ (challenges R).1.1 = some z) (k : Fin 3) (lst : Fin 16)
    (htest : ∀ j ≤ lst, RO.reduce e₀ (R ⟨83 + 16 * k.val + j.val, by have := k.isLt; have := j.isLt; omega⟩) ∈ mEx ↔ j < lst) :
    (Wire.points e₀ (challenges R)).t k =
      RO.reduce e₀ (R ⟨83 + 16 * k.val + lst.val, by have := k.isLt; have := lst.isLt; omega⟩) := by
  have hpt : (Wire.points e₀ (challenges R)).t k = (z k).val := points_t_eq R z hz k
  rw [hpt]
  exact circles_val ((challenges R).1.1) z hz k lst htest

section helpers
variable (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : live12 e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : verdict12 e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn (H8 H) {k | k ∈ honestKeys (honestL pay valid H s) i})
include hlive hverd hinj

/-- The digest absorbed at row `r` is the reply of the absorbing slot. -/
theorem honest_absorbed (r : ℕ) (sl : Fin 245)
    (hsl_m : sl ∈ producerSlotList (Online.stops e₀ (replies (honestL pay valid H s) i)).scan)
    (hop : operation (Online.stops e₀ (replies (honestL pay valid H s) i)) sl.val = .absorb r) :
    absorbed (honestTrace H (honestL pay valid H s) i)
      (script (honestRecorded pay valid H s i hlive hverd hinj)) r =
      replies (honestL pay valid H s) i sl := by
  have hsc := (honestRecorded_script_row pay valid H s i hlive hverd hinj r sl hsl_m hop).1
  unfold absorbed absorbPos
  rw [hsc]
  exact (honestTrace_output_slot H _ i sl _).trans
    (active_slot_key_and_reply pay valid H s i hlive hverd sl
      (producerSlots_sub_active _ sl (producerSlotList_isProducer _ sl hsl_m))).2.2.symm

omit hinj in
/-- Lookup of an active slot's key returns its reply. -/
theorem honest_slot_lookup (sl : Fin 245)
    (ha : slotActive (Online.stops e₀ (replies (honestL pay valid H s) i)) sl = true) :
    (honestTrace H (honestL pay valid H s) i).lookup (Wire.keyAt (honestL pay valid H s) (.inr (i, sl))) =
      some (replies (honestL pay valid H s) i sl) := by
  have hmem : Wire.keyAt (honestL pay valid H s) (.inr (i, sl)) ∈ honestKeys (honestL pay valid H s) i := by
    rw [← honestKeys_slotPos _ i sl ha]; exact List.getElem_mem _
  rw [honestTrace_lookup H _ i hmem]
  exact congrArg some (active_slot_key_and_reply pay valid H s i hlive hverd sl ha).2.2.symm

/-- The retry word `(k, j)` of the out-of-domain draw is the reply of slot `83 + 16 k + j`. -/
theorem honest_retry_word (k : Fin 3) (j : Fin 16)
    (hj : j.val ≤ ((Online.stops e₀ (replies (honestL pay valid H s) i)).outside k).val) :
    retryWord (honestTrace H (honestL pay valid H s) i)
      (absorbed (honestTrace H (honestL pay valid H s) i)
        (script (honestRecorded pay valid H s i hlive hverd hinj)) 27) k j =
      some (replies (honestL pay valid H s) i ⟨83 + 16 * k.val + j.val, by omega⟩) := by
  have habs := honest_absorbed pay valid H s i hlive hverd hinj 27 ⟨82, by decide⟩
    (List.mem_append_left _ (List.mem_append_left _ (by decide))) (by simp [operation])
  rw [habs]
  have hop : operation (Online.stops e₀ (replies (honestL pay valid H s) i)) (83 + 16 * k.val + j.val) =
      .readAt [1, k.val.toUInt8, j.val.toUInt8] := op_ood _ hj
  have ha : slotActive (Online.stops e₀ (replies (honestL pay valid H s) i))
      ⟨83 + 16 * k.val + j.val, by omega⟩ = true := by
    unfold slotActive; rw [hop]
  have hsh := transcript_key_shape pay valid H s i hlive hverd ⟨83 + 16 * k.val + j.val, by omega⟩ ha
  dsimp only at hsh; rw [hop] at hsh
  obtain ⟨_, hk, _, _⟩ := hsh
  have hp82 : parentAt (Online.stops e₀ (replies (honestL pay valid H s) i)) (83 + 16 * k.val + j.val) = 82 :=
    parent_ood _ (by omega) (by have := k.isLt; have := j.isLt; omega)
  rw [rawP_parent (replies (honestL pay valid H s) i) _ ⟨82, by decide⟩ _ hp82] at hk
  unfold retryWord
  rw [← hk]
  exact honest_slot_lookup pay valid H s i hlive hverd _ ha

end helpers

/-- The value of a read slot `sl'` (`readAt (1 :: tail)`) hanging off an absorb slot `sl` of row `r`. -/
theorem honest_probe_read
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : live12 e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : verdict12 e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn (H8 H) {k | k ∈ honestKeys (honestL pay valid H s) i})
    (r : ℕ) (hr : r ∈ Sequential.rows) (sl : Fin 245)
    (hsl_m : sl ∈ producerSlotList (Online.stops e₀ (replies (honestL pay valid H s) i)).scan)
    (hop : operation (Online.stops e₀ (replies (honestL pay valid H s) i)) sl.val = .absorb r)
    (sl' : Fin 245) (tail : Bytes) (htail : tail.length ≤ 2)
    (hop1 : operation (Online.stops e₀ (replies (honestL pay valid H s) i)) sl'.val = .readAt (1 :: tail))
    (hp1 : parentAt (Online.stops e₀ (replies (honestL pay valid H s) i)) sl'.val = sl.val)
    (stg : Test) (k : Fin (v2 bF stg).count) (j : Fin (width stg))
    (haddr : slot bF r (1 :: tail) 0 = some ⟨stg, k, j⟩) :
    let L := honestL pay valid H s
    let log := honestRecorded pay valid H s i hlive hverd hinj
    let t := honestTrace H L i
    probe bF t (startPos (script log) r) stg k j = some (replies L i sl') := by
  intro L log t
  have hClean := honestTrace_cleanTrace pay valid H s i hlive hverd hinj
  have hOrd := cleanTrace_ordered hClean
  have hUnc := cleanTrace_uncontested hClean
  have hparse := honest_parseProof_some pay valid H s i hlive hverd hinj
  have ha1 : slotActive (Online.stops e₀ (replies L i)) sl' = true := by
    unfold slotActive; rw [hop1]
  have hsh1 := transcript_key_shape pay valid H s i hlive hverd sl' ha1
  dsimp only at hsh1; rw [hop1] at hsh1
  obtain ⟨_, hk1, _, _⟩ := hsh1
  rw [rawP_parent (replies L i) _ sl _ hp1] at hk1
  have hmem : Wire.keyAt L (.inr (i, sl')) ∈ honestKeys L i := by
    rw [← honestKeys_slotPos L i sl' ha1]; exact List.getElem_mem _
  have hlu1 : t.lookup (octets (replies L i sl) ++ 1 :: tail) = some (replies L i sl') := by
    rw [← hk1, honestTrace_lookup H L i hmem]
    exact congrArg some (active_slot_key_and_reply pay valid H s i hlive hverd sl' ha1).2.2.symm
  have habs : absorbed t (script log) r = replies L i sl := by
    have hsc := (honestRecorded_script_row pay valid H s i hlive hverd hinj r sl hsl_m hop).1
    unfold absorbed absorbPos
    rw [hsc]
    exact (honestTrace_output_slot H L i sl _).trans
      (active_slot_key_and_reply pay valid H s i hlive hverd sl
        (producerSlots_sub_active _ sl (producerSlotList_isProducer _ sl hsl_m))).2.2.symm
  obtain ⟨o, _⟩ := row_origin hOrd log hparse hr
  exact read_at hOrd hUnc (at_first o) (by decide) htail haddr (by rw [habs]; exact hlu1)


private theorem stageOf_copy {r : ℕ} (h : r ≤ 3) : (stageOf r).1 = .copy := by
  unfold stageOf; rw [ite_eq_left h]
private theorem stageOf_equality {r : ℕ} (h : 5 ≤ r ∧ r ≤ 14) : (stageOf r).1 = .equality := by
  unfold stageOf; rw [ite_eq_right (by omega), ite_eq_left h]
private theorem stageOf_masked {r : ℕ} (h : 17 ≤ r ∧ r ≤ 26) : (stageOf r).1 = .masked := by
  unfold stageOf; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
private theorem stageOf_final {r : ℕ} (h : 50 ≤ r ∧ r ≤ 55) : (stageOf r).1 = .finalRounds := by
  unfold stageOf; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
private theorem startPos_copy {Q : ℕ} (b : Script Q) {r : ℕ} (h : r ≤ 3) :
    startPos b r = (b .copy 0).pos := by
  unfold startPos; rw [ite_eq_left h]
private theorem startPos_equality {Q : ℕ} (b : Script Q) {r : ℕ} (h : 5 ≤ r ∧ r ≤ 14) :
    startPos b r = (b .equality 0).pos := by
  unfold startPos; rw [ite_eq_right (by omega), ite_eq_left h]
private theorem startPos_masked {Q : ℕ} (b : Script Q) (m : ℕ) (h : m < 10) :
    startPos b (17 + m) = (b .masked m).pos := by
  unfold startPos stageOf
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega)]
  simp
private theorem startPos_final {Q : ℕ} (b : Script Q) (m : ℕ) (h : m < 6) :
    startPos b (50 + m) = (b .finalRounds m).pos := by
  unfold startPos stageOf
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  simp

private theorem startPos_mid {Q : ℕ} (b : Script Q) {r : ℕ} (h1 : ¬ r ≤ 3) (h2 : ¬ (5 ≤ r ∧ r ≤ 14)) :
    startPos b r = (b (stageOf r).1 (stageOf r).2).pos := by
  unfold startPos; rw [ite_eq_right h1, ite_eq_right h2]

private theorem scalar_of_slot (rawP : Prefix) (sl : Fin 245) (n : ℕ) (h : sl.val = n) :
    RO.reduce e₀ (rawP sl) = scalar e₀ rawP n := by
  subst h; unfold scalar
  rw [show Fin.ofNat 245 sl.val = sl from Fin.ext (Nat.mod_eq_of_lt sl.isLt)]

private theorem ordinary_lt10 (k : Fin 22) (h : k.val < 10) : (Forest.Derivation.Extended.Schedule.ordinary k).val = 53 + 3 * k.val := by
  unfold Forest.Derivation.Extended.Schedule.ordinary; simp [h]

private theorem pts_x (R : Prefix) (m : Fin 10) :
    (Wire.points e₀ (challenges R)).x m = RO.reduce e₀ (R (Forest.Derivation.Extended.Schedule.ordinary ⟨m.val, by omega⟩)) := rfl

private theorem pts_kappa (R : Prefix) :
    (Wire.points e₀ (challenges R)).kappa = RO.reduce e₀ (R (Forest.Derivation.Extended.Schedule.ordinary ⟨10, by omega⟩)) := rfl

private theorem pts_alpha (R : Prefix) :
    (Wire.points e₀ (challenges R)).alpha =
      algebraMap F G (RO.reduce e₀ (R (Forest.Derivation.Extended.Schedule.ordinary ⟨11, by omega⟩))) +
        AdjoinRoot.root (quadratic F) * algebraMap F G (RO.reduce e₀ (R (Forest.Derivation.Extended.Schedule.ordinary ⟨12, by omega⟩))) := rfl

private theorem pts_beta (R : Prefix) :
    (Wire.points e₀ (challenges R)).beta =
      algebraMap F G (RO.reduce e₀ (R (Forest.Derivation.Extended.Schedule.ordinary ⟨13, by omega⟩))) +
        AdjoinRoot.root (quadratic F) * algebraMap F G (RO.reduce e₀ (R (Forest.Derivation.Extended.Schedule.ordinary ⟨14, by omega⟩))) := rfl
theorem pts_g_eq (R : Prefix) (b : Fin 3) :
    (Wire.points e₀ (challenges R)).g b =
      Concrete.unpack (scalar e₀ R (186 + 2 * b.val), scalar e₀ R (187 + 2 * b.val)) := by
  have h1 : (Wire.points e₀ (challenges R)).g b =
      algebraMap F G (RO.reduce e₀ (R (Forest.Derivation.Extended.Schedule.ordinary ⟨2 * (7 + b.val) + 1, by omega⟩))) +
        AdjoinRoot.root (quadratic F) * algebraMap F G
          (RO.reduce e₀ (R (Forest.Derivation.Extended.Schedule.ordinary ⟨2 * (7 + b.val) + 1 + 1, by omega⟩))) := rfl
  have o1 : (Forest.Derivation.Extended.Schedule.ordinary ⟨2 * (7 + b.val) + 1, by omega⟩).val = 186 + 2 * b.val := by
    unfold Forest.Derivation.Extended.Schedule.ordinary
    have := b.isLt
    simp only [show ¬ (2 * (7 + b.val) + 1 < 10) by omega, show ¬ (2 * (7 + b.val) + 1 = 10) by omega,
      show ¬ (2 * (7 + b.val) + 1 < 13) by omega, show ¬ (2 * (7 + b.val) + 1 < 15) by omega,
      show 2 * (7 + b.val) + 1 < 21 by omega, if_true, if_false]
    omega
  have o2 : (Forest.Derivation.Extended.Schedule.ordinary ⟨2 * (7 + b.val) + 1 + 1, by omega⟩).val = 187 + 2 * b.val := by
    unfold Forest.Derivation.Extended.Schedule.ordinary
    have := b.isLt
    simp only [show ¬ (2 * (7 + b.val) + 1 + 1 < 10) by omega, show ¬ (2 * (7 + b.val) + 1 + 1 = 10) by omega,
      show ¬ (2 * (7 + b.val) + 1 + 1 < 13) by omega, show ¬ (2 * (7 + b.val) + 1 + 1 < 15) by omega,
      show 2 * (7 + b.val) + 1 + 1 < 21 by omega, if_true, if_false]
    omega
  rw [h1, scalar_of_slot R _ _ o1, scalar_of_slot R _ _ o2]
  unfold Concrete.unpack Concrete.pair; simp [mul_comm, Algebra.smul_def]

/-- Exact coin values of `r.w` for all 15 `Test` stages on the honest attempt. -/
theorem honest_coins_eq
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : live12 e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : verdict12 e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn (H8 H) {k | k ∈ honestKeys (honestL pay valid H s) i}) :
    let L := honestL pay valid H s
    let rawP := replies L i
    let pts := Wire.points e₀ (challenges rawP)
    let log := honestRecorded pay valid H s i hlive hverd hinj
    let succ := honest_success pay valid H s i hlive hverd hinj
    let r := Online.attempt bF D₀ pack₀ (honestTrace H L i) log succ (honestLeaves L i)
    r.w .copy = ((scalar e₀ rawP 2, scalar e₀ rawP 5), (scalar e₀ rawP 8, scalar e₀ rawP 11)) ∧
    r.w .theta = scalar e₀ rawP 14 ∧
    (∀ m : Fin 10, (r.w .equality : Fin 10 → F) m = scalar e₀ rawP (17 + 3 * m.val)) ∧
    r.w .mu = scalar e₀ rawP 47 ∧
    r.w .eta = scalar e₀ rawP 50 ∧
    (∀ m : Fin 10, (r.w .masked : Fin 10 → F) m = pts.x m) ∧
    (let o := IOP.points D₀ mEx r.w; o = (pts.t 0, pts.t 1, pts.t 2)) ∧
    (∀ j : Fin 29, (r.w .affineBatch : Coeff G) j =
      if h : j.val < 26 then Wire.mixers e₀ rawP ⟨j.val + 1, by omega⟩
      else unpack (scalar e₀ rawP (134 + 2 * j.val), scalar e₀ rawP (135 + 2 * j.val))) ∧
    r.w .kappa = pts.kappa ∧
    r.w .fold₀ = pts.alpha ∧
    r.w .fold₁ = pts.beta ∧
    r.w .residual = scalar e₀ rawP 222 ∧
    r.w .finalBatch = scalar e₀ rawP 225 ∧
    (∀ m : Fin 6, (r.w .finalRounds : Fin 6 → F) m = scalar e₀ rawP (228 + 3 * m.val)) := by
  intro L rawP pts log succ r
  let t := honestTrace H L i
  let st := Online.stops e₀ rawP
  have hClean := honestTrace_cleanTrace pay valid H s i hlive hverd hinj
  have hOrd := cleanTrace_ordered hClean
  have hUnc := cleanTrace_uncontested hClean
  have hparse := honest_parseProof_some pay valid H s i hlive hverd hinj
  have hMin := honest_stopsMinimal pay valid H s i hlive hverd hinj
  have hr_exec := Online.execution bF D₀ pack₀ t log succ (honestLeaves L i)
  have hscalar : ∀ (sl : Fin 245), RO.reduce bF (rawP sl) = scalar e₀ rawP sl.val := fun sl => by
    rw [← reduce_e0_eq_basisF]; unfold scalar
    have hfin : Fin.ofNat 245 sl.val = sl := Fin.ext (Nat.mod_eq_of_lt sl.isLt)
    rw [hfin]
  have haddr' : ∀ (r_row : ℕ) (sfx : Bytes) (stg : Test) (k : Fin (v2 bF stg).count) (j : Fin (width stg)),
      (stageOf r_row).1 = stg → Exchange.position r_row sfx 0 = some (k.val, j.val) →
      slot bF r_row sfx 0 = some ⟨stg, k, j⟩ := fun r_row sfx stg k j h1 h2 => addr_eq bF k j h1 h2
  have haddr : ∀ (r_row : ℕ) (stg : Test) (k : Fin (v2 bF stg).count) (j : Fin (width stg)),
      (stageOf r_row).1 = stg → Exchange.position r_row [1] 0 = some (k.val, j.val) →
      slot bF r_row [1] 0 = some ⟨stg, k, j⟩ := fun r_row stg k j h1 h2 => haddr' r_row [1] stg k j h1 h2
  have hunpack_pair : ∀ (a b : F),
      algebraMap F G a + AdjoinRoot.root (quadratic F) * algebraMap F G b = Concrete.unpack (a, b) := fun a b => by
    unfold Concrete.unpack Concrete.pair; simp [mul_comm, Algebra.smul_def]
  have hlo : ∀ (m : ℕ) (hm : m < 27) (stg : Test) (k : Fin (v2 bF stg).count) (j : Fin (width stg)),
      slot bF m [1] 0 = some ⟨stg, k, j⟩ →
      probe bF t (startPos (script log) m) stg k j = some (rawP ⟨2 + 3 * m, by omega⟩) :=
    fun m hm stg k j ha =>
      honest_probe_read pay valid H s i hlive hverd hinj m (mem_rows_lt27 hm) ⟨1 + 3 * m, by omega⟩
        (List.mem_append_left _ (List.mem_append_left _ (mem_producerPrefix_triple (by omega))))
        (op_lo_absorb st hm) ⟨2 + 3 * m, by omega⟩ [] (by simp) (op_lo_read1 st hm)
        (parent_lo_1 st hm) stg k j ha
  -- 1. `.copy`
  have hw_copy : r.w .copy = ((scalar e₀ rawP 2, scalar e₀ rawP 5), (scalar e₀ rawP 8, scalar e₀ rawP 11)) := by
    have hg : readStream bF t (script log .copy 0).pos .copy ((pack₀ .copy).symm (r.w .copy)) :=
      hr_exec.groups .copy (by decide) (by decide)
    have hc : ∀ k : Fin 4, (pack₀ .copy).symm (r.w .copy) k = scalar e₀ rawP (2 + 3 * k.val) := fun k => by
      obtain ⟨y, hy, hred⟩ := hg k
      have hp := hlo k.val (by omega) .copy k (0 : Fin 1) (haddr k.val .copy k (0 : Fin 1) (stageOf_copy (by omega)) (by fin_cases k <;> rfl))
      rw [startPos_copy _ (by omega)] at hp
      rw [← hred, Option.some.inj (hy.symm.trans hp), hscalar]
    have heq := congrArg (pack₀ .copy) (funext hc)
    rw [Equiv.apply_symm_apply] at heq
    exact heq
  -- 2. `.theta`
  have hw_theta : r.w .theta = scalar e₀ rawP 14 := by
    have hg : readStream bF t (script log .theta 0).pos .theta ((pack₀ .theta).symm (r.w .theta)) :=
      hr_exec.groups .theta (by decide) (by decide)
    obtain ⟨y, hy, hred⟩ := hg (0 : Fin 1)
    have hp := hlo 4 (by decide) .theta (0 : Fin 1) (0 : Fin 1) (haddr 4 .theta (0 : Fin 1) (0 : Fin 1) rfl rfl)
    rw [startPos_mid _ (by decide) (by decide)] at hp
    change probe bF t (script log (stageOf 4).1 (stageOf 4).2).pos _ _ _ = _ at hp
    rw [show stageOf 4 = (.theta, 0) from rfl] at hp
    have hq : r.w .theta = RO.reduce bF y := hred.symm
    rw [hq, Option.some.inj (hy.symm.trans hp), hscalar]
  -- 3. `.equality`
  have hw_eq : ∀ m : Fin 10, (r.w .equality : Fin 10 → F) m = scalar e₀ rawP (17 + 3 * m.val) := fun m => by
    have hg : readStream bF t (script log .equality 0).pos .equality ((pack₀ .equality).symm (r.w .equality)) :=
      hr_exec.groups .equality (by decide) (by decide)
    obtain ⟨y, hy, hred⟩ := hg m
    have hp := hlo (5 + m.val) (by omega) .equality m (0 : Fin 1)
      (haddr (5 + m.val) .equality m (0 : Fin 1) (stageOf_equality (by omega)) (by fin_cases m <;> rfl))
    rw [startPos_equality _ (by omega)] at hp
    have hq : (r.w .equality : Fin 10 → F) m = RO.reduce bF y := hred.symm
    rw [hq, Option.some.inj (hy.symm.trans hp), hscalar]
    simp only [show 2 + 3 * (5 + m.val) = 17 + 3 * m.val by omega]
  -- 4. `.mu`
  have hw_mu : r.w .mu = scalar e₀ rawP 47 := by
    have hg : readStream bF t (script log .mu 0).pos .mu ((pack₀ .mu).symm (r.w .mu)) :=
      hr_exec.groups .mu (by decide) (by decide)
    obtain ⟨y, hy, hred⟩ := hg (0 : Fin 1)
    have hp := hlo 15 (by decide) .mu (0 : Fin 1) (0 : Fin 1) (haddr 15 .mu (0 : Fin 1) (0 : Fin 1) rfl rfl)
    rw [startPos_mid _ (by decide) (by decide)] at hp
    change probe bF t (script log (stageOf 15).1 (stageOf 15).2).pos _ _ _ = _ at hp
    rw [show stageOf 15 = (.mu, 0) from rfl] at hp
    have hq : r.w .mu = RO.reduce bF y := hred.symm
    rw [hq, Option.some.inj (hy.symm.trans hp), hscalar]
  -- 5. `.eta`
  have hw_eta : r.w .eta = scalar e₀ rawP 50 := by
    have hg : readStream bF t (script log .eta 0).pos .eta ((pack₀ .eta).symm (r.w .eta)) :=
      hr_exec.groups .eta (by decide) (by decide)
    obtain ⟨y, hy, hred⟩ := hg (0 : Fin 1)
    have hp := hlo 16 (by decide) .eta (0 : Fin 1) (0 : Fin 1) (haddr 16 .eta (0 : Fin 1) (0 : Fin 1) rfl rfl)
    rw [startPos_mid _ (by decide) (by decide)] at hp
    change probe bF t (script log (stageOf 16).1 (stageOf 16).2).pos _ _ _ = _ at hp
    rw [show stageOf 16 = (.eta, 0) from rfl] at hp
    have hq : r.w .eta = RO.reduce bF y := hred.symm
    rw [hq, Option.some.inj (hy.symm.trans hp), hscalar]
  -- 6. `.masked`
  have hw_masked : ∀ m : Fin 10, (r.w .masked : Fin 10 → F) m = pts.x m := fun m => by
    obtain ⟨y, hy, hred⟩ := hr_exec.semanticWords m
    have hp := hlo (17 + m.val) (by omega) .masked m (0 : Fin 1)
      (haddr (17 + m.val) .masked m (0 : Fin 1) (stageOf_masked (by omega)) (by fin_cases m <;> rfl))
    rw [startPos_masked _ _ m.isLt] at hp
    rw [← hred, Option.some.inj (hy.symm.trans hp), hscalar]
    have hx := pts_x rawP m
    rw [hx, scalar_of_slot rawP (Forest.Derivation.Extended.Schedule.ordinary ⟨m.val, by omega⟩) (53 + 3 * m.val) (ordinary_lt10 _ m.isLt)]
    change scalar e₀ rawP (2 + 3 * (17 + m.val)) = _
    rw [show 2 + 3 * (17 + m.val) = 53 + 3 * m.val by omega]
  -- 9. `.kappa`
  have hw_kappa : r.w .kappa = pts.kappa := by
    have hg : readStream bF t (script log .kappa 0).pos .kappa ((pack₀ .kappa).symm (r.w .kappa)) :=
      hr_exec.groups .kappa (by decide) (by decide)
    obtain ⟨y, hy, hred⟩ := hg (0 : Fin 1)
    have hp := honest_probe_read pay valid H s i hlive hverd hinj 31 (by decide) ⟨193, by decide⟩
      (List.mem_append_left _ (List.mem_append_left _ (by decide)))
      (by simp [operation, tripleAt]) ⟨194, by decide⟩ [] (by simp) (by simp [operation, tripleAt])
      (by simp [parentAt, middleAt]) .kappa (0 : Fin 1) (0 : Fin 1)
      (haddr 31 .kappa (0 : Fin 1) (0 : Fin 1) rfl rfl)
    dsimp only at hp
    rw [startPos_mid _ (by decide) (by decide)] at hp
    change probe bF t (script log (stageOf 31).1 (stageOf 31).2).pos _ _ _ = _ at hp
    rw [show stageOf 31 = (.kappa, 0) from rfl] at hp
    have hq : r.w .kappa = RO.reduce bF y := hred.symm
    rw [hq, Option.some.inj (hy.symm.trans hp), hscalar]
    have hk := pts_kappa rawP
    rw [hk, scalar_of_slot rawP (Forest.Derivation.Extended.Schedule.ordinary ⟨10, by omega⟩) 194 (by unfold Forest.Derivation.Extended.Schedule.ordinary; simp)]
  -- 10. `.fold₀`
  have hw_fold0 : r.w .fold₀ = pts.alpha := by
    have hg : readStream bF t (script log .fold₀ 0).pos .fold₀ ((pack₀ .fold₀).symm (r.w .fold₀)) :=
      hr_exec.groups .fold₀ (by decide) (by decide)
    have hf0 : ∀ b : Fin 2, (pack₀ .fold₀).symm (r.w .fold₀) b = scalar e₀ rawP (197 + b.val) := fun b => by
      obtain ⟨y, hy, hred⟩ := hg b
      have hp := honest_probe_read pay valid H s i hlive hverd hinj 32 (by decide) ⟨196, by decide⟩
        (List.mem_append_left _ (List.mem_append_left _ (by decide)))
        (by simp [operation, foldAt]) ⟨197 + b.val, by omega⟩ [b.val.toUInt8] (by simp)
        (by fin_cases b <;> simp [operation, foldAt]) (by fin_cases b <;> simp [parentAt, middleAt])
        .fold₀ b (0 : Fin 1) (haddr' 32 [1, b.val.toUInt8] .fold₀ b (0 : Fin 1) rfl (by fin_cases b <;> rfl))
      dsimp only at hp
      rw [startPos_mid _ (by decide) (by decide)] at hp
      change probe bF t (script log (stageOf 32).1 (stageOf 32).2).pos _ _ _ = _ at hp
      rw [show stageOf 32 = (.fold₀, 0) from rfl] at hp
      rw [← hred, Option.some.inj (hy.symm.trans hp), hscalar]
    have hrew : r.w .fold₀ = pack₀ .fold₀ ((pack₀ .fold₀).symm (r.w .fold₀)) :=
      (Equiv.apply_symm_apply _ _).symm
    rw [hrew]
    refine (v2Packing_fold₀ D₀ _).trans ?_
    rw [hf0 0, hf0 1]
    have ha := pts_alpha rawP
    rw [ha, scalar_of_slot rawP (Forest.Derivation.Extended.Schedule.ordinary ⟨11, by omega⟩) 197 (by unfold Forest.Derivation.Extended.Schedule.ordinary; simp),
      scalar_of_slot rawP (Forest.Derivation.Extended.Schedule.ordinary ⟨12, by omega⟩) 198 (by unfold Forest.Derivation.Extended.Schedule.ordinary; simp)]
    rfl
  -- 11. `.fold₁`
  have hw_fold1 : r.w .fold₁ = pts.beta := by
    have hg : readStream bF t (script log .fold₁ 0).pos .fold₁ ((pack₀ .fold₁).symm (r.w .fold₁)) :=
      hr_exec.groups .fold₁ (by decide) (by decide)
    have hf1 : ∀ b : Fin 2, (pack₀ .fold₁).symm (r.w .fold₁) b = scalar e₀ rawP (201 + b.val) := fun b => by
      obtain ⟨y, hy, hred⟩ := hg b
      have hp := honest_probe_read pay valid H s i hlive hverd hinj 33 (by decide) ⟨200, by decide⟩
        (List.mem_append_left _ (List.mem_append_left _ (by decide)))
        (by simp [operation, foldAt]) ⟨201 + b.val, by omega⟩ [b.val.toUInt8] (by simp)
        (by fin_cases b <;> simp [operation, foldAt]) (by fin_cases b <;> simp [parentAt, middleAt])
        .fold₁ b (0 : Fin 1) (haddr' 33 [1, b.val.toUInt8] .fold₁ b (0 : Fin 1) rfl (by fin_cases b <;> rfl))
      dsimp only at hp
      rw [startPos_mid _ (by decide) (by decide)] at hp
      change probe bF t (script log (stageOf 33).1 (stageOf 33).2).pos _ _ _ = _ at hp
      rw [show stageOf 33 = (.fold₁, 0) from rfl] at hp
      rw [← hred, Option.some.inj (hy.symm.trans hp), hscalar]
    have hrew : r.w .fold₁ = pack₀ .fold₁ ((pack₀ .fold₁).symm (r.w .fold₁)) :=
      (Equiv.apply_symm_apply _ _).symm
    rw [hrew]
    refine (v2Packing_fold₁ D₀ _).trans ?_
    rw [hf1 0, hf1 1]
    have hb := pts_beta rawP
    rw [hb, scalar_of_slot rawP (Forest.Derivation.Extended.Schedule.ordinary ⟨13, by omega⟩) 201 (by unfold Forest.Derivation.Extended.Schedule.ordinary; simp),
      scalar_of_slot rawP (Forest.Derivation.Extended.Schedule.ordinary ⟨14, by omega⟩) 202 (by unfold Forest.Derivation.Extended.Schedule.ordinary; simp)]
    rfl
  -- 12. `.residual`
  have hw_res : r.w .residual = scalar e₀ rawP 222 := by
    have hg : readStream bF t (script log .residual 0).pos .residual ((pack₀ .residual).symm (r.w .residual)) :=
      hr_exec.groups .residual (by decide) (by decide)
    obtain ⟨y, hy, hred⟩ := hg (0 : Fin 1)
    have hp := honest_probe_read pay valid H s i hlive hverd hinj 35 (by decide) ⟨221, by decide⟩
      (List.mem_append_right _ (by decide))
      (by simp [operation, tripleAt]) ⟨222, by decide⟩ [] (by simp) (by simp [operation, tripleAt])
      (by simp [parentAt, endAt]) .residual (0 : Fin 1) (0 : Fin 1)
      (haddr 35 .residual (0 : Fin 1) (0 : Fin 1) rfl rfl)
    dsimp only at hp
    rw [startPos_mid _ (by decide) (by decide)] at hp
    change probe bF t (script log (stageOf 35).1 (stageOf 35).2).pos _ _ _ = _ at hp
    rw [show stageOf 35 = (.residual, 0) from rfl] at hp
    have hq : r.w .residual = RO.reduce bF y := hred.symm
    rw [hq, Option.some.inj (hy.symm.trans hp), hscalar]
  -- 13. `.finalBatch`
  have hw_fb : r.w .finalBatch = scalar e₀ rawP 225 := by
    have hg : readStream bF t (script log .finalBatch 0).pos .finalBatch ((pack₀ .finalBatch).symm (r.w .finalBatch)) :=
      hr_exec.groups .finalBatch (by decide) (by decide)
    obtain ⟨y, hy, hred⟩ := hg (0 : Fin 1)
    have hp := honest_probe_read pay valid H s i hlive hverd hinj 49 (by decide) ⟨224, by decide⟩
      (List.mem_append_right _ (by decide))
      (by simp [operation, tripleAt]) ⟨225, by decide⟩ [] (by simp) (by simp [operation, tripleAt])
      (by simp [parentAt, endAt]) .finalBatch (0 : Fin 1) (0 : Fin 1)
      (haddr 49 .finalBatch (0 : Fin 1) (0 : Fin 1) rfl rfl)
    dsimp only at hp
    rw [startPos_mid _ (by decide) (by decide)] at hp
    change probe bF t (script log (stageOf 49).1 (stageOf 49).2).pos _ _ _ = _ at hp
    rw [show stageOf 49 = (.finalBatch, 0) from rfl] at hp
    have hq : r.w .finalBatch = RO.reduce bF y := hred.symm
    rw [hq, Option.some.inj (hy.symm.trans hp), hscalar]
  -- 14. `.finalRounds`
  have hw_fr : ∀ m : Fin 6, (r.w .finalRounds : Fin 6 → F) m = scalar e₀ rawP (228 + 3 * m.val) := fun m => by
    obtain ⟨y, hy, hred⟩ := hr_exec.finalWords m
    have hmem : (⟨227 + 3 * m.val, by omega⟩ : Fin 245) ∈ producerSuffix := by
      have h := mem_producerSuffix_final (k := m.val + 1) (by omega)
      convert h using 2; omega
    have hrow : 50 + m.val ∈ Sequential.rows := by
      have h := mem_rows_final (m := m.val + 1) (by omega)
      rwa [show 49 + (m.val + 1) = 50 + m.val by omega] at h
    have hop0 : operation st (227 + 3 * m.val) = .absorb (50 + m.val) := by
      have h := op_final_absorb st (m.val + 1)
      rwa [show 224 + 3 * (m.val + 1) = 227 + 3 * m.val by omega,
        show 49 + (m.val + 1) = 50 + m.val by omega] at h
    have hop1 : operation st (228 + 3 * m.val) = .readAt [1] := by
      have h := op_final_read1 st (m.val + 1)
      rwa [show 225 + 3 * (m.val + 1) = 228 + 3 * m.val by omega] at h
    have hpar : parentAt st (228 + 3 * m.val) = 227 + 3 * m.val := by
      have h := parent_final_1 st (m.val + 1)
      rwa [show 225 + 3 * (m.val + 1) = 228 + 3 * m.val by omega,
        show 224 + 3 * (m.val + 1) = 227 + 3 * m.val by omega] at h
    have hp := honest_probe_read pay valid H s i hlive hverd hinj (50 + m.val) hrow
      ⟨227 + 3 * m.val, by omega⟩ (List.mem_append_right _ hmem) hop0
      ⟨228 + 3 * m.val, by omega⟩ [] (by simp) hop1 hpar .finalRounds m (0 : Fin 1)
      (haddr (50 + m.val) .finalRounds m (0 : Fin 1) (stageOf_final (by omega)) (by fin_cases m <;> rfl))
    dsimp only at hp
    rw [startPos_final _ _ m.isLt] at hp
    rw [← hred, Option.some.inj (hy.symm.trans hp), hscalar]
  -- 7. `.ood`
  have hw_ood : IOP.points D₀ mEx r.w = (pts.t 0, pts.t 1, pts.t 2) := by
    have hg : readStream bF t (script log .ood 0).pos .ood ((pack₀ .ood).symm (r.w .ood)) :=
      hr_exec.groups .ood (by decide) (by decide)
    obtain ⟨hcirc, _, _⟩ := verdict_inr_some_parts L i hverd
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hcirc
    have hcoord : ∀ k : Fin 3, ((pack₀ .ood).symm (r.w .ood) k).val = pts.t k := fun k => by
      have hgk := hg k
      have htest : ∀ j ≤ st.outside k, ∃ y, probe bF t (script log .ood 0).pos .ood k j = some y ∧
          (RO.reduce bF y ∈ mEx ↔ j < st.outside k) := fun j hj => by
        rw [retry_slots hOrd hUnc hparse k j hj]
        exact hMin.valid.retry k j hj
      obtain ⟨u, hu, hnot, hout⟩ := retry_result (e := bF)
        (probe bF t (script log .ood 0).pos .ood k) (st.outside k) htest
      have hsub : (pack₀ .ood).symm (r.w .ood) k = ⟨RO.reduce bF u, hnot⟩ :=
        Option.some.inj (hgk.symm.trans hout)
      have hu' : u = rawP ⟨83 + 16 * k.val + (st.outside k).val,
          by have := k.isLt; have := (st.outside k).isLt; omega⟩ := by
        rw [retry_slots hOrd hUnc hparse k (st.outside k) le_rfl,
          honest_retry_word pay valid H s i hlive hverd hinj k (st.outside k) le_rfl] at hu
        exact (Option.some.inj hu).symm
      have hcv := ood_coord rawP z hz k (st.outside k) (fun j hj => by
        obtain ⟨v, hv, hiff⟩ := hMin.valid.retry k j hj
        rw [honest_retry_word pay valid H s i hlive hverd hinj k j hj] at hv
        have hveq := Option.some.inj hv
        rw [← reduce_e0_eq_basisF, ← hveq] at hiff
        exact hiff)
      rw [hsub]
      change RO.reduce bF u = _
      rw [hcv, hu', ← reduce_e0_eq_basisF]
    have hw : r.w .ood = ((pack₀ .ood).symm (r.w .ood) (0 : Fin 3), (pack₀ .ood).symm (r.w .ood) (1 : Fin 3),
        (pack₀ .ood).symm (r.w .ood) (2 : Fin 3)) :=
      (Equiv.apply_symm_apply (pack₀ .ood) (r.w .ood)).symm
    unfold IOP.points
    dsimp only
    rw [hw]
    exact Prod.ext (hcoord 0) (Prod.ext (hcoord 1) (hcoord 2))
  -- 8. `.affineBatch`
  have hw_aff : ∀ j : Fin 29, (r.w .affineBatch : Coeff G) j =
      if h : j.val < 26 then Wire.mixers e₀ rawP ⟨j.val + 1, by omega⟩
      else Concrete.unpack (scalar e₀ rawP (134 + 2 * j.val), scalar e₀ rawP (135 + 2 * j.val)) := fun j => by
    have hg : readStream bF t (script log .affineBatch 0).pos .affineBatch
        ((pack₀ .affineBatch).symm (r.w .affineBatch)) :=
      hr_exec.groups .affineBatch (by decide) (by decide)
    have hslot : ∀ k : Fin 58, (pack₀ .affineBatch).symm (r.w .affineBatch) k =
        scalar e₀ rawP (134 + k.val) := fun k => by
      obtain ⟨y, hy, hred⟩ := hg k
      have hop' : operation st (134 + k.val) =
          .readAt (1 :: [(k.val / 2 + 1).toUInt8, (k.val % 2).toUInt8]) := by
        have h1 := op_affine st (k := ⟨k.val / 2, by omega⟩) (b := ⟨k.val % 2, by omega⟩)
        rwa [show 134 + 2 * (k.val / 2) + k.val % 2 = 134 + k.val by omega] at h1
      have adr : Exchange.position 30 [1, (k.val / 2 + 1).toUInt8, (k.val % 2).toUInt8] 0 =
          some (k.val, ((0 : Fin 1) : ℕ)) := by
        simp only [Exchange.position, show ¬ (30 : ℕ) = 27 by decide, ↓reduceIte,
          UInt8.toNat_ofNat_of_lt' (show k.val / 2 + 1 < 256 by omega),
          UInt8.toNat_ofNat_of_lt' (show k.val % 2 < 256 by omega)]
        rw [ite_eq_left ⟨trivial, by omega, by omega⟩]
        simp only [Nat.add_sub_cancel]
        rw [show 2 * (k.val / 2) + k.val % 2 = k.val by omega]
        rfl
      have hp := honest_probe_read pay valid H s i hlive hverd hinj 30 (by decide) ⟨133, by decide⟩
        (List.mem_append_left _ (List.mem_append_left _ (by decide)))
        (by simp [operation]) ⟨134 + k.val, by omega⟩ [(k.val / 2 + 1).toUInt8, (k.val % 2).toUInt8]
        (by simp) hop' (parent_affine st (n := 134 + k.val) (by omega) (by have := k.isLt; omega)) .affineBatch k (0 : Fin 1)
        (haddr' 30 (1 :: [(k.val / 2 + 1).toUInt8, (k.val % 2).toUInt8]) .affineBatch k (0 : Fin 1) rfl adr)
      dsimp only at hp
      rw [startPos_mid _ (by decide) (by decide)] at hp
      change probe bF t (script log (stageOf 30).1 (stageOf 30).2).pos _ _ _ = _ at hp
      rw [show stageOf 30 = (.affineBatch, 0) from rfl] at hp
      rw [← hred, Option.some.inj (hy.symm.trans hp), hscalar]
    have hrew : (r.w .affineBatch : Coeff G) j =
        pack₀ .affineBatch ((pack₀ .affineBatch).symm (r.w .affineBatch)) j := by
      rw [Equiv.apply_symm_apply]
    rw [hrew]
    refine (v2Packing_affine D₀ _ j).trans ?_
    rw [hslot ⟨2 * j.val, by omega⟩, hslot ⟨2 * j.val + 1, by omega⟩, hunpack_pair]
    by_cases h26 : j.val < 26
    · rw [dite_eq_left h26]; unfold Wire.mixers
      rw [ite_eq_right (by simp : ¬ (⟨j.val + 1, by omega⟩ : Fin 27).val = 0)]
      simp only [show 132 + 2 * (j.val + 1) = 134 + 2 * j.val by omega,
        show 133 + 2 * (j.val + 1) = 134 + (2 * j.val + 1) by omega]
    · rw [dite_eq_right h26]
      simp only [show 134 + (2 * j.val + 1) = 135 + 2 * j.val by omega]
  exact ⟨hw_copy, hw_theta, hw_eq, hw_mu, hw_eta, hw_masked, hw_ood, hw_aff,
    hw_kappa, hw_fold0, hw_fold1, hw_res, hw_fb, hw_fr⟩

end V2.Complete9.HonestNK
