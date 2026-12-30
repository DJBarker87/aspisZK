import complete9.HonestMerkleGenNK9
import complete9.HonestRootsNK9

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

/-- All Merkle path keys are in `honestMerkleKeys`. -/
theorem path_mem_keys (L : Online.Log) (i : Fin 8) (tr : Fin 3) (k : Fin 21) (d : Fin 22) :
    Wire.keyAt L (.inl ((i, tr), Fin.ofNat (2 * V2.Sound.N - 1)
      ((V2.Sound.N + Online.location tr (Wire.indices L i k)) / 2 ^ d.val - 1))) ∈
      honestKeys L i := by
  unfold honestKeys
  refine List.mem_append_left _ ?_
  unfold honestMerkleKeys
  rw [List.mem_dedup]
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨tr, k, d, rfl⟩

theorem siblings_perm (u : Locations) (σ : Fin 21 ≃ Fin 21) (a : Layers) :
    siblings (fun j => u (σ j)) a = siblings u a := by
  have h : ∀ n, Run.active (fun j => u (σ j)) n = Run.active u n := fun n => by
    ext m
    simp only [Run.active, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ => ⟨σ j, hj⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, by simpa using hj⟩⟩
  unfold siblings
  simp only [h]

/-- `NodesOrd` holds on `honestTrace H L i` and `Wire.encode L i` with `honestLeaves` and `honestLayer`. -/
theorem honest_nodesOrd
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : live12 e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : verdict12 e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn (H8 H) {k | k ∈ honestKeys (honestL pay valid H s) i}) :
    let L := honestL pay valid H s
    let log := honestRecorded pay valid H s i hlive hverd hinj
    let succ := honest_success pay valid H s i hlive hverd hinj
    let r := Online.attempt bF D₀ pack₀ (honestTrace H L i) log succ (honestLeaves L i)
    let ord := OnlineV2.ordOf (honestTrace H L i) log (r.w .queries)
    NodesOrd D₀ (honestTrace H L i) r ord (Wire.encode L i)
      (honestLayer L i 0) (honestLayer L i 1) (honestLayer L i 2) := by
  intro L log succ r ord
  obtain ⟨_, q, hq⟩ := verdict_inr_some_parts L i hverd
  have hwq : r.w .queries = q := honest_w_queries pay valid H s i hlive hverd hinj q hq
  have hord_k : ∀ k : Fin 21, indexOrd D₀ mEx r.w ord k = Wire.indices L i k := fun k => by
    unfold indexOrd ord
    have h1 := honest_ordOf_eq pay valid H s i hlive hverd hinj q hq k
    dsimp only at h1
    cases hwq
    exact h1
  obtain ⟨hsem, hfold, hcert, ha, hb, hc, hm0, hm1, hm2, _⟩ :=
    honest_encode_segment_lengths pay valid H s i hlive hverd
  have mnk := merkle_node_key_and_reply pay valid H s i hlive hverd
  have hpar : ∀ (tr : Fin 3) (a : Forest.Parent),
      Wire.keyAt L (.inl ((i, tr), Forest.Derivation.Extended.vertex (.inr a))) =
        branch (answer L (.inl ((i, tr), Forest.left a))) (answer L (.inl ((i, tr), Forest.right a))) :=
    fun tr a => by rw [(mnk tr _).2.1, Online.parent]
  have hleafK : ∀ (tr : Fin 3) (loc : ℕ), loc < V2.Sound.N → ∃ R : Bytes,
      Wire.keyAt L (.inl ((i, tr), Fin.ofNat (2 * V2.Sound.N - 1) (V2.Sound.N + loc - 1))) =
        [0x10, Forest.tag (i, tr)] ++ R ∧ R.length = Forest.width (i, tr) + 32 := fun tr loc hu => by
    rw [(mnk tr _).2.1]
    unfold Online.treeKey
    rw [vertex_symm_leaf loc hu]
    exact ⟨_, rfl, by simp [octets]⟩
  have hleaf : ∀ (tr : Fin 3) (k : Fin 21), Wire.heap L i tr
      (V2.Sound.N + Online.location tr (Wire.indices L i k)) =
      [0x10, Forest.tag (i, tr)] ++ Wire.dataAt L i k tr := fun tr k => by
    obtain ⟨R, hR, _⟩ := hleafK tr _ (location_lt_N tr (Wire.indices L i k))
    unfold Wire.dataAt
    have : Wire.heap L i tr (V2.Sound.N + Online.location tr (Wire.indices L i k)) =
        [0x10, Forest.tag (i, tr)] ++ R := hR
    rw [this]; simp
  have hleafshape : ∀ (tr : Fin 3) (k : Fin 21), leaf (Wire.keyAt L (.inl ((i, tr),
      Fin.ofNat (2 * V2.Sound.N - 1) (V2.Sound.N + Online.location tr (Wire.indices L i k) - 1)))) :=
    fun tr k => by
    obtain ⟨R, hR, hl⟩ := hleafK tr _ (location_lt_N tr (Wire.indices L i k))
    rw [hR]
    fin_cases tr <;> simp [Exchange.leaf, Forest.tag, Forest.width, hl] at hl ⊢ <;> simp [hl]
  have hpath : ∀ (tr : Fin 3) (k : Fin 21) (d : Fin 22),
      (Wire.keyAt L (.inl ((i, tr), Fin.ofNat (2 * V2.Sound.N - 1)
          ((V2.Sound.N + Online.location tr (Wire.indices L i k)) / 2 ^ d.val - 1))),
       answer L (.inl ((i, tr), Fin.ofNat (2 * V2.Sound.N - 1)
          ((V2.Sound.N + Online.location tr (Wire.indices L i k)) / 2 ^ d.val - 1)))) ∈
        honestTrace H L i := fun tr k d => by
    rw [honestTrace_mem_iff]
    exact ⟨path_mem_keys L i tr k d, (mnk tr _).2.2.trans (congrArg (H8 H) (mnk tr _).2.1.symm)⟩
  let x := Wire.encode L i
  let t := honestTrace H L i
  let perm := (IOP.order (r.w .queries)).trans ord.symm
  have hidx_eq : ∀ j : Fin 21, Wire.indices L i (perm j) = IOP.index D₀ mEx r.w j := fun j => by
    rw [← hord_k (perm j)]; unfold indexOrd IOP.index perm
    exact congrArg Subtype.val (Equiv.apply_symm_apply ord (IOP.order (r.w .queries) j))
  have hopen := openingsAt_eq L i hsem hfold ha hb hc hleaf
  have hmerge : ∀ (tr : Fin 3) (data : Fin 21 → Bytes),
      (∀ j, data j = Wire.heap L i tr (V2.Sound.N + Online.location tr (IOP.index D₀ mEx r.w j))) →
      Merge t (fun j => Online.location tr (IOP.index D₀ mEx r.w j)) data (root L i tr)
        (honestLayer L i tr) := fun tr data hdata =>
    merge_gen L i t hpar hpath hleafshape tr (fun j => Online.location tr (IOP.index D₀ mEx r.w j)) data
      (fun j => ⟨perm j, by rw [hidx_eq j]⟩) (fun j => (hdata j).trans rfl)
  have hsib : ∀ tr : Fin 3, siblings (fun j => Online.location tr (IOP.index D₀ mEx r.w j))
      (honestLayer L i tr) = Wire.missing L i tr := fun tr => by
    have hf : (fun j => Online.location tr (IOP.index D₀ mEx r.w j)) =
        fun j => (fun m => Online.location tr (Wire.indices L i m)) (perm j) :=
      funext fun j => by dsimp only; rw [hidx_eq j]
    rw [← sib_gen L i hpar tr, hf]
    exact siblings_perm (fun m => Online.location tr (Wire.indices L i m)) perm _
  have hroot0_eq : (r.script .copy 0).root = root L i 0 :=
    honestRecorded_copy0_root pay valid H s i hlive hverd hinj
  have hroot1_eq : (r.script .theta 0).root = root L i 1 := by
    have h := (honestRecorded_script_row pay valid H s i hlive hverd hinj 4 ⟨13, by decide⟩
      (by unfold producerSlotList; apply List.mem_append_left; apply List.mem_append_left; decide)
      (by unfold operation; simp [tripleAt])).2.2
    rw [show stageOf 4 = (.theta, 0) from rfl, if_pos rfl] at h
    exact h
  have hroot2_eq : (r.script .fold₁ 0).root = root L i 2 := by
    have h := (honestRecorded_script_row pay valid H s i hlive hverd hinj 33 ⟨200, by decide⟩
      (by unfold producerSlotList; apply List.mem_append_left; apply List.mem_append_left; decide)
      (by unfold operation; simp [foldAt])).2.2
    rw [show stageOf 33 = (.fold₁, 0) from rfl, if_neg (by decide), if_pos rfl] at h
    exact h
  have hdat : ∀ (tr : Fin 3) (j : Fin 21),
      Wire.heap L i tr (V2.Sound.N + Online.location tr (IOP.index D₀ mEx r.w j)) =
        Wire.heap L i tr (V2.Sound.N + Online.location tr (Wire.indices L i (perm j))) :=
    fun tr j => by rw [hidx_eq j]
  have hab := area_gen L i hsem hfold hcert ha hb hc hm0 hm1 hm2
  refine ⟨fun k => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [hord_k k, hopen k]; rfl
  · rw [hroot0_eq]
    exact hmerge 0 _ (fun j => by rw [hopen (perm j), hidx_eq j])
  · rw [hroot1_eq]
    exact hmerge 1 _ (fun j => by rw [hopen (perm j), hidx_eq j])
  · rw [hroot2_eq]
    exact hmerge 2 _ (fun j => by rw [hopen (perm j), hidx_eq j])
  · refine ⟨?_, ?_, ?_⟩
    · rw [hroot0_eq]; unfold slice Wire.encode; simp only [List.append_assoc]
      rw [List.drop_left' (by decide : Wire.headerBytes.length = 16), List.take_left' (by simp [octets])]
    · rw [hroot1_eq]; exact honest_root1_slice pay valid H s i hlive hverd hinj
    · rw [hroot2_eq]; exact honest_root2_slice pay valid H s i hlive hverd hinj
  · have hs0 : siblings (loc D₀ r) (honestLayer L i 0) = Wire.missing L i 0 := hsib 0
    have hs1 : siblings (loc D₀ r) (honestLayer L i 1) = Wire.missing L i 1 := hsib 1
    have hs2 : siblings (foldedLoc D₀ r) (honestLayer L i 2) = Wire.missing L i 2 := hsib 2
    rw [hs0, hs1, hs2]
    exact hab
  · intro k f
    rw [hord_k k, hint_word L i hsem hfold hcert ha hb hc hm0 hm1 hm2 k f]
    refine ⟨ZMod.val_lt _, ?_⟩
    rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ (V2.Sound.Geom.run_divisor_ne_zero _ f)]

end V2.Complete9.HonestNK
