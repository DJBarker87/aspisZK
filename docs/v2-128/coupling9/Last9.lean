import Cut9
import Used9
noncomputable section
namespace V2.Coupling.R3.Scan
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine4 f5w24_verify
open ZK3 ZK3.Honest ZK3.Hybrid.Lazy ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 320000
attribute [local irreducible] Online.body Online.next MultiRho3.logOf
  TranscriptF5.queries
local notation "e₀" => Cost2.v2EquivF_comp

private theorem count (n : ℕ) (xs acc : List U32) (ok : acc.Nodup) (le : acc.length ≤ 21) :
    (scanList n xs acc).length = 21 ↔ 21 ≤ (acc.toFinset ∪ (xs.take n).toFinset).card := by
  induction n generalizing xs acc with
  | zero =>
    simp only [scanList,List.take_zero,List.toFinset_nil,Finset.union_empty,List.toFinset_card_of_nodup ok]
    omega
  | succ n ih =>
    cases xs with
    | nil =>
      simp only [scanList,List.take_nil,List.toFinset_nil,Finset.union_empty,List.toFinset_card_of_nodup ok]
      omega
    | cons a xs =>
      rw [scanList,List.take_succ_cons,List.toFinset_cons]
      split
      next h =>
        exact iff_of_true h ((le_of_eq ((List.toFinset_card_of_nodup ok).trans h).symm).trans
          (Finset.card_le_card Finset.subset_union_left))
      next h =>
        by_cases ha : a ∈ acc
        · rw [ite_eq_left ha,ih _ _ ok le,Finset.union_insert,Finset.insert_eq_of_mem]
          exact Finset.mem_union_left _ (List.mem_toFinset.mpr ha)
        · have nd : (acc ++ [a]).Nodup := List.nodup_append.mpr
            ⟨ok,by simp,fun y hy z hz eq => ha ((eq.trans (List.mem_singleton.mp hz)) ▸ hy)⟩
          rw [ite_eq_right ha,ih _ _ nd (by rw [List.length_append,List.length_singleton]; omega)]
          simp [Finset.union_insert,Finset.insert_union]

private theorem cut (f : Fin 64 → Line₁) (n : ℕ) :
    (scanList n ((List.ofFn f).map lineIndex) []).length = 21 ↔
      21 ≤ ((Finset.univ.filter (fun i : Fin 64 => i.val < n)).image f).card := by
  rw [count n _ _ List.nodup_nil (by decide),List.toFinset_nil,Finset.empty_union]
  let s := Finset.univ.filter (fun i : Fin 64 => i.val < n)
  have eq : (((List.ofFn f).map lineIndex).take n).toFinset = (s.image f).image lineIndex := by
    ext a
    simp only [List.mem_toFinset,List.mem_iff_getElem,List.length_take,List.length_map,List.length_ofFn,
      List.getElem_take,List.getElem_map,List.getElem_ofFn,Finset.mem_image,s,Finset.mem_filter,
      Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,h,eq⟩
      exact ⟨f ⟨j,by omega⟩,⟨⟨j,by omega⟩,by simp only; omega,rfl⟩,eq⟩
    · rintro ⟨_,⟨j,h,rfl⟩,rfl⟩
      exact ⟨j.val,by omega,rfl⟩
  rw [eq,Finset.card_image_of_injective _ lineIndex.injective]

open Wire.TrialHash in
theorem lastBlock (e : Fin orderF ≃ F) (x : Prefix) (O : Bytes → Block) (d : Block)
    (matchWord : ∀ k : Fin 8, k ≤ (stops e x).scan →
      x (number (.inr (.inl k))) = fill O d (number (.inr (.inl k))))
    (last : Fin 8)
    (tests : ∀ j, j+1 ≤ last.val+1 → j+1 < 8 →
      ((scanList (8*j+7) (queryOutputs O 8 d) []).length = 21 ↔ last.val+1 = j+1)) :
    last = (stops e x).scan := by
  have rule (j : Fin 8) (le : j ≤ last) (lt : j.val < 7) (read : j ≤ (stops e x).scan) :
      scanned x j ↔ last.val = j.val := by
    have h := tests j.val (by omega) (by omega)
    rw [outputs9 O d _ (wordAt O d),cut,Nat.succ.injEq] at h
    have same : (Finset.univ.filter (fun i : Fin 64 => i.val < 8*j.val+7)).image
        (challenges x).1.2 = (Finset.univ.filter (fun i : Fin 64 => i.val < 8*j.val+7)).image
        (challenges (fill O d)).1.2 := by
      apply Finset.image_congr
      intro k hk
      have bound := (Finset.mem_filter.mp hk).2
      exact Wire.wordEq _ _ k (matchWord _ (le_trans (show Wire.block k ≤ j from
        (show k.val/8 ≤ j.val by omega)) read))
    unfold scanned
    rw [same]; exact h
  rcases lt_trichotomy last (stops e x).scan with lt | eq | gt
  · have h := (rule last le_rfl (by omega) lt.le).mpr rfl
    exact False.elim (lt.not_ge (earliestLe (scanned x) last h))
  · exact eq
  · exact Fin.ext ((rule (stops e x).scan gt.le (by omega) le_rfl).mp (Wire.stoppedEarly (scanned x) last gt))

variable (H : MultiRho3.Hash) (c : Request) (w : Coins) (l : Log) (i : Fin 8)
  (law : ∀ b, l b = (Online.next e₀ c w l b).map (fun k => (k,H k)))
  (hl : live e₀ w l i) (circle : circles e₀ (challenges (replies l i)).1.1 ≠ none)
local notation "x₀" => (replies l i)
local notation "O" => (Coupling.block ∘ H)
include law hl circle

variable (st : TranscriptF5 Unit) (data : Slice U8) (state : value st.state = replies l i 203)
  (msg : bytes data.val = Online.body c w l i 34 2560) (len : data.val.length = 2560)
local notation "d₀" => (O (transcriptAbsorbKey st.state 34#u8 data))
include state msg len in
theorem exactQuery :
    let k := (stops e₀ x₀).scan
    let result : core.result.Result QueryKeys verifier.Error → Prop := match chooseSet (challenges x₀).1.2 with
      | none => fun r => r = .Err .Transcript
      | some _ => fun r => ∃ u : QueryKeys, r = .Ok u ∧
          u.val = List.ofFn (fun j => lineIndex (Wire.indices l i j))
    value (queryAfterBlocks O (k.val+1) d₀) = Schedule8.parentKey l i 221 ∧
    ∃ r, TranscriptF5.queries (pureDigest32 O) st 34#u8 data =
      .ok (r,{st with state := queryAfterBlocks O (k.val+1) d₀}) ∧ result r := by
  intro k result
  constructor
  · rw [← cursor H c w l i law hl circle st data state msg len _ le_rfl]
    rw [Schedule8.parentKey,dite_eq_right (by decide : ¬(221 : Fin 245).val = 0)]
    apply congrArg (replies l i)
    apply Fin.ext
    change (position (k.val+1)).val = 206+2*k.val
    rw [position,Fin.val_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨u,v,last,run,tests⟩ := cut9 (pureDigest32 O) O st (pureDigest32_spec _) 34#u8 data (by omega)
  have eq := lastBlock e₀ x₀ O d₀ (used H c w l i law hl circle st data state msg len) last tests
  rw [eq] at run
  refine ⟨_,run,?_⟩
  have out := query H c w l i law hl circle st data state msg len
  dsimp only [result] at *
  cases h : chooseSet (challenges x₀).1.2 with
  | none =>
    rw [h] at out
    exact congrArg Prod.fst (Result.ok_injective (run.symm.trans out))
  | some q =>
    rw [h] at out
    obtain ⟨y,_,hy,order⟩ := out
    exact ⟨y,congrArg Prod.fst (Result.ok_injective (run.symm.trans hy)),order⟩

#print axioms count
#print axioms cut
#print axioms lastBlock
#print axioms exactQuery
end V2.Coupling.R3.Scan
