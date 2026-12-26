import Words9
import Live7
noncomputable section
namespace V2.Coupling.R3.Scan
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine4 f5w24_verify
open ZK3 ZK3.Honest ZK3.Hybrid.Lazy ZK3.Campaign.Seeded.Online
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 380000
attribute [local irreducible] queryOutputs queryAfterBlocks RO.collect
  scanList Trial.Lines.pick TranscriptF5.queries

private theorem size (n : ℕ) (x : Fin n → Line₁) (a : List Line₁) (ha : a.Nodup) :
    (scanList n ((List.ofFn x).map lineIndex) (a.map lineIndex)).length =
      (RO.collect n x a.toFinset).card := by
  induction n generalizing a with
  | zero => simp [scanList,RO.collect,List.toFinset_card_of_nodup ha]
  | succ n ih =>
    rw [List.ofFn_succ,List.map_cons,scanList,RO.collect,List.length_map,
      List.toFinset_card_of_nodup ha]
    split
    · rw [List.length_map,List.toFinset_card_of_nodup ha]
    simp only [List.mem_map_of_injective lineIndex.injective]
    by_cases h : x 0 ∈ a
    · erw [ite_eq_left h,ih (Fin.tail x) _ ha]
      congr 2
      ext y
      simp only [Finset.mem_insert,List.mem_toFinset]
      exact ⟨Or.inr,fun k => k.elim (fun e => e.symm ▸ h) id⟩
    · rw [ite_eq_right h]
      have nd : (a ++ [x 0]).Nodup := List.nodup_append.mpr
        ⟨ha,by simp,fun y hy z hz eq => h ((eq.trans (List.mem_singleton.mp hz)) ▸ hy)⟩
      have step := ih (Fin.tail x) _ nd
      rw [List.map_append,List.map_singleton] at step
      erw [step]
      congr 2
      ext y
      simp only [Finset.mem_insert,List.mem_toFinset,List.mem_append,List.mem_singleton]
      exact or_comm

variable (O : Bytes → Block) (d : Block)
def fill : Prefix := fun j => value (O (octets (value (queryAfterBlocks O ((j.val-205)/2) d)) ++ [1]))

theorem atBlock (b : Fin 8) : fill O d (number (.inr (.inl b))) =
    value (O (octets (value (queryAfterBlocks O b.val d)) ++ [1])) := by
  simp only [fill,number,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem wordAt (b w : Fin 8) :
    (challenges (fill O d)).1.2 (finProdFinEquiv (m := 8) (n := 8) (b,w)) =
    (Exchange.word.symm ((finFunctionFinEquiv (m := 2^32) (n := 8)).symm
      (value (O (octets (value (queryAfterBlocks O b.val d)) ++ [1]))) w)).1 := by
  rw [← atBlock O d b]
  let k := finProdFinEquiv (m := 8) (n := 8) (b,w)
  change (Exchange.word.symm ((finFunctionFinEquiv (m := 2^32) (n := 8)).symm
    (fill O d (number (.inr (.inl (finProdFinEquiv.symm k : Fin 8 × Fin 8).1))))
    (finProdFinEquiv.symm k : Fin 8 × Fin 8).2)).1 = _
  rw [show (finProdFinEquiv.symm k : Fin 8 × Fin 8) = (b,w) from Equiv.symm_apply_apply _ _]

variable {B : Type} (inst : aspis_core.digest.Digest32 B) (st : TranscriptF5 B)
  (spec : DigestSpec inst st.hash O) (r : U8) (data : Slice U8) (small : data.val.length < 2^32)
  (e : Fin orderF ≃ F) (l : Log) (i : Fin 8)
local notation "d₀" => (O (transcriptAbsorbKey st.state r data))
local notation "x₀" => (replies l i)
local notation "f₀" => (fill O d₀)

include spec small in
theorem decision (used : ∀ k : Fin 8, k ≤ (stops e x₀).scan →
    x₀ (number (.inr (.inl k))) = f₀ (number (.inr (.inl k)))) :
    let run := TranscriptF5.queries inst st r data
    match chooseSet (challenges x₀).1.2 with
    | none => run = .ok (.Err .Transcript,{st with state := queryAfterBlocks O 8 d₀})
    | some _ => ∃ u : QueryKeys, ∃ last : Fin 8,
        run = .ok (.Ok u,{st with state := queryAfterBlocks O (last.val+1) d₀}) ∧
        u.val = List.ofFn (fun j => lineIndex (Wire.indices l i j)) := by
  have eq := Wire.scanStable e x₀ f₀ used
  dsimp only
  cases hs : chooseSet (challenges x₀).1.2 with
  | some q =>
    have ord := Wire.Joint.sequenceStable e x₀ f₀ (by rw [hs]; simp) used
    obtain ⟨u,last,run,order⟩ := queries_eq_wire_indices inst O st spec r data small
      (challenges f₀).1.2 (wordAt O _) q (eq.symm.trans hs)
    refine ⟨u,last,run,?_⟩
    simp only [Wire.indices,ord]
    exact order
  | none =>
    obtain ⟨u,v,last,run,hg,stop,_,scan⟩ := transcript_queries_refines inst O st spec r data small
    have full : chooseSet (challenges f₀).1.2 = none := eq.symm.trans hs
    have short : v.val ≠ 21 := by
      have n := size 64 (challenges f₀).1.2 [] List.nodup_nil
      rw [List.map_nil,List.toFinset_nil,← outputs9 O d₀ _ (wordAt O _),← scan,
        seenQueries,List.length_take,u.property,UScalar.ofNatCore_val_eq,Nat.min_eq_left hg.1] at n
      intro h
      unfold chooseSet at full
      rw [dite_eq_left (n.symm.trans h)] at full
      contradiction
    have endAt := stop (lt_of_le_of_ne hg.1 short)
    rw [run,queryResult,ite_eq_right (fun h => short (congrArg UScalar.val h)),endAt]

#print axioms atBlock
#print axioms wordAt
#print axioms decision
end V2.Coupling.R3.Scan
