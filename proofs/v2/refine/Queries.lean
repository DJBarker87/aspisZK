import Blocks
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open V2.Sound.RO.Exchange.Strict

theorem scan_calls (H : Bytes → Block) (p : ℕ) (d : Block) (keys : List Bytes)
    (mem : ∀ k ∈ queryCalls H p d, k ∈ keys) :
    scanBlocks (keys.map (event H)) p (value d) = some (value (afterBlocks H p d)) := by
  induction p generalizing d with
  | zero => rfl
  | succ p ih =>
    rw [queryCalls] at mem
    have a := lookup_event H keys (suffix d 1) (mem _ (by simp))
    have b := lookup_event H keys (suffix d 2) (mem _ (by simp))
    unfold suffix at a b
    rw [scanBlocks,presentHash,a,afterBlocks]
    simpa only [advance,b,Option.isSome_some,guard,↓reduceIte,Option.pure_def,
      Option.bind_eq_bind,Option.bind_some,suffix] using
      ih (H (suffix d 2)) (fun k hk => mem k (by simp [hk]))

def queryResult (u : Keys) (v : Usize) :
    core.result.Result Keys aspis_r1_cost_probe.verifier.Error :=
  if v = 21#usize then .Ok u else .Err .Transcript

theorem queries (H : Bytes → Block) (h : SHA H) (st : State) (data : Slice U8)
    (len : data.val.length < 2^32) :
    let key := absorbKey st 34#u8 data
    let d := H key
    ∃ u v, ∃ last : Fin 8, let p := last.val+1
      let z := afterBlocks H p d
      TranscriptF5.queries sha st 34#u8 data = Result.ok (queryResult u v,{st with state := z}) ∧
      Good u v ∧ (v.val < 21 → p = 8) ∧
      readWords 64 (outputs H p d) ∅ = some (seen u v).toFinset ∧
      ∀ (x claims : Bytes) (stops : Stops), stops.scan = last →
        frameBytes x claims 34 = some (frame 34#u8 data) →
        ∀ (keys pre post : List Bytes), keys = post ++ (queryCalls H p d).reverse ++ key::pre →
          ∀ b : Script keys.length, (b (stageOf 34).1 (stageOf 34).2).pos.val = pre.length →
          step (keys.map (event H)) b x claims stops (value st.state) 34 = some (value z) := by
  intro key d
  let a := Array.repeat 21#usize 0#u32
  have ok : Good a 0#usize := by simp [Good,seen]
  obtain ⟨u,v,p,e,g,le,pos,full,r⟩ := blocks_loop H h st.hash a 0#usize 0#usize 0#usize
    (Array.repeat 33#usize 0#u8) (Array.repeat 32#usize 0#u8) d 8 (by simp) (by simp) ok
  cases p with
  | zero => exact (Nat.lt_irrefl 0 (pos (by decide))).elim
  | succ p =>
    refine ⟨u,v,⟨p,le⟩,?_,g,?_,?_,?_⟩
    · unfold a d key at e
      simp only [TranscriptF5.queries,absorb H h st 34#u8 data len,bind_ok,e,Aeneas.Std.uncurry,
        QUERIES,queryResult,d,key]
      split <;> rfl
    · intro hv
      exact le_antisymm le (le_of_not_gt (fun lt => hv.ne (full lt)))
    · simpa only [seen,UScalar.ofNatCore_val_eq,List.take_zero,List.toFinset_nil] using r
    intro x claims stops scan fr keys pre post order b index
    have i := slot_input H keys key pre _ order _ index
    have first := lookup_event H keys key (by rw [order]; simp)
    have next := scan_calls H (p+1) d keys (by intro k hk; rw [order]; simp [hk])
    unfold d key at next
    unfold key absorbKey at i first
    simpa [Sequential.step,fr,i,first,squeezeRow,scan,d,key,absorbKey] using next

#print axioms scan_calls
#print axioms queries
end
end V2.Refine
