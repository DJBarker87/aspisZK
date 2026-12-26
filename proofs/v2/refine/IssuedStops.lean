import ReadReservations
import OnlineRoots
import OnlineSlices
import Allocation

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
set_option maxRecDepth 4096

variable {H : Bytes → Block} {ks : List Bytes}

theorem issued_first {x d} (hit : (Refine.history H ks).lookup x = some d) :
    ∃ a : Fin ks.reverse.length, Fresh (Refine.history H ks) a x d := by
  obtain ⟨pre,post,eq,absent,rfl⟩ := original_split hit
  let a : Fin ks.reverse.length := ⟨pre.length,by rw [eq,List.length_append,List.length_cons]; omega⟩
  have len : ks.reverse.length - (a.val+1) = post.length := by
    simp only [a,eq,List.length_append,List.length_cons]; omega
  have before : beforeRead (Refine.history H ks) a = pre.map (event H) := by
    rw [beforeRead,show ks.reverse.length - a.val = post.length+1 by omega,Refine.history,
      eq,List.map_append,List.map_cons,← List.drop_drop,
      ← List.length_map (f := event H) («as» := post),List.drop_append_length]
    rfl
  refine ⟨a,?_,?_⟩
  · rw [entry,len,Refine.history,eq,List.map_append,List.map_cons]; simp [event]
  rw [before]
  apply List.lookup_eq_none_iff.mpr
  intro pair hp
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
  exact bne_iff_ne.mpr (fun eq => absent ((show x = k from eq).symm ▸ hk))

theorem first_tries {d : Block} {k last : U8} {u : QuinticCirclePoint}
    (first : First H d k 0 last u) {n : ℕ} (hn : n ≤ last.val)
    (logged : ∀ key ∈ attempts d k (last.val+1), key ∈ ks) :
    ∃ v, (Refine.history H ks).lookup (attemptKey d k n) = some v ∧
      (RO.reduce sampleBasis v ∈ Record.excluded ↔ n < last.val) := by
  have mem := logged _ (List.mem_map.mpr ⟨n,List.mem_range.mpr (by omega),rfl⟩)
  refine ⟨_,lookup_event H _ _ (List.mem_reverse.mpr mem),?_,first.2.2.1 n (Nat.zero_le _)⟩
  intro hit
  by_contra bad
  obtain rfl := le_antisymm hn (not_lt.mp bad)
  exact first.2.2.2.1 hit

def RetryTest (t : Trace) (d : Digest) (last : Fin 3 → Fin 16) :=
  ∀ k j, j ≤ last k → ∃ v, retryWord t d k j = some v ∧
    (RO.reduce sampleBasis v ∈ Record.excluded ↔ j < last k)

theorem retry_test {d : Block} {a b c : U8} {u v w : QuinticCirclePoint}
    (fa : First H d 0#u8 0 a u) (fb : First H d 1#u8 0 b v) (fc : First H d 2#u8 0 c w)
    (logged : ∀ key ∈ retries d a b c, key ∈ ks) :
    RetryTest (Refine.history H ks) (value d)
      ![⟨a.val,fa.2.1⟩,⟨b.val,fb.2.1⟩,⟨c.val,fc.2.1⟩] := by
  intro k j le
  fin_cases k
  · exact first_tries fa (n := j.val) le (fun _ h =>
      logged _ (List.mem_append_left _ (List.mem_append_left _ h)))
  · exact first_tries fb (n := j.val) le (fun _ h =>
      logged _ (List.mem_append_left _ (List.mem_append_right _ h)))
  · exact first_tries fc (n := j.val) le (fun _ h => logged _ (List.mem_append_right _ h))

theorem scan_hit {d : Block} {n i : ℕ} (lt : i < n)
    (logged : ∀ key ∈ queryCalls H n d, key ∈ ks) :
    (Refine.history H ks).lookup (octets (scanState (Refine.history H ks) (value d) i) ++ [1]) =
      some (value (H (suffix (afterBlocks H i d) 1))) := by
  induction i generalizing n d with
  | zero =>
    cases n with
    | zero => omega
    | succ n => exact lookup_event H _ _ (List.mem_reverse.mpr (logged _ (by rw [queryCalls]; simp [suffix,scanState])))
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have adv : advance (Refine.history H ks) (value d) [2] = some (value (H (suffix d 2))) :=
        lookup_event H _ _ (List.mem_reverse.mpr (logged _ (by rw [queryCalls]; simp [suffix,scanState])))
      have shift (j : ℕ) : scanState (Refine.history H ks) (value d) (j+1) =
          scanState (Refine.history H ks) (value (H (suffix d 2))) j := by
        induction j with
        | zero => rw [scanState,scanState,scanState,adv]; rfl
        | succ j step => rw [scanState,step]; rfl
      rw [shift,afterBlocks]
      exact ih (by omega : i < n) (fun k h => logged k (by rw [queryCalls]; simp [h]))

#print axioms issued_first
#print axioms first_tries
#print axioms retry_test
#print axioms scan_hit
end
end V2.Refine.OnlineProof
