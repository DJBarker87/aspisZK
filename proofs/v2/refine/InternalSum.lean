import ExternalVerified
import Parent
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24
open V2.Sound.IOP.Payment Mixing


def sumStep (a : Wide5) (q : Quintic) :=
  let w := addW (limb a) (liftW q)
  five (w 0) (w 1) (w 2) (w 3) (w 4)

theorem sum_untouched (a : Wide5) (i : Usize) (v : U64) (j : ℕ) (ne : i.val ≠ j) :
    limb (Aeneas.Std.Array.set a i v) j = limb a j := by
  simp [limb,Aeneas.Std.Array.set,ne]

theorem sum_store (s : Wide5) (a b c d e : U64) :
    (Aeneas.Std.Array.set (Aeneas.Std.Array.set (Aeneas.Std.Array.set (Aeneas.Std.Array.set
      (Aeneas.Std.Array.set s 0#usize a) 1#usize b) 2#usize c) 3#usize d) 4#usize e) =
      five a b c d e := by
  rw [← expand_five s]
  apply Aeneas.Std.Array.ext
  simp only [Aeneas.Std.Array.set_val_eq,UScalar.ofNatCore_val_eq,five,Array.make_val]
  rfl

theorem sum_step (s : State24) (a : Wide5) (i : Usize) (hi : i.val < 24) :
    internal_linear_lazy_24_f_loop0.body s a i =
      Result.ok (.cont (sumStep a (laneAt s ⟨i.val,hi⟩),inc i)) := by
  simp only [internal_linear_lazy_24_f_loop0.body,show i < 24#usize from hi,
    ↓reduceIte,lane_read _ _ hi,bind_ok,bind_lift,idx0,idx1,idx2,idx3,idx4,
    write_w _ 0#usize (by decide),write_w _ 1#usize (by decide),write_w _ 2#usize (by decide),
    write_w _ 3#usize (by decide),write_w _ 4#usize (by decide)]
  simp only [sum_untouched _ 0#usize _ 1 (by decide),
    sum_untouched _ 0#usize _ 2 (by decide),
    sum_untouched _ 0#usize _ 3 (by decide),
    sum_untouched _ 0#usize _ 4 (by decide),
    sum_untouched _ 1#usize _ 2 (by decide),
    sum_untouched _ 1#usize _ 3 (by decide),
    sum_untouched _ 1#usize _ 4 (by decide),
    sum_untouched _ 2#usize _ 3 (by decide),
    sum_untouched _ 2#usize _ 4 (by decide),
    sum_untouched _ 3#usize _ 4 (by decide),sum_store]
  rfl

theorem internal_sum_loop (s : State24) (z : Vector24) (hs : Represents24 s z)
    (a : Wide5) (i : Usize) (hi : i.val ≤ 24)
    (ha : Good (limb a) i.val (∑ j ∈ Finset.range i.val, z j)) :
    ∃ u, internal_linear_lazy_24_f_loop0 s a i = Result.ok u ∧
      Good (limb u) 24 (∑ j : Fin 24, z j.val) := by
  generalize hf : 24-i.val = n
  induction n generalizing a i with
  | zero =>
    have stop : ¬i < 24#usize := by change ¬i.val < 24; omega
    rw [show i.val = 24 by omega,← Fin.sum_univ_eq_sum_range] at ha
    refine ⟨a,?_,ha⟩
    unfold internal_linear_lazy_24_f_loop0
    rw [loop]
    simp only [internal_linear_lazy_24_f_loop0.body,stop,↓reduceIte,bind_ok]
  | succ n ih =>
    have lt : i.val < 24 := by omega
    have next : (inc i).val = i.val + 1 := next_val i 24#usize lt
    let j : Fin 24 := ⟨i.val,lt⟩
    have step : Good (limb (sumStep a (laneAt s j))) (inc i).val
        (∑ k ∈ Finset.range (inc i).val, z k) := by
      rw [next,Finset.sum_range_succ,← show absF (laneAt s j) = z i.val from hs.2 j]
      apply Mixing.replace (added ha (lifted (hs.1 j)) (by omega))
      intro k hk
      interval_cases k <;> rfl
    obtain ⟨u,run,ok⟩ := ih _ (inc i) (by omega) step (by omega)
    refine ⟨u,?_,ok⟩
    unfold internal_linear_lazy_24_f_loop0 at run ⊢
    rw [loop]
    simp only [sum_step _ _ _ lt,bind_ok]
    exact run

theorem internal_sum (s : State24) (z : Vector24) (hs : Represents24 s z) :
    ∃ u, internal_linear_lazy_24_f_loop0 s (Array.repeat 5#usize 0#u64) 0#usize = Result.ok u ∧
      Good (limb u) 24 (∑ j : Fin 24, z j.val) := by
  apply internal_sum_loop s z hs _ _ (by decide)
  apply Mixing.replace (w := fun _ => 0#u64)
  · exact ⟨fun k _ => by simp,by simp [evalW,eval5]⟩
  · intro k hk
    interval_cases k <;> rfl

#print axioms sum_untouched
#print axioms sum_store
#print axioms sum_step
#print axioms internal_sum_loop
#print axioms internal_sum
end
end V2.Refine
