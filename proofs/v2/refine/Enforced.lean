import Binding
import LibraryUse
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run

theorem increasing_sorted {d : Bool} {ix : Keys} {src : Bank} {n i : Usize} {xs : List Cell}
    (sp : Span d ix src n i xs) (incKeys : Increasing ix n 1#usize) : Sorted xs := by
  induction xs generalizing i with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    have tail := ih sp.2.2.2
    refine List.pairwise_cons.mpr ⟨?_,tail⟩
    cases xs with
    | nil => simp
    | cons y ys =>
      have e : (inc i).val = i.val + 1 := next_val i n sp.1
      have prev : predIx (inc i) = i := by
        apply UScalar.val_eq_imp
        rw [pred_val _ (by omega),e,Nat.add_sub_cancel]
      have xy := incKeys (inc i) (show 1 ≤ _ by omega) sp.2.2.2.1
      rw [prev,sp.2.1,sp.2.2.2.2.1] at xy
      intro z hz
      rcases List.mem_cons.mp hz with rfl|mem
      · exact xy
      · exact lt_trans xy ((List.pairwise_cons.mp tail).1 _ mem)

def parentsOK (d : Bool) (s : SolanaDigest) (r t : Block) (ix : Keys)
    (src : Bank) (n : Usize) (nodes : Slots) :=
  if d then ∃ j u v, verify_parents_pair_prefixed_f5 sha s r t ix src.1 src.2 n nodes.1 nodes.2 =
      Result.ok (.Ok (),j,u,v)
  else ∃ j u, verify_parents_prefixed_f5 sha s r ix src.1 n nodes.1 = Result.ok (.Ok (),j,u)

theorem enforced_order {d : Bool} {ix : Keys} {src : Bank} {n : Usize} {xs : List Cell}
    (sp : Span d ix src n 0#usize xs) (hn : n.val ≤ 21) (pos : 0 < n.val)
    (s : SolanaDigest) (r t : Block) (nodes : Slots) (safe : Safe nodes)
    (run : parentsOK d s r t ix src n nodes) : Sorted xs := by
  apply increasing_sorted sp
  by_contra bad
  have check := order_test ix n hn
  rw [paddingVerdict,ite_eq_right bad] at check
  have nz : n ≠ 0#usize := ne_of_gt (show 0#usize < n from pos)
  have ng : ¬ n > QUERIES := by rw [QUERIES]; exact not_lt.mpr hn
  have last := get_ok ix (predIx n) (by rw [pred_val _ pos]; omega)
  unfold predIx at last
  have len : Slice.len nodes.1 = Slice.len nodes.2 := UScalar.val_eq_imp _ _ safe.1
  cases d <;> simp only [parentsOK,Bool.false_eq_true,↓reduceIte,
    verify_parents_pair_prefixed_f5,verify_parents_prefixed_f5,nz,ng,bind_lift,bind_ok,last,
    ← len,bne_self_eq_false,check,core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run <;> split at run <;> simp_all

#print axioms increasing_sorted
#print axioms enforced_order
end
end V2.Refine
