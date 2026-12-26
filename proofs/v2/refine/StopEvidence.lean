import IssuedStops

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

def RequestAt (ks : List Bytes) (n : ℕ) (x : Bytes) :=
  ∃ pre post, ks = pre ++ x :: post ∧ pre.length = n

theorem request_value {n : ℕ} {x : Bytes} {a b : Fin ks.reverse.length}
    (hit : RequestAt ks n x) (idx : a.val = n)
    (same : input (Refine.history H ks) b = input (Refine.history H ks) a) :
    output (Refine.history H ks) b = value (H x) := by
  obtain ⟨pre,post,split,rfl⟩ := hit
  have inp := slot_input H ks.reverse x pre.reverse post.reverse
    (by rw [split,List.reverse_append,List.reverse_cons,List.append_assoc]; rfl) a
    (idx.trans List.length_reverse.symm)
  let i := ks.reverse.length-(b.val+1)
  have lt : i < ks.reverse.length := by unfold i; omega
  have eq : entry (Refine.history H ks) b = some (event H ks.reverse[i]) := by
    change ((ks.reverse.map (event H)).drop i).head? = _
    rw [List.head?_drop,List.getElem?_map,List.getElem?_eq_getElem lt]; rfl
  rw [input,eq] at same
  have read : ks.reverse[i] = x := same.trans inp
  rw [output,eq,read]; rfl

theorem sample_mem {J : Type} [Fintype J] {u : Finset J} (h : u.card = 21) :
    ∃ v : ↥((Finset.univ : Finset J).powersetCard 21), v.val = u :=
  ⟨⟨u,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,h⟩⟩,rfl⟩

theorem order_eq : orderF = p^5 := Nat.card_eq_fintype_card.symm.trans card_f

def basisF : Fin orderF ≃ F := (finCongr order_eq).trans sampleBasis

theorem reduce_basis (v : Digest) : RO.reduce basisF v = RO.reduce sampleBasis v := by
  apply congrArg sampleBasis
  apply Fin.ext
  change v.val % orderF = v.val % (p^5)
  rw [order_eq]

def ScanTest (t : Trace) (d : Digest) (last : Fin 8) (q : Keys) :=
  ∃ set : Sample, Partial.scan 64 (Partial.unpack (truncated t d last)) ∅ = some set.val ∧
    set.val.map lineIndex = (seen q 21#usize).toFinset

theorem scan_test {d : Block} {last : Fin 8} {q : Keys}
    (run : readWords 64 (outputs H (last.val+1) d) ∅ = some (seen q 21#usize).toFinset)
    (good : Good q 21#usize) (logged : ∀ k ∈ queryCalls H (last.val+1) d, k ∈ ks) :
    ScanTest (Refine.history H ks) (value d) last q := by
  obtain ⟨lines,hit,same⟩ := line_scan H _ _ _ run (truncated (Refine.history H ks) (value d) last)
    (fun j lt => by rw [truncated,ite_eq_left (show j ≤ last from Nat.le_of_lt_succ lt)]
                    exact scan_hit lt logged)
  have card : lines.card = 21 := by rw [← Finset.card_map (f := lineIndex),same,count_seen good]; rfl
  obtain ⟨v,rfl⟩ := sample_mem (J := Line₁) card
  exact ⟨v,hit,same⟩

def StopEvidence (H : Bytes → Block) (pre : List Bytes) (s : Stops) (q : Keys) :=
  ∀ post : List Bytes, let ks := pre ++ post
    ∃ a b, RequestAt ks 82 a ∧ RequestAt ks (82 + width27 s + 71) b ∧
      RetryTest (Refine.history H ks) (value (H a)) s.outside ∧
      ScanTest (Refine.history H ks) (value (H b)) s.scan q

theorem stops_at {s : Stops} {pre post : List Bytes} {q : Keys}
    (h : StopEvidence H pre s q) (order : ks = pre ++ post)
    {j k : Script ks.reverse.length} (pos : Positions s j)
    (same : ∀ p ∈ (.copy,0)::rows.map stageOf, input (Refine.history H ks) (k p.1 p.2).pos =
      input (Refine.history H ks) (j p.1 p.2).pos) :
    StopsValid basisF (Refine.history H ks) k s ∧
    ScanTest (Refine.history H ks) (absorbed (Refine.history H ks) k 34) s.scan q := by
  subst ks
  obtain ⟨a,b,ha,hb,retry,scan⟩ := h post
  have pa := pos.2.2.1.1
  have pb := pos.2.2.1.2.2.2.2.2.1
  have da := request_value ha pa (same (stageOf 27)
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨27,by decide,rfl⟩)))
  have off : (j .queries 0).pos.val = 82 + width27 s + 71 := by
    change (j .queries 0).pos.val = _ at pb
    rw [pb]
  have db := request_value hb off (same (stageOf 34)
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨34,by decide,rfl⟩)))
  rw [← da] at retry
  rw [← db] at scan
  refine ⟨⟨?_, ⟨scan.choose,scan.choose_spec.1⟩⟩,scan⟩
  intro i j hj
  simp only [reduce_basis]
  exact retry i j hj

#print axioms sample_mem
#print axioms order_eq
#print axioms reduce_basis

#print axioms request_value
#print axioms scan_test
#print axioms stops_at
end
end V2.Refine.OnlineProof
