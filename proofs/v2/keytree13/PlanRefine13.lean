import Selection13
namespace V2.KeysProof.R13.Split
open Aeneas Aeneas.Std Result AspisPlan13
open V2.ClientProof.Interval (returned)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option linter.concreteInstances false

private theorem access (notes : Notes) (fee : U32) (chosen : Indices) (index : Usize → Note)
    (valid : ∀ i ∈ chosen.val, Available notes fee index i) :
    Selection notes chosen 0 (chosen.val.map index) := by
  suffices ∀ j xs, chosen.val.drop j = xs → Selection notes chosen j (xs.map index) from
    this 0 chosen.val rfl
  intro j xs
  induction xs generalizing j with
  | nil => exact fun _ => .nil _
  | cons i is ih =>
    intro eq
    have read : chosen.val[j]? = some i := by
      simpa using congrArg List.head? eq
    obtain ⟨cm,v,h,_,idx⟩ := valid i (List.mem_of_getElem? read)
    rw [List.map_cons, idx]
    apply Selection.cons read h
    apply ih
    rw [← List.drop_drop,eq]
    rfl

private theorem minimal (fee target : Nat) (ns : List Note) (n : Note)
    (lo : 0 < target - total fee ns) (hi : target - total fee ns ≤ room fee n) :
    Minimal fee target (ns ++ [n]) := by
  constructor
  · have eq : total fee (ns ++ [n]) = total fee ns + room fee n := by simp [total]
    omega
  intro xs ys e ne
  have h : xs.length ≤ ns.length := by
    have l := congrArg List.length e
    simp only [List.length_append,List.length_cons,List.length_nil] at l
    have := List.length_pos_iff.mpr ne
    omega
  have t : xs = ns.take xs.length := by
    have a := congrArg (List.take xs.length) e
    rwa [List.take_append_of_le_length h, List.take_left, eq_comm] at a
  have b : total fee xs ≤ total fee ns := by
    calc
      _ = total fee (ns.take xs.length) := congrArg (total fee) t
      _ ≤ total fee (ns.take xs.length ++ ns.drop xs.length) := by
        simp only [total,List.map_append,List.sum_append]
        omega
      _ = _ := by rw [List.take_append_drop]
  omega

def Refines (notes : Notes) (index : Usize → Note) (amount fee : U32) (v : Parts) :=
  ∃ ns, Minimal fee.val amount.val ns ∧ (∀ n ∈ ns, fee.val < n.value) ∧
    (∀ n ∈ ns, ∃ i, Available notes fee index i ∧ n = index i) ∧
    (ns.map Note.cm).Nodup ∧ (v.val.map part).Perm (allocate fee.val amount.val ns)

variable [Lib13] {T : Type} (draw : Pick T)
def SortParts : Prop :=
  ∀ (s t : Slice SplitPart),
    Lib13.sort_by
      (plan_split.closure_2.Insts.CoreOpsFunctionFnMutPairShared0SplitPartShared1SplitPartOrdering draw)
      s () = .ok t → t.val.Perm s.val

theorem planner (swap : Swap) (sort : SortParts draw) (notes : Notes) (index : Usize → Note)
    (amount fee : U32) (below final : T) (v : Parts)
    (lookup : ∀ i cm x, Slice.index_usize notes i = .ok (cm,x) → index i = ⟨cm,x.val⟩)
    (unique : ∀ i j, Available notes fee index i → Available notes fee index j →
      (index i).cm = (index j).cm → i = j)
    (ok : plan_split draw notes amount fee below = .ok (.Ok (some v),final)) :
    Refines notes index amount fee v := by
  unfold plan_split at ok
  simp only [lift, bind_ok, uncurry] at ok
  obtain ⟨⟨free,caps⟩,first,ok⟩ := returned ok
  have start := eligible notes fee index lookup 0#usize notes.len notes.len.val
    (Nat.zero_add _) _ _ _ _ (by simp [alloc.vec.Vec.new]) (by simp [alloc.vec.Vec.new])
    (by simp [alloc.vec.Vec.new]) first
  simp only [uncurry] at ok
  obtain ⟨_,_,ok⟩ := returned ok
  obtain ⟨⟨k,acc⟩,_,ok⟩ := returned ok
  simp only [uncurry] at ok
  split at ok
  · simp at ok
  split at ok
  · simp at ok
  obtain ⟨⟨b,chosen,rem,err⟩,sel,ok⟩ := returned ok
  cases err with
  | some => simp at ok
  | none =>
    simp only [uncurry] at ok
    split at ok
    · obtain ⟨_,_,h⟩ := returned ok
      simp at h
    rename_i nz
    obtain ⟨last,atLast,ok⟩ := returned ok
    obtain ⟨c,lastCap,ok⟩ := returned ok
    split at ok
    · obtain ⟨_,_,h⟩ := returned ok
      simp at h
    rename_i fits
    have widen := V2.KeysProof.R13.widen amount
    obtain ⟨count,⟨unused,perm⟩,remaining⟩ :=
      selection draw notes fee k swap index amount.val 0#usize below b free _ chosen _ _ rem
        k.val (Nat.zero_add _) rfl start.2 (by simp [total,alloc.vec.Vec.new,widen])
        (fun _ => .inr rfl) sel
    obtain ⟨nonempty,left⟩ := remaining.resolve_right nz
    change free.val.Perm (chosen.val ++ unused) at perm
    have valid : ∀ i ∈ chosen.val, Available notes fee index i :=
      fun i hi => start.2 i (perm.symm.subset (List.mem_append_left _ hi))
    have nd : (chosen.val.map index |>.map Note.cm).Nodup := by
      rw [List.map_map]
      exact ((List.nodup_append.mp (perm.nodup_iff.mp start.1)).1).map_on
        (fun i hi j hj => unique i j (valid i hi) (valid j hj))
    have usable : ∀ n ∈ chosen.val.map index, fee.val < n.value := by
      intro n hn
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
      obtain ⟨_,_,_,u,e⟩ := valid i hi
      rw [e]
      exact u
    have spec : Minimal fee.val amount.val (chosen.val.map index) := by
      have len := List.length_pos_iff.mpr nonempty
      have sub : (Usize.wrapping_sub chosen.len 1#usize).val = chosen.val.length - 1 := by
        rw [Usize.wrapping_sub_val_eq,alloc.vec.Vec.len_val,UScalar.ofNatCore_val_eq]
        have lt := UScalar.hSize chosen.len
        rw [alloc.vec.Vec.len_val] at lt
        change chosen.val.length < UScalar.size .Usize at lt
        have e : chosen.val.length + (UScalar.size .Usize - 1) =
            chosen.val.length - 1 + UScalar.size .Usize := by omega
        rw [e,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
      have pos : 0 < rem.val := by scalar_tac
      have f : rem.val ≤ c.val := by scalar_tac
      generalize eq : chosen.val = xs at *
      induction xs using List.reverseRecOn with
      | nil => simp at nonempty
      | append_singleton xs i ih =>
        have pick : chosen.val[(chosen.len.wrapping_sub 1#usize).val]? = some i := by
          rw [sub, eq]
          simp
        have readLast : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) chosen
            (chosen.len.wrapping_sub 1#usize) = .ok i := by
          generalize chosen.len.wrapping_sub 1#usize = j at *
          simp [alloc.vec.Vec.index_usize,pick]
        rw [readLast,Result.ok.injEq] at atLast
        subst last
        obtain ⟨cm,x,read,u,e⟩ := valid i (by simp)
        obtain ⟨c',cc,val,_⟩ := capacity notes fee i cm x read u
        rw [cc,Result.ok.injEq] at lastCap
        subst c'
        simp only [List.map_append, List.map_singleton] at left ⊢
        simp at left
        apply minimal
        · omega
        rw [e]
        simp only [room]
        omega
    obtain ⟨out,write,ok⟩ := returned ok
    obtain ⟨s,sorted,ok⟩ := returned ok
    obtain ⟨made,run,data⟩ := writeParts notes fee k chosen rem 0#usize (alloc.vec.Vec.new _)
      _ amount.val (by simp [count]) rfl (access notes fee chosen index valid) spec usable (fun _ => left)
    have len : chosen.len = k := UScalar.val_eq_imp _ _ ((alloc.vec.Vec.len_val _).trans count)
    rw [len,run,Result.ok.injEq] at write
    subst out
    refine ⟨_,spec,usable,?_,nd,?_⟩
    · intro n hn
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
      exact ⟨i,valid i hi,rfl⟩
    have per := sort _ _ sorted
    simp only [Result.ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq,Option.some.injEq] at ok
    rw [← ok.1]
    simp [alloc.vec.Vec.new] at data
    rw [← data]
    exact per.map part

#print axioms planner
end V2.KeysProof.R13.Split
