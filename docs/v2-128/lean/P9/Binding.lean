import P9.Absorption

noncomputable section
namespace V2.Sound.RO.Exchange.Strict.Sequential
open IOP
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
variable {Q : ℕ} (t : Exchange.Trace) (b : Script Q) (x claims : Bytes) (stops : Stops)
  (pubBytes : Bytes) (z : Digest) (ok : parseProof t b x claims stops pubBytes = some z)

theorem prefixSize (r : ℕ) (tag : Bytes) (n : ℕ) (h : r ≤ 55) (e : shape r = some (tag,n)) :
    38+tag.length = if (stageOf r).1.ctorIdx ≤ Test.ood.ctorIdx then 39 else 38 := by
  let test := fun i : Fin 56 =>
    match shape i.val with
    | some (v,_) => decide (38+v.length =
        if (stageOf i.val).1.ctorIdx ≤ Test.ood.ctorIdx then 39 else 38)
    | none => true
  have table : ∀ i, test i = true := by decide
  have a := table ⟨r,by omega⟩
  simp only [test,e,decide_eq_true_eq] at a
  exact a

theorem bodyRead (r : ℕ) (tag : Bytes) (n : ℕ) (d : Digest) (data : Bytes)
    (h : r ≤ 55) (e : shape r = some (tag,n)) :
    payload (stageOf r).1 (octets d ++ ([0,(160+r).toUInt8] ++ (tag ++ le32 n) ++ data)) =
      data := by
  let l := octets d ++ ([0,(160+r).toUInt8] ++ (tag ++ le32 n))
  have size : l.length = 38+tag.length := by
    simp only [l,List.length_append,octets,List.length_ofFn,le32,List.length_cons,List.length_nil]
    omega
  rw [payload,← prefixSize _ _ _ h e,← size,← List.append_assoc]
  exact List.drop_left

include ok in
theorem boundBody (r : ℕ) (tag : Bytes) (n : ℕ) (hr : r ∈ rows)
    (e : shape r = some (tag,n)) (active : (stageOf r).2 < arity (stageOf r).1) :
    bodies t b (stageOf r).1 (stageOf r).2 = pieces x claims r n := by
  have small : r ≤ 55 := by
    simp only [rows,List.mem_append,List.mem_range,List.mem_range'] at hr
    omega
  obtain ⟨pre,post,split⟩ := List.append_of_mem hr
  obtain ⟨_,_,all⟩ := allFrames t b x claims stops pubBytes z ok
  obtain ⟨d,f,_,_,_,hf,hi,_⟩ := all pre r post split
  rw [bodies,if_pos active,hi]
  unfold frameBytes at hf
  simp only [e,Option.bind_eq_bind,Option.bind_some] at hf
  split_ifs at hf <;> try contradiction
  all_goals
    obtain rfl := Option.some.inj hf
    exact bodyRead _ _ _ _ _ small e

include ok in
theorem claimBytes : bodies t b .finalBatch 0 = claims :=
  boundBody t b x claims stops pubBytes z ok 49 [] 80 (by decide) rfl (by decide)

#print axioms boundBody
#print axioms claimBytes
end V2.Sound.RO.Exchange.Strict.Sequential
