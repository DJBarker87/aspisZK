import ClockExcerpt
namespace V2.Refine
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
noncomputable section
open scoped Classical

variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

def NoSlot (x : Bytes) := ∀ r n, position r (x.drop 32) n = none

theorem unassigned {a : Fin Q} {x y} (entryEq : entry t a = some (x,y)) (free : NoSlot x) :
    assignment e t a = none := by
  have empty : route e t a = none := by
    unfold route
    simp only [entryEq,Option.bind_eq_bind,Option.bind_some]
    cases locate (beforeRead t a) (digest x 0) 0 8 with
    | none => rfl
    | some p =>
      obtain ⟨j,r,n⟩ := p
      simp only [slot,free r n,Option.bind_eq_bind,Option.bind_none,Option.bind_some]
  unfold assignment
  split
  · rfl
  exact empty

theorem original_split {H : Bytes → Block} {ks : List Bytes} {x : Bytes} {y : Digest}
    (hit : (ks.map (event H)).lookup x = some y) :
    ∃ pre post, ks = post ++ x::pre ∧ x ∉ pre ∧ y = value (H x) := by
  have someKey : ((ks.map (event H)).lookup x).isSome := by rw [hit]; rfl
  obtain ⟨_,mem,eq⟩ := List.lookup_isSome_iff.mp someKey
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
  have hx : x ∈ ks := (show x = k from beq_iff_eq.mp eq).symm ▸ hk
  have ey := Option.some.inj (hit.symm.trans (lookup_event H ks x hx))
  suffices ∃ pre post, ks = post ++ x::pre ∧ x ∉ pre by
    obtain ⟨pre,post,hp,a⟩ := this
    exact ⟨pre,post,hp,a,ey⟩
  clear * - hx
  induction ks with
  | nil => contradiction
  | cons k ks ih =>
    by_cases old : x ∈ ks
    · obtain ⟨pre,post,hp,a⟩ := ih old
      exact ⟨pre,k::post,by rw [hp]; rfl,a⟩
    obtain rfl := (List.mem_cons.mp hx).resolve_right old
    exact ⟨ks,[],rfl,old⟩

theorem original_producer {H : Bytes → Block} {ks : List Bytes} {x : Bytes} {y : Digest}
    (hit : (history H ks).lookup x = some y) (free : NoSlot x) :
    ∃ a : Fin ks.reverse.length, producerAt e (history H ks) a ∧
      input (history H ks) a = x ∧ output (history H ks) a = y := by
  obtain ⟨pre,post,eq,absent,rfl⟩ := original_split hit
  let a : Fin ks.reverse.length := ⟨pre.length,by rw [eq,List.length_append,List.length_cons]; omega⟩
  have ea : entry (history H ks) a = some (event H x) := by
    have len : ks.reverse.length - (a.val+1) = post.length := by
      simp only [a,eq,List.length_append,List.length_cons]; omega
    rw [entry,len,history,eq,List.map_append,List.map_cons]
    simp
  have before : beforeRead (history H ks) a = pre.map (event H) := by
    have len : ks.reverse.length - a.val = post.length+1 := by
      simp only [a,eq,List.length_append,List.length_cons]; omega
    rw [beforeRead,len,history,eq,List.map_append,List.map_cons]
    rw [← List.drop_drop,← List.length_map (f := event H) («as» := post),List.drop_append_length]
    rfl
  have inp : input (history H ks) a = x := by rw [input,ea]; rfl
  refine ⟨a,⟨?_,?_,unassigned ea free⟩,inp,by rw [output,ea]; rfl⟩
  · intro j lt he
    rw [inp] at he
    have small : j.val < pre.length := lt
    have index : pre.length-1-j.val < pre.length := by omega
    obtain ⟨p,q,ep,lp⟩ : ∃ p q, pre = q ++ pre[pre.length-1-j.val]::p ∧ p.length = j.val := by
      let m := pre.length-1-j.val
      have hm : m < pre.length := by unfold m; omega
      exact ⟨pre.drop (m+1),pre.take m,by rw [← List.drop_eq_getElem_cons hm,List.take_append_drop],
        by rw [List.length_drop]; unfold m; omega⟩
    have same := slot_input H ks.reverse pre[pre.length-1-j.val] p (post ++ x::q)
      (eq.trans (by rw [List.append_assoc,List.cons_append,← ep])) j lp.symm
    apply absent
    rw [← he,history,same]
    exact List.getElem_mem _
  · rw [before,inp]
    apply List.lookup_eq_none_iff.mpr
    intro pair hp
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
    exact bne_iff_ne.mpr (fun eq => absent ((show x = k from eq).symm ▸ hk))

#print axioms unassigned
#print axioms original_split
#print axioms original_producer
end
end V2.Refine
