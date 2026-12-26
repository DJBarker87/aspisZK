import Priv.P9.Domains

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open Sound.RO Sound.RO.Exchange Strict.Sequential
open scoped Classical
set_option autoImplicit false
variable (p : Public) (d : Digest) (b : Payload) (f : Fin 8 → Frames) (x : AllWords)
  (inj : Function.Injective x)
attribute [local irreducible] initialKey

include inj in
theorem transcriptCase (i : CallsAt) (k : Bytes) (h : message p f x i = some k) :
    family x k = 3 := by
  let s := (f i.1).stops
  let v := x (fromSlot s i)
  change encodeOp p (f i.1) v (operation s i.2.val) = some k at h
  have len := rangeOf p (f i.1) v _ _ _ (valid s i.2) k h
  cases e : operation s i.2.val <;> rw [e] at h len <;> unfold extent at len
  · exact regular x _ [header.length+2037+32] 3 (by decide) (by simp only [List.mem_singleton,len])
  · have first : k.head? ≠ some 0x52 := by
      rw [← show reseed ++ octets v = k from Option.some.inj h]
      exact (by decide : (some (85 : UInt8)) ≠ some 82)
    rw [family,if_neg (by omega),if_pos len,if_neg first]
  · exact regular x _ sizes 3 (by decide) len
  · rename_i tail
    by_cases a : k.length = 36
    · have eq : digest k 0 = v := recoverOp p (f i.1) v (.readAt tail) k h
      have nz : i.2.val ≠ 0 := by intro z; rw [z] at e; change Op.start = Op.readAt tail at e; contradiction
      unfold v fromSlot at eq
      rw [dif_neg nz,hashAt] at eq
      exact shortKey x inj _ (.inr (.inr (.inr (.inl _)))) a eq
    refine regular x _ [33,34,35] 3 (by decide) ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  · contradiction

def kind : Input → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr (.inl _))) => 3
  | _ => 4

include inj in
theorem which (i : Input) (k : Bytes) (h : input p d b f x i = some k) :
    family x k = kind i := by
  rcases i with i|i|i|i|i
  · exact baseCase p d b x inj _ _ h
  · obtain rfl := Option.some.inj h
    exact seedsCase p d x _
  · obtain rfl := Option.some.inj h
    exact blocksCase x inj _
  · exact transcriptCase p f x inj _ _ h
  · contradiction

include inj in
theorem distinctKeys (i j : Input) (k : Bytes) (h : input p d b f x i = some k)
    (g : input p d b f x j = some k) : i = j := by
  have a := (which p d b f x inj _ _ h).symm.trans (which p d b f x inj _ _ g)
  rcases i with i|i|i|i|i <;> rcases j with j|j|j|j|j <;>
    simp only [kind] at a <;> try contradiction
  · have restricted : Function.Injective (x ∘ prior) :=
      inj.comp (fun _ _ e => Sum.inl.inj (address.injective e))
    exact congrArg Sum.inl (clock.symm.injective
      (distinct p d b _ restricted (h.trans g.symm)))
  · rw [seedInj p d x inj i j (Option.some.inj (h.trans g.symm))]
  · rw [blockInj x inj i j (Option.some.inj (h.trans g.symm))]
  · rw [messageInj p f x inj i j k h g]

#print axioms transcriptCase
#print axioms which
#print axioms distinctKeys
end V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
