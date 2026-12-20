import Priv.P9.Frames

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open Sound.RO Sound.RO.Exchange Strict.Sequential
open scoped Classical
set_option autoImplicit false

theorem sameOp (p : Public) (f : Frames) (v : Digest) (o q : Op)
    (i j u : ℕ) (l : locates i u o) (r : locates j u q) (k : Bytes)
    (h : encodeOp p f v o = some k) (g : encodeOp p f v q = some k) :
    i = j := by
  have eq := (classes o q _ (rangeOf p f v _ _ _ l _ h) (rangeOf p f v _ _ _ r _ g)).1
  cases o <;> cases q <;> simp only [category] at eq <;> try contradiction
  · exact Eq.trans l (Eq.symm r)
  · exact Eq.trans l (Eq.symm r)
  · rename_i a b
    rw [encodeOp,Option.map_eq_some_iff] at h g
    obtain ⟨x,hx,h⟩ := h
    obtain ⟨y,hy,g⟩ := g
    have z := List.append_cancel_left (h.trans g.symm)
    subst y
    have t := Option.some.inj ((frame f a _ l.2 hx).2.symm.trans (frame f b _ r.2 hy).2)
    have e := congrArg UInt8.toNat t
    have ha := l.2
    have hb := r.2
    rw [UInt8.toNat_ofNat_of_lt' (show 160+a < 256 by omega),
      UInt8.toNat_ofNat_of_lt' (show 160+b < 256 by omega)] at e
    have ab : a = b := by omega
    subst b
    exact l.1.trans r.1.symm
  · rename_i a b
    have ab : a = b := List.append_cancel_left (Option.some.inj (h.trans g.symm))
    subst b
    exact l.1.trans r.1.symm

theorem sourceEq (f : Fin 8 → Frames) (i j : CallsAt)
    (e : fromSlot (f i.1).stops i = fromSlot (f j.1).stops j) :
    i.1 = j.1 ∧ parentAt (f i.1).stops i.2.val = parentAt (f j.1).stops j.2.val := by
  unfold fromSlot at e
  split_ifs at e with a b b
  · have t := marking (Sum.inl.inj (address.injective e))
    have u : i.1 = j.1 := congrArg (fun x : Label => x.1.1) t
    rw [a,b,u]; exact ⟨rfl,rfl⟩
  · have z := address.injective e; contradiction
  · have z := address.injective e; contradiction
  · have t := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (address.injective e))))
    have u := congrArg Prod.fst t
    exact ⟨u,congrArg (fun x : CallsAt => x.2.val) t⟩

theorem messageInj (p : Public) (f : Fin 8 → Frames) (x : AllWords)
    (inj : Function.Injective x) (i j : CallsAt) (k : Bytes)
    (h : message p f x i = some k) (g : message p f x j = some k) : i = j := by
  let s := fun i : CallsAt => (f i.1).stops
  let o := fun i : CallsAt => operation (s i) i.2.val
  let z := fun i : CallsAt => x (fromSlot (s i) i)
  have val (i : CallsAt) : locates i.2.val (parentAt (s i) i.2.val) (o i) := valid _ _
  have eq := (classes _ _ _ (rangeOf p _ (z i) _ _ _ (val i) k h)
    (rangeOf p _ (z j) _ _ _ (val j) k g)).2
  have he : z i = z j := (recoverOp p _ _ (o i) _ h).symm.trans
    ((congrArg (digest k) eq).trans (recoverOp p _ _ (o j) _ g))
  obtain ⟨a,b⟩ := sourceEq f i j (inj he)
  have hv := val j
  change parentAt (s i) i.2.val = parentAt (s j) j.2.val at b
  rw [← b] at hv
  change encodeOp p (f j.1) (z j) (o j) = _ at g
  rw [← a,← he] at g
  exact Prod.ext a (Fin.ext (sameOp p _ _ _ _ _ _ _ (val i) hv k h g))

#print axioms sameOp
#print axioms sourceEq
#print axioms messageInj
end V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
