import Priv.P9.Locate

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open Sound.RO Sound.RO.Exchange Strict.Sequential
open scoped Classical
set_option autoImplicit false

def sizes := [39,71,59,579,2439,1838,78,278,310,2598,38,118]
theorem shapeLen (r : ℕ) (tag : Bytes) (n : ℕ) (h : r ≤ 55) (e : shape r = some (tag,n)) :
    38 + tag.length + n ∈ sizes := by
  let test := fun i : Fin 56 =>
    match shape i.val with
    | some (b,k) => decide (38 + b.length + k ∈ sizes)
    | none => true
  have checked : ∀ i, test i = true := by decide
  have ht := checked ⟨r,by omega⟩
  simp only [test,e,decide_eq_true_eq] at ht
  exact ht

theorem frame (f : Frames) (r : ℕ) (b : Bytes) (hr : r ≤ 55)
    (h : frameBytes f.proof f.claims r = some b) :
    32+b.length ∈ sizes ∧ b[1]? = some (160+r).toUInt8 := by
  unfold frameBytes at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨⟨tag,n⟩,e,h⟩ := h
  dsimp only at h
  split_ifs at h <;> try contradiction
  all_goals
    rename_i ok
    obtain rfl := Option.some.inj h
    refine ⟨?_,rfl⟩
    simp only [List.length_append,List.length_cons,List.length_nil,le32,ok.2.1]
    rw [show 32+(2+(tag.length+4)+n) = 38+tag.length+n by omega]
    exact shapeLen r tag n hr e

def extent (o : Op) (n : ℕ) : Prop :=
  match o with
  | .start => n = header.length+2037+32
  | .reseedAt => n = 66
  | .readAt _ => 33 ≤ n ∧ n ≤ 36
  | .absorb _ => n ∈ sizes
  | .skip => False

variable (p : Public) (f : Frames) (v : Digest)
attribute [local irreducible] initialKey
theorem rangeOf (o : Op) (n u : ℕ) (l : locates n u o) (k : Bytes)
    (h : encodeOp p f v o = some k) : extent o k.length := by
  cases o with
  | skip => contradiction
  | start =>
    rw [← show initialKey p ++ octets v = k from Option.some.inj h,extent,
      List.length_append,initLength]
    simp only [octets,List.length_ofFn]
  | reseedAt => obtain rfl := Option.some.inj h; simp only [extent,List.length_append,
      octets,List.length_ofFn]; rfl
  | readAt z =>
    obtain rfl := Option.some.inj h
    obtain ⟨_,h1,h2⟩ := l
    simp only [extent,List.length_append,octets,List.length_ofFn]
    omega
  | absorb r =>
    rw [encodeOp,Option.map_eq_some_iff] at h
    obtain ⟨b,e,rfl⟩ := h
    simp only [extent,List.length_append,octets,List.length_ofFn]
    exact (frame f r b l.2 e).1

def category : Op → ℕ
  | .start => 0
  | .reseedAt => 1
  | .readAt _ => 2
  | .absorb _ => 3
  | .skip => 4

theorem classes (o q : Op) (n : ℕ) (h : extent o n) (g : extent q n) :
    category o = category q ∧ offset o = offset q := by
  have hn : header.length+2037+32 > 2109 ∧ header.length+2037+32 < 2152 := by decide
  cases o <;> cases q <;> first | exact ⟨rfl,rfl⟩ | contradiction |
    (simp only [extent,sizes,List.mem_cons,List.not_mem_nil,or_false] at h g; omega)

#print axioms frame
#print axioms rangeOf
#print axioms classes
end V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
