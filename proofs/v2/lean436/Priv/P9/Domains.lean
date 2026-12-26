import Priv.P9.BlockKeys

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open Sound.RO Sound.RO.Exchange Strict.Sequential
open scoped Classical
set_option autoImplicit false
local instance : Nonempty (Fin internal) := ⟨prior (old 0)⟩

def zone : Input → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 2
  | _ => 3

def family (x : AllWords) (k : Bytes) : ℕ :=
  if k.length = 36 then zone (address.symm (Function.invFun x (digest k 0)))
  else if k.length = 66 then if k.head? = some 0x52 then 0 else 3
  else if k.length ∈ [182,184,135,137] then 1
  else if k.length ∈ [37,69,79] then 2
  else if k.length ∈ sizes ∨ k.length ∈ [33,34,35,header.length+2037+32] then 3
  else 0

def basic (n : ℕ) : ℕ :=
  if n ∈ [182,184,135,137] then 1 else if n ∈ [37,69,79] then 2
  else if n ∈ sizes ∨ n ∈ [33,34,35,header.length+2037+32] then 3 else 0

theorem defaultCase (x : AllWords) (k : Bytes) (h : k.length ≠ 36) (g : k.length ≠ 66) :
    family x k = basic k.length := by rw [family,if_neg h,if_neg g]; rfl

theorem regular (x : AllWords) (k : Bytes) (l : List ℕ) (j : ℕ)
    (test : ∀ n ∈ l, n ≠ 36 ∧ n ≠ 66 ∧ basic n = j) (h : k.length ∈ l) :
    family x k = j := by
  obtain ⟨a,b,c⟩ := test _ h
  exact (defaultCase x k a b).trans c

theorem shortKey (x : AllWords) (inj : Function.Injective x) (k : Bytes) (i : Input)
    (len : k.length = 36) (eq : digest k 0 = x (address i)) : family x k = zone i := by
  rw [family,if_pos len,eq,Function.leftInverse_invFun inj,Equiv.symm_apply_apply]

variable (p : Public) (d : Digest) (b : Payload) (f : Fin 8 → Frames) (x : AllWords)
  (inj : Function.Injective x)

include inj in
theorem baseCase (i : Fin m) (k : Bytes) (h : (circuit p d b).input i (x ∘ prior) = some k) :
    family x k = 0 := by
  change read _ _ _ _ (clock.symm i) = _ at h
  rcases e : clock.symm i with i|i|i <;> rw [e,read] at h
  · have len := lengths p d _ _ k h
    have table : ∀ j : Fin 10, size j ≠ 36 ∧ size j ≠ 66 ∧ basic (size j) = 0 := by decide
    rw [defaultCase x k (by rw [len]; exact (table _).1) (by rw [len]; exact (table _).2.1),
      len]
    exact (table _).2.2
  · have len := (congrArg List.length (Option.some.inj h)).symm.trans (extraLength p d _ i)
    rw [defaultCase x k (by omega) (by omega),len]; decide
  · obtain rfl := Option.some.inj h
    let z := (x ∘ prior) ∘ wire
    have len := forestLength z b i
    by_cases q : (key z b i).length = 36
    · have hv := Forest.protects z b i
      rw [field,if_pos q] at hv
      exact shortKey x inj _ (.inl (wire (pin i))) q hv
    by_cases u : (key z b i).length = 66
    · have first : (key z b i).head? = some 0x52 := by
        obtain ⟨t,j|j|j⟩ := i
        · simp [key,le32,octets] at u
        · simp [key,octets] at u; unfold width at u; split at u <;> contradiction
        · rfl
      change family x (key z b i) = _
      rw [family,if_neg q,if_pos u,if_pos first]
    refine regular x _ [194,546] 0 (by decide) ?_
    change (key z b i).length ∈ _
    simpa [q,u] using len

theorem seedsCase (i : Seeds) : family x (seedKey p d x i) = 1 := by
  refine regular x _ [182,184,135,137] 1 (by decide) ?_
  rw [seedLength]; exact seedRange _

include inj in
theorem blocksCase (i : BlocksAt) : family x (blockKey x i) = 2 := by
  have len := blockLen x i
  by_cases q : lengthOf i.2 = 36
  · have hv := blockPin x i
    obtain ⟨t,j|j|j⟩ := i
    · simp [lengthOf] at q
    · simp [lengthOf] at q
    · exact shortKey x inj _ (.inr (.inl (t,col j.1))) (len.trans q) hv
  refine regular x _ [37,69,79] 2 (by decide) ?_
  rw [len]
  simpa [q] using blockRange i.2

#print axioms baseCase
#print axioms seedsCase
#print axioms blocksCase
end V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
