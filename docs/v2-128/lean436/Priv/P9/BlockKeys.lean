import Priv.P9.Messages

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open Sound.RO Sound.RO.Exchange
open scoped Classical
set_option autoImplicit false

def lengthOf : Expanders → ℕ
  | .inl _ => 79
  | .inr (.inl _) => 69
  | .inr (.inr j) => if j.2 = 0 then 36 else 37

theorem blockLen (x : AllWords) (i : BlocksAt) : (blockKey x i).length = lengthOf i.2 := by
  obtain ⟨t,j|j|j⟩ := i <;>
    simp only [blockKey,blockPrefix,suffix,le64,le32,octets,List.length_append,
      List.length_cons,List.length_nil,List.length_ofFn,lengthOf]
  · rfl
  · rfl
  · split <;> rfl

theorem blockRange (i : Expanders) : lengthOf i ∈ [36,37,69,79] := by
  rcases i with j|j|j <;> simp only [lengthOf] <;> first | decide | split <;> decide

theorem fRow (i j : Blocks 3072) (h : col i.1 = col j.1)
    (s : suffix (.inr (.inr i)) = suffix (.inr (.inr j))) : i = j := by
  have k := congrArg (List.take 4) s
  have e : i.1.val%1024 = j.1.val%1024 := congrArg (fun u : Leaf => u.val)
    (Forest.address (i := ⟨i.1.val%1024,by unfold Sound.N; omega⟩)
      (j := ⟨j.1.val%1024,by unfold Sound.N; omega⟩) k)
  have hi := congrArg Fin.val h
  simp only [col] at hi
  have eq : i.1 = j.1 := Fin.ext (by omega)
  refine Prod.ext eq ?_
  simp only [suffix,eq,List.append_cancel_left_eq] at s
  split_ifs at s <;> first | contradiction | omega

theorem blockInj (x : AllWords) (inj : Function.Injective x) (i j : BlocksAt)
    (eq : blockKey x i = blockKey x j) : i = j := by
  have l := congrArg List.length eq
  rw [blockLen,blockLen] at l
  have dom : blockPrefix i.2 = blockPrefix j.2 := by
    obtain ⟨t,i|i|i⟩ := i
    all_goals obtain ⟨u,j|j|j⟩ := j
    all_goals first | rfl | (simp only [lengthOf] at l; first | omega | split_ifs at l <;> omega)
  have w := blockPin x i
  rw [dom,eq,blockPin] at w
  have pin := inj w.symm
  unfold blockKey at eq
  rw [dom,← w,List.append_cancel_left_eq] at eq
  obtain ⟨t,i|i|i⟩ := i
  all_goals obtain ⟨u,j|j|j⟩ := j
  all_goals simp only [blockSource,seedAt,tagAt,prior,Sum.inl.injEq,Sum.inr.injEq,
    Prod.mk.injEq,reduceCtorEq,Equiv.apply_eq_iff_eq] at pin
  all_goals try (simp only [lengthOf] at l; split_ifs at l <;> omega)
  · rw [pin.1,counterUnique (by decide) i j eq]
  · rw [pin.1,counterUnique (by decide) i j eq]
  · rw [pin.1,fRow i j pin.2 eq]

variable (p : Public) (d : Digest) (x : AllWords)
def seedLen (j : Fin 5) := (seedDomain j).length + (if j.val < 2 then 145 else 113)

theorem seedLength (i : Seeds) : (seedKey p d x i).length = seedLen i.2 := by
  unfold seedKey seedLen
  dsimp only
  split <;> simp only [context,octets,List.length_append,List.length_ofFn,List.length_cons,
    List.length_nil]

theorem seedRange (j : Fin 5) : seedLen j ∈ [182,184,135,137] := by
  fin_cases j <;> decide

theorem seedInj (inj : Function.Injective x) (i j : Seeds)
    (eq : seedKey p d x i = seedKey p d x j) : i = j := by
  have l := congrArg List.length eq
  rw [seedLength,seedLength] at l
  have pre (u : Seeds) : (seedKey p d x u).take (seedDomain u.2).length = seedDomain u.2 := by
    unfold seedKey
    dsimp only
    split <;> simp only [List.append_assoc,List.take_left]
  have table : ∀ i j, seedLen i = seedLen j → (seedDomain i).length = (seedDomain j).length := by
    decide
  have k := pre i
  rw [eq,table _ _ l,pre] at k
  have same : j.2 = i.2 := (show ∀ a b, seedDomain a = seedDomain b → a = b by decide) _ _ k
  have hv := seedPin p d x j
  rw [same,← eq,seedPin] at hv
  have pin := inj hv
  simp only [seedSource,same] at pin
  split at pin <;> simp only [prior,old,tagAt,Equiv.apply_eq_iff_eq,Sum.inl.injEq,
    Sum.inr.injEq,Prod.mk.injEq] at pin <;> exact Prod.ext pin.1 same.symm

#print axioms blockInj
#print axioms seedInj
end V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
