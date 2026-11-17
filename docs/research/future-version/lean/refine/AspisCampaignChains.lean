import AspisCampaignExecution

/-! Completed causal chains survive log extension with their ORIGINAL table
and sampler. This does not assign a consumer to an oracle read. -/
set_option autoImplicit false
namespace AspisCampaign
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.MemoizedProgramLaw
variable {I A X M C Y : Type} [DecidableEq I] [Inhabited A]

theorem bfollow_append (g : Y → List A → C) (pre tail : List (I × A))
    (own : BS I A Y) (pend : List (I × Option A)) (t : Table I A) (out : C)
    (h : bfollow g pre own pend t = some out) :
    bfollow g (pre ++ tail) own pend t = some out := by
  induction pre generalizing own pend t with
  | nil =>
      change finished g (pushSpawns own pend).1 (pushSpawns own pend).2 = some out at h
      cases tail with
      | nil => exact h
      | cons cell rest => simpa only [List.nil_append, bfollow, h] using h
  | cons cell rest ih =>
      rcases cell with ⟨a,v⟩
      cases hf : finished g (pushSpawns own pend).1 (pushSpawns own pend).2 with
      | some c => simpa only [List.cons_append, bfollow, hf] using h
      | none =>
          simp only [List.cons_append, bfollow, hf] at h ⊢
          split_ifs at h ⊢ <;> first | contradiction | exact ih _ _ _ h

/-- An extension preserves the very same fresh start, decoder result,
pre-answer table, completed output, and bad predicate. Thus multiple later
consumers do not multiply this event. -/
theorem hitsChain3_append (dec : Dec X M C I A Y)
    (bad : Prefix X M C → M → Table I A → C → Prop)
    (t : Table I A) (pre tail : List (I × A)) :
    hitsChain3 dec bad t pre → hitsChain3 dec bad t (pre ++ tail) := by
  induction pre generalizing t with
  | nil => exact False.elim
  | cons cell rest ih =>
      rcases cell with ⟨a,v⟩
      rintro (⟨fresh,own,pend,g,p,m,c,hd,hf,hb⟩ | later)
      · exact Or.inl ⟨fresh,own,pend,g,p,m,c,hd,
          bfollow_append g ((a,v)::rest) tail own pend t (p,m,c) hf,hb⟩
      · exact Or.inr (ih (put t a v) later)

#print axioms bfollow_append
#print axioms hitsChain3_append
end AspisCampaign
