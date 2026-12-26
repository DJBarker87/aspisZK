import P9.Agreement
import P9.Guide

noncomputable section
namespace V2.Sound.RO.Exchange.Strict.Sequential
open IOP IOP.Payment
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

variable (D : Geometry M F G) (layout : Layout M F G Bytes)
  (s : Statement) (C₀ : Codes D)
local notation "m" => Record.excluded
local notation "S" => Game D m
local notation "A" => completeAir s D

theorem aligned (a : Packet D) (p : Strategy S)
    (blocks : ∀ i, i ≠ .masked → i ≠ .finalRounds →
      msg D m a.w p i = play S (full D layout s C₀ a) i a.w)
    (masked : msg D m a.w p .masked = play S (full D layout s C₀ a) .masked a.w)
    (last : ∀ j, (msg D m a.w p .finalRounds : Sequence F G 6 1 2) j
      (prefixAt j (a.w .finalRounds)) =
      (play S (full D layout s C₀ a) .finalRounds a.w : Sequence F G 6 1 2) j
        (prefixAt j (a.w .finalRounds))) :
    Tables D A m (messages D layout a) a.w p booleanRows (links s) := by
  have t := tables D s C₀ (messages D layout a) booleanRows (actualTruth D layout s C₀ a) a.w
    (fun v h _ => truthChain D layout s C₀ a v h)
  obtain ⟨z,hz,rec⟩ := t.final.partialSums
  refine ⟨⟨t.final.evaluation,?_,?_,z,hz,?_⟩,?_,?_,?_,?_,?_,t.endpoint,?_,?_⟩
  · rw [blocks .residual (by decide) (by decide)]; exact t.final.residuals
  · rw [blocks .finalBatch (by decide) (by decide)]; exact t.final.pair
  · intro i; rw [last i]; exact rec i
  · rw [blocks .affineBatch (by decide) (by decide)]; exact t.parity
  · rw [blocks .affineBatch (by decide) (by decide)]; exact t.values
  · rw [blocks .kappa (by decide) (by decide)]; exact t.kappa
  · rw [blocks .fold₀ (by decide) (by decide)]; exact t.first
  · rw [blocks .fold₁ (by decide) (by decide)]; exact t.second
  · intro v h code
    obtain ⟨r,e,u,q,b,c⟩ := t.semantic v h code
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [blocks .theta (by decide) (by decide)]; exact r
    · rw [blocks .equality (by decide) (by decide)]; exact e
    · rw [blocks .mu (by decide) (by decide)]; exact u
    · rw [blocks .eta (by decide) (by decide)]; exact q
    · rw [masked]; exact b
    · rw [masked]; exact c
  · obtain ⟨r,e,u,q⟩ := t.copy
    refine ⟨r,e,?_,q⟩
    rw [blocks .copy (by decide) (by decide)]; exact u

variable {Q : ℕ} {u : User} {e : Fin orderF ≃ F} {t : Exchange.Trace}
  (packing : Packing (v2 e) (Game D Record.excluded))
  (c : Claim D Q) {l : Log Bytes (Raw (v2 e))} (v : Lift e u Q t l)
local notation "sample" => grouped (v2 e) S packing
def aux : Auxiliary D (Raw (v2 e)) :=
  fun pre path key => guide D layout s C₀ (inspect layout D sample pre path key)

local notation "reader" => readPrefix D layout sample Payload.decode (aux D layout s C₀ packing)
local notation "joined" => combine D reader (calls D c v)
local notation "a" => whole layout D c v

theorem registration (hr : Read e D packing t c) (ho : ordered t c.script) :
    Tables D A m (messages D layout a) c.w joined booleanRows (links s) := by
  apply aligned D layout s C₀ a joined
  · intro i hm hf
    have h := blockGuide layout s C₀ i hm hf
      (agreement v hr ho (i := i) (k := 0) (by cases i <;> decide) layout)
    cases i <;> first | contradiction | exact h
  · have h (i : Fin 10) := maskedGuide layout s C₀ i
      (agreement v hr ho (i := .masked) (k := i.val) i.isLt layout)
    refine congrArg₂ Rounds.mk ?_ ?_
    · exact funext fun i => funext fun _ => (h i).1
    · exact funext fun i => funext fun j => funext fun _ => (h i).2 j
  · intro j
    exact endGuide layout s C₀ j
      (agreement v hr ho (i := .finalRounds) (k := j.val) j.isLt layout)

#print axioms aligned
#print axioms registration
end V2.Sound.RO.Exchange.Strict.Sequential
