import RootFrame
namespace V2.Refine
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
noncomputable section
open scoped Classical

variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

def ScriptRoots (b : Script Q) (x : Bytes) :=
  octets (b .copy 0).root = slice x 16 32 ∧
  octets (b .theta 0).root = slice x 73 32 ∧
  octets (b .fold₁ 0).root = slice x 10120 32

theorem recorded_roots {x claims data : Bytes} {s : Stops} {z : Digest} (recd : Recorded t e l)
    (ok : parseProof t (script recd) x claims s data = some z) : ScriptRoots (script recd) x := by
  simp only [parseProof,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,gu,_,gv,_,_,run⟩ := ok
  have valid : data.length = 2037 ∧ format x := by
    by_contra bad
    simp [guard,bad] at gu
  have sr : (slice x 16 32).length = 32 := by simp [slice,valid.2.1]
  have read : input t (script recd .copy 0).pos = header ++ data ++ slice x 16 32 := by
    by_contra bad
    simp only [guard,bad,↓reduceIte] at gv
    contradiction
  have lab := record_label recd .copy 0 (by decide)
  dsimp only at lab
  rw [read,(parse_initial data _ valid.1 sr).2] at lab
  have first := (Key.ask.inj lab).2.2.2.2.symm
  refine ⟨?_,?_,?_⟩
  · rw [first,prefix_root (by rw [List.length_append,valid.1]) sr.ge,List.take_of_length_le sr.le]
  · have key4 := root_from_row recd run (r := 4) (by decide) (.inl rfl)
      (tag := [1]) (n := 32) rfl le_rfl rfl
    change octets (script recd .theta 0).root = (slice x 73 32).take 32 at key4
    rw [key4,slice,List.take_take,min_self]
  have key33 := root_from_row recd run (r := 33) (by decide) (.inr rfl)
    (tag := []) (n := 272) rfl (by decide) rfl
  change octets (script recd .fold₁ 0).root = (slice x 10120 272).take 32 at key33
  rw [key33,slice,List.take_take]
  rfl

#print axioms recorded_roots
end
end V2.Refine
