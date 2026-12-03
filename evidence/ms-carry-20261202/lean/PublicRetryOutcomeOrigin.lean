import PublicRetrySampler
noncomputable section
open Classical
namespace ManySpend.PublicSampler
open PTOP.ComposeTerminal31P
set_option autoImplicit false

/-- A returned retry-loop outcome was produced by its reported absolute
attempt index. The existential seed suffices for pointwise attempt invariants. -/
theorem runRetry_returned {S O : Type} (step : Nat → S → O) (retry : O → Prop) :
    ∀ (n k : Nat) (tape : Fin n → S) (i : Fin n) (o : O),
      runRetry step retry n k tape = some (i,o) →
      ∃ seed, step (k+i.val) seed = o := by
  intro n
  induction n with
  | zero => intro k tape i; exact Fin.elim0 i
  | succ n ih =>
    intro k tape i o h
    unfold runRetry call31 at h
    split at h
    · cases ht : call31 step retry n (k+1) (Fin.tail tape) with
      | none => simp [ht] at h
      | some z =>
        have hz : (z.1.succ,z.2) = (i,o) := by
          simpa only [ht,Option.map_some,Option.some.injEq] using h
        have hi := congrArg (fun z => (z.1 : Fin (n+1)).val) hz
        have ho : z.2 = o := congrArg Prod.snd hz
        obtain ⟨seed,hs⟩ := ih (k+1) (Fin.tail tape) z.1 z.2 ht
        refine ⟨seed,?_⟩
        have index : k+i.val = (k+1)+z.1.val := by
          change z.1.val+1 = i.val at hi
          omega
        rw [index,hs,ho]
    · have hz := Option.some.inj h
      have hi := congrArg (fun z => (z.1 : Fin (n+1)).val) hz
      have ho : step k (tape 0) = o := congrArg Prod.snd hz
      have hi0 : i.val = 0 := by simpa using hi.symm
      exact ⟨tape 0,by simpa only [hi0,Nat.add_zero] using ho⟩

end ManySpend.PublicSampler
end
#print axioms ManySpend.PublicSampler.runRetry_returned
