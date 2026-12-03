import PublicRetrySampler
noncomputable section
open Classical
namespace ManySpend.PublicSampler
open PTOP.ComposeTerminal31P PVSim.Causal
set_option autoImplicit false

/-- Pure retry core: the returned outcome is never a retry outcome. -/
theorem runRetry_nonretry {S O : Type} (step : Nat → S → O) (retry : O → Prop) :
    ∀ (n k : Nat) (tape : Fin n → S) (i : Fin n) (o : O),
      runRetry step retry n k tape = some (i,o) → ¬ retry o := by
  intro n
  induction n with
  | zero => intro k tape i; exact Fin.elim0 i
  | succ n ih =>
    intro k tape i o h
    unfold runRetry call31 at h
    split at h
    · rename_i hr
      cases ht : call31 step retry n (k+1) (Fin.tail tape) with
      | none => simp [ht] at h
      | some z =>
        simp only [ht,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        exact h.2 ▸ ih (k+1) (Fin.tail tape) z.1 z.2 ht
    · rename_i hr
      have eq := Option.some.inj h
      have eo : step k (tape 0) = o := congrArg Prod.snd eq
      simpa only [eo] using hr

end ManySpend.PublicSampler
end
#print axioms ManySpend.PublicSampler.runRetry_nonretry
