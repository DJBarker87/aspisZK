import PublicRetryNonretry

noncomputable section
open Classical
namespace ManySpend.PublicSampler
open PTOP.ComposeTerminal31P PVSim.Causal
set_option autoImplicit false

/-- A public scan of the first terminal decision, independent of sampler draws. -/
def firstTerminal (env : Nat → Option Terminal21) : Nat → Nat → Option (Nat × Terminal21)
  | 0,_ => none
  | n+1,k => match env k with
    | some tag => some (k,tag)
    | none => firstTerminal env n (k+1)

/-- Pure public scan head equation, separated from retry outcome transport. -/
theorem firstTerminal_hit (env : Nat → Option Terminal21) (n k : Nat)
    (tag : Terminal21) (h : env k = some tag) :
    firstTerminal env (n+1) k = some (k,tag) := by
  simp only [firstTerminal,h]

/-- If every terminal comes from the public environment, an observed terminal
has the unique first public terminal index. Earlier retries cannot skip it. -/
theorem runRetry_terminal_index {S Pi : Type}
    (step : Nat → S → Outcome31 Pi) (env : Nat → Option Terminal21)
    (terminal : ∀ k seed tag, step k seed = .inl tag ↔ env k = some tag) :
    ∀ (n k : Nat) (tape : Fin n → S) (i : Fin n) (tag : Terminal21),
      runRetry step retry31 n k tape = some (i,.inl tag) →
      firstTerminal env n k = some (k+i.val,tag) := by
  intro n
  induction n with
  | zero => intro k tape i; exact Fin.elim0 i
  | succ n ih =>
    intro k tape i tag h
    unfold runRetry call31 at h
    split at h
    · rename_i hr
      have he : env k = none := by
        cases heq : env k with
        | none => rfl
        | some t =>
          have hs := (terminal k (tape 0) t).mpr heq
          simp only [hs,retry31] at hr
      cases ht : call31 step retry31 n (k+1) (Fin.tail tape) with
      | none => simp [ht] at h
      | some z =>
        have hz : (z.1.succ,z.2) = (i,Sum.inl tag) := by
          simpa only [ht,Option.map_some,Option.some.injEq] using h
        have hi := congrArg (fun z => (z.1 : Fin (n+1)).val) hz
        have ho : z.2 = Sum.inl tag := congrArg Prod.snd hz
        have ht' : runRetry step retry31 n (k+1) (Fin.tail tape) = some (z.1,Sum.inl tag) :=
          ht.trans (congrArg (fun out => some (z.1,out)) ho)
        have result := ih (k+1) (Fin.tail tape) z.1 tag ht'
        rw [firstTerminal,he]
        have index : k+i.val = (k+1)+z.1.val := by
          change z.1.val+1 = i.val at hi
          omega
        simpa only [index] using result
    · rename_i hr
      have hz := Option.some.inj h
      have hi := congrArg (fun z => (z.1 : Fin (n+1)).val) hz
      have ho : step k (tape 0) = Sum.inl tag := congrArg Prod.snd hz
      have he := (terminal k (tape 0) tag).mp ho
      rw [firstTerminal_hit env n k tag he]
      have hi0 : i.val = 0 := by simpa using hi.symm
      simp only [hi0,Nat.add_zero]

end ManySpend.PublicSampler
end
#print axioms ManySpend.PublicSampler.runRetry_terminal_index
