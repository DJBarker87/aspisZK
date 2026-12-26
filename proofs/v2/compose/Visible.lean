import compose.Withdrawal

noncomputable section
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace V2.Compose.Linked.Withdrawal
open V2.Sound.RO.Exchange V2.Refine V2.Refine.Fwd8 V2Model V2.Funds10.Sample
variable {R I V : Type} (d : Withdrawal R I V)

/-- One observed list, with a digest for each verifier request. The list
can contain other calls and repeated keys. -/
def Visible (b : V2.Sound.RO.Exchange.Bytes) (z : Trace) : Prop :=
  ∃ H, SHA H ∧ ∀ c, Invoked (withdrawal d.accounts) c → c.actual →
    Iff.CommonCaller c.pub (some c.slices) pay envelope ∧ bytes c.proof.val = b ∧
    TraceContains z (value ∘ H) (callsOf
      (Observed.verify_unobserved_with_slices c.pub (some c.slices) c.proof ()) H)

/-- `Visible` on the executed CPI context `(id, accounts)` only (UNIFY10): one verifier call was
executed there and every call executed there is visible. The program id and account slice are the
ones of the Pool's executed CPI, so no call executed under other accounts is quantified over. -/
def VisibleAt (id : V2.Funds5.PK)
    (accounts : Aeneas.Std.Slice AspisV2.solana_account_info.AccountInfo)
    (b : V2.Sound.RO.Exchange.Bytes) (z : Trace) : Prop :=
  ∃ H, SHA H ∧ (∃ c, InvokedAt id accounts (withdrawal d.accounts) c ∧ c.actual) ∧
    ∀ c, InvokedAt id accounts (withdrawal d.accounts) c → c.actual →
    Iff.CommonCaller c.pub (some c.slices) pay envelope ∧ bytes c.proof.val = b ∧
    TraceContains z (value ∘ H) (callsOf
      (Observed.verify_unobserved_with_slices c.pub (some c.slices) c.proof ()) H)

theorem logged_of_visible {c : Call} {H : V2.Sound.RO.Exchange.Bytes → Block}
    (spec : SHA H) {z : Trace} (s : Sample R 1 Qpriv) (sub : z.Sublist (d.source.trace s))
    (calls : TraceContains z (value ∘ H) (callsOf
      (Observed.verify_unobserved_with_slices c.pub (some c.slices) c.proof ()) H)) :
    c.logged (d.source.trace s) := by
  refine ⟨H,spec,?_⟩
  intro p hp
  have same : (d.source.trace s).lookup (keyBytes p) = some (value (H (keyBytes p))) :=
    lookup_eq_some_of_mem_consistent (byteRun_consistent _ _ _) (sub.subset (calls _ hp))
  have back : fromDigest (value (H (keyBytes p))) = H (keyBytes p) :=
    value_inj (fromDigest_value _)
  rw [recordedHandler,same,show syscall p = Aeneas.Std.Result.ok (H (keyBytes p)) from spec p]
  simp only [back]

/-- Freeze the submitted proof. Use exactly one visible request list to
select executions. The choice is made before the random draws. -/
def fixed (b : V2.Sound.RO.Exchange.Bytes) (z : Trace) : Withdrawal R I V :=
  { d with
    committed := fun out => out.1 = z
    source := { d.source with
      build := fun pub =>
        let p := d.source.build pub
        { p with submit := fun view i => { p.submit view i with proof := b } } } }

def fixed_coupling (b : V2.Sound.RO.Exchange.Bytes) (z : Trace) (C : d.source.Coupling) :
    (d.fixed b z).source.Coupling :=
  ⟨C.honest,⟨rfl,C.model.seedLaw,C.model.seedEntropy,C.model.rustMasked⟩,C.marginal,C.asks⟩

#print axioms logged_of_visible
#print axioms fixed_coupling
end V2.Compose.Linked.Withdrawal
