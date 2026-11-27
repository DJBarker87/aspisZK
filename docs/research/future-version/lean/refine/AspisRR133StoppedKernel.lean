import AspisRR133WindowBudget
import AspisRR132StoppedTransport

/-! Widened generic stopped kernel and deterministic first-hit preservation.
The actual full-cache history certificate is not constructed here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round133
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable

/-- Stop AFTER the triggering input, retaining its bad-event marker. This
is a trace transformer, not a claim about its adaptive distribution. -/
def stopAtFirst (reads : List (VisitTrace.Origin × Bytes))
    (honest shown : Nat → List State) : List (VisitTrace.Origin × Bytes) :=
  if h : HiddenLabelQuery reads honest shown then reads.take (Nat.find h + 1) else reads

theorem first_hit_preserved (reads : List (VisitTrace.Origin × Bytes))
    (honest shown : Nat → List State) :
    HiddenLabelQuery (stopAtFirst reads honest shown) honest shown ↔
      HiddenLabelQuery reads honest shown := by
  unfold stopAtFirst
  split
  · rename_i h
    constructor
    · intro _; exact h
    · intro _
      obtain ⟨origin,input,label,hit,paid,owned,unseen,window⟩ := Nat.find_spec h
      exact ⟨Nat.find h,origin,input,label,by
        rw [List.getElem?_take_of_succ]; exact hit,paid,owned,unseen,window⟩
  · exact Iff.rfl

/-- Test all windows, with their exact coefficient. The reference program is
label blind. The hypothesis is the syntactic stopped-cache certificate above,
not an assumed probability bound or conditional-entropy assertion. Its
construction for the complete honest game remains a separate obligation. -/
theorem stopped_window_kernel (B windowCap : Nat)
    (D : Bytes → Bytes → (State ≃ State) → Prop)
    (p : (Fin B → State) → Program Bytes State (Option (List (VisitTrace.Origin × Bytes))))
    (q : Program Bytes State (Option (List (VisitTrace.Origin × Bytes))))
    (t : (Fin B → State) → Table Bytes State) (u : Table Bytes State)
    (coverage : ∀ labels, Round132.StoppedCoverage D (p labels) q (t labels) u)
    (budget : ∀ H, ∀ reads, (eval (complete u H) q).2 = some reads → W reads ≤ windowCap) :
    mean (fun labels => lazyMean (p labels) (t labels) (fun r =>
      r.2.elim 0 (fun reads => if ∃ i input origin, (origin,input) ∈ reads ∧
        QueryOrigin origin ∧ Round56.SuppliedLabel input (labels i)
        then (1:ℚ) else 0))) ≤ (windowCap:ℚ)*B/(2:ℚ)^256 := by
  let test := fun (labels : Fin B → State) (reads : List (VisitTrace.Origin × Bytes)) =>
    if ∃ i input origin, (origin,input) ∈ reads ∧ QueryOrigin origin ∧
      Round56.SuppliedLabel input (labels i) then (1:ℚ) else 0
  have step := FS.mean_mono (fun labels => Round132.stopped_coupling D (p labels) q
    (t labels) u (coverage labels) (test labels) (fun _ => by dsimp [test]; split <;> norm_num))
  apply le_trans step
  change mean (fun labels => lazyMean q u (fun r => r.2.elim 0 (test labels))) ≤ _
  rw [← lazyMean_mean q u (fun labels r => r.2.elim 0 (test labels))]
  apply Round102.lazyMean_bound
  intro H
  cases out : (eval (complete u H) q).2 with
  | none => simp only [out,Option.elim_none,mean_const]; positivity
  | some reads =>
      simp only [out,Option.elim_some]
      apply le_trans (fixed_windows B reads)
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast budget H reads out

/-- Conditional generic work-form bound. The coverage premise remains
UNINSTANTIATED for the actual honest campaign; this is not its certificate. -/
theorem stopped_compression_kernel (B C_H k : Nat)
    (D : Bytes → Bytes → (State ≃ State) → Prop)
    (p : (Fin B → State) → Program Bytes State (Option (List (VisitTrace.Origin × Bytes))))
    (q : Program Bytes State (Option (List (VisitTrace.Origin × Bytes))))
    (t : (Fin B → State) → Table Bytes State) (u : Table Bytes State)
    (coverage : ∀ labels, Round132.StoppedCoverage D (p labels) q (t labels) u)
    (paid : ∀ H reads, (eval (complete u H) q).2 = some reads → Round132.C_H reads ≤ C_H)
    (verifier : ∀ H reads, (eval (complete u H) q).2 = some reads →
      verifierCompressions reads ≤ k * C_V) :
    mean (fun labels => lazyMean (p labels) (t labels) (fun r =>
      r.2.elim 0 (fun reads => if ∃ i input origin, (origin,input) ∈ reads ∧
        QueryOrigin origin ∧ Round56.SuppliedLabel input (labels i)
        then (1:ℚ) else 0))) ≤
      64 * ((C_H:ℚ) + k * C_V) * B / (2:ℚ)^256 := by
  have h := stopped_window_kernel B (64 * (C_H + k * C_V)) D p q t u coverage
    (fun H reads out => window_budget reads C_H k (paid H reads out) (verifier H reads out))
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using h

#print axioms first_hit_preserved
#print axioms stopped_window_kernel
#print axioms stopped_compression_kernel
end AspisRR.Round133
