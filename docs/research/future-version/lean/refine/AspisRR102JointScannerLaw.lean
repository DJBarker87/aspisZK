import AspisRR102Q22Kernel

/-! Transport through the existing complete honest-call joint law. No new
probabilistic contract, independence premise or distinctness premise. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round102
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.ReadScope
attribute [local instance] Classical.propDecidable

/-- Exact joint-record law plus the existing chronological log provider
transports the interpreter theorem. The history table stores its prior log.
All tape values, rejected paths and private execution are retained. -/
theorem conditionalTable_earliestQ22 {Tape : Type}
    (S : AspisRR.Repaired.Simulator Tape) (n c : Nat)
    (code : Fin n → AspisRR.Public → AspisRR.History → Program Bytes State (JointCall Tape))
    (law : ConditionalTableLawFixed S n code)
    (provider : ChronologicalProviderFixed n c code)
    (iv : State) (Q : Nat) (x : AspisRR.Public) (h : AspisRR.History)
    (cached : ∀ av ∈ h.log, h.table av.1 = some av.2)
    (absorb : Bytes) (kind : Round84.Kind) (frame : Round84.Frame x kind absorb)
    (notAdvance : kind ≠ .advance) (notSqueeze : kind ≠ .squeeze)
    (M : Finset (Fin (2^18))) :
    ((S x h).map (fun ow => ow.2 *
      (if ChainScannerEvent iv Q h.log h.table absorb (RawScannerInside M) (ow.1.log,ow.1)
       then (1 : ℚ) else 0))).sum ≤
      (M.card.choose 22 : ℚ) / (Nat.choose 262144 22 : ℚ) := by
  letI : Nonempty (Fin n) := ⟨⟨0,law.1⟩⟩
  rw [law.2.2 x h (fun r =>
    if ChainScannerEvent iv Q h.log h.table absorb (RawScannerInside M) (r.log,r)
    then (1 : ℚ) else 0)]
  calc
    _ = mean (fun seed => lazyMean (code seed x h) h.table
        (fun r => if ChainScannerEvent iv Q h.log h.table absorb (RawScannerInside M) r then (1 : ℚ) else 0)) := by
      apply mean_congr
      intro seed
      apply lazyMean_eval_congr
      intro H
      rw [(provider.2 seed x h H).1]
    _ ≤ _ := le_trans (FS.mean_mono (fun seed =>
      earliestQ22_coverage iv Q x absorb kind frame notAdvance notSqueeze h.log h.table cached
        (code seed x h) M)) (le_of_eq (mean_const _))

#print axioms conditionalTable_earliestQ22
end AspisRR.Round102
end
