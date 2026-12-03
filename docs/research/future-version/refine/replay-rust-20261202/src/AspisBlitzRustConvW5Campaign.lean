import AspisBlitzRustConvW5Caller
import AspisBlitzRustConvW2Logs
import AspisRRKS4Origin

/-! Instantiation of the generic logged campaign coupling with the model
verifier on the caller image, the caller filter and the Rust verdict bit.
Every hypothesis stays visible; nothing about the emitted code is assumed
beyond the lane's adopted rows (inherited externals, listed in the record),
the PROPOSED allocation row, and the named open residuals. -/
set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustConvW5
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2
open AspisR1 OraclePortStoredExperimentC4
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisV8R19.OracleFiniteSupport AspisRefine.Extension
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- The model program run on the caller image of an entry. -/
def modelOnImage (D : LiteralByteProtocol.Decoder) (d : Input) (c : EntryContext) :
    Program Bytes State Bool :=
  AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (callerImage d c)

theorem modelOnImage_reads (D : LiteralByteProtocol.Decoder) (d : Input) :
    ∀ (H : Bytes → State) (c : EntryContext), (eval H (modelOnImage D d c)).1.length ≤ 1111 :=
  fun H c => AspisRR.RoundKS4.pass_length D (callerImage d c) H

/-- Local discrepancy coverage on a filtered model campaign: from the
adopted rows, the proved forward direction, the proved filter rejection and
the named open converse residual, every disagreement is covered by the
named bad events. -/
theorem rust_campaign_coupling
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (Bad' : EntryContext → (Bytes → State) → Prop)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (alloc : AspisBlitzRustConvW4.ProposedVerifierTryReserveExactSuccess25015)
    (conv : ConverseOffFilter D X callerFilter (callerImage d) Bad')
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (iv : State)
    (budget : ∀ H, ownReads (filtered callerFilter (modelOnImage D d)) id adv H k [] [] ≤ Q)
    (covF : ∀ H, ∀ r ∈ (eval H (simulate (filtered callerFilter (modelOnImage D d)) id adv k [] [] [])).2,
      rustVerdict H r.context = true → Bad D X r.context H (callerImage d r.context) →
        BinCombinedMerkleCollision.Coll iv (Q+k*1111) (r.log, ()))
    (covR : ∀ H, ∀ r ∈ (eval H (simulate (filtered callerFilter (modelOnImage D d)) id adv k [] [] [])).2,
      r.reply = true → (Bad D X r.context H (callerImage d r.context) ∨ Bad' r.context H) →
        BinCombinedMerkleCollision.Coll iv (Q+k*1111) (r.log, ()))
    (s : Finset Bytes) (hs : support (simulate (filtered callerFilter (modelOnImage D d)) id adv k [] [] []) ⊆ s)
    (g : Bytes → State)
    (event : (Bytes → State) → List (Submission Bytes State EntryContext Bool) → Prop) :
    mean (fun h : {q // q ∈ s} → State => indicator
      (event (extendWith s h g) (shadow (filtered callerFilter (modelOnImage D d)) (rustVerdict (extendWith s h g)) adv
        (extendWith s h g) k [] [] []))) ≤
    mean (fun h : {q // q ∈ s} → State => indicator
      (event (extendWith s h g)
        (eval (extendWith s h g) (simulate (filtered callerFilter (modelOnImage D d)) id adv k [] [] [])).2)) +
      BinCombinedMerkleCollision.kappa (Q+k*1111) := by
  refine logged_campaign_mass (modelOnImage D d) callerFilter rustVerdict adv k Q 1111 iv
    (modelOnImage_reads D d) budget ?_ s hs g event
  intro H r hr ne
  refine directional_prefix_coverage (modelOnImage D d) callerFilter (rustVerdict H)
    (fun c => Bad D X c H (callerImage d c))
    (fun c => Bad D X c H (callerImage d c) ∨ Bad' c H) adv H k (Q+k*1111) iv
    (fun c hS => callerFilter_verdict_false c hS H) ?_ ?_ (covF H) (covR H) r hr ne
  · intro c hr' hb
    obtain ⟨input,ha⟩ := of_decide_eq_true hr'
    have himg := rustAccepts_entryImage c H input ha
    have hS : callerFilter c = false := decide_eq_false (not_not.mpr ⟨input,himg⟩)
    have spec := callerImage_spec d c hS
    have ha' : RustAccepts c H (callerImage d c) :=
      (rustAccepts_image_iff c H _ spec).mpr ((rustAccepts_image_iff c H input himg).mp ha)
    exact forward_lib D X ContractNe ContractMap ContractAny ContractUnwrap ContractReserve
      ContractClone c H _ ha' hb
  · intro c hS hm hn
    have spec := callerImage_spec d c hS
    have rev := conv ContractNe ContractMap ContractAny ContractUnwrap ContractReserve
      ContractClone alloc c H hS spec (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h))
      hm
    exact decide_eq_true ⟨_,rev⟩

#check @modelOnImage_reads
#print axioms modelOnImage_reads
#check @rust_campaign_coupling
#print axioms rust_campaign_coupling
end AspisBlitzRustConvW5
end
