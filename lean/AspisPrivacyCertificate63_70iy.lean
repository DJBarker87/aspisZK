import AspisPrivacyCertificate63_70ix

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeArithmetic17P PTOP.ComposeArithmetic25P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Pure input core for the ONE payload step: accepted material exposes the
same restricted callback input when its two sampler results agree. Arbitrary
salts, seeds, contexts, stores and oracle addresses may differ. This lemma has
no transcript coordinate/family and performs no recurrence evaluation.
ADDED stream equalities are local mathematical inputs, still to be supplied
by the native segment comparison at the concrete use. -/
theorem material_callback_input_pair70 (HU HV : Hash) (enc : Encoder) (w : Witness)
    (ctxU ctxV : Context) (secU secV : Secrets) (storeU storeV : Store) (rU rV : Ready)
    (acceptedU_added : (material HU enc w ctxU secU storeU).outcome = .Accepted rU)
    (acceptedV_added : (material HV enc w ctxV secV storeV).outcome = .Accepted rV)
    (mask_added : (stream HU false (maskSeedOf17 HU ctxU secU) 21375 initial).value =
      (stream HV false (maskSeedOf17 HV ctxV secV) 21375 initial).value)
    (source_added : (stream HU true (dSeedOf17 HU ctxU secU) 4096 initial).value =
      (stream HV true (dSeedOf17 HV ctxV secV) 4096 initial).value) :
    restrictReady21 rU = restrictReady21 rV := by
  have a := material_accepted25 HU enc w ctxU secU storeU rU acceptedU_added
  have b := material_accepted25 HV enc w ctxV secV storeV rV acceptedV_added
  have masks : rU.maskWords = rV.maskWords := Option.some.inj (a.1.symm.trans (mask_added.trans b.1))
  have sources : rU.dWords = rV.dWords := Option.some.inj (a.2.1.symm.trans (source_added.trans b.2.1))
  change Ready21.mk rU.payload rU.maskWords rU.dWords = Ready21.mk rV.payload rV.maskWords rV.dWords
  rw [a.2.2,b.2.2,masks,sources]

#print axioms material_callback_input_pair70
end PTOP.AspisPrivacyCertificate62
