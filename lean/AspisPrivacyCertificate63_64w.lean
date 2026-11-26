import AspisPrivacyCertificate63_64v3

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Native material evaluation on any exhausted mask stream. The ADDED
hypothesis names the actual stream result, without expanding 21375 samples. -/
theorem material_eval_mask64 (H : Hash) (enc : Encoder480) (w : Witness)
    (c : Context) (sec : Secrets) (store : Store)
    (failed_added : (eval H (streamCode false (H (maskFrame c sec.root).address) 21375 initial)).2.value = none) :
    eval H (materialCode enc w c sec store) =
      let mf := maskFrame c sec.root
      let m := eval H (streamCode false (H mf.address) 21375 initial)
      ((mf.address,H mf.address)::m.1,
       ⟨.Rejected .maskExhausted,store,mf::m.2.trace⟩) := by
  simp only [materialCode,askAll,eval,answerAt,List.getElem?_cons_zero,Option.getD_some,
    eval_bind,failed_added,List.append_nil]

/-- The input's reserved store and exact mask trace propagate to the actual
prelude. ADDED inputs name entropy, successful reservation and mask failure. -/
theorem prelude_eval_mask64 (H : Hash) (st : Statement) (w : Witness) (coins : Coins)
    (enc : Encoder480) (available : Fin 16 → Bool) (store ns : Store) (sec : Secrets)
    (entropy_added : getSecrets coins available = .ok sec)
    (reserve_added : reserve (H (ExtraFrame.statement st.pub.pubBytes).address) sec.nonce store = some ns)
    (failed_added :
      (eval H (streamCode false (H (maskFrame
        ⟨H (ExtraFrame.statement st.pub.pubBytes).address,
         H (ExtraFrame.precommit st.pub.pubBytes st.variant
           (H (ExtraFrame.statement st.pub.pubBytes).address) sec.nonce).address,sec.nonce⟩ sec.root).address)
        21375 initial)).2.value = none) :
    let pf := ExtraFrame.statement st.pub.pubBytes
    let bf := ExtraFrame.precommit st.pub.pubBytes st.variant (H pf.address) sec.nonce
    let c : Context := ⟨H pf.address,H bf.address,sec.nonce⟩
    let mf := maskFrame c sec.root
    let m := eval H (streamCode false (H mf.address) 21375 initial)
    eval H (preludeCode st w coins enc available store) =
      ((pf.address,H pf.address)::(bf.address,H bf.address)::(mf.address,H mf.address)::m.1,
       ⟨.Rejected .maskExhausted,ns,[pf,bf]++mf::m.2.trace⟩) := by
  simp only [preludeCode,entropy_added,askAll,eval,answerAt,List.getElem?_cons_zero,Option.getD_some,
    reserve_added,eval_bind,material_eval_mask64 H enc w _ sec ns failed_added,List.append_nil]

#print axioms material_eval_mask64
#print axioms prelude_eval_mask64
end PTOP.AspisPrivacyCertificate62
