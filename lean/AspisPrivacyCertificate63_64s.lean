import AspisPrivacyCertificate63_64r

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Isolated actual prelude reservation branch. ADDED entropy_added and
reserved_added name input validity and an existing store entry. -/
theorem prelude_reservation64 (a : Nat) (st : Statement) (w : Witness) (coins : Coins)
    (enc : Encoder480) (available : Fin 16 → Bool) (store : Store) (sec : Secrets)
    (entropy_added : getSecrets coins available = .ok sec)
    (reserved_added : ∃ old ∈ store, old.2 = sec.nonce) :
    prelude33 a st w coins enc available store =
      .ask ((a,.statement,0),(ExtraFrame.statement st.pub.pubBytes).address) (fun pv =>
        .ask ((a,.precommit,0),(ExtraFrame.precommit st.pub.pubBytes st.variant pv sec.nonce).address)
          (fun _ => .done ⟨.Rejected .reservation,store,
            [ExtraFrame.statement st.pub.pubBytes,
             ExtraFrame.precommit st.pub.pubBytes st.variant pv sec.nonce]⟩)) := by
  simp only [prelude33,entropy_added,mark33,askAll,AspisV8R19.OracleProgramOps.bind,answerAt,List.getElem?_cons_zero,Option.getD_some,
    reserve,if_pos reserved_added]

#print axioms prelude_reservation64
end PTOP.AspisPrivacyCertificate62
