import AspisPrivacyCertificate63_64w6

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Five physical asks for one of the two distinct entered nonces. -/
def collisionFrames64 (x : AspisRR.Public) (variant : Fin 256) (nonce : State) : Prelude.Trace :=
  [.statement x.pubBytes,.precommit x.pubBytes variant (word36s 7) nonce,
   collisionMaskFrame64 nonce,.expand false (word36s 5) 0,.expand false (word36s 5) 1]

/-- Concrete five-read native prelude, with its actual reservation retained.
ADDED inputs are public shape, successful entropy, one of the two nonces,
and absence of that nonce from the previous store. -/
theorem collisionPrelude64 (st : Statement) (w : Witness) (coins : Coins) (enc : Encoder480)
    (available : Fin 16 → Bool) (store : Store) (nonce : State)
    (guard_added : sourcePublicCheck st.pub = true)
    (entropy_added : getSecrets coins available = .ok ⟨nonce,word36s 3,word36s 4⟩)
    (nonce_added : nonce = word36s 1 ∨ nonce = word36s 2)
    (reserved_added : ¬∃ old ∈ store, old.2 = nonce) :
    eval (collisionHash64 st.pub) (preludeCode st w coins enc available store) =
      (reads (collisionHash64 st.pub) (collisionFrames64 st.pub st.variant nonce),
       ⟨.Rejected .maskExhausted,store ++ [(word36s 7,nonce)],collisionFrames64 st.pub st.variant nonce⟩) := by
  have vals := collisionHash_values64 st.pub st.variant guard_added
  have seed : collisionHash64 st.pub (collisionMaskFrame64 nonce).address = word36s 5 := by
    rcases nonce_added with first_added | second_added
    · rw [first_added]; exact vals.2.2.1
    · rw [second_added]; exact vals.2.2.2.1
  have rejected := stream_reject64 (collisionHash64 st.pub) false (word36s 5) 21344
    (vals.2.2.2.2 _ 0) (vals.2.2.2.2 _ 1)
  have pv : answer (collisionHash64 st.pub) (.statement st.pub.pubBytes) = word36s 7 := vals.1
  have bv : answer (collisionHash64 st.pub)
      (.precommit st.pub.pubBytes st.variant (word36s 7) nonce) = rejectBlock64 := vals.2.1 nonce
  have mv : answer (collisionHash64 st.pub) (maskFrame ⟨word36s 7,rejectBlock64,nonce⟩ (word36s 3)) = word36s 5 := seed
  rw [preludeCode_eval]
  simp only [prelude,entropy_added,pv,bv,reserve,if_neg reserved_added,material,mv,rejected,finiteResult,finiteOutcome]
  rfl

#print axioms collisionPrelude64
end PTOP.AspisPrivacyCertificate62
