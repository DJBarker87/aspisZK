import AspisPrivacyCertificate63_68f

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

def sanityStore68 : Store := [(word36s 7,indexState66 2),(word36s 7,word36s 9)]

def sanityFirstFrames68 (x : AspisRR.Public) (v : Fin 256) : Prelude.Trace :=
  [sanityFrame68 x v 0,sanityFrame68 x v 1,sanityFrame68 x v 2,
   sanityFrame68 x v 3,sanityFrame68 x v 4]

/-- Local entropy facts; availability is the only ADDED premise. -/
theorem sanity_entropy68 (available : Fin 16 → Bool)
    (available_added : available 0 = true) (changed : Bool) (k : Fin 8)
    (attempt_added : k.val < 2) :
    getSecrets (coinsOf50 (sanityCoins68 changed) k) available =
      .ok ⟨if changed && decide (k = 1) then word36s 9 else indexState66 (k.val+1),word36s 3,word36s 4⟩ := by
  have nz1_added : nonzero (indexState66 1) := ⟨0,by norm_num [indexState66]⟩
  have nz2_added : nonzero (indexState66 2) := ⟨0,by norm_num [indexState66]⟩
  have nz9_added : nonzero (word36s 9) := ⟨0,by decide⟩
  have nz3_added : nonzero (word36s 3) := ⟨0,by decide⟩
  have nz4_added : nonzero (word36s 4) := ⟨0,by decide⟩
  have cases_k_added : k = 0 ∨ k = 1 := by
    have : k.val = 0 ∨ k.val = 1 := by omega
    rcases this with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases cases_k_added with rfl | rfl
  all_goals cases changed
  all_goals
    simp only [coinsOf50,sanityCoins68,distinctCoins67,Function.update]
    norm_num [getSecrets,nz1_added,nz2_added,nz9_added,distinctCoins67]
    rw [List.finRange_succ]
    norm_num [entropy,distinctCoins67,available_added,nz1_added,nz2_added,nz3_added,nz4_added,nz9_added]

/-- Exact native prelude of the first failed attempt. All ADDED hypotheses
are its original public check and its successful entropy result. -/
theorem sanityPrelude68 (st : Statement) (w : Witness) (coins : Coins) (enc : Encoder480)
    (available : Fin 16 → Bool)
    (guard_added : sourcePublicCheck st.pub = true)
    (entropy_added : getSecrets coins available = .ok ⟨indexState66 1,word36s 3,word36s 4⟩) :
    eval (sanityHash68 st.pub st.variant) (preludeCode st w coins enc available sanityStore68) =
      (reads (sanityHash68 st.pub st.variant) (sanityFirstFrames68 st.pub st.variant),
       ⟨.Rejected .maskExhausted,sanityStore68 ++ [(word36s 7,indexState66 1)],
         sanityFirstFrames68 st.pub st.variant⟩) := by
  let H := sanityHash68 st.pub st.variant
  have vals := sanityHash_values68 st.pub st.variant guard_added
  have pv : answer H (.statement st.pub.pubBytes) = word36s 7 := vals 0
  have bv : answer H (.precommit st.pub.pubBytes st.variant (word36s 7) (indexState66 1)) = indexState66 1 := vals 1
  have mv : answer H (maskFrame ⟨word36s 7,indexState66 1,indexState66 1⟩ (word36s 3)) = indexState66 2 := vals 2
  have sample := sample_two_reject66 H (indexState66 2) (vals 3) (vals 4)
  have stream : stream H false (indexState66 2) 21375 initial =
      ⟨none,⟨2,secondReject66,8⟩,[.expand false (indexState66 2) 0,.expand false (indexState66 2) 1]⟩ := by
    rw [PVSim.Prelude.stream,sample]
  have n12_added : indexState66 2 ≠ indexState66 1 := by
    intro impossible_added
    have byte_added := congrArg Fin.val (congrFun impossible_added 0)
    norm_num [indexState66] at byte_added
  have n19_added : word36s 9 ≠ indexState66 1 := by
    intro impossible_added
    have byte_added := congrArg Fin.val (congrFun impossible_added 0)
    norm_num [indexState66,word36s] at byte_added
  have reserved : ¬∃ old ∈ sanityStore68, old.2 = indexState66 1 := by
    simp [sanityStore68,n12_added,n19_added]
  rw [preludeCode_eval]
  change (let p := prelude st w coins H (eraseEncoder enc) available sanityStore68; (reads H p.trace,finiteResult p)) = _
  simp only [prelude,entropy_added,pv,bv,reserve,if_neg reserved,material,mv,stream,finiteResult,finiteOutcome]
  rfl


#print axioms sanity_entropy68
#print axioms sanityPrelude68
end PTOP.AspisPrivacyCertificate62
