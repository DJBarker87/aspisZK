import AspisPrivacyCertificate63_70jl
import AspisPrivacyCertificate63_70jj
import AspisPrivacyCertificate63_70hi

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- Every actual read at ANY original publishing transcript site is
carried publicly. The literal ordinal is recovered from original native
validity and the static decoder; it is not assumed from site equality.
This is one all-position supplier for reverse consumers, with no Good,
stability, output equality or reverse-closure construction premise. -/
theorem native_published_chain_site_public70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (k : Fin 8) (pub : Publication)
    (hp : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub)
    (t : Fin 115) (e : (Occurrence33 × Bytes) × State)
    (read_added : e ∈ nativeHistory68 s0 store x u)
    (site_added : callSite36s e.1.1 = (k.val,site33 (transcriptCoordinateX t.val).1 (transcriptCoordinateX t.val).2)) :
    ¬hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) e.1.2 := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  have precheck := (native_published_stage63 s store H k.val pub hp).1
  obtain ⟨target,reached,slots⟩ := native_published_chain_coordinate70 s0 store x u k pub hp
  obtain ⟨i,a,ha,ca,_,_⟩ := slots t
  have validE := native_ordinals68 s store (cut38 store) (fun j => u (.inl j))
    (fun _ => x (anchor57 s0 store)) guard_added precheck c2width_added e read_added
  have validA := native_ordinals68 s store (cut38 store) (fun j => u (.inl j))
    (fun _ => x (anchor57 s0 store)) guard_added precheck c2width_added a (List.mem_of_getElem? ha)
  rw [ca] at validA
  have sameSite := congrArg Prod.snd site_added
  have coordinate : e.1.1.2 = transcriptCoordinateX t.val := by
    rcases site_key68 e.1.1.2.1 (transcriptCoordinateX t.val).1 e.1.1.2.2 (transcriptCoordinateX t.val).2
      validE validA sameSite with same | binding
    · exact Prod.ext same.1 same.2
    · exact False.elim ((transcript_chain_partition70 t).2.2 (sameSite.symm.trans binding))
  have attempt : e.1.1.1 = k.val := congrArg (fun z : Nat × Site33 => z.1) site_added
  have label : e.1.1 = (k.val,transcriptCoordinateX t.val) := Prod.ext attempt coordinate
  have attached := native_chain_current_attachment70 s0 store x u k pub hp t e read_added label
  apply published_replay_not_hidden70 s0 store publish0 x u k pub hp (e.1.2,e.2)
  change (e.1.2,e.2) ∈ transcriptLogX s0.publicInput pub _ ++ _ ++ _ ++ _
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ attached.2.2))

#print axioms native_published_chain_site_public70
end PTOP.AspisPrivacyCertificate62
