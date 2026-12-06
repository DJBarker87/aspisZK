import AspisPrivacyCertificate63_70jl
import AspisPrivacyCertificate63_70jj
import AspisPrivacyCertificate63_70jh
import AspisPrivacyCertificate63_70iu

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

/-- The entire original step, with no payload, physical-alignment or
address-attachment construction premise. ADDED advances_added is exactly the
still-open one-run reverse closure for the remaining 39 advance coordinates.
This conditional theorem does not assert that closure or output equality. -/
theorem native_publishing_chain_step_of_advances70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (advances_added : PublishedAdvanceReverseClosure70 s0 store publish0) :
    PublishedTranscriptChainStep70 s0 store publish0 := by
  intro x u v gu gv cl overlap k pu pv hu hv
  dsimp only
  intro t previous payload
  obtain ⟨i,a,b,ha,hb,ca,cb⟩ := native_publishing_chain_alignment70 s0 store publish0 x u v
    guard_added c2width_added gu gv cl k pu pv hu hv overlap t
  let gameU : GamePublication := ⟨pu,transcriptAnswersX (nativeReader62 (nativeHistory68 s0 store x u) k.val)⟩
  let gameV : GamePublication := ⟨pv,transcriptAnswersX (nativeReader62 (nativeHistory68 s0 store x v) k.val)⟩
  have atU := native_chain_current_attachment70 s0 store x u k pu hu t a (List.mem_of_getElem? ha) ca
  have atV := native_chain_current_attachment70 s0 store x v k pv hv t b (List.mem_of_getElem? hb) cb
  have earlier (n : Nat) (hn : n < t.val) : gameU.answer10 n = gameV.answer10 n := by
    obtain ⟨j,c,d,hc,hd,cc,cd,_,_,_,value,_,_⟩ := previous ⟨n,by have := t.isLt; omega⟩ hn
    have rc := nativeReader_index70 s0 store x u j.val c hc
    have rd := nativeReader_index70 s0 store x v j.val d hd
    rw [cc] at rc
    rw [cd] at rd
    rw [transcript_answer_coordinateX pu _ n (by have := t.isLt; omega),
      transcript_answer_coordinateX pv _ n (by have := t.isLt; omega)]
    exact rc.trans (value.trans rd.symm)
  have address : a.1.2 = b.1.2 := atU.1.trans
    ((transcript_chain_address_step70 s0.publicInput gameU gameV t earlier payload).trans atV.1.symm)
  have unselected (w : J57 → State) (pub : Publication)
      (good : Good65 s0 store publish0 Dc67 x w)
      (hp : (eval (nativeLabelHash36s (nativeHash68 s0 store x w))
        (guarded33 (withCoins50 s0 (jointCoins62 w)) store)).2.outcome = .published k.val pub)
      (e : (Occurrence33 × Bytes) × State)
      (he : (nativeHistory68 s0 store x w)[i.val]? = some e)
      (ce : e.1.1 = (k.val,transcriptCoordinateX t.val)) :
      Sum.inl i ∉ commonInventory69 s0 store publish0 x w := by
    rcases (transcript_chain_partition70 t).1 with absorb | remaining | squeeze
    · exact native_published_absorb_slots70 s0 store publish0 x w guard_added c2width_added good
        k pub hp t.val absorb i e he ce
    · have closure := (published_remaining_reverse_closure_iff_advances70 s0 store publish0
        guard_added c2width_added).mpr advances_added
      exact (native_remaining_unselection_iff70 s0 store publish0 x w guard_added c2width_added good
        k.val t.val remaining i e he ce).mpr (closure x w good k pub hp t.val remaining i e he ce)
    · apply native_squeeze_site_unselected70 s0 store publish0 x w guard_added c2width_added i e he
      rw [ce]
      exact squeeze
  have nu := unselected u pu gu hu a ha ca
  have nv := unselected v pv gv hv b hb cb
  have precheck := (native_published_stage63 (withCoins50 s0 (jointCoins62 u)) store
    (nativeHash68 s0 store x u) k.val pu hu).1
  have nonshared (w : J57 → State) (e : (Occurrence33 × Bytes) × State)
      (he : (nativeHistory68 s0 store x w)[i.val]? = some e)
      (ce : e.1.1 = (k.val,transcriptCoordinateX t.val)) : e.1.2 ≠ s0.publicInput.pubBytes := by
    intro shared
    have statement := (native_shared_iff68 (withCoins50 s0 (jointCoins62 w)) store (cut38 store)
      (fun j => w (.inl j)) (fun _ => x (anchor57 s0 store)) guard_added precheck c2width_added
      e (List.mem_of_getElem? he)).mp shared
    rw [ce] at statement
    exact (transcript_chain_partition70 t).2.1 statement
  have nonbinding (e : (Occurrence33 × Bytes) × State)
      (ce : e.1.1 = (k.val,transcriptCoordinateX t.val)) : (callSite36s e.1.1).2 ≠ .poolBinding := by
    rw [ce]
    exact (transcript_chain_partition70 t).2.2
  have values := nativeReader_overlap70 s0 store publish0 x u v guard_added precheck c2width_added
    gu gv i a b ha hb (nonshared u a ha ca) (nonshared v b hb cb) (nonbinding a ca) (nonbinding b cb) nu nv overlap
  rw [nativeReader_index70 s0 store x u i.val a ha,nativeReader_index70 s0 store x v i.val b hb] at values
  exact ⟨i,a,b,ha,hb,ca,cb,address,nu,nv,values,atU.2.2,atV.2.2⟩

#print axioms native_publishing_chain_step_of_advances70
end PTOP.AspisPrivacyCertificate62
