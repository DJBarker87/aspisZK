import ProgrammedAspisInstance

/-! Cross-statement domain separation. The other statement need not have the
same length, contents or witness. This uses the selected encoding census. -/
set_option autoImplicit false
namespace ManySpend.PublicDomains
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PTOP.ComposeWidths35P PVSim.Causal

def publicPoints (r : ManySpend.Request) (q : Bytes) : Prop := q = r.publicInput.pubBytes

theorem nonstatement_ne_public (P : Nat) (k : Kind35) (a : Bytes)
    (shape : Shape35 P k a) (privateKind : k ≠ .statement)
    (x : AspisRR.Public) (guard : sourcePublicCheck x = true) : a ≠ x.pubBytes := by
  intro eq
  subst a
  have pub := public_guard35 x guard
  rcases shape with ⟨len,h0,h1,h32,h33,hpub⟩
  cases k <;>
    simp_all [length35,head35,second35,marker35,rowMarker35,test35,List.head?_eq_getElem?] <;> omega

/-- Once each emitted patch has a non-statement census witness, disjointness
holds against EVERY allowed request, including adaptively chosen repeats. -/
theorem patches_disjoint_all_requests (p : HonestCall.Rev2.Patch Bytes State)
    (shape : ∀ z ∈ p, ∃ P k, Shape35 P k z.1 ∧ k ≠ .statement)
    (policy : ManySpend.Request → Prop) (r : ManySpend.Request)
    (allowed : ManySpend.Allowed policy r) :
    ∀ z ∈ p, ¬ publicPoints r z.1 := by
  intro z hz
  obtain ⟨P,k,hs,hk⟩ := shape z hz
  exact nonstatement_ne_public P k z.1 hs hk r.publicInput allowed.1

end ManySpend.PublicDomains
#print axioms ManySpend.PublicDomains.nonstatement_ne_public
#print axioms ManySpend.PublicDomains.patches_disjoint_all_requests
