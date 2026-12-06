import AspisRRBlitzB2dCounterexample
import AspisRR121SaltLawDiagnostic

set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2d
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1
open AspisRR.RealReuseKS

/-- Concrete attempt-binding grammar, replacing the old free `ab` parameter. -/
def BindingShape (q : Bytes) : Prop := ∃ p dg n, q = Round121.bindingFrame p dg n

/-- Byte grammar of the model verifier. Its attachment to the actual runner
is a separate theorem/residual; this definition contains no execution facts. -/
inductive ReadShape : Bytes → Prop
  | start (x : Public) (root : State) : ReadShape (Fixed.semanticStartAddress x root)
  | absorb (s : State) (row : Nat) (payload : Bytes) :
      ReadShape (RawTranscriptFrameBytes.absorb s row payload)
  | challenge (s : State) : ReadShape (Fixed.challengeInput s)
  | advance (s : State) : ReadShape (Fixed.advanceInput s)
  | reseed (tag : Fin 256) (s : State) : ReadShape (RawTranscriptFrameBytes.reseed tag s)
  | leaf (tag : Fin 256) (payload : Bytes) (s : State) : ReadShape (Fixed.saltedLeafAddress tag payload s)
  | node (l r : State) : ReadShape (Fixed.nodeAddress l r)

def AbsorbShape (q : Bytes) : Prop := ∃ s row payload, q = RawTranscriptFrameBytes.absorb s row payload

theorem precommit_length (x : Public) (v : Fin 256) (dg n : State) :
    (Fixed.precommitAddress x v dg n).length = 112 + x.pubBytes.length := by
  simp [Fixed.precommitAddress, Fixed.contextBytes_length]
  omega

theorem binding_domain : Round121.ascii "aspis:state-only:pool-v1:private-attempt-binding:v1" =
    [97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,111,111,108,45,118,49,58,112,114,105,118,97,116,101,45,97,116,116,101,109,112,116,45,98,105,110,100,105,110,103,58,118,49] := by
  unfold Round121.ascii
  decide +kernel

theorem binding_profile_length :
    (Round121.ascii "profile=pool-v1-tag73;generators=H26,G27,D28;factorD=0;rows=1024;c1=16;selected=28;theta=29;queries=16;first-cap=203").length = 116 := by
  unfold Round121.ascii
  decide +kernel

theorem binding_length (p dg n : State) : (Round121.bindingFrame p dg n).length = 280 := by
  simp only [Round121.bindingFrame, List.length_append, bytes_length, Fixed.contextBytes_length,
    binding_domain, binding_profile_length]
  rfl

theorem absorb_ne_binding (s : State) (row : Nat) (payload : Bytes) (p dg n : State) :
    RawTranscriptFrameBytes.absorb s row payload ≠ Round121.bindingFrame p dg n := by
  intro e
  have h := congrArg (fun q : Bytes => q[32]?) e
  simp [RawTranscriptFrameBytes.absorb, List.getElem?_append, bytes_length,
    Round121.bindingFrame, binding_domain] at h

theorem read_not_binding (q : Bytes) (h : ReadShape q) : ¬ BindingShape q := by
  rintro ⟨p, dg, n, e⟩
  cases h with
  | absorb s row payload => exact absorb_ne_binding s row payload p dg n e
  | challenge s =>
    have hl := congrArg List.length e
    rw [binding_length] at hl
    simp only [Fixed.challengeInput, List.length_append, bytes_length, List.length_singleton] at hl
    omega
  | advance s =>
    have hl := congrArg List.length e
    rw [binding_length] at hl
    simp only [Fixed.advanceInput, List.length_append, bytes_length, List.length_singleton] at hl
    omega
  | start x root =>
    have hh := congrArg List.head? e
    simp [Fixed.semanticStartAddress, RawTranscriptFrameBytes.publicInit,
      RawTranscriptFrameBytes.semanticDomain, Round121.bindingFrame, binding_domain] at hh
  | reseed tag s =>
    have hh := congrArg List.head? e
    simp [RawTranscriptFrameBytes.reseed, RawTranscriptFrameBytes.openingDomain,
      Round121.bindingFrame, binding_domain] at hh
  | leaf tag payload s =>
    rw [AspisRR.RealNativeDead.saltedLeaf_shape] at e
    have hh := congrArg List.head? e
    simp [Round121.bindingFrame, binding_domain] at hh
  | node l r =>
    have hh := congrArg List.head? e
    simp [Fixed.nodeAddress, Round121.bindingFrame, binding_domain] at hh

/-- Among the model's frame constructors, only state-led absorbs can overlap
precommit heads. The proof uses full domains, marker positions and lengths. -/
theorem read_head_is_absorb (q : Bytes) (h : ReadShape q) (hh : HeadShape BindingShape q) :
    AbsorbShape q := by
  rcases hh with ⟨x,v,dg,n,e⟩ | hb
  · cases h with
    | absorb s row payload => exact ⟨s,row,payload,rfl⟩
    | start y root => exact (start_ne_precommit y x root dg n v e).elim
    | challenge s => exact (challenge_ne_precommit s x v dg n e).elim
    | advance s =>
      have hl := congrArg List.length e
      rw [precommit_length] at hl
      simp only [Fixed.advanceInput, List.length_append, bytes_length, List.length_singleton] at hl
      omega
    | leaf tag payload s => exact (leaf_ne_precommit tag payload s x v dg n e).elim
    | node l r =>
      have hl := congrArg List.length e
      rw [precommit_length] at hl
      simp only [Fixed.nodeAddress, List.length_append, bytes_length, List.length_singleton] at hl
      omega
    | reseed tag s =>
      have hl := congrArg List.length e
      rw [precommit_length] at hl
      simp [RawTranscriptFrameBytes.reseed, RawTranscriptFrameBytes.openingDomain, bytes_length] at hl
      omega
  · exact (read_not_binding q h hb).elim

/-- Exact overlap test, including the suffix constraints omitted by the
previous worker's informal prefix argument. -/
theorem absorb_precommit_iff (s : State) (row : Nat) (payload : Bytes)
    (x : Public) (v : Fin 256) (dg n : State) :
    RawTranscriptFrameBytes.absorb s row payload = Fixed.precommitAddress x v dg n ↔
      bytes s = (Fixed.precommitAddress x v dg n).take 32 ∧
      [0, RawTranscriptFrameBytes.label row] ++ payload =
        (Fixed.precommitAddress x v dg n).drop 32 := by
  constructor
  · intro e
    constructor
    · rw [← e]
      simp [RawTranscriptFrameBytes.absorb, List.take_append, bytes_length]
    · rw [← e]
      simp [RawTranscriptFrameBytes.absorb, List.drop_append, bytes_length]
  · rintro ⟨h1,h2⟩
    rw [RawTranscriptFrameBytes.absorb, List.append_assoc, h1, h2, List.take_append_drop]

/-- The fixed thirty-byte domain, rather than the unpublished nonce, is the
obstruction to reaching a precommit frame along a fresh transcript chain. -/
theorem absorb_precommit_prefix (s : State) (row : Nat) (payload : Bytes)
    (x : Public) (v : Fin 256) (dg n : State)
    (h : RawTranscriptFrameBytes.absorb s row payload = Fixed.precommitAddress x v dg n) :
    (bytes s).take 30 = preDomain := by
  have e := congrArg (fun q : Bytes => q.take 30) h
  have hs : 30 ≤ (bytes s).length := by rw [bytes_length]; omega
  rw [RawTranscriptFrameBytes.absorb, List.append_assoc,
    List.take_append_of_le_length hs] at e
  change _ = (preDomain ++ (x.pubBytes ++ ([v] ++ Fixed.contextBytes dg n))).take 30 at e
  simpa [preDomain] using e

#check precommit_length
#print axioms precommit_length
#check binding_domain
#print axioms binding_domain
#check binding_profile_length
#print axioms binding_profile_length
#check binding_length
#print axioms binding_length
#check absorb_ne_binding
#print axioms absorb_ne_binding
#check read_not_binding
#print axioms read_not_binding
#check read_head_is_absorb
#print axioms read_head_is_absorb
#check absorb_precommit_iff
#print axioms absorb_precommit_iff
#check absorb_precommit_prefix
#print axioms absorb_precommit_prefix
end AspisRR.BlitzB2d
