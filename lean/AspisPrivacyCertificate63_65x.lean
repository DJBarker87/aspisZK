import AspisPrivacyCertificate63_65w

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeCollision30P PTOP.ComposeMemo29P
open PTOP.ComposeFactor38P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- The retained producer is a classified first touch, not a value match in
an arbitrary consumed stream position. -/
def SourceProducerValue65 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (w : State) (i : Fin 28427056) : Prop :=
  let t := observationTree29 (ComposeP.recode (sourceAddresses35 s store) (sourceAnchor35 s store))
    id cut 28427056 (honestCallGuarded21 s store)
  ∃ (a : ↥(sourceAddresses35 s store)) (k : WholeKind30),
    firstTouches30 (sourceShared35 s store) t (fun _ => none) u sigma i = some a ∧
    wholeClassifier35 s.publicInput.pubBytes.length Subtype.val (sourceShared35 s store) t sigma u i = some k ∧
    u i = w

/-- Strengthened whole-answer coordinate theorem, retaining the actual
first touch, its address and its classified whole-operand role. All
antecedents are the existing public validity and domain-membership inputs. -/
theorem whole_producer65 {O : Type} (x : AspisRR.Public) (guard : sourcePublicCheck x = true)
    (AD : Finset Bytes) [Fintype (↥AD)] (anchor : ↥AD) (statement : x.pubBytes ∈ AD)
    (S : Finset (↥AD)) (sharedSet : S = {ComposeP.recode AD anchor x.pubBytes})
    (n : Nat) (p : Program Bytes State O) (cut : O) (u : Fin n → State) (sigma : ↥S → State)
    (b : Bytes) (hb : b ∈ wholeDomain35 x.pubBytes.length AD anchor S n p cut u sigma) :
    let t := observationTree29 (ComposeP.recode AD anchor) id cut n p
    ∃ (i : Fin n) (a : ↥AD) (k : WholeKind30),
      firstTouches30 S t (fun _ => none) u sigma i = some a ∧ a.val = b ∧
      wholeClassifier35 x.pubBytes.length Subtype.val S t sigma u i = some k ∧
      u i = firstTouchHash29 S (ComposeP.recode AD anchor) n p cut u sigma
        (ComposeP.recode AD anchor b) := by
  obtain ⟨aa,rfl,va,ka,wa,ha,sa,ca⟩ := hb
  have ea : ComposeP.recode AD anchor aa.val = aa := by
    apply Subtype.ext
    simp only [ComposeP.recode,dite_eq_left aa.property]
  have pa : aa ∉ S := by
    rw [sharedSet]
    exact whole_nonshared35 x guard AD anchor statement aa ka wa sa ca
  have ha' := ha
  rw [← toTree_fresh29] at ha'
  obtain ⟨i,ti,vi⟩ := cache_origin35 S (observationTree29 (ComposeP.recode AD anchor) id cut n p)
    (memo_tree35 (ComposeP.recode AD anchor) id cut n p) (fun _ => none) u sigma
    (by intro a ha v hv; cases hv) aa va pa rfl ha'
  refine ⟨i,aa,wa,ti,rfl,?_,?_⟩
  · exact (classify_touch35 x.pubBytes.length Subtype.val S
      (observationTree29 (ComposeP.recode AD anchor) id cut n p) sigma u i aa ka (public_guard35 x guard).1 sa ti).trans ca
  · simp only [ea,firstTouchHash29,PrivacyGame.Chain.complete,ha,Option.getD_some]
    exact vi

/-- Every native whole-domain answer has a genuine classified producer. -/
theorem source_whole_producer65 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (b : Bytes)
    (hb : b ∈ sourceWhole35 s store cut u sigma) :
    ∃ i, SourceProducerValue65 s store cut u sigma (sourceHash35 s store cut u sigma b) i := by
  have member : s.publicInput.pubBytes ∈ sourceAddresses35 s store := Finset.mem_insert_self _ _
  have sharedSet : sourceShared35 s store =
      {ComposeP.recode (sourceAddresses35 s store) (sourceAnchor35 s store) s.publicInput.pubBytes} := by
    simp only [sourceShared35,ComposeP.recode,dite_eq_left member]
    rfl
  obtain ⟨i,a,k,touch,_,kind,value⟩ := whole_producer65 s.publicInput guard
    (sourceAddresses35 s store) (sourceAnchor35 s store) member (sourceShared35 s store) sharedSet
    28427056 (honestCallGuarded21 s store) cut u sigma b hb
  exact ⟨i,a,k,touch,kind,value⟩

/-- Native source producer values have unique coordinates off the charged
source event. ADDED safe_added and the two producer witnesses are local
mathematical inputs, not a stronger collision event. -/
theorem source_producer_unique65 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (safe_added : ¬sourceBad35 s store cut u sigma) (w : State) (i j : Fin 28427056)
    (producer_i_added : SourceProducerValue65 s store cut u sigma w i)
    (producer_j_added : SourceProducerValue65 s store cut u sigma w j) : i = j := by
  obtain ⟨a,ki,ti,ci,vi⟩ := producer_i_added
  obtain ⟨b,kj,tj,cj,vj⟩ := producer_j_added
  exact producer_coordinate_unique65 _ _ _ _ _ safe_added i j a b ki kj ti tj ci cj (vi.trans vj.symm)

#print axioms whole_producer65
#print axioms source_whole_producer65
#print axioms source_producer_unique65
end PTOP.AspisPrivacyCertificate62
