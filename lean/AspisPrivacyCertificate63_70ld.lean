import AspisPrivacyCertificate63_70lc
import AspisPrivacyCertificate63_70fr
import AspisPrivacyCertificate63_70kw
import AspisPrivacyCertificate63_70kn
import AspisPrivacyCertificate63_70f
import AspisPrivacyCertificate63_70kt
import AspisPrivacyCertificate63_70kq
import AspisPrivacyCertificate63_70kj
import ComposeReadback50bP
import ComposeReadback50aP
import AspisPrivacyCertificate63_70jn

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeReadback49cP PTOP.ComposeReadback47P
open PTOP.ComposeArithmetic24P PVSim.PreludeJoin AspisRR.Fixed
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic27P PTOP.ComposeArithmetic23P PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- Within one ORIGINAL native run, matched sites have identical addresses.
The binding alternative uses the canonical original frame; every other site
uses actual ordinal keys and occurrence uniqueness. No Good premise is needed. -/
theorem native_same_site_address70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat), ((backbone21 s0).encodeC2 r hs j).length = 128)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (e f : (Occurrence33 × Bytes) × State)
    (he : e ∈ nativeHistory68 s0 store x u) (hf : f ∈ nativeHistory68 s0 store x u)
    (site : callSite36s e.1.1 = callSite36s f.1.1) : e.1.2 = f.1.2 := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  have precheck := (labelled_guarded_read_attempt36s H s store e he).1
  have ve := native_ordinals68 s store (cut38 store) (fun j => u (.inl j)) (fun _ => x (anchor57 s0 store)) guard_added precheck c2width_added e he
  have vf := native_ordinals68 s store (cut38 store) (fun j => u (.inl j)) (fun _ => x (anchor57 s0 store)) guard_added precheck c2width_added f hf
  rcases site_key68 _ _ _ _ ve vf (congrArg Prod.snd site) with keys | binding
  · have label : e.1.1 = f.1.1 := Prod.ext (congrArg (fun z : Nat × Site33 => z.1) site) (Prod.ext keys.1 keys.2)
    exact congrArg (fun a : (Occurrence33 × Bytes) × State => a.1.2) (native_occurrence_unique68 s store H e f he hf label)
  · have be : (callSite36s e.1.1).2 = .poolBinding := binding
    have bf : (callSite36s f.1.1).2 = .poolBinding := (congrArg Prod.snd site).symm.trans be
    rw [native_binding_address68 s store (cut38 store) (fun j => u (.inl j)) (fun _ => x (anchor57 s0 store)) guard_added precheck c2width_added e he be,
      native_binding_address68 s store (cut38 store) (fun j => u (.inl j)) (fun _ => x (anchor57 s0 store)) guard_added precheck c2width_added f hf bf,
      show e.1.1.1 = f.1.1.1 from congrArg (fun z : Nat × Site33 => z.1) site]

/-- On the ORIGINAL Good set, nonstatement native address exposure can be
classified by site membership. This is a one-run equivalence, not a claim
that arbitrary addresses agree across runs. -/
theorem native_nonstatement_address_iff_site70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat), ((backbone21 s0).encodeC2 r hs j).length = 128)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (good : Good65 s0 store publish0 Dc67 x u)
    (e f : (Occurrence33 × Bytes) × State)
    (he : e ∈ nativeHistory68 s0 store x u) (hf : f ∈ nativeHistory68 s0 store x u)
    (nonstatement : (callSite36s e.1.1).2 ≠ .statement) :
    e.1.2 = f.1.2 ↔ callSite36s e.1.1 = callSite36s f.1.1 := by
  constructor
  · intro address
    by_cases label : e.1.1 = f.1.1
    · exact congrArg callSite36s label
    let s := withCoins50 s0 (jointCoins62 u)
    let H := nativeHash68 s0 store x u
    have precheck := (labelled_guarded_read_attempt36s H s store e he).1
    have nonshared : e.1.2 ≠ s0.publicInput.pubBytes := by
      intro shared
      exact nonstatement ((native_shared_iff68 s store (cut38 store) (fun j => u (.inl j)) (fun _ => x (anchor57 s0 store))
        guard_added precheck c2width_added e he).mp shared)
    obtain ⟨be,bf,attempt,rest⟩ := distinct_nonshared_repeat68 s0 store publish0 x u guard_added precheck c2width_added good e f he hf address label nonshared
    exact Prod.ext attempt (be.trans bf.symm)
  · exact native_same_site_address70 s0 store guard_added c2width_added x u e f he hf

/-- Canonical native-site support of the complete original replay. Separate
leaf duplicates have the same membership support as the forest leaf entries.
This definition does not assert that the native replay realizes the support. -/
def publishingReplaySites70 (k : Nat) (pub : Publication) : List (Nat × Site33) :=
  ((List.range 115).map fun t => (k,site33 (transcriptCoordinateX t).1 (transcriptCoordinateX t).2)) ++
  (pub.queries.flatMap fun q => [(k,.leaf 0 q),(k,.leaf 1 q),(k,.leaf 2 (q/4))] ++
    (List.range 18).flatMap fun l =>
      [(k,treeSite33 0 (PModel.offset 18 (l+1)+q/2^(l+1))),
       (k,treeSite33 1 (PModel.offset 18 (l+1)+q/2^(l+1))),
       (k,treeSite33 2 (PModel.offset 18 (l+1)+(q/4)/2^(l+1)))]) ++ [(k,.precommit),(k,.poolBinding)]

/-- EXACT first unfinished exposure construction. This is only a goal
proposition, not an asserted supplier or an adopted final premise. -/
def PublishingReplaySiteCensus70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi) : Prop :=
  ∀ (x : ↥(AD57 s0 store) → State) (u : J57 → State),
    Good65 s0 store publish0 Dc67 x u → ∀ (k : Fin 8) (pub : Publication),
    (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub →
    ∀ e ∈ nativeHistory68 s0 store x u, (callSite36s e.1.1).2 ≠ .statement →
      ((∃ a ∈ replayLogX s0.publicInput pub s0.variant
        (nativeHash68 s0 store x u s0.publicInput.pubBytes) (u (.inr (k,.nonce)))
        (nativeReader62 (nativeHistory68 s0 store x u) k.val)
        (nativeReader62 (nativeHistory68 s0 store x u) k.val), a.1 = e.1.2) ↔
        callSite36s e.1.1 ∈ publishingReplaySites70 k.val pub)

#print axioms native_same_site_address70
#print axioms native_nonstatement_address_iff_site70
#check PublishingReplaySiteCensus70
end PTOP.AspisPrivacyCertificate62
