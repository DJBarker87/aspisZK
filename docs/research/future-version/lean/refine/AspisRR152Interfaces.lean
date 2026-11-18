import AspisRR151Bounds
import AspisRR119AcceptedBound
import AspisRR133StoppedKernel
import AspisRR124LabelWindowDiagnostic
import AspisRRRootSplit

/-! Statement-level interface audit. Deliberate errors below are checked by
#guard_msgs; no consumer is restated with a weaker premise. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round152
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8PairedCommitment Round147 Round151
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
variable {I A O R Z C K X L : Type} [DecidableEq I]
variable [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
variable [Fintype C] [DecidableEq C] [Fintype K] [Nonempty K] [DecidableEq K]
variable [Fintype X] [Nonempty X]

theorem producer_under_own_premises
    {PA QA PK QK : Type} [Fintype PA] [Fintype QA] [Fintype PK] [Fintype QK]
    {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂] [DecidableEq J₁] [DecidableEq J₂]
    (S : I → Prop) (default : A) (n P B₁ B₂ W₁ W₂ : Nat)
    (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (e : (X × ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j)) ≃ Round149.Space I A C K n)
    (H : X → I → A) (g : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → L)
    (actual : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Finset (J₁ ⊕ J₂))
    (ext : X → L → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Finset (J₁ ⊕ J₂))
    (coins : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Set C)
    (slots : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Set Nat)
    (windows : (j : J₁ ⊕ J₂) → I → List (Alphabet A K J₁ J₂ j))
    (cert : PathCertificate S default n P pre p post det e H g actual ext coins slots windows (widths W₁ W₂))
    (cap₁ : ∀ x u, leftCount (actual x u) ≤ B₁)
    (cap₂ : ∀ x u, rightCount (actual x u) ≤ B₂)
    (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K)
    (aa : PA → Round149.AnswerGraph I A C K n) (ap : QA → Round149.AnswerGraph I A C K n)
    (ka : PK → Round149.CoinGraph I A C K n) (kp : QK → Round149.CoinGraph I A C K n)
    (addressing : Round149.Addressing S default pre p aa ap ka kp) :
    mean (fun c : C → K => mean (fun h : I → A =>
      Round146.score (HiddenEvent S det) (Round146.actual h pre (p c) post))) ≤
      (P:ℚ)*((W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ))) +
      ((Fintype.card PA:ℚ)+(Fintype.card QA:ℚ))/Fintype.card A +
      ((Fintype.card PK:ℚ)+(Fintype.card QK:ℚ))/Fintype.card K := by
  exact Round151.composed_hidden_two_kind_bound S default n P B₁ B₂ W₁ W₂
    pre p post det e H g actual ext coins slots windows cert cap₁ cap₂ range₁ range₂
    aa ap ka kp addressing

/-- The consumer excludes a semantic event, rather than taking a rational mass. -/
def ResidualExclusion (D : AspisR1.LiteralByteProtocol.Decoder)
    (z : Round56.Observation) : Prop := ¬ Round64.MissingLabelSHA2 D z

/--
error: Type mismatch
  producer_under_own_premises S default n P B₁ B₂ W₁ W₂ pre p post det e H g actual ext coins slots windows cert cap₁
    cap₂ range₁ range₂ aa ap ka kp addressing
has type
  (mean fun c => mean fun h => Round146.score (HiddenEvent S det) (Round146.actual h pre (p c) post)) ≤
    ↑P * (↑W₁ * ↑B₁ / (↑(Fintype.card A) - ↑W₁) + ↑W₂ * ↑B₂ / (↑(Fintype.card K) - ↑W₂)) +
        (↑(Fintype.card PA) + ↑(Fintype.card QA)) / ↑(Fintype.card A) +
      (↑(Fintype.card PK) + ↑(Fintype.card QK)) / ↑(Fintype.card K)
but is expected to have type
  ResidualExclusion D z
-/
#guard_msgs (error, drop info) in
#check fun (D : AspisR1.LiteralByteProtocol.Decoder) (z : Round56.Observation)
    {PA QA PK QK : Type} [Fintype PA] [Fintype QA] [Fintype PK] [Fintype QK]
    {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂] [DecidableEq J₁] [DecidableEq J₂]
    (S : I → Prop) (default : A) (n P B₁ B₂ W₁ W₂ : Nat)
    (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (e : (X × ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j)) ≃ Round149.Space I A C K n)
    (H : X → I → A) (g : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → L)
    (actual : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Finset (J₁ ⊕ J₂))
    (ext : X → L → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Finset (J₁ ⊕ J₂))
    (coins : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Set C)
    (slots : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Set Nat)
    (windows : (j : J₁ ⊕ J₂) → I → List (Alphabet A K J₁ J₂ j))
    (cert : PathCertificate S default n P pre p post det e H g actual ext coins slots windows (widths W₁ W₂))
    (cap₁ : ∀ x u, leftCount (actual x u) ≤ B₁)
    (cap₂ : ∀ x u, rightCount (actual x u) ≤ B₂)
    (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K)
    (aa : PA → Round149.AnswerGraph I A C K n) (ap : QA → Round149.AnswerGraph I A C K n)
    (ka : PK → Round149.CoinGraph I A C K n) (kp : QK → Round149.CoinGraph I A C K n)
    (addressing : Round149.Addressing S default pre p aa ap ka kp) =>
  (show ResidualExclusion D z from
    producer_under_own_premises S default n P B₁ B₂ W₁ W₂ pre p post det e H g actual ext
      coins slots windows cert cap₁ cap₂ range₁ range₂ aa ap ka kp addressing)

/--
error: failed to synthesize
  Fintype Bytes

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth Fintype Bytes

/-- An actual salted leaf input is longer than a bare label. -/
theorem leaf_not_label (l : Leaf) : l.address ≠ bytes l.label := by
  intro eq
  have h := congrArg List.length eq
  simp [Leaf.address,AspisRR.Fixed.saltedLeafAddress,
    AspisR1.BinMerkle32Leaf.leafInput,bytes_length] at h

/-- Same leaf read and suffix bytes: a verifier-origin hidden LABEL window
can occur without querying the honest leaf ADDRESS. This is an interface
counterexample, with no accepted-candidate claim. -/
def labelView (l : Leaf) : Round146.CompleteView Bytes State Unit Unit Unit :=
  (([],()), ([(l.address,l.label)],some ()), ([(bytes l.label,l.label)],()))

theorem label_window_not_address (l : Leaf) :
    Round133.HiddenLabelQuery [(.verifier,bytes l.label)]
      (fun _ => [l.label]) (fun _ => []) ∧
    ¬ HiddenEvent (fun _ => False) (fun (_ : Option Unit) (_ : Bytes) => none)
      (labelView l) := by
  constructor
  · exact ⟨0,.verifier,bytes l.label,l.label,rfl,Or.inr rfl,
      by simp,by simp,Round56.supplied_satisfier _⟩
  · simp [HiddenEvent,labelView,Round139.Hidden,Round139.freshCache,
      Round139.cache,put,Ne.symm (leaf_not_label l)]

/-- Dropping the verifier origin from a window trace loses a genuine arm. -/
theorem verifier_only (label : State) :
    Round133.HiddenLabelQuery [(.verifier,bytes label)]
      (fun _ => [label]) (fun _ => []) ∧
    ¬ Round131.HiddenLabelQuery [(.verifier,bytes label)]
      (fun _ => [label]) (fun _ => []) := by
  constructor
  · exact ⟨0,.verifier,bytes label,label,rfl,Or.inr rfl,
      by simp,by simp,Round56.supplied_satisfier _⟩
  · rintro ⟨k,o,a,l,atRead,origin,_⟩
    cases k with
    | zero => cases atRead; simp [Round80.NonHonest] at origin
    | succ k => simp at atRead

/-- Views of two calls sharing the same oracle and the same suffix. Each
call has a different hidden address. The final call alone loses the first. -/
def callView (i : Bool) : Round146.CompleteView Bool Bool Unit Unit Unit :=
  (([],()), ([(i,false)],some ()), ([(false,false)],()))

theorem final_call_loses_target :
    HiddenEvent (fun _ => False) (fun (_ : Option Unit) (_ : Bool) => none) (callView false) ∧
    ¬ HiddenEvent (fun _ => False) (fun (_ : Option Unit) (_ : Bool) => none) (callView true) := by
  simp [HiddenEvent,callView,Round139.Hidden,Round139.freshCache,Round139.cache,put]

/-- Exact multi-target loss on two independent coins; no new oracle is
sampled between calls. One target has mass 1/4, their union has mass 7/16. -/
theorem two_target_masses :
    mean (fun v : Fin 2 → Fin 4 => if v 0 = 0 then (1:ℚ) else 0) = 1/4 ∧
    mean (fun v : Fin 2 → Fin 4 => if v 1 = 0 then (1:ℚ) else 0) = 1/4 ∧
    mean (fun v : Fin 2 → Fin 4 => if v 0 = 0 ∨ v 1 = 0 then (1:ℚ) else 0) = 7/16 ∧
    (7/16:ℚ) > 1/4 := by
  simp only [AspisGeneric.mean_vector_succ,Fin.cons_zero,mean_const]
  have card0 : (Finset.univ.filter (fun x : Fin 4 => x = 0)).card = 1 := by decide
  norm_num [mean,Fin.sum_univ_succ,card0]

/-- Prefix-only queries are absent from the suffix event even if the honest
call renews that address: PreAny is the separate charge. -/
def prefixView : Round146.CompleteView Unit Bool Unit Unit Unit :=
  (([((),false)],()), ([((),false)],some ()), ([],()))

theorem prefix_not_suffix :
    ¬ HiddenEvent (fun _ => False) (fun (_ : Option Unit) (_ : Unit) => none) prefixView := by
  simp [HiddenEvent,prefixView]

/-- The new Alias ignores shared renewals. Old logical-to-physical alias
still sees two distinct logical cells at the same physical address. -/
def sharedRepeat (_ : Unit → Bool) : Round146.Code Unit Bool Unit :=
  .ask .renew () (fun _ => .ask .renew () (fun _ => .done ()))

def noAnswer : Empty → Round149.AnswerGraph Unit Bool Unit Bool 2 := Empty.elim
def noCoin : Empty → Round149.CoinGraph Unit Bool Unit Bool 2 := Empty.elim

theorem addressing_not_old_alias :
    Round149.Addressing (fun _ => True) false (.done ()) sharedRepeat
      noAnswer noAnswer noCoin noCoin ∧
    Round123.HasAlias (fun _ : Bool => ()) [false,true] := by
  constructor
  · refine ⟨(fun t => nomatch t),(fun t => nomatch t),
      (fun t => nomatch t),(fun t => nomatch t),?_,?_⟩ <;>
      intro x hit <;>
      simp [Round146.Alias,Round146.PreAny,Round146.Core.Alias,
        Round146.Core.PreAny,Round146.Core.event,Round146.emptyCode,Round146.lower,
        sharedRepeat] at hit
  · exact ⟨false,by simp,true,by simp,by decide,rfl⟩

#print axioms producer_under_own_premises
#print axioms leaf_not_label
#print axioms label_window_not_address
#print axioms verifier_only
#print axioms final_call_loses_target
#print axioms two_target_masses
#print axioms prefix_not_suffix
#print axioms addressing_not_old_alias
end AspisRR.Round152
