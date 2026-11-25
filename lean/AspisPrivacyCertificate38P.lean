import AspisPrivacyCertificate37P
import CausalTreeLookup9
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate38.lean (sha256 f664d9d6da78d8f0): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 2. The fresh Hit route and the separate prefix route are
retained. A further structural obstruction is recorded below: det = none
at a published root does not imply that its ADDRESS has an unshown component.
The finite witness has one parent ask, both operands shown, and no unshown
honest answer. It is not a complete publishing-call instance. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate38P
variable (pivot : Fin 10 → Bool)
open PrivacyGame PrivacyGame.Chain
open AspisV8R19.MemoizedProgramLaw AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Round23 PVSim.Round23.Provenance AspisRR.Repaired
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option linter.unusedSectionVars false

/-- First-touch transport: the suffix may run against the completed cache or
against a programmed table. Equality is needed only outside the charged set. -/
theorem touched_transport38 {I B Z : Type} [Fintype I] [Fintype B] [Nonempty B]
    {n : Nat} (t : Tree I B Z n) (bad : I → Prop) (h k : I → B)
    (agree : ∀ a, ¬bad a → h a = k a) :
    touchedTree bad t h ↔ touchedTree bad t k := by
  induction t with
  | done => rfl
  | skip t ih => exact ih
  | ask m a c ih =>
    by_cases hb : bad a
    · simp only [touchedTree,hb,true_or]
    · simp only [touchedTree,hb,false_or,agree a hb]
      exact ih (k a)

/-- Coverage/readback and shared-cache correctness suffice for the oracle
change used by the fresh Hit theorem; no Bad union is added here. -/
theorem completed_programmed38 {I B Pi : Type} [Fintype I] [Fintype B] [Nonempty B]
    (S : Finset I) (det : Pi → I → Option B) (pi : Pi)
    (c : Cache I B) (H : I → B)
    (readback : ∀ a b, det pi a = some b → c a = some b)
    (shared : ∀ a ∈ S, ∀ b, c a = some b → b = H a)
    (a : I) (outside : ¬Hidden S det pi c a) :
    PrivacyGame.Chain.complete c H a = programmed det pi H a := by
  cases hd : det pi a with
  | some b => simp [programmed,hd,PrivacyGame.Chain.complete,readback a b hd]
  | none =>
    cases hc : c a with
    | none => simp [programmed,hd,PrivacyGame.Chain.complete,hc]
    | some b =>
      have hs : a ∈ S := by
        by_contra hn
        exact outside ⟨hn,by simp [hc],hd⟩
      simp [programmed,hd,PrivacyGame.Chain.complete,hc,shared a hs b hc]

theorem fresh_hit_transport38 {I B Pi PC R : Type}
    [Fintype I] [Fintype B] [Nonempty B] {N Q1 Q2 : Nat}
    (S : Finset I) (p : PC → Tree I B Pi N) (det : Pi → I → Option B)
    (d : TwoPhase I B Pi R Q1 Q2) (x : Space I B PC N)
    (readback : ∀ a b, det (freshRun S p x).output a = some b →
      (freshRun S p x).cache a = some b)
    (shared : ∀ a ∈ S, ∀ b, (freshRun S p x).cache a = some b → b = x.1 a) :
    Hit S p det d x ↔
      touchedTree (Hidden S det (freshRun S p x).output (freshRun S p x).cache)
        (d.after (freshRun S p x).output (real d.before x.1))
        (programmed det (freshRun S p x).output x.1) :=
  touched_transport38 _ _ _ _ (completed_programmed38 S det _ _ x.1 readback shared)

/-- Separate PREFIX direction on the original uniform space. This needs
only Addressing's erased graph covers, not the suffix PathCertificate. -/
theorem prefix_charge38 {I A C K O R PA QA PK QK : Type}
    [DecidableEq I] [DecidableEq C] [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype C] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype PA] [Fintype QA] [Fintype PK] [Fintype QK] {n : Nat}
    (S : I → Prop) (default : A) (pre : Program I A R)
    (p : (C → K) → AspisRR.Round146.Code I A O)
    (aa : PA → AspisRR.Round149.AnswerGraph I A C K n)
    (ap : QA → AspisRR.Round149.AnswerGraph I A C K n)
    (ka : PK → AspisRR.Round149.CoinGraph I A C K n)
    (kp : QK → AspisRR.Round149.CoinGraph I A C K n)
    (h : AspisRR.Round149.Addressing S default pre p aa ap ka kp) :
    AspisRR.Round149.mass (fun q : AspisRR.Round149.Space I A C K n =>
      AspisRR.Round146.PreAny (AspisRR.Round139.cache (eval q.2.1 pre).1) S q.2.1
        (AspisRR.Round141.extend default q.2.2) (p q.1)) ≤
      (Fintype.card PA:ℚ)/Fintype.card A + (Fintype.card QA:ℚ)/Fintype.card A +
      (Fintype.card PK:ℚ)/Fintype.card K + (Fintype.card QK:ℚ)/Fintype.card K := by
  apply le_trans _ (AspisRR.Round149.bad_bound S default pre p aa ap ka kp h)
  unfold AspisRR.Round149.mass
  apply AspisRR.Round149.mean_mono
  intro c
  apply AspisRR.Round149.mean_mono
  intro H
  apply AspisRR.Round149.mean_mono
  intro u
  split_ifs with hp hb hb
  · exact le_refl _
  · exact False.elim (hb (Or.inr hp))
  · norm_num
  · exact le_refl _

/-- Literal known-address suffix. In particular it needs no oracle answer
in order to ask the address reconstructed from the publication. -/
def knownAddress38 {I B Pi : Type} (address : Pi → I) : TwoPhase I B Pi Unit 0 1 where
  before := .done ()
  after := fun pi _ => .ask .base (address pi) (fun _ => .done false)

theorem known_address_hit38 {I B Pi PC : Type}
    [Fintype I] [Fintype B] [Nonempty B] {N : Nat}
    (S : Finset I) (p : PC → Tree I B Pi N) (det : Pi → I → Option B)
    (address : Pi → I) (x : Space I B PC N)
    (hidden : Hidden S det (freshRun S p x).output (freshRun S p x).cache
      (address (freshRun S p x).output)) :
    Hit S p det (knownAddress38 address) x := Or.inl hidden

/-- Attachment to EXACTLY translation29 of honestCallGuarded21. The three
premises expose what a native readback must establish; none is silently
supplied by the finite witness below. The address function is publication-only. -/
theorem native_known_address_hit38 {I Pi PC C D : Type} [Fintype I]
    (S : Finset I) (encode : Bytes → I) (inputs : PC → CallInputs21 C D)
    (store : Store) (observe : CallResult21 → Pi) (N : Nat)
    (det : Pi → I → Option State) (address : Pi → I)
    (x : Space I State PC N)
    (nonshared : address (freshRun S (fun pc => ComposeMemo29P.observationTree29
      encode observe (observe ⟨store,.exhausted,[]⟩) N
        (honestCallGuarded21 (inputs pc) store)) x).output ∉ S)
    (read : (freshRun S (fun pc => ComposeMemo29P.observationTree29
      encode observe (observe ⟨store,.exhausted,[]⟩) N
        (honestCallGuarded21 (inputs pc) store)) x).cache
      (address (freshRun S (fun pc => ComposeMemo29P.observationTree29
      encode observe (observe ⟨store,.exhausted,[]⟩) N
        (honestCallGuarded21 (inputs pc) store)) x).output) ≠ none)
    (undetermined : det (freshRun S (fun pc => ComposeMemo29P.observationTree29
      encode observe (observe ⟨store,.exhausted,[]⟩) N
        (honestCallGuarded21 (inputs pc) store)) x).output
      (address (freshRun S (fun pc => ComposeMemo29P.observationTree29
      encode observe (observe ⟨store,.exhausted,[]⟩) N
        (honestCallGuarded21 (inputs pc) store)) x).output) = none) :
    Hit S (fun pc => ComposeMemo29P.observationTree29 encode observe
      (observe ⟨store,.exhausted,[]⟩) N (honestCallGuarded21 (inputs pc) store))
      det (knownAddress38 address) x :=
  known_address_hit38 S _ det address x ⟨nonshared,read,undetermined⟩

namespace Root
/- Smallest read-count witness: one honest MEMO/cache ask, no prefix, one
suffix ask. Unit encodes the single parent address; State is the native answer
alphabet. Both child components are public constants; the answer is published.
Thus the inventory of unshown honest answers is empty, even though det is none. -/
def tree : Tree Unit State State 1 := .ask .cache () (fun b => .done b)
def family (_ : Unit) := tree
def det (_ : State) (_ : Unit) : Option State := none
def observer : TwoPhase Unit State State Unit 0 1 := knownAddress38 (fun _ => ())
def honest (_ : Unit → State) : AspisRR.Round146.Code Unit State State :=
  .ask .memo () (fun b => .done b)
def S (_ : Unit) : Prop := False
def rd (_ : Option State) (_ : Unit) : Option State := none
def post (_ : Option State) : Program Unit State Unit := .ask () (fun _ => .done ())
def pre : Program Unit State Unit := .done ()

theorem hidden (x : Space Unit State Unit 1) :
    Hidden ∅ det (freshRun ∅ family x).output (freshRun ∅ family x).cache () := by
  simp [Hidden,det,freshRun,family,tree,fresh]

theorem hit (x : Space Unit State Unit 1) : Hit ∅ family det observer x :=
  known_address_hit38 ∅ family det (fun _ => ()) x (hidden x)

theorem no_pre (x : Space Unit State Unit 1) : ¬PreAny ∅ family observer x := by
  simp [PreAny,observer,knownAddress38,firstSet,firstCache,eager]

theorem round_run (H : Unit → State) (u : Nat → State) (c : Unit → State) :
    AspisRR.Round147.run S H u (honest c) = ([((),u 0)],some (u 0)) := by
  simp [AspisRR.Round147.run,AspisRR.Round146.fresh,AspisRR.Round146.Core.fresh,
    AspisRR.Round146.Core.run,AspisRR.Round146.lower,honest,S]

theorem valid (c : Unit → State) : AspisRR.Round146.Valid (honest c) (fun _ => False) := by
  simp [honest,AspisRR.Round146.valid_memo]

theorem bounded (c : Unit → State) : AspisRR.Round146.Bounded 1 (honest c) := by
  simp [AspisRR.Round146.Bounded,AspisRR.Round146.Core.Bounded,AspisRR.Round146.lower,honest]

theorem coverage (c : Unit → State) (H : Unit → State) :
    AspisRR.Round147.Coverage S rd (honest c) H := by intro u; simp [rd]

theorem all_answers_shown (H : Unit → State) (u : Nat → State) (c : Unit → State) :
    ∀ a ∈ (AspisRR.Round147.run S H u (honest c)).1.map Prod.snd,
      (AspisRR.Round147.run S H u (honest c)).2 = some a := by simp [round_run]

theorem round_safe (H : Unit → State) (u : Nat → State) (c : Unit → State) :
    ¬AspisRR.Round146.Bad S H u pre (honest c) := by
  simp [AspisRR.Round146.Bad,AspisRR.Round146.Alias,AspisRR.Round146.PreAny,
    AspisRR.Round146.Core.Alias,AspisRR.Round146.Core.PreAny,AspisRR.Round146.Core.event,
    AspisRR.Round146.lower,honest,S,pre,eval,AspisRR.Round139.cache]

theorem round_hit (H : Unit → State) (u : Nat → State) (c : Unit → State) :
    AspisRR.Round147.Hit S rd H (AspisRR.Round147.run S H u (honest c))
      (post (AspisRR.Round147.run S H u (honest c)).2) := by
  simp [AspisRR.Round147.Hit,round_run,post,AspisRR.Round139.touched,
    AspisRR.Round139.Hidden,AspisRR.Round139.freshCache,AspisRR.Round139.cache,
    AspisV8PairedCommitment.put,S,rd]

/-- The fresh events coincide in this witness. This is not the previous
prefix/suffix mismatch, and adding Bad does not pay for it: Bad is empty. -/
theorem event_transport (x : Space Unit State Unit 1) :
    Hit ∅ family det observer x ↔
    (¬AspisRR.Round146.Alias S x.1 (AspisRR.Round141.extend zero x.2.2) (honest (fun _ => zero)) ∧
      AspisRR.Round147.Hit S rd x.1
        (AspisRR.Round147.run S x.1 (AspisRR.Round141.extend zero x.2.2) (honest (fun _ => zero)))
        (post (some (x.2.2 0)))) := by
  constructor
  · intro _
    exact ⟨fun ha => round_safe x.1 _ _ (Or.inl ha),by
      simpa only [round_run,post] using round_hit x.1 (AspisRR.Round141.extend zero x.2.2) (fun _ => zero)⟩
  · intro _; exact hit x

/-- Whole-Hidden cover fails for the actual empty unshown-answer inventory,
regardless of window definitions or the class/extension choices. -/
theorem whole_hidden_cover_false {J : Type} (Alph : J → Type)
    (u : (j : J) → Alph j) (windows : (j : J) → Unit → List (Alph j))
    (H : Unit → State) (t : Nat → State) :
    ¬(∀ i, AspisRR.Round139.Hidden S rd
      (AspisRR.Round147.run S H t (honest (fun _ => zero))).2
      (AspisRR.Round139.freshCache S
        (AspisRR.Round147.run S H t (honest (fun _ => zero))).1) i →
      ∃ j ∈ (∅ : Set J), u j ∈ windows j i) := by
  intro cover
  have hh : AspisRR.Round139.Hidden S rd
      (AspisRR.Round147.run S H t (honest (fun _ => zero))).2
      (AspisRR.Round139.freshCache S
        (AspisRR.Round147.run S H t (honest (fun _ => zero))).1) () := by
    simp [round_run,AspisRR.Round139.Hidden,AspisRR.Round139.freshCache,
      AspisRR.Round139.cache,AspisV8PairedCommitment.put,S,rd]
  obtain ⟨j,hj,_⟩ := cover () hh
  exact hj

theorem masses :
    mass (uniform : Space Unit State Unit 1 → ℚ) (Hit ∅ family det observer) = 1 ∧
    mass (uniform : Space Unit State Unit 1 → ℚ) (PreAny ∅ family observer) = 0 ∧
    AspisRR.Round149.mass (fun q : AspisRR.Round149.Space Unit State Unit State 1 =>
      AspisRR.Round146.Bad S q.2.1 (AspisRR.Round141.extend zero q.2.2) pre (honest q.1)) = 0 ∧
    ¬((1:ℚ) ≤ 156044361 * (2*0/(256^32-2) + 0*0/(2^256-1))) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [mass,hit,uniform]
  · simp [mass,no_pre]
  · unfold AspisRR.Round149.mass
    simp only [round_safe,ite_false,AspisV8R19.OracleResampling.mean_const]
  · simp

/-- Law check on exactly the producer's coins/baseline/tape space. Constant
integrands are simplified symbolically; no finite alphabet is enumerated. -/
theorem round_mass :
    AspisV8R19.OracleResampling.mean (fun c : Unit → State =>
      AspisV8R19.OracleResampling.mean (fun H : Unit → State =>
        AspisV8R19.OracleResampling.mean (fun u : Fin 1 → State =>
          if ¬AspisRR.Round146.Alias S H (AspisRR.Round141.extend zero u) (honest c) ∧
            AspisRR.Round147.Hit S rd H
              (AspisRR.Round147.run S H (AspisRR.Round141.extend zero u) (honest c))
              (post (AspisRR.Round147.run S H (AspisRR.Round141.extend zero u) (honest c)).2)
          then (1:ℚ) else 0))) = 1 := by
  have point (c : Unit → State) (H : Unit → State) (u : Fin 1 → State) :
      ¬AspisRR.Round146.Alias S H (AspisRR.Round141.extend zero u) (honest c) ∧
      AspisRR.Round147.Hit S rd H
        (AspisRR.Round147.run S H (AspisRR.Round141.extend zero u) (honest c))
        (post (AspisRR.Round147.run S H (AspisRR.Round141.extend zero u) (honest c)).2) :=
    ⟨fun ha => round_safe H _ c (Or.inl ha),round_hit H _ c⟩
  simp only [if_pos (point _ _ _),AspisV8R19.OracleResampling.mean_const]

/-- With canonical readback the SAME published answer can be programmed and
this particular Hidden event vanishes. The mandated none choice prevents
using that repair in the requested certificate. -/
theorem canonical_not_hidden (x : Space Unit State Unit 1) :
    ¬Hidden ∅ (fun pi (_ : Unit) => some pi) (freshRun ∅ family x).output
      (freshRun ∅ family x).cache () := by simp [Hidden]
end Root

/-- Exact native parent grammar, with public operands and a published root.
No native execution or randomness is asserted by encoding this fragment. -/
def parent38 (pub : AspisRR.Public) (left right : State) : Program Bytes State State :=
  .ask (frameAddress pub (.node left right)) (fun root => .done root)

theorem parent_native38 (pub : AspisRR.Public) (left right : State) (H : Hash) :
    eval H (parent38 pub left right) =
      ([(frameAddress pub (.node left right),H (frameAddress pub (.node left right)))],
        H (frameAddress pub (.node left right))) := rfl

/-- Address encoding for the singleton parent carrier; the inverse recoding
is checked on the only reached address. State answers use identity. -/
def parentAddress38 (pub : AspisRR.Public) (left right : State) (_ : Unit) : Bytes :=
  frameAddress pub (.node left right)

theorem parent_encoding38 (pub : AspisRR.Public) (left right : State) :
    parentAddress38 pub left right () = frameAddress pub (.node left right) := rfl

theorem parent_code_encoding38 (pub : AspisRR.Public) (left right : State) :
    AspisPrivacyCertificate37P.code37 (fun _ : Bytes => ()) (parent38 pub left right) =
      Root.honest (fun _ => zero) := rfl

/-- Ordinary verifier-style replay. Its inputs are precisely a published
leaf digest, position and sibling list; there is no honest tape argument. -/
def path38 (pub : AspisRR.Public) : Nat → State → List State → Program Bytes State State
  | _,v,[] => .done v
  | i,v,s::ss => .ask (if i % 2 = 0 then frameAddress pub (.node v s)
      else frameAddress pub (.node s v)) (fun w => path38 pub (i/2) w ss)

def rootAddress38 (pub : AspisRR.Public) (H : Hash) (d : PVSim.PModel.Input)
    (l j : Nat) : Bytes := frameAddress pub (.node
      (PVSim.PModel.foldRow pub H d l (2*j)) (PVSim.PModel.foldRow pub H d l (2*j+1)))

theorem pair_address38 (pub : AspisRR.Public) (H : Hash) (d : PVSim.PModel.Input) (l i : Nat) :
    (if i % 2 = 0 then frameAddress pub (.node (PVSim.PModel.foldRow pub H d l i)
      (PVSim.PModel.foldRow pub H d l (siblingIndex8 i))) else
      frameAddress pub (.node (PVSim.PModel.foldRow pub H d l (siblingIndex8 i))
        (PVSim.PModel.foldRow pub H d l i))) = rootAddress38 pub H d l (i/2) := by
  have hm := Nat.mod_lt i (by omega : 0 < 2)
  have hd := Nat.mod_add_div i 2
  by_cases he : i % 2 = 0
  · have hi : 2*(i/2) = i := by omega
    simp [he,siblingIndex8,rootAddress38,hi]
  · have hleft : 2*(i/2) = i-1 := by omega
    have hright : 2*(i/2)+1 = i := by omega
    have hend : i-1+1 = i := by omega
    simp [he,siblingIndex8,rootAddress38,hleft,hend]

theorem path_last38 (pub : AspisRR.Public) (H : Hash) (d : PVSim.PModel.Input)
    (fuel l i : Nat) :
    (rootAddress38 pub H d (l+fuel) (i/2^(fuel+1)),
      PVSim.PModel.foldRow pub H d (l+fuel+1) (i/2^(fuel+1))) ∈
    (eval H (path38 pub i (PVSim.PModel.foldRow pub H d l i)
      (rowSiblings8 (PVSim.PModel.foldRow pub H d) (fuel+1) l i))).1 := by
  induction fuel generalizing l i with
  | zero =>
    simp only [rowSiblings8,path38,eval,List.mem_cons]
    left
    simp only [pair_address38,rootAddress38,PVSim.PModel.foldRow,PVSim.PModel.parentRow]
    simp
  | succ fuel ih =>
    rw [rowSiblings8,path38,eval]
    apply List.mem_cons_of_mem
    have step : H (if i % 2 = 0 then frameAddress pub (.node
        (PVSim.PModel.foldRow pub H d l i) (PVSim.PModel.foldRow pub H d l (siblingIndex8 i)))
        else frameAddress pub (.node (PVSim.PModel.foldRow pub H d l (siblingIndex8 i))
          (PVSim.PModel.foldRow pub H d l i))) = PVSim.PModel.foldRow pub H d (l+1) (i/2) := by
      split_ifs <;> simpa [*] using row_step8 pub H d l i
    rw [step]
    simpa [Nat.pow_succ,Nat.div_div_eq_div_mul,Nat.mul_comm,Nat.add_assoc,
      Nat.add_comm,Nat.add_left_comm] using ih (l+1) (i/2)

/-- A height-18 C1 source builder actually asks its root address, and the
canonical published opening lets a suffix replay ask that same address. This
uses symbolic readback lemmas, not normalization of a concrete large tree. -/
theorem native_root_replay38 (pub : AspisRR.Public) (H : Hash) (d : PVSim.PModel.Input)
    (i : Nat) (hi : i < 2^18) :
    (rootAddress38 pub H d 17 0,PVSim.PModel.foldRow pub H d 18 0) ∈
      (eval H (treeBodyCode3 pub d 18)).1 ∧
    (rootAddress38 pub H d 17 0,PVSim.PModel.foldRow pub H d 18 0) ∈
      (eval H (path38 pub i (openingData8 (bodyEvents3 pub H d 18) .C1 i).leaf.digest
        (openingData8 (bodyEvents3 pub H d 18) .C1 i).siblings)).1 := by
  constructor
  · exact body_parent_received8 pub H d 18 17 0 (by omega) (by norm_num [PVSim.PModel.width])
  · have leaf := body_leaf_readback8 pub H d 18 i (by simpa [PVSim.PModel.width] using hi)
    rw [openingData8_leaf _ _ _ _ leaf]
    change _ ∈ (eval H (path38 pub i (PVSim.PModel.leafWord pub H d i)
      ((List.range 18).map fun l =>
        (nodeData8 (bodyEvents3 pub H d 18) .C1 l (siblingIndex8 (i/2^l))).getD zero))).1
    rw [body_siblings_readback9 pub H d 18 i hi]
    change (rootAddress38 pub H d 17 0,PVSim.PModel.foldRow pub H d 18 0) ∈
      (eval H (path38 pub i (PVSim.PModel.foldRow pub H d 0 i)
        (rowSiblings8 (PVSim.PModel.foldRow pub H d) 18 0 i))).1
    have h := path_last38 pub H d 17 0 i
    simpa only [Nat.zero_add,Nat.div_eq_of_lt hi] using h

/-- The mandated none-at-root choice makes the SOURCE replay a Hidden touch.
Only nonshared classification remains explicit. This source-fragment theorem
does not claim the pending whole-call observation/readback join. -/
theorem native_root_hidden38 (pub : AspisRR.Public) (H : Hash) (d : PVSim.PModel.Input)
    (i : Nat) (hi : i < 2^18) (S : Bytes → Prop) (Pi : Type)
    (det : Pi → Bytes → Option State) (pi : Pi)
    (ns : ¬S (rootAddress38 pub H d 17 0))
    (root_none : det pi (rootAddress38 pub H d 17 0) = none) :
    AspisRR.Round139.touched (AspisRR.Round139.Hidden S det pi
      (AspisRR.Round139.freshCache S (eval H (treeBodyCode3 pub d 18)).1)) H
      (path38 pub i (openingData8 (bodyEvents3 pub H d 18) .C1 i).leaf.digest
        (openingData8 (bodyEvents3 pub H d 18) .C1 i).siblings) := by
  obtain ⟨honest,replay⟩ := native_root_replay38 pub H d i hi
  apply (AspisRR.Round141.touched_log _ _ _).mpr
  refine ⟨rootAddress38 pub H d 17 0,PVSim.PModel.foldRow pub H d 18 0,replay,ns,?_,root_none⟩
  have domain := (AspisRR.Round147.cache_domain _ _).mpr
    ⟨PVSim.PModel.foldRow pub H d 18 0,honest⟩
  simpa only [AspisRR.Round139.freshCache,ns,ite_false] using domain

end PTOP.AspisPrivacyCertificate38P

#print axioms PTOP.AspisPrivacyCertificate38P.touched_transport38
#print axioms PTOP.AspisPrivacyCertificate38P.known_address_hit38
#print axioms PTOP.AspisPrivacyCertificate38P.native_known_address_hit38
#print axioms PTOP.AspisPrivacyCertificate38P.Root.event_transport
#print axioms PTOP.AspisPrivacyCertificate38P.Root.whole_hidden_cover_false
#print axioms PTOP.AspisPrivacyCertificate38P.Root.masses
#print axioms PTOP.AspisPrivacyCertificate38P.parent_native38
#print axioms AspisRR.Round151.fresh_hit_bound
#print axioms AspisRR.Round149.bad_bound

#print axioms PTOP.AspisPrivacyCertificate38P.native_root_replay38
#print axioms PTOP.AspisPrivacyCertificate38P.native_root_hidden38

#print axioms PTOP.AspisPrivacyCertificate38P.fresh_hit_transport38
#print axioms PTOP.AspisPrivacyCertificate38P.prefix_charge38
#print axioms PTOP.AspisPrivacyCertificate38P.Root.valid
#print axioms PTOP.AspisPrivacyCertificate38P.Root.bounded
#print axioms PTOP.AspisPrivacyCertificate38P.Root.coverage
#print axioms PTOP.AspisPrivacyCertificate38P.Root.all_answers_shown

#print axioms PTOP.AspisPrivacyCertificate38P.parent_code_encoding38

#print axioms PTOP.AspisPrivacyCertificate38P.Root.round_mass
