import AspisPrivacyCertificate38P
import CausalTreeLookup9
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate39.lean (sha256 f40d0ae03f0e682c): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 3. The lead's ruling replaces the none-at-hidden-component
decoder by the CANONICAL publication decoder: det pi a = some b exactly when a
is a non-shared address of the verifier-style replay log of pi and b is the
answer that log records there. The decoder is defined from the replay log of
pi alone (no oracle, no tape); it is correct on honest runs once the replay log
is faithful to the honest read log.  Faithfulness is proved here for the opened
C1 path of the source tree builder (leaf entry and all 18 parent entries,
interior answers supplied by the publication view's pathAnswers, as in
ComposeStatementP.PublicationView); it is NOT proved for transcript reads or for
a complete publishing run. Fixtures are fixtures. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate39P
variable (pivot : Fin 10 → Bool)
open PrivacyGame PrivacyGame.Chain
open AspisV8R19.MemoizedProgramLaw AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Round23 PVSim.Round23.Provenance AspisRR.Repaired
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option linter.unusedSectionVars false

section Generic
variable {I B Pi : Type}

/-- Decoder from a replay log: the answer the log records at a non-shared
address (first entry), nothing elsewhere. -/
def detOfLog39 (S : I → Prop) (l : List (I × B)) (a : I) : Option B :=
  if S a then none else (l.find? (fun e => decide (e.1 = a))).map Prod.snd

/-- Canonical decoder: it factors through the replay log of the publication. -/
def canonicalDet39 (S : I → Prop) (reads : Pi → List (I × B)) : Pi → I → Option B :=
  fun pi => detOfLog39 S (reads pi)

/-- Soundness-side form (publication option: none when nothing is published). -/
def canonicalDetO39 (S : I → Prop) (reads : Pi → List (I × B)) : Option Pi → I → Option B
  | none => fun _ => none
  | some pi => detOfLog39 S (reads pi)

theorem canonical_factors39 (S : I → Prop) (reads : Pi → List (I × B)) (pi : Pi) :
    canonicalDet39 S reads pi = detOfLog39 S (reads pi) := rfl

/-- The decoder is a function of the replay log, hence of the publication
only: equal replay logs give equal decoders (no H, no tape, no run). -/
theorem canonical_pub_only39 (S : I → Prop) (reads : Pi → List (I × B)) {pi pi' : Pi}
    (h : reads pi = reads pi') : canonicalDet39 S reads pi = canonicalDet39 S reads pi' := by
  simp only [canonicalDet39,h]

theorem detOfLog_some39 {S : I → Prop} {l : List (I × B)} {a : I} {b : B}
    (h : detOfLog39 S l a = some b) : ¬S a ∧ (a,b) ∈ l := by
  unfold detOfLog39 at h
  by_cases hs : S a
  · simp [hs] at h
  · simp only [hs,if_false] at h
    obtain ⟨e,he,hb⟩ := Option.map_eq_some_iff.mp h
    have h1 := List.find?_some he
    have h2 := List.mem_of_find?_eq_some he
    simp only [decide_eq_true_eq] at h1
    refine ⟨hs,?_⟩
    have : e = (a,b) := Prod.ext h1 hb
    rw [← this]; exact h2

theorem detOfLog_none39 {S : I → Prop} {l : List (I × B)} {a : I} :
    detOfLog39 S l a = none ↔ S a ∨ ∀ e ∈ l, e.1 ≠ a := by
  unfold detOfLog39
  by_cases hs : S a
  · simp [hs]
  · simp only [hs,if_false,false_or,Option.map_eq_none_iff,List.find?_eq_none,
      decide_eq_true_eq]

/-- Readback on honest runs: if the replay log of the observed publication is
contained in the honest read log, and the honest cache holds every non-shared
logged answer, the decoder never contradicts the honest cache. -/
theorem canonical_readback39 {S : I → Prop} {reads : Pi → List (I × B)} {pi : Pi}
    {log : List (I × B)} {cache : I → Option B}
    (faithful : ∀ e ∈ reads pi, e ∈ log)
    (cached : ∀ e ∈ log, ¬S e.1 → cache e.1 = some e.2) :
    ∀ a b, canonicalDet39 S reads pi a = some b → cache a = some b := by
  intro a b h
  obtain ⟨hs,hm⟩ := detOfLog_some39 h
  exact cached (a,b) (faithful _ hm) hs

/-- Hidden addresses are exactly the non-shared cached addresses that the
publication's replay log does not mention. -/
theorem hidden_canonical_iff39 (S : I → Prop) (reads : Pi → List (I × B))
    (o : Option Pi) (c : I → Option B) (i : I) :
    AspisRR.Round139.Hidden S (canonicalDetO39 S reads) o c i ↔
      ¬S i ∧ c i ≠ none ∧ (match o with | none => True | some pi => ∀ e ∈ reads pi, e.1 ≠ i) := by
  unfold AspisRR.Round139.Hidden
  cases o with
  | none => simp [canonicalDetO39]
  | some pi =>
    simp only [canonicalDetO39,detOfLog_none39]
    constructor
    · rintro ⟨h1,h2,h3 | h3⟩
      · exact absurd h3 h1
      · exact ⟨h1,h2,h3⟩
    · rintro ⟨h1,h2,h3⟩; exact ⟨h1,h2,Or.inr h3⟩

/-- Same for the consumer game's Hidden (Finset shared set). -/
def canonicalDetF39 (S : Finset I) (reads : Pi → List (I × B)) : Pi → I → Option B :=
  canonicalDet39 (fun a => a ∈ S) reads

theorem hidden_canonicalF_iff39 (S : Finset I) (reads : Pi → List (I × B))
    (pi : Pi) (c : Cache I B) (i : I) :
    PTOP.PrivacyGame.Chain.Hidden S (canonicalDetF39 S reads) pi c i ↔
      i ∉ S ∧ c i ≠ none ∧ ∀ e ∈ reads pi, e.1 ≠ i := by
  unfold PTOP.PrivacyGame.Chain.Hidden canonicalDetF39 canonicalDet39
  rw [detOfLog_none39]
  constructor
  · rintro ⟨h1,h2,h3 | h3⟩
    · exact absurd h3 h1
    · exact ⟨h1,h2,h3⟩
  · rintro ⟨h1,h2,h3⟩; exact ⟨h1,h2,Or.inr h3⟩

/-- The only place det enters the fresh Hit theorem is mapCarrier; with the
canonical decoder it is exactly a cover of the UNDETERMINED non-shared reads. -/
theorem cover_of_undetermined39 {Q : I → Prop} (S : I → Prop) (reads : Pi → List (I × B))
    (o : Option Pi) (c : I → Option B)
    (cov : ∀ i, ¬S i → c i ≠ none →
      (match o with | none => True | some pi => ∀ e ∈ reads pi, e.1 ≠ i) → Q i) :
    ∀ i, AspisRR.Round139.Hidden S (canonicalDetO39 S reads) o c i → Q i := by
  intro i h
  obtain ⟨h1,h2,h3⟩ := (hidden_canonical_iff39 S reads o c i).mp h
  exact cov i h1 h2 h3

end Generic

/-! The opened C1 path replay. -/

/-- Verifier-style replay of one authentication path: position, current value,
and per level (sibling, interior answer). Pure in the publication view. -/
def pathReads39 (pub : AspisRR.Public) : Nat → State → List (State × State) →
    List (Bytes × State)
  | _, _, [] => []
  | i, v, (s,w) :: rest =>
      ((if i % 2 = 0 then frameAddress pub (.node v s) else frameAddress pub (.node s v)),w)
        :: pathReads39 pub (i/2) w rest

def rowPairs39 (row : Nat → PVSim.PModel.Row) : Nat → Nat → Nat → List (State × State)
  | 0,_,_ => []
  | n+1,l,i => (row l (siblingIndex8 i),row (l+1) (i/2)) :: rowPairs39 row n (l+1) (i/2)

theorem width_half39 (height l i : Nat) (hl : l < height) (hi : i < PVSim.PModel.width height l) :
    i / 2 < PVSim.PModel.width height (l+1) := by
  unfold PVSim.PModel.width at *
  have he : height - l = (height - (l+1)) + 1 := by omega
  rw [he, Nat.pow_succ] at hi
  have : height - (l+1) = height - (l+1) := rfl
  omega

/-- Same address expression as pair_address38, in the unfolded form needed
by body_parent_received8. -/
theorem pair_address38' (pub : AspisRR.Public) (H : Hash) (d : PVSim.PModel.Input) (l i : Nat) :
    (if i % 2 = 0 then frameAddress pub (.node (PVSim.PModel.foldRow pub H d l i)
      (PVSim.PModel.foldRow pub H d l (siblingIndex8 i))) else
      frameAddress pub (.node (PVSim.PModel.foldRow pub H d l (siblingIndex8 i))
        (PVSim.PModel.foldRow pub H d l i))) =
    frameAddress pub (.node (PVSim.PModel.foldRow pub H d l (2*(i/2)))
        (PVSim.PModel.foldRow pub H d l (2*(i/2)+1))) :=
  PTOP.AspisPrivacyCertificate38P.pair_address38 pub H d l i

/-- Every replay entry of the honest path is an honest body read. -/
theorem pathReads_body39 (pub : AspisRR.Public) (H : Hash) (d : PVSim.PModel.Input)
    (height : Nat) :
    ∀ fuel l i, l + fuel ≤ height → i < PVSim.PModel.width height l →
      ∀ e ∈ pathReads39 pub i (PVSim.PModel.foldRow pub H d l i)
        (rowPairs39 (PVSim.PModel.foldRow pub H d) fuel l i),
        e ∈ (eval H (treeBodyCode3 pub d height)).1 := by
  intro fuel
  induction fuel with
  | zero => intro l i _ _ e he; simp [rowPairs39,pathReads39] at he
  | succ fuel ih =>
    intro l i hle hi e he
    have hl : l < height := by omega
    have hw := width_half39 height l i hl hi
    simp only [rowPairs39,pathReads39,List.mem_cons] at he
    rcases he with he | he
    · subst he
      rw [pair_address38' pub H d l i]
      exact body_parent_received8 pub H d height l (i/2) hl hw
    · exact ih (l+1) (i/2) (by omega) hw e he

/-- One opened leaf with its authentication path. pairs = (sibling, interior
answer) per level; the last interior answer is the published root. -/
structure OpenedPath39 where
  pos : Nat
  tag : Fin 256
  payload : Bytes
  salt : State
  digest : State
  pairs : List (State × State)

def OpenedPath39.reads (pub : AspisRR.Public) (p : OpenedPath39) : List (Bytes × State) :=
  (frameAddress pub (.leaf p.tag p.payload p.salt),p.digest) ::
    pathReads39 pub p.pos p.digest p.pairs

def honestPath39 (pub : AspisRR.Public) (H : Hash) (d : PVSim.PModel.Input) (i : Nat) :
    OpenedPath39 :=
  ⟨i,0x71,d.payload i,d.salt i,PVSim.PModel.leafWord pub H d i,
    rowPairs39 (PVSim.PModel.foldRow pub H d) 18 0 i⟩

def openingReads39 (pub : AspisRR.Public) (ps : List OpenedPath39) : List (Bytes × State) :=
  ps.flatMap (OpenedPath39.reads pub)

theorem honestPath_faithful39 (pub : AspisRR.Public) (H : Hash) (d : PVSim.PModel.Input)
    (i : Nat) (hi : i < 2^18) :
    ∀ e ∈ (honestPath39 pub H d i).reads pub, e ∈ (eval H (treeBodyCode3 pub d 18)).1 := by
  intro e he
  have hw : i < PVSim.PModel.width 18 0 := by simpa [PVSim.PModel.width] using hi
  simp only [OpenedPath39.reads,honestPath39,List.mem_cons] at he
  rcases he with he | he
  · subst he; exact body_leaf_received8 pub H d 18 i hw
  · exact pathReads_body39 pub H d 18 18 0 i (by omega) hw e he

/-- Faithfulness of the canonical opening decoder for a publication whose
opened paths are the honest ones at positions qs (all below 2^18). -/
theorem opening_faithful39 (pub : AspisRR.Public) (H : Hash) (d : PVSim.PModel.Input)
    (qs : List Nat) (hq : ∀ q ∈ qs, q < 2^18) :
    ∀ e ∈ openingReads39 pub (qs.map (honestPath39 pub H d)),
      e ∈ (eval H (treeBodyCode3 pub d 18)).1 := by
  intro e he
  simp only [openingReads39,List.mem_flatMap,List.mem_map] at he
  obtain ⟨p,⟨q,hqm,rfl⟩,hp⟩ := he
  exact honestPath_faithful39 pub H d q (hq q hqm) e hp

/-- Canonical decoder for the openings, and its readback against any honest
cache that holds the C1 body reads at non-shared addresses. -/
theorem canonical_opening_readback39 (pub : AspisRR.Public) (H : Hash)
    (d : PVSim.PModel.Input) (S : Bytes → Prop) (qs : List Nat) (hq : ∀ q ∈ qs, q < 2^18)
    (cache : Bytes → Option State)
    (body_cached : ∀ e ∈ (eval H (treeBodyCode3 pub d 18)).1, ¬S e.1 → cache e.1 = some e.2) :
    ∀ a b, detOfLog39 S (openingReads39 pub (qs.map (honestPath39 pub H d))) a = some b →
      cache a = some b :=
  canonical_readback39 (S := S) (reads := fun _ : Unit => openingReads39 pub (qs.map (honestPath39 pub H d)))
    (pi := ()) (log := (eval H (treeBodyCode3 pub d 18)).1) (cache := cache)
    (opening_faithful39 pub H d qs hq) body_cached


/-! Fixtures. They test the decoder and the cover shape; they are not the
real call. -/

namespace Root39
open PTOP.AspisPrivacyCertificate38P

def reads (pi : State) : List (Unit × State) := [((),pi)]
def detc : State → Unit → Option State := canonicalDetF39 (∅ : Finset Unit) reads

theorem detc_eq : detc = fun pi _ => some pi := by
  funext pi a
  simp [detc,canonicalDetF39,canonicalDet39,detOfLog39,reads]

/-- The pass-2 obstruction disappears: with the canonical decoder the fresh
Hit event of the Root witness is empty (it was mass 1 with det = none). -/
theorem not_hit (x : Space Unit State Unit 1) : ¬Hit ∅ Root.family detc Root.observer x := by
  intro h
  rcases h with h | h
  · exact (Root.canonical_not_hidden x) (by simpa only [detc_eq] using h)
  · exact h

theorem hit_mass :
    mass (uniform : Space Unit State Unit 1 → ℚ) (Hit ∅ Root.family detc Root.observer) = 0 := by
  simp [mass,not_hit]

def rdc : Option State → Unit → Option State :=
  canonicalDetO39 (fun _ => False) (fun pi : State => [((),pi)])

/-- The soundness-side Hidden set of the Root witness is EMPTY, so the
whole-Hidden cover holds with an empty coordinate inventory (the same
instance on which Certificate38.Root.whole_hidden_cover_false held). -/
theorem hidden_empty (H : Unit → State) (t : Nat → State) (i : Unit) :
    ¬AspisRR.Round139.Hidden Root.S rdc
      (AspisRR.Round147.run Root.S H t (Root.honest (fun _ => zero))).2
      (AspisRR.Round139.freshCache Root.S
        (AspisRR.Round147.run Root.S H t (Root.honest (fun _ => zero))).1) i := by
  intro h
  rw [Root.round_run] at h
  obtain ⟨_,_,h3⟩ := (hidden_canonical_iff39 Root.S (fun pi : State => [((),pi)]) _ _ i).mp h
  exact h3 _ (List.mem_singleton_self _) (Subsingleton.elim _ _)

theorem whole_hidden_cover39 {J : Type} (Alph : J → Type)
    (u : (j : J) → Alph j) (windows : (j : J) → Unit → List (Alph j))
    (H : Unit → State) (t : Nat → State) :
    ∀ i, AspisRR.Round139.Hidden Root.S rdc
      (AspisRR.Round147.run Root.S H t (Root.honest (fun _ => zero))).2
      (AspisRR.Round139.freshCache Root.S
        (AspisRR.Round147.run Root.S H t (Root.honest (fun _ => zero))).1) i →
      ∃ j ∈ (∅ : Set J), u j ∈ windows j i :=
  fun i h => (hidden_empty H t i h).elim
end Root39

/-! Salted: the first read carries a private coin, the second the first
answer; the publication is the last answer and its replay log is empty. Both
reads are Hidden and each has an unshown operand. -/
namespace Salted

abbrev Ad := Bool ⊕ Bool
def S : Ad → Prop := fun _ => False
def honest (c : Unit → Bool) : AspisRR.Round146.Code Ad Bool Bool :=
  .ask .memo (Sum.inl (c ())) (fun b => .ask .memo (Sum.inr b) (fun w => .done w))
def rd : Option Bool → Ad → Option Bool :=
  canonicalDetO39 S (fun _ : Bool => ([] : List (Ad × Bool)))

theorem run_eq (H : Ad → Bool) (t : Nat → Bool) (c : Unit → Bool) :
    AspisRR.Round147.run S H t (honest c) =
      ([(Sum.inl (c ()),t 0),(Sum.inr (t 0),t 1)],some (t 1)) := by
  simp [AspisRR.Round147.run,AspisRR.Round146.fresh,AspisRR.Round146.Core.fresh,
    AspisRR.Round146.Core.run,AspisRR.Round146.lower,honest,S]

/-- Whole-Hidden cover by two coordinates (coin, tape cell 0); windows are the
operand components of the address. -/
def val (c : Unit → Bool) (t : Nat → Bool) : Bool → Bool := fun j => if j then t 0 else c ()
def windows : Bool → Ad → List Bool
  | false, .inl x => [x]
  | false, .inr _ => []
  | true, .inl _ => []
  | true, .inr y => [y]

theorem cover (c : Unit → Bool) (H : Ad → Bool) (t : Nat → Bool) (i : Ad)
    (h : AspisRR.Round139.Hidden S rd (AspisRR.Round147.run S H t (honest c)).2
      (AspisRR.Round139.freshCache S (AspisRR.Round147.run S H t (honest c)).1) i) :
    ∃ j ∈ (Finset.univ : Finset Bool), val c t j ∈ windows j i := by
  rw [run_eq] at h
  obtain ⟨_,hc,_⟩ := (hidden_canonical_iff39 S _ _ _ i).mp h
  cases i with
  | inl x =>
    have hx : x = c () := by
      by_contra hne
      apply hc
      simp [AspisRR.Round139.freshCache,AspisRR.Round139.cache,AspisV8PairedCommitment.put,S,hne]
    exact ⟨false,Finset.mem_univ _,by simp [val,windows,hx]⟩
  | inr y =>
    have hy : y = t 0 := by
      by_contra hne
      apply hc
      simp [AspisRR.Round139.freshCache,AspisRR.Round139.cache,AspisV8PairedCommitment.put,S,hne]
    exact ⟨true,Finset.mem_univ _,by simp [val,windows,hy]⟩

theorem both_hidden (c : Unit → Bool) (H : Ad → Bool) (t : Nat → Bool) :
    AspisRR.Round139.Hidden S rd (AspisRR.Round147.run S H t (honest c)).2
      (AspisRR.Round139.freshCache S (AspisRR.Round147.run S H t (honest c)).1) (Sum.inl (c ())) ∧
    AspisRR.Round139.Hidden S rd (AspisRR.Round147.run S H t (honest c)).2
      (AspisRR.Round139.freshCache S (AspisRR.Round147.run S H t (honest c)).1) (Sum.inr (t 0)) := by
  rw [run_eq]
  unfold rd
  constructor <;>
  · rw [hidden_canonical_iff39]
    simp [AspisRR.Round139.freshCache,AspisRR.Round139.cache,AspisV8PairedCommitment.put,S]
end Salted


/-- Deliverable (4): the fresh Hit charge with the canonical decoder. det enters
Round151.fresh_hit_bound only through mapCarrier; here that premise is the
cover of the NON-shared reads that the replay log of the publication does not
mention (all of them when nothing is published). Every other premise is the
theorem's own certificate item and is NOT supplied for the real call. -/
theorem hit_charge39 {I A O R : Type} [DecidableEq I]
    {X C K L J : Type} [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J]
    {Alph : J → Type} [∀ j, Fintype (Alph j)] [∀ j, Nonempty (Alph j)]
    [∀ j, DecidableEq (Alph j)]
    (g : X → ((j : J) → Alph j) → L) (P : Nat)
    (count : ∀ x, (AspisRR.Round150.classes (g x)).card ≤ P)
    (actual : X → ((j : J) → Alph j) → Finset J)
    (ext : X → L → ((j : J) → Alph j) → Finset J)
    (stable : ∀ x l, AspisRR.Round150.StableSelection.Stable (ext x l))
    (agree : ∀ x u, ext x (g x u) u = actual x u)
    (coins : X → ((j : J) → Alph j) → Set C) (slots : X → ((j : J) → Alph j) → Set Nat)
    (ci : X → ((j : J) → Alph j) → C → K) (ti : X → ((j : J) → Alph j) → Nat → A)
    (split : ∀ x u v, (∀ j, j ∉ actual x u → v j = u j) →
      AspisRR.Round141.SameRest (coins x u) (slots x u) (ci x u) (ci x v) (ti x u) (ti x v))
    (S : I → Prop) (H : X → I → A) (p : (C → K) → AspisRR.Round146.Code I A O)
    (ao : AspisRR.Round151.AddressOnly coins slots ci ti g S H p)
    (reads : O → List (I × A)) (post : X → Option O → Program I A R)
    (windows : (j : J) → I → List (Alph j)) (W : J → Nat)
    (cover : ∀ x u i, ¬S i →
      AspisRR.Round139.freshCache S (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))).1 i ≠ none →
      (match (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))).2 with
        | none => True | some pi => ∀ e ∈ reads pi, e.1 ≠ i) →
      ∃ j ∈ actual x u, u j ∈ windows j i)
    (budget : ∀ x u j, ((eval
      (AspisRR.Round139.programmed (canonicalDetO39 S reads)
        (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))).2 (H x))
      (post x (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))).2)).1.flatMap
        (fun r => windows j r.1)).length ≤ W j)
    (range : ∀ j, W j < Fintype.card (Alph j))
    (d : ℚ) (nonneg : 0 ≤ d)
    (inventory : ∀ x u, (∑ j ∈ actual x u, (W j:ℚ)/(Fintype.card (Alph j)-(W j:ℚ))) ≤ d) :
    AspisV8R19.OracleResampling.mean (fun x => AspisV8R19.OracleResampling.mean (fun u =>
      if ¬AspisRR.Round146.Alias S (H x) (ti x u) (p (ci x u)) ∧
        AspisRR.Round147.Hit S (canonicalDetO39 S reads) (H x)
          (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u)))
          (post x (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))).2)
      then (1:ℚ) else 0)) ≤ (P:ℚ)*d :=
  AspisRR.Round151.fresh_hit_bound g P count actual ext stable agree coins slots ci ti split S H p
    ao (canonicalDetO39 S reads) post windows W
    (fun x u i hh => cover_of_undetermined39
      (Q := fun i => ∃ j ∈ actual x u, u j ∈ windows j i) S reads _ _ (cover x u) i hh)
    budget range d nonneg inventory


/-! Replay against the oracle (coordinator ruling): the extended observation is
(publication, replay log), the replay being the verifier's recomputation of the
publication's openings with oracle answers. -/

def oraclePairs39 (H : Hash) (pub : AspisRR.Public) : Nat → State → List State →
    List (State × State)
  | _, _, [] => []
  | i, v, s :: ss =>
      (s, H (if i % 2 = 0 then frameAddress pub (.node v s) else frameAddress pub (.node s v))) ::
        oraclePairs39 H pub (i/2)
          (H (if i % 2 = 0 then frameAddress pub (.node v s) else frameAddress pub (.node s v))) ss

theorem path_log39 (H : Hash) (pub : AspisRR.Public) (sibs : List State) :
    ∀ i v, (eval H (PTOP.AspisPrivacyCertificate38P.path38 pub i v sibs)).1 =
      pathReads39 pub i v (oraclePairs39 H pub i v sibs) := by
  induction sibs with
  | nil => intro i v; simp [PTOP.AspisPrivacyCertificate38P.path38,eval,pathReads39,oraclePairs39]
  | cons s ss ih =>
    intro i v
    simp only [PTOP.AspisPrivacyCertificate38P.path38,eval,pathReads39,oraclePairs39,ih]

theorem path_length39 (H : Hash) (pub : AspisRR.Public) (sibs : List State) :
    ∀ i v, (eval H (PTOP.AspisPrivacyCertificate38P.path38 pub i v sibs)).1.length = sibs.length := by
  induction sibs with
  | nil => intro i v; simp [PTOP.AspisPrivacyCertificate38P.path38,eval]
  | cons s ss ih =>
    intro i v
    simp only [PTOP.AspisPrivacyCertificate38P.path38,eval,List.length_cons,ih]

/-- The path replay depends on the oracle only through its answers at the
replayed addresses. -/
theorem path_simulatable39 (H H' : Hash) (pub : AspisRR.Public) (sibs : List State) :
    ∀ i v, (∀ e ∈ (eval H (PTOP.AspisPrivacyCertificate38P.path38 pub i v sibs)).1, H e.1 = H' e.1) →
      eval H' (PTOP.AspisPrivacyCertificate38P.path38 pub i v sibs) =
        eval H (PTOP.AspisPrivacyCertificate38P.path38 pub i v sibs) := by
  induction sibs with
  | nil => intro i v _; simp [PTOP.AspisPrivacyCertificate38P.path38,eval]
  | cons s ss ih =>
    intro i v hag
    generalize ha : (if i % 2 = 0 then frameAddress pub (.node v s)
      else frameAddress pub (.node s v)) = a
    have h0 : H a = H' a := hag (a,H a) (by simp [PTOP.AspisPrivacyCertificate38P.path38,eval,ha])
    have key := ih (i/2) (H a) (fun e he => hag e (by
      simp only [PTOP.AspisPrivacyCertificate38P.path38,eval,ha]
      exact List.mem_cons_of_mem _ he))
    simp only [PTOP.AspisPrivacyCertificate38P.path38,eval,ha]
    rw [← h0,key]


/-- Publication side of one opened path: no digest, no interior answer. -/
structure PubPath39 where
  pos : Nat
  tag : Fin 256
  payload : Bytes
  salt : State
  sibs : List State

/-- The verifier's replay of one opening: recompute the leaf digest, then the
18 (or |sibs|) parents, all against the oracle. -/
def replayProg39 (pub : AspisRR.Public) (p : PubPath39) : Program Bytes State State :=
  .ask (frameAddress pub (.leaf p.tag p.payload p.salt))
    (fun d => PTOP.AspisPrivacyCertificate38P.path38 pub p.pos d p.sibs)

def replayLog39 (H : Hash) (pub : AspisRR.Public) (ps : List PubPath39) : List (Bytes × State) :=
  ps.flatMap (fun p => (eval H (replayProg39 pub p)).1)

/-- Q_replay: the exact number of oracle asks of the replay, fixed by the
publication's shape (1 leaf ask plus one ask per sibling for every opening). -/
def qReplay39 (ps : List PubPath39) : Nat := (ps.map (fun p => 1 + p.sibs.length)).sum

theorem replay_length39 (H : Hash) (pub : AspisRR.Public) (p : PubPath39) :
    (eval H (replayProg39 pub p)).1.length = 1 + p.sibs.length := by
  simp only [replayProg39,eval,List.length_cons,path_length39]; omega

theorem replayLog_length39 (H : Hash) (pub : AspisRR.Public) (ps : List PubPath39) :
    (replayLog39 H pub ps).length = qReplay39 ps := by
  induction ps with
  | nil => simp [replayLog39,qReplay39]
  | cons p ps ih =>
    simp only [replayLog39,qReplay39,List.flatMap_cons,List.length_append,List.map_cons,
      List.sum_cons] at ih ⊢
    rw [replay_length39,ih]

theorem replay_simulatable_one39 (H H' : Hash) (pub : AspisRR.Public) (p : PubPath39)
    (hag : ∀ e ∈ (eval H (replayProg39 pub p)).1, H e.1 = H' e.1) :
    eval H' (replayProg39 pub p) = eval H (replayProg39 pub p) := by
  generalize ha : frameAddress pub (.leaf p.tag p.payload p.salt) = a
  have h0 : H a = H' a := hag (a,H a) (by simp [replayProg39,eval,ha])
  have key := path_simulatable39 H H' pub p.sibs p.pos (H a) (fun e he => hag e (by
    simp only [replayProg39,eval,ha]
    exact List.mem_cons_of_mem _ he))
  simp only [replayProg39,eval,ha]
  rw [← h0,key]

/-- replay_simulatable (i): the replay log is a function of the publication
(the opened paths) and the oracle's answers at the replay addresses only. -/
theorem replay_simulatable39 (H H' : Hash) (pub : AspisRR.Public) (ps : List PubPath39)
    (hag : ∀ e ∈ replayLog39 H pub ps, H e.1 = H' e.1) :
    replayLog39 H' pub ps = replayLog39 H pub ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have e1 : replayLog39 H' pub (p :: ps) =
        (eval H' (replayProg39 pub p)).1 ++ replayLog39 H' pub ps := by simp [replayLog39]
    have e2 : replayLog39 H pub (p :: ps) =
        (eval H (replayProg39 pub p)).1 ++ replayLog39 H pub ps := by simp [replayLog39]
    rw [e1,e2,replay_simulatable_one39 H H' pub p (fun e he => hag e (by
      rw [e2]; exact List.mem_append_left _ he)),
      ih (fun e he => hag e (by rw [e2]; exact List.mem_append_right _ he))]

theorem oraclePairs_honest39 (pub : AspisRR.Public) (H : Hash) (d : PVSim.PModel.Input) :
    ∀ fuel l i, oraclePairs39 H pub i (PVSim.PModel.foldRow pub H d l i)
      (rowSiblings8 (PVSim.PModel.foldRow pub H d) fuel l i) =
        rowPairs39 (PVSim.PModel.foldRow pub H d) fuel l i := by
  intro fuel
  induction fuel with
  | zero => intro l i; simp [rowSiblings8,oraclePairs39,rowPairs39]
  | succ fuel ih =>
    intro l i
    have hs := row_step8 pub H d l i
    have hs' : H (if i % 2 = 0 then frameAddress pub (.node (PVSim.PModel.foldRow pub H d l i)
        (PVSim.PModel.foldRow pub H d l (siblingIndex8 i)))
      else frameAddress pub (.node (PVSim.PModel.foldRow pub H d l (siblingIndex8 i))
        (PVSim.PModel.foldRow pub H d l i))) = PVSim.PModel.foldRow pub H d (l+1) (i/2) := by
      rw [← hs]; split_ifs <;> rfl
    simp only [rowSiblings8,oraclePairs39,rowPairs39,hs',ih]

def honestPub39 (pub : AspisRR.Public) (H : Hash) (d : PVSim.PModel.Input) (i : Nat) :
    PubPath39 :=
  ⟨i,0x71,d.payload i,d.salt i,rowSiblings8 (PVSim.PModel.foldRow pub H d) 18 0 i⟩

/-- (ii) On honest data the verifier replay of the publication IS the honest
path reads (leaf entry and parents), including the interior answers. -/
theorem replay_honest39 (pub : AspisRR.Public) (H : Hash) (d : PVSim.PModel.Input) (i : Nat) :
    (eval H (replayProg39 pub (honestPub39 pub H d i))).1 =
      (honestPath39 pub H d i).reads pub := by
  have h2 : oraclePairs39 H pub i (PVSim.PModel.leafWord pub H d i)
      (rowSiblings8 (PVSim.PModel.foldRow pub H d) 18 0 i) =
        rowPairs39 (PVSim.PModel.foldRow pub H d) 18 0 i :=
    oraclePairs_honest39 pub H d 18 0 i
  have hl : H (frameAddress pub (.leaf 0x71 (d.payload i) (d.salt i))) =
      PVSim.PModel.leafWord pub H d i := rfl
  simp only [replayProg39,honestPub39,eval,path_log39,OpenedPath39.reads,honestPath39,hl,h2]

theorem replayLog_honest39 (pub : AspisRR.Public) (H : Hash) (d : PVSim.PModel.Input)
    (qs : List Nat) :
    replayLog39 H pub (qs.map (honestPub39 pub H d)) =
      openingReads39 pub (qs.map (honestPath39 pub H d)) := by
  simp only [replayLog39,openingReads39,List.flatMap_map,Function.comp_def,replay_honest39]

/-- Canonical det over the replay log is correct on honest runs and Hidden is
exactly the non-shared reads the replay does not mention. -/
theorem canonical_replay_readback39 (pub : AspisRR.Public) (H : Hash)
    (d : PVSim.PModel.Input) (S : Bytes → Prop) (qs : List Nat) (hq : ∀ q ∈ qs, q < 2^18)
    (cache : Bytes → Option State)
    (body_cached : ∀ e ∈ (eval H (treeBodyCode3 pub d 18)).1, ¬S e.1 → cache e.1 = some e.2) :
    ∀ a b, detOfLog39 S (replayLog39 H pub (qs.map (honestPub39 pub H d))) a = some b →
      cache a = some b := by
  rw [replayLog_honest39]
  exact canonical_opening_readback39 pub H d S qs hq cache body_cached

theorem classes_guarded39 {C D T : Type} [Fintype T] (s : CallInputs21 C D)
    (g : T → GuardedClass21 s) :
    (AspisRR.Round150.classes g).card ≤ 156044361 := by
  have h1 : (AspisRR.Round150.classes g).card ≤ Fintype.card (GuardedClass21 s) :=
    Finset.card_le_univ _ |>.trans' (Finset.card_le_card (Finset.subset_univ _))
  have hc : Fintype.card (GuardedClass21 s) ≤ 9^8 + (20+1)*((9^8-1)/8) := by
    unfold GuardedClass21
    split
    · exact Nat.le_of_eq call_class_count21.1
    · norm_num
  have h3 : (9^8 + (20+1)*((9^8-1)/8) : Nat) = 156044361 := by norm_num
  omega

/-- THE ONE NAMED ATTACHMENT HYPOTHESIS (open): every non-shared read of the
fresh run of the translated honestCallGuarded21 that the replay log of the
publication does not mention lies in a window of a coordinate of the actual
(unshown) inventory. r is the run of the cache-mode translation. -/
def WholeCallCover39 {I A O X J : Type} {Alph : J → Type} [DecidableEq I]
    (S : I → Prop) (reads : O → List (I × A))
    (r : X → ((j : J) → Alph j) → List (I × A) × Option O)
    (actual : X → ((j : J) → Alph j) → Finset J)
    (windows : (j : J) → I → List (Alph j)) : Prop :=
  ∀ x (u : (j : J) → Alph j) i, ¬S i →
    AspisRR.Round139.freshCache S (r x u).1 i ≠ none →
    (match (r x u).2 with | none => True | some pi => ∀ e ∈ reads pi, e.1 ≠ i) →
    ∃ j ∈ actual x u, u j ∈ windows j i

/-- (3)+(4) conditional on the single named attachment: class count
P = 156044361 is DISCHARGED (g maps into GuardedClass21 s), the cover is the
named hypothesis; the other certificate items stay premises of the theorem. -/
theorem hit_bound_guarded39 {I A O R : Type} [DecidableEq I] {C0 D0 : Type}
    {X C K J : Type} [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J]
    {Alph : J → Type} [∀ j, Fintype (Alph j)] [∀ j, Nonempty (Alph j)]
    [∀ j, DecidableEq (Alph j)] (s : CallInputs21 C0 D0)
    (g : X → ((j : J) → Alph j) → GuardedClass21 s)
    (actual : X → ((j : J) → Alph j) → Finset J)
    (ext : X → GuardedClass21 s → ((j : J) → Alph j) → Finset J)
    (stable : ∀ x l, AspisRR.Round150.StableSelection.Stable (ext x l))
    (agree : ∀ x u, ext x (g x u) u = actual x u)
    (coins : X → ((j : J) → Alph j) → Set C) (slots : X → ((j : J) → Alph j) → Set Nat)
    (ci : X → ((j : J) → Alph j) → C → K) (ti : X → ((j : J) → Alph j) → Nat → A)
    (split : ∀ x u v, (∀ j, j ∉ actual x u → v j = u j) →
      AspisRR.Round141.SameRest (coins x u) (slots x u) (ci x u) (ci x v) (ti x u) (ti x v))
    (S : I → Prop) (H : X → I → A) (p : (C → K) → AspisRR.Round146.Code I A O)
    (ao : AspisRR.Round151.AddressOnly coins slots ci ti g S H p)
    (reads : O → List (I × A)) (post : X → Option O → Program I A R)
    (windows : (j : J) → I → List (Alph j)) (W : J → Nat)
    (att : WholeCallCover39 S reads
      (fun x u => AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))) actual windows)
    (budget : ∀ x u j, ((eval
      (AspisRR.Round139.programmed (canonicalDetO39 S reads)
        (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))).2 (H x))
      (post x (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))).2)).1.flatMap
        (fun r => windows j r.1)).length ≤ W j)
    (range : ∀ j, W j < Fintype.card (Alph j))
    (d : ℚ) (nonneg : 0 ≤ d)
    (inventory : ∀ x u, (∑ j ∈ actual x u, (W j:ℚ)/(Fintype.card (Alph j)-(W j:ℚ))) ≤ d) :
    AspisV8R19.OracleResampling.mean (fun x => AspisV8R19.OracleResampling.mean (fun u =>
      if ¬AspisRR.Round146.Alias S (H x) (ti x u) (p (ci x u)) ∧
        AspisRR.Round147.Hit S (canonicalDetO39 S reads) (H x)
          (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u)))
          (post x (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))).2)
      then (1:ℚ) else 0)) ≤ ((156044361 : Nat):ℚ)*d :=
  hit_charge39 g 156044361 (fun x => classes_guarded39 s (g x)) actual ext stable agree
    coins slots ci ti split S H p ao reads post windows W att budget range d nonneg inventory

end PTOP.AspisPrivacyCertificate39P

#print axioms PTOP.AspisPrivacyCertificate39P.canonical_pub_only39
#print axioms PTOP.AspisPrivacyCertificate39P.canonical_readback39
#print axioms PTOP.AspisPrivacyCertificate39P.hidden_canonical_iff39
#print axioms PTOP.AspisPrivacyCertificate39P.hidden_canonicalF_iff39
#print axioms PTOP.AspisPrivacyCertificate39P.cover_of_undetermined39
#print axioms PTOP.AspisPrivacyCertificate39P.pathReads_body39
#print axioms PTOP.AspisPrivacyCertificate39P.honestPath_faithful39
#print axioms PTOP.AspisPrivacyCertificate39P.opening_faithful39
#print axioms PTOP.AspisPrivacyCertificate39P.canonical_opening_readback39
#print axioms PTOP.AspisPrivacyCertificate39P.Root39.not_hit
#print axioms PTOP.AspisPrivacyCertificate39P.Root39.hit_mass
#print axioms PTOP.AspisPrivacyCertificate39P.Root39.whole_hidden_cover39
#print axioms PTOP.AspisPrivacyCertificate39P.Salted.cover
#print axioms PTOP.AspisPrivacyCertificate39P.Salted.both_hidden
#print axioms PTOP.AspisPrivacyCertificate39P.hit_charge39
#print axioms PTOP.AspisPrivacyCertificate39P.path_log39
#print axioms PTOP.AspisPrivacyCertificate39P.path_simulatable39
#print axioms PTOP.AspisPrivacyCertificate39P.replay_length39
#print axioms PTOP.AspisPrivacyCertificate39P.replayLog_length39
#print axioms PTOP.AspisPrivacyCertificate39P.replay_simulatable39
#print axioms PTOP.AspisPrivacyCertificate39P.replay_honest39
#print axioms PTOP.AspisPrivacyCertificate39P.canonical_replay_readback39
#print axioms PTOP.AspisPrivacyCertificate39P.classes_guarded39
#print axioms PTOP.AspisPrivacyCertificate39P.hit_bound_guarded39
