import P5.Reader

open scoped Classical V2.Sound.Concrete
noncomputable section
namespace V2.Sound.RO.Exchange
open IOP
variable {X : Type} (D : Geometry M F G)
local notation "S" => Game D Record.excluded
variable (layout : Layout M F G Bytes) (pick : Sampler (Game D Record.excluded) X)
  (decode : Bytes → Tail → G) (aux : Auxiliary D X)
  (l : Log Bytes X) (u : Submission D Bytes X) (b : PathData X)

def rootCell (r : Root Bytes X) (i : Test) : Cell X :=
  ⟨r.pre,.ask i 0 r.payload r.state r.digest,r.answer⟩

def previousDraw (b : PathData X) (i j : Test) :=
  recordedAt j (b i 0).path = some ⟨(b j 0).pre,(b j 0).key j 0,(b j 0).answer⟩

/-- Conditions on the selected records, with no equality of completed
columns or registration messages among the premises. -/
structure Wire : Prop where
  single : ∀ i, i ≠ .masked → i ≠ .finalRounds →
    Present l (b i 0) i 0 ∧ pick i (b i 0).answer.2 = some (u.w i)
  semantic : ∀ j : Fin 10, Present l (b .masked j.val) .masked j.val ∧
    ∃ y : Fin 10 → F, pick .masked (b .masked j.val).answer.2 = some y ∧
      y j = (u.w .masked : Fin 10 → F) j
  last : ∀ j : Fin 6, Present l (b .finalRounds j.val) .finalRounds j.val ∧
    ∃ y : Fin 6 → F, pick .finalRounds (b .finalRounds j.val).answer.2 = some y ∧
      y j = (u.w .finalRounds : Fin 6 → F) j
  trees : ∀ i, i = .ood ∨ i = .affineBatch ∨ i = .fold₀ ∨ i = .queries →
    recordedAt .copy (b i 0).path = some (rootCell u.roots.first .copy) ∧
    recordedAt .theta (b i 0).path = some (rootCell u.roots.second .theta)
  fold : recordedAt .fold₁ (b .queries 0).path = some (rootCell u.roots.folded .fold₁)
  current : (b .fold₁ 0).pre = u.roots.folded.pre ∧ (b .fold₁ 0).root = u.roots.folded.digest
  batch : previousDraw b .fold₀ .affineBatch
  draws : previousDraw b .queries .affineBatch ∧ previousDraw b .queries .fold₀ ∧ previousDraw b .queries .fold₁
  coeffs : decode ((b .queries 0).bytes.drop 38) = u.messages.final

theorem decodeWire (h : Wire D pick decode l u b) :
    Decoded D pick (readPrefix D layout pick decode aux) b l (completed D layout u) u.w := by
  let z := fun i => snap D (readPrefix D layout pick decode aux) b i 0
  let T := completed D layout u
  have trees (i) (hi : i = .ood ∨ i = .affineBatch ∨ i = .fold₀ ∨ i = .queries) :
      (z i).T.base = T.base ∧ (z i).T.mask = T.mask ∧ (z i).T.helpers = T.helpers := by
    obtain ⟨a,c⟩ := h.trees i hi
    simp only [z,T,snap,readPrefix,partialMessages,fromRoot,a,c,rootCell,completed,
      fill,complete,Root.value]
    exact ⟨trivial,trivial,trivial⟩
  have prev (i j : Test) (hj : j ≠ .masked) (hf : j ≠ .finalRounds)
      (e : previousDraw b i j) : (z i).w j = u.w j := by
    unfold previousDraw at e
    simp only [z,snap,readPrefix,coin,e,Option.bind_some,(h.single j hj hf).2,Option.getD_some]
  refine ⟨?_,h.semantic,h.last⟩
  intro i hi hf
  refine ⟨(h.single i hi hf).1,(h.single i hi hf).2,?_⟩
  cases i <;> try exact True.intro
  · exact trees _ (.inl rfl)
  · exact trees _ (.inr (.inl rfl))
  · exact ⟨trees _ (.inr (.inr (.inl rfl))),prev _ _ (by decide) (by decide) h.batch⟩
  · change (z .fold₁).T.V = T.V
    simp only [z,T,snap,readPrefix,partialMessages,folded,Absorption.key,h.current.1,h.current.2,completed,
      fill,complete,Root.value]
  · refine ⟨trees _ (.inr (.inr (.inr rfl))),?_,h.coeffs,
      prev _ _ (by decide) (by decide) h.draws.1,
      prev _ _ (by decide) (by decide) h.draws.2.1,
      prev _ _ (by decide) (by decide) h.draws.2.2⟩
    change (z .queries).T.V = T.V
    simp only [z,T,snap,readPrefix,partialMessages,folded,Absorption.key,fromRoot,h.fold,rootCell,completed,
      fill,complete,Root.value]

def submitted (valid : Log Bytes X → Submission D Bytes X → Prop)
    (log : Log Bytes X) (s : Submission D Bytes X) :=
  valid log s ∧ ∃ calls, Wire D pick decode log s calls

theorem wireRestoration (C : Codes D)
    (valid : Log Bytes X → Submission D Bytes X → Prop)
    (algebra : ∀ log s calls, valid log s →
      Paths D Record.excluded s.w layout s.roots s.leaves log →
      Clean (fun _ _ _ => False) log → Wire D pick decode log s calls →
      RowLayout D s.A s.perm s.air ∧ ∃ bits perm,
        Tables D s.A Record.excluded (completed D layout s) s.w
          (combine D (readPrefix D layout pick decode aux) calls) bits perm) :
    Restoration D layout (submitted D pick decode valid) pick
      (book D C (readPrefix D layout pick decode aux)) C := by
  constructor
  rintro log s ⟨hv,calls,hw⟩ hp ok
  obtain ⟨row,bits,perm,ht⟩ := algebra log s calls hv hp ok hw
  exact ⟨row,constant D (completed D layout s),combine D _ calls,bits,perm,
    (playback D _ _).symm,ht,reconstruct D pick _ calls _ _ _ C ok
      (decodeWire D layout pick decode aux log s calls hw)⟩

#print axioms wireRestoration
#print axioms decodeWire
end V2.Sound.RO.Exchange
