import Priv.P14.Causal

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open PMF Sound Sound.IOP Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest Honest
open Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open Deferred Attempted
open scoped Classical V2.Sound.Concrete
local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local notation "node" => Trial.Domain.node
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
local instance : NeZero (2 * N - 1) := ⟨by decide⟩
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

namespace Joint
open TrialHash Sound.RO.Exchange.Strict.Sequential Concrete Concrete.Fibre

/-! ### Deep-leaf-tolerant replay invariant

In the frontier-only hybrid, pre-payment external queries may hit deep hidden leaves
(leaves that are neither opened nor height-0 frontier siblings of opened leaves).
Any such hit perturbs the digest of that deep leaf and therefore the input key
`branch dL dR` of its height-1 parent, without propagating to height ≥ 2 or to any
disclosed or transcript event. This module extends `P14/Replay.lean` to track the
exact log and store produced by `replaySlots` under `deepClear`. -/

def attemptLive (e : Fin orderF ≃ F) (x : AllWords) (i : Fin 8) : Prop :=
  (coinsAt e x).ok i = true ∧
  ∀ j < i, (coinsAt e x).ok j = true ∧
    (StrictRank.check e node ((byQuery x).1 j).2.2).isLeft = true

def wonAttempt (e : Fin orderF ≃ F) (x : AllWords) (i : Fin 8) : Prop :=
  attemptLive e x i ∧
    StrictRank.check e node ((byQuery x).1 i).2.2 = .inr (some ((byQuery x).1 i).2.2)

def isFrontierLeaf (e : Fin orderF ≃ F) (x : AllWords) (i : Fin 8) (t : Fin 3) (u : Leaf) : Prop :=
  wonAttempt e x i ∧
    ∃ q : Sound.Sample, chooseSet ((byQuery x).1 i).2.2.1.2 = some q ∧
      ∃ l ∈ q.val, location t l / 2 = u.val / 2

def isDeepLeaf (e : Fin orderF ≃ F) (x : AllWords) (ev : Event) : Prop :=
  ∃ (i : Fin 8) (t : Fin 3) (u : Leaf),
    ev = treeAt i t (vertex (.inl u)) ∧ ¬ isFrontierLeaf e x i t u

def marked2 (x : AllWords) (k : Bytes) (i : Fin 8) (m : Fin 245) : Prop :=
  marked x k i m ∧
  ∃ (o : Op) (p : Event),
    (p = treeAt i 0 0 ∨ ∃ j : Fin 245, p = readAt i j) ∧
    extent o k.length ∧
    digest k (offset o) = x (Online.slot p)

def origin2 (x : AllWords) (k : Bytes) : Event → Prop
  | .inl (t,v) => match vertex.symm v with
    | .inl j => (k.length = 194 ∨ k.length = 546) ∧
        digest k (k.length-32) = x (treeSlot (t,.inl j))
    | .inr j => k.length = 66 ∧ k.head? = some 0x52 ∧
        digest k 2 = x (Online.slot (.inl (t,Forest.left j))) ∧
        digest k 34 = x (Online.slot (.inl (t,Forest.right j)))
  | .inr (i,m) => marked2 x k i m

theorem origin2_imp_origin (x : AllWords) (k : Bytes) (ev : Event) :
    origin2 x k ev → origin x k ev := by
  rcases ev with ⟨t,v⟩ | ⟨i,m⟩
  · obtain ⟨a,rfl⟩ := vertex.surjective v
    rcases a with j | j
    · simp only [origin2,origin,Equiv.symm_apply_apply]; exact id
    · simp only [origin2,origin,Equiv.symm_apply_apply]
      rintro ⟨h1,h2,h3,_⟩; exact ⟨h1,h2,h3⟩
  · exact And.left

/-- A store `h0` is deep-clear for tape `x` if:
1. No live non-deep-leaf event of `x` has an `origin2`-matching key already in `h0`.
2. Any pre-hit deep leaf digest in `h0` is distinct from all words of `x`.
3. For every deep height-1 parent `q`, at most one of its two leaf children has an
   `origin2`-matching key in `h0`, and no `branch dL dR` matching `(x L, x R)` or a
   pre-hit child paired with the other child's tape digest is in `h0`. -/
def deepClear (e : Fin orderF ≃ F) (x : AllWords) (h0 : Store) : Prop :=
  (∀ ev k, attemptLive e x (attemptOf ev) → ¬ isDeepLeaf e x ev → origin2 x k ev → h0 k = none) ∧
  (∀ ev k d, isDeepLeaf e x ev → origin2 x k ev → h0 k = some d → ∀ a : Fin internal, d ≠ x a) ∧
  (∀ (i : Fin 8) (t : Fin 3) (q : Parent),
    N / 2 - 1 ≤ q.val →
    isDeepLeaf e x (treeAt i t (Forest.left q)) →
    (¬ ((∃ kL, origin2 x kL (treeAt i t (Forest.left q)) ∧ h0 kL ≠ none) ∧
        (∃ kR, origin2 x kR (treeAt i t (Forest.right q)) ∧ h0 kR ≠ none))) ∧
    (∀ dL dR : Digest,
      ((dL = x (Online.slot (treeAt i t (Forest.left q))) ∧
          dR = x (Online.slot (treeAt i t (Forest.right q)))) ∨
       (dL = x (Online.slot (treeAt i t (Forest.left q))) ∧
          ∃ kR, origin2 x kR (treeAt i t (Forest.right q)) ∧ h0 kR = some dR) ∨
       ((∃ kL, origin2 x kL (treeAt i t (Forest.left q)) ∧ h0 kL = some dL) ∧
          dR = x (Online.slot (treeAt i t (Forest.right q))))) →
      h0 (branch dL dR) = none))

theorem vertex_inl_val (u : Leaf) : (vertex (.inl u)).val = N - 1 + u.val := by
  simp only [vertex,Equiv.trans_apply,Equiv.sumComm_apply,Sum.swap_inl]
  rfl

theorem left_is_leaf_iff (q : Parent) :
    (∃ u : Leaf, Forest.left q = vertex (.inl u)) ↔ N / 2 - 1 ≤ q.val := by
  constructor
  · rintro ⟨u,hu⟩
    have hv := congrArg Fin.val hu
    rw [vertex_inl_val] at hv
    simp only [Forest.left,N] at hv ⊢
    omega
  · intro hq
    refine ⟨⟨2 * q.val + 2 - N,by have := q.isLt; unfold N at *; omega⟩,?_⟩
    apply Fin.ext
    rw [vertex_inl_val]
    simp only [Forest.left,N] at hq ⊢
    omega

theorem right_is_leaf_iff (q : Parent) :
    (∃ u : Leaf, Forest.right q = vertex (.inl u)) ↔ N / 2 - 1 ≤ q.val := by
  constructor
  · rintro ⟨u,hu⟩
    have hv := congrArg Fin.val hu
    rw [vertex_inl_val] at hv
    simp only [Forest.right,N] at hv ⊢
    omega
  · intro hq
    refine ⟨⟨2 * q.val + 3 - N,by have := q.isLt; unfold N at *; omega⟩,?_⟩
    apply Fin.ext
    rw [vertex_inl_val]
    simp only [Forest.right,N] at hq ⊢
    omega

theorem left_right_deep_iff (e : Fin orderF ≃ F) (x : AllWords) (i : Fin 8) (t : Fin 3)
    (q : Parent) :
    isDeepLeaf e x (treeAt i t (Forest.left q)) ↔ isDeepLeaf e x (treeAt i t (Forest.right q)) := by
  have aux : ∀ (uL uR : Leaf),
      Forest.left q = vertex (.inl uL) → Forest.right q = vertex (.inl uR) →
      uL.val / 2 = uR.val / 2 := by
    intro uL uR hL hR
    have hvL := congrArg Fin.val hL
    have hvR := congrArg Fin.val hR
    rw [vertex_inl_val] at hvL hvR
    simp only [Forest.left,Forest.right,N] at hvL hvR
    omega
  constructor
  · rintro ⟨i',t',uL,heq,hnf⟩
    have h1 := Sum.inl.inj heq
    have h2 := Prod.mk.inj (Prod.mk.inj h1).1
    rcases h2 with ⟨rfl,rfl⟩
    have hL : Forest.left q = vertex (.inl uL) := (Prod.mk.inj h1).2
    have hq := (left_is_leaf_iff q).mp ⟨uL,hL⟩
    obtain ⟨uR,hR⟩ := (right_is_leaf_iff q).mpr hq
    refine ⟨i,t,uR,by rw [treeAt,treeAt,hR],?_⟩
    intro hf
    apply hnf
    obtain ⟨hw,s,hs,l,hl,hdiv⟩ := hf
    exact ⟨hw,s,hs,l,hl,hdiv.trans (aux uL uR hL hR).symm⟩
  · rintro ⟨i',t',uR,heq,hnf⟩
    have h1 := Sum.inl.inj heq
    have h2 := Prod.mk.inj (Prod.mk.inj h1).1
    rcases h2 with ⟨rfl,rfl⟩
    have hR : Forest.right q = vertex (.inl uR) := (Prod.mk.inj h1).2
    have hq := (right_is_leaf_iff q).mp ⟨uR,hR⟩
    obtain ⟨uL,hL⟩ := (left_is_leaf_iff q).mpr hq
    refine ⟨i,t,uL,by rw [treeAt,treeAt,hL],?_⟩
    intro hf
    apply hnf
    obtain ⟨hw,s,hs,l,hl,hdiv⟩ := hf
    exact ⟨hw,s,hs,l,hl,hdiv.trans (aux uL uR hL hR)⟩

theorem readAt_not_deepLeaf (e : Fin orderF ≃ F) (x : AllWords) (i : Fin 8) (m : Fin 245) :
    ¬ isDeepLeaf e x (readAt i m) := by
  rintro ⟨_,_,_,heq,_⟩; cases heq

theorem parent_not_deepLeaf (e : Fin orderF ≃ F) (x : AllWords) (i : Fin 8) (t : Fin 3)
    (q : Parent) : ¬ isDeepLeaf e x (treeAt i t (vertex (.inr q))) := by
  rintro ⟨_,_,u,heq,_⟩
  have h1 := (Prod.mk.inj (Sum.inl.inj heq)).2
  have h2 := vertex.injective h1
  cases h2

theorem root_not_deepLeaf (e : Fin orderF ≃ F) (x : AllWords) (i : Fin 8) (t : Fin 3) :
    ¬ isDeepLeaf e x (treeAt i t 0) := by
  have h0 : (0 : Vertex) = vertex (.inr ⟨0,by unfold N; omega⟩) := rfl
  rw [h0]; exact parent_not_deepLeaf e x i t _

def deepBranchShape (e : Fin orderF ≃ F) (x : AllWords) (h0 : Store) (j : Event) (k : Bytes) : Prop :=
  ∃ (i : Fin 8) (t : Fin 3) (q : Parent),
    j = treeAt i t (vertex (.inr q)) ∧ N / 2 - 1 ≤ q.val ∧
    isDeepLeaf e x (treeAt i t (Forest.left q)) ∧
    ∃ dL dR : Digest, k = branch dL dR ∧
      ((dL = x (Online.slot (treeAt i t (Forest.left q))) ∧
        (dR = x (Online.slot (treeAt i t (Forest.right q))) ∨
         (∃ kR, origin2 x kR (treeAt i t (Forest.right q)) ∧ h0 kR = some dR ∧ ∀ a, dR ≠ x a))) ∨
       (dR = x (Online.slot (treeAt i t (Forest.right q))) ∧
        (dL = x (Online.slot (treeAt i t (Forest.left q))) ∨
         (∃ kL, origin2 x kL (treeAt i t (Forest.left q)) ∧ h0 kL = some dL ∧ ∀ a, dL ≠ x a))))

def nonDeepLabels (e : Fin orderF ≃ F) (w : Coins) (x : AllWords) (l : Log) (r : ℕ) : Prop :=
  ∀ j, time j < r → active e w l j → ¬ isDeepLeaf e x j → answer l j = x (Online.slot j)

def activeLogged (e : Fin orderF ≃ F) (w : Coins) (l : Log) (r : ℕ) : Prop :=
  ∀ j, time j < r → active e w l j → (l j).isSome = true

def deepKeyOK (e : Fin orderF ≃ F) (x : AllWords) (h0 : Store) (l : Log) (r : ℕ) : Prop :=
  ∀ j k v, time j < r → l j = some (k,v) →
    (origin2 x k j ∧
      (¬ isDeepLeaf e x j → v = x (Online.slot j)) ∧
      (isDeepLeaf e x j → v = (h0 k).getD (x (Online.slot j)))) ∨
    (deepBranchShape e x h0 j k ∧ v = x (Online.slot j))

def storeMatch (h0 h : Store) (l : Log) (r : ℕ) : Prop :=
  (∀ k d, h0 k = some d → h k = some d) ∧
  (∀ k, h0 k = none →
    ∀ d, h k = some d ↔ ∃ j, time j < r ∧ l j = some (k,d))

def replayRecord (e : Fin orderF ≃ F) (c : Request) (w : Coins) (x : AllWords) (h0 : Store)
    (l : Log) (r : ℕ) : Prop :=
  (∀ j, r ≤ time j → l j = none) ∧
  (∀ j, time j < r →
    let lpre : Log := fun j' => if time j' < time j then l j' else none
    l j = (next e c w lpre j).map fun k =>
      (k,if isDeepLeaf e x j then (h0 k).getD (x (Online.slot j)) else x (Online.slot j)))

theorem branch_eq_iff (a b c d : Digest) : branch a b = branch c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h1 := (Exchange.pieces a b).1.symm.trans ((congrArg (fun u => digest u 2) h).trans (Exchange.pieces c d).1)
    have h2 := (Exchange.pieces a b).2.symm.trans ((congrArg (fun u => digest u 34) h).trans (Exchange.pieces c d).2)
    exact ⟨h1,h2⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem deep_branch_ne_origin (e : Fin orderF ≃ F) (x : AllWords) (inj : Function.Injective x)
    (h0 : Store) {j₁ j₂ : Event} {k : Bytes} (hb : deepBranchShape e x h0 j₁ k) (ho : origin2 x k j₂) :
    j₁ = j₂ := by
  obtain ⟨i,t,q,rfl,_,_,dL,dR,rfl,hd⟩ := hb
  have hlen : (branch dL dR).length = 66 := by simp [branch,octets]
  have hhd : (branch dL dR).head? = some 0x52 := rfl
  have ho' := origin2_imp_origin x (branch dL dR) j₂ ho
  rcases j₂ with ⟨t',v'⟩|⟨i',m'⟩
  · obtain ⟨a,rfl⟩ := vertex.surjective v'
    cases a with
    | inl u =>
      simp only [origin,Equiv.symm_apply_apply] at ho'
      have := ho'.1; omega
    | inr q' =>
      simp only [origin,Equiv.symm_apply_apply] at ho'
      have hleft : digest (branch dL dR) 2 = dL := (Exchange.pieces dL dR).1
      rw [hleft] at ho'
      rcases hd with ⟨rfl,_⟩ | ⟨_,rfl | ⟨_,_,_,hneL⟩⟩
      · have eq := Sum.inl.inj (Online.distinct (inj ho'.2.2))
        have h1 := (Prod.mk.inj eq).1
        have h2 := congrArg Fin.val (Prod.mk.inj eq).2
        simp only [Forest.left] at h2
        have hqq : q' = q := Fin.ext (by omega)
        rw [treeAt,h1,hqq]
      · have eq := Sum.inl.inj (Online.distinct (inj ho'.2.2))
        have h1 := (Prod.mk.inj eq).1
        have h2 := congrArg Fin.val (Prod.mk.inj eq).2
        simp only [Forest.left] at h2
        have hqq : q' = q := Fin.ext (by omega)
        rw [treeAt,h1,hqq]
      · exact False.elim (hneL _ ho'.2.2)
  · obtain ⟨op,p,_,hext,hne52,_⟩ := ho'
    exact False.elim (hne52 hlen hhd)

theorem deep_branch_ne_branch (e : Fin orderF ≃ F) (x : AllWords) (inj : Function.Injective x)
    (h0 : Store) {j₁ j₂ : Event} {k : Bytes}
    (hb₁ : deepBranchShape e x h0 j₁ k) (hb₂ : deepBranchShape e x h0 j₂ k) :
    j₁ = j₂ := by
  obtain ⟨i₁,t₁,q₁,rfl,_,_,dL₁,dR₁,rfl,hd₁⟩ := hb₁
  obtain ⟨i₂,t₂,q₂,rfl,_,_,dL₂,dR₂,heq,hd₂⟩ := hb₂
  obtain ⟨rfl,rfl⟩ := (branch_eq_iff dL₁ dR₁ dL₂ dR₂).mp heq
  rcases hd₁ with ⟨hL1,_⟩ | ⟨hR1,hL1 | ⟨_,_,_,hneL1⟩⟩
  · rcases hd₂ with ⟨hL2,_⟩ | ⟨_,hL2 | ⟨_,_,_,hneL2⟩⟩
    · have eq := Sum.inl.inj (Online.distinct (inj (hL1.symm.trans hL2)))
      have h1 := (Prod.mk.inj eq).1
      have h2 := congrArg Fin.val (Prod.mk.inj eq).2
      simp only [Forest.left] at h2
      have hqq : q₁ = q₂ := Fin.ext (by omega)
      rw [treeAt,treeAt,h1,hqq]
    · have eq := Sum.inl.inj (Online.distinct (inj (hL1.symm.trans hL2)))
      have h1 := (Prod.mk.inj eq).1
      have h2 := congrArg Fin.val (Prod.mk.inj eq).2
      simp only [Forest.left] at h2
      have hqq : q₁ = q₂ := Fin.ext (by omega)
      rw [treeAt,treeAt,h1,hqq]
    · exact False.elim (hneL2 _ hL1)
  · rcases hd₂ with ⟨hL2,_⟩ | ⟨_,hL2 | ⟨_,_,_,hneL2⟩⟩
    · have eq := Sum.inl.inj (Online.distinct (inj (hL1.symm.trans hL2)))
      have h1 := (Prod.mk.inj eq).1
      have h2 := congrArg Fin.val (Prod.mk.inj eq).2
      simp only [Forest.left] at h2
      have hqq : q₁ = q₂ := Fin.ext (by omega)
      rw [treeAt,treeAt,h1,hqq]
    · have eq := Sum.inl.inj (Online.distinct (inj (hL1.symm.trans hL2)))
      have h1 := (Prod.mk.inj eq).1
      have h2 := congrArg Fin.val (Prod.mk.inj eq).2
      simp only [Forest.left] at h2
      have hqq : q₁ = q₂ := Fin.ext (by omega)
      rw [treeAt,treeAt,h1,hqq]
    · exact False.elim (hneL2 _ hL1)
  · rcases hd₂ with ⟨hL2,_⟩ | ⟨hR2,_⟩
    · exact False.elim (hneL1 _ hL2)
    · have eq := Sum.inl.inj (Online.distinct (inj (hR1.symm.trans hR2)))
      have h1 := (Prod.mk.inj eq).1
      have h2 := congrArg Fin.val (Prod.mk.inj eq).2
      simp only [Forest.right] at h2
      have hqq : q₁ = q₂ := Fin.ext (by omega)
      rw [treeAt,treeAt,h1,hqq]

theorem deepKey_fresh_in_log (e : Fin orderF ≃ F) (x : AllWords) (inj : Function.Injective x)
    (h0 : Store) (l : Log) (j : Event) (k : Bytes)
    (kOK : deepKeyOK e x h0 l (time j))
    (hk : origin2 x k j ∨ deepBranchShape e x h0 j k) :
    ∀ j' v, time j' < time j → l j' ≠ some (k,v) := by
  intro j' v hlt hl
  have hne : j' ≠ j := fun eq => by subst eq; exact Nat.lt_irrefl _ hlt
  rcases kOK j' k v hlt hl with ⟨ho',_,_⟩ | ⟨hb',_⟩
  · rcases hk with ho | hb
    · exact hne (originInj x inj k j' j (origin2_imp_origin _ _ _ ho') (origin2_imp_origin _ _ _ ho))
    · exact hne (deep_branch_ne_origin e x inj h0 hb ho').symm
  · rcases hk with ho | hb
    · exact hne (deep_branch_ne_origin e x inj h0 hb' ho)
    · exact hne (deep_branch_ne_branch e x inj h0 hb' hb)

theorem live_imp_attemptLive (e : Fin orderF ≃ F) (x : AllWords) (l : Log) (ev : Event)
    (old : nonDeepLabels e (coinsAt e x) x l (time ev)) :
    ∀ j : Fin 8, j ≤ attemptOf ev → live e (coinsAt e x) l j → attemptLive e x j := by
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro hj hlj
    refine ⟨hlj.1,fun i hi => ?_⟩
    have hli : live e (coinsAt e x) l i := ⟨(hlj.2 i hi).1,fun k hk => hlj.2 k (hk.trans hi)⟩
    have hal : aligned e (replies l i) (fun k => x (hashAt (i,k))) := by
      intro k lt g on
      have hlt : time (readAt i k) < time ev := priorRead i k ev (Or.inl (lt_of_lt_of_le hi hj))
      refine old (readAt i k) hlt ⟨?_,fun _ => on⟩ (readAt_not_deepLeaf e x i k)
      exact ⟨hli,g.1,g.2,fun z => False.elim (by change 221 ≤ k.val at z; omega),
        fun z => False.elim (by change 224 ≤ k.val at z; omega)⟩
    have hdec := stoppedDecision e (replies l i) (fun k => x (hashAt (i,k))) hal
    have hch : challenges (fun k => x (hashAt (i,k))) = ((byQuery x).1 i).2.2 := rfl
    rw [hch] at hdec
    have hleft1 : (decidePool e (challenges (replies l i))).isLeft = (verdict e l i).isLeft := by
      unfold decidePool verdict; cases StrictRank.check e node (challenges (replies l i)) <;> rfl
    have hleft2 : (decidePool e ((byQuery x).1 i).2.2).isLeft =
        (StrictRank.check e node ((byQuery x).1 i).2.2).isLeft := by
      unfold decidePool; cases StrictRank.check e node ((byQuery x).1 i).2.2 <;> rfl
    refine ⟨(hlj.2 i hi).1,?_⟩
    rw [← hleft2,← hdec,hleft1]
    exact (hlj.2 i hi).2

theorem next_some_live (e : Fin orderF ≃ F) (c : Request) (w : Coins) (l : Log) (ev : Event)
    {b : Bytes} (hu : next e c w l ev = some b) : live e w l (attemptOf ev) := by
  rcases ev with ⟨⟨i,t⟩,v⟩ | ⟨i,m⟩
  · unfold next at hu; dsimp only at hu
    by_cases h : needed e w l i (if t = 2 then 200 else 0)
    · exact h.1
    · rw [if_neg h] at hu; cases hu
  · unfold next at hu; dsimp only at hu
    by_cases h : needed e w l i m.val
    · exact h.1
    · rw [if_neg h] at hu; cases hu

attribute [local irreducible] digest octet

theorem deepStep (e : Fin orderF ≃ F) (w : Coins) (x : AllWords) (c : Request)
    (h0 : Store) (l : Log) (j : Event)
    (salt : salts w x) (dc : deepClear e x h0)
    (old : nonDeepLabels e w x l (time j))
    (lAct : activeLogged e w l (time j))
    (kOK : deepKeyOK e x h0 l (time j)) :
    (next e c w l j = none ∧ ¬active e w l j) ∨
    (∃ k, next e c w l j = some k ∧ capKey k ∧ (origin2 x k j ∨ deepBranchShape e x h0 j k)) := by
  rcases j with ⟨⟨i,t⟩,v⟩ | ⟨i,m⟩
  · by_cases gate : needed e w l i (whenTree t)
    · right
      obtain ⟨a,rfl⟩ := vertex.surjective v
      rcases a with u | q
      · refine ⟨treeKey c w l (i,t) (vertex (.inl u)),if_pos gate,?_,Or.inl ?_⟩
        · unfold capKey treeKey
          rw [Equiv.symm_apply_apply]
          simp only [List.length_append,List.length_cons,List.length_nil,List.length_ofFn,
            octets]
          unfold Forest.width; split <;> decide
        · unfold salts at salt
          simp only [origin2,treeKey,Equiv.symm_apply_apply,salt]
          let b : Bytes := [0x10,tag (i,t)] ++
            List.ofFn (leafBytes c.arithmetic (w.expansion i) (replies l i) (i,t) u)
          let d := x (treeSlot ((i,t),.inl u))
          have len : (b ++ octets d).length = b.length + 32 := by
            simp only [List.length_append,octets,List.length_ofFn]
          refine ⟨?_,?_⟩
          · simp only [List.length_append,List.length_cons,List.length_nil,List.length_ofFn,
              octets]; unfold Forest.width; split <;> decide
          · change digest (b ++ octets d) ((b ++ octets d).length - 32) = d
            rw [len,Nat.add_sub_cancel]
            simpa only [List.append_nil] using Forest.recover b [] d
      · have ltL : time (treeAt i t (Forest.left q)) < time (treeAt i t (vertex (.inr q))) := by
          rw [treeTime,treeTime]
          have eq : (vertex (.inr q)).val = q.val := rfl
          have h : q.val < 2097151 := q.isLt
          simp only [eq,Forest.left]; omega
        have ltR : time (treeAt i t (Forest.right q)) < time (treeAt i t (vertex (.inr q))) := by
          rw [treeTime,treeTime]
          have eq : (vertex (.inr q)).val = q.val := rfl
          have h : q.val < 2097151 := q.isLt
          simp only [eq,Forest.right]; omega
        have onL : active e w l (treeAt i t (Forest.left q)) :=
          ⟨gate,fun bad => False.elim (Bool.false_ne_true bad)⟩
        have onR : active e w l (treeAt i t (Forest.right q)) :=
          ⟨gate,fun bad => False.elim (Bool.false_ne_true bad)⟩
        have hkey : treeKey c w l (i,t) (vertex (.inr q)) =
            branch (answer l (treeAt i t (Forest.left q))) (answer l (treeAt i t (Forest.right q))) := by
          rw [Online.parent]; rfl
        have hcap : capKey (treeKey c w l (i,t) (vertex (.inr q))) := by
          rw [hkey]; unfold capKey; simp [branch,octets]
        refine ⟨treeKey c w l (i,t) (vertex (.inr q)),if_pos gate,hcap,?_⟩
        by_cases hdeep : isDeepLeaf e x (treeAt i t (Forest.left q))
        · right
          have hdeepR : isDeepLeaf e x (treeAt i t (Forest.right q)) :=
            (left_right_deep_iff e x i t q).mp hdeep
          have hq : N / 2 - 1 ≤ q.val := by
            obtain ⟨_,_,u,heq,_⟩ := hdeep
            exact (left_is_leaf_iff q).mp ⟨u,(Prod.mk.inj (Sum.inl.inj heq)).2⟩
          have hchild : ∀ (ev : Event), time ev < time (treeAt i t (vertex (.inr q))) →
              active e w l ev → isDeepLeaf e x ev →
              answer l ev = x (Online.slot ev) ∨
              (∃ k, origin2 x k ev ∧ h0 k = some (answer l ev) ∧ ∀ a, answer l ev ≠ x a) := by
            intro ev hlt hact hdev
            have his : (l ev).isSome = true := lAct ev hlt hact
            obtain ⟨kv,hl⟩ := Option.isSome_iff_exists.mp his
            rcases kOK ev kv.1 kv.2 hlt hl with ⟨ho,_,hval⟩ | ⟨⟨i',t',q',heq',_⟩,_⟩
            · have hv := hval hdev
              have hans : answer l ev = kv.2 := by simp [answer,hl]
              rw [hans,hv]
              cases hh : h0 kv.1 with
              | none => left; rfl
              | some d =>
                right
                exact ⟨kv.1,ho,hh,dc.2.1 ev kv.1 d hdev ho hh⟩
            · exact False.elim (parent_not_deepLeaf e x i' t' q' (heq' ▸ hdev))
          refine ⟨i,t,q,rfl,hq,hdeep,
            answer l (treeAt i t (Forest.left q)),answer l (treeAt i t (Forest.right q)),hkey,?_⟩
          rcases hchild _ ltL onL hdeep with hL | ⟨kL,hoL,hhL,hneL⟩
          · rcases hchild _ ltR onR hdeepR with hR | ⟨kR,hoR,hhR,hneR⟩
            · exact Or.inl ⟨hL,Or.inl hR⟩
            · exact Or.inl ⟨hL,Or.inr ⟨kR,hoR,hhR,hneR⟩⟩
          · rcases hchild _ ltR onR hdeepR with hR | ⟨kR,hoR,hhR,_⟩
            · exact Or.inr ⟨hR,Or.inr ⟨kL,hoL,hhL,hneL⟩⟩
            · exact False.elim ((dc.2.2 i t q hq hdeep).1
                ⟨⟨kL,hoL,by rw [hhL]; exact nofun⟩,⟨kR,hoR,by rw [hhR]; exact nofun⟩⟩)
        · left
          have hdeepR : ¬ isDeepLeaf e x (treeAt i t (Forest.right q)) :=
            fun hR => hdeep ((left_right_deep_iff e x i t q).mpr hR)
          have hL := old _ ltL onL hdeep
          have hR := old _ ltR onR hdeepR
          simp only [origin2,treeAt,Equiv.symm_apply_apply,hkey]
          refine ⟨by simp [branch,octets],rfl,(Exchange.pieces _ _).1.trans hL,
            (Exchange.pieces _ _).2.trans hR⟩
    · left; exact ⟨if_neg gate,fun a => gate a.1⟩
  · let y := replies l i
    let s := stops e y
    by_cases g : needed e w l i m.val
    · have eq : next e c w l (readAt i m) = pack c w l i (answer l (source i s m)) (operation s m.val) := by
        rw [readAt,next,if_pos g,Online.transcript]
        dsimp only
        change _ = pack c w l i (answer l (source i (stops e (replies l i)) m))
          (operation (stops e (replies l i)) m.val)
        unfold source
        by_cases h : m.val = 0
        · rw [dif_pos h,dif_pos h]; cases operation (stops e (replies l i)) m.val <;> rfl
        · rw [dif_neg h,dif_neg h]; cases operation (stops e (replies l i)) m.val <;> rfl
      by_cases on : openSlot e y m.val
      · have which : attemptOf (source i s m) = i := by unfold source; split <;> rfl
        have prev : time (source i s m) < time (readAt i m) ∧ active e w l (source i s m) := by
          unfold source
          split
          next zero =>
            have mz : m = 0 := Fin.ext zero
            refine ⟨by rw [mz,treeTime,readTime]; simp,earlier e w l i 0 _ (Nat.zero_le _) g,
              fun h => False.elim (Bool.false_ne_true h)⟩
          next nz =>
            have h := backwards s _ nz
            exact ⟨priorRead i _ (readAt i m) (.inr ⟨rfl,h⟩),earlier e w l i _ _ h.le g,
              fun _ => parentUsed s m.val on⟩
        have hnd : ¬ isDeepLeaf e x (source i s m) := by
          unfold source
          split
          · exact root_not_deepLeaf e x i 0
          · exact readAt_not_deepLeaf e x i _
        have label := old _ prev.1 prev.2 hnd
        have pr (nz : m.val ≠ 0) : ∃ j, source i s m = readAt i j ∧ j.val = parentAt s m.val := by
          rw [source,dif_neg nz]; exact ⟨_,rfl,rfl⟩
        obtain ⟨k,hk,mark⟩ := frameOK c w l i x m s _ pr which on
        have hsrc_shape : source i s m = treeAt i 0 0 ∨ ∃ j : Fin 245, source i s m = readAt i j := by
          unfold source
          split
          · left; rfl
          · right; exact ⟨_,rfl⟩
        have mark2 : marked2 x k i m := by
          refine ⟨mark,?_⟩
          obtain ⟨o,p,_,hext,_,hdig,_⟩ := mark
          -- Use `frameOK`'s witness directly: `p` has `x (Online.slot p) = digest k (offset o)`
          -- Wait: since `inj` gives uniqueness of `p` if we compare with `source i s m`!
          have hdig_src : ∃ o', extent o' k.length ∧ digest k (offset o') = x (Online.slot (source i s m)) := by
            have loc := valid s m
            cases hop : operation s m.val
            · rw [hop] at hk
              obtain rfl := Option.some.inj hk.symm
              refine ⟨.start,by simp only [extent,List.length_append,initLength,octets,List.length_ofFn],
                recoverOp c.publicInput ⟨[],[],s⟩ _ .start _ rfl⟩
            · rw [hop] at hk
              obtain rfl := Option.some.inj hk.symm
              refine ⟨.reseedAt,by simp only [extent,List.length_append,octets,List.length_ofFn]; rfl,
                recoverOp c.publicInput ⟨[],[],s⟩ _ .reseedAt _ rfl⟩
            · rename_i r
              rw [hop] at hk loc
              obtain ⟨tag,n,sh,sz⟩ := shapeOK s _ _ m.isLt hop
              simp only [pack,sh,Option.map_some] at hk
              obtain rfl := Option.some.inj hk.symm
              refine ⟨.absorb r,?_,by
                have h := Forest.recover [] ([0,(160+r).toUInt8] ++ (tag ++ (le32 n ++ body c w l i r n))) (x (Online.slot (source i s m)))
                change digest _ 0 = _
                rw [List.append_assoc,List.append_assoc,List.append_assoc]
                simpa only [List.nil_append,List.length_nil] using h⟩
              simp only [extent,List.length_append,octets,List.length_ofFn,List.length_cons,
                List.length_nil,le32,lengths,sz]
              convert shapeLen r tag n loc.2 sh using 1
              omega
            · rename_i z
              rw [hop] at hk loc
              obtain rfl := Option.some.inj hk.symm
              refine ⟨.readAt z,rangeOf c.publicInput ⟨[],[],s⟩ _ _ _ _ loc _ rfl,
                Forest.recover [] z _⟩
            · exact False.elim (on hop)
          obtain ⟨o',hext',hdig'⟩ := hdig_src
          exact ⟨o',source i s m,hsrc_shape,hext',hdig'⟩
        right
        exact ⟨k,eq.trans (by rw [label,hk]),(pinned x k (readAt i m) mark).1,Or.inl mark2⟩
      · have skip : operation s m.val = .skip := not_not.mp on
        left; exact ⟨eq.trans (by rw [skip]; rfl),fun a => on (a.2 rfl)⟩
    · left; exact ⟨if_neg g,fun a => g a.1⟩

/-- One step of `replaySlots` preserves all five deep-replay invariants. -/
theorem advanceDeep (R : Finset Bytes) (e : Fin orderF ≃ F) (x : AllWords) (c : Request)
    (h0 : Store) (l : Log) (h : Store) (i : Event)
    (inj : Function.Injective x) (all : complete R) (dc : deepClear e x h0)
    (old : nonDeepLabels e (coinsAt e x) x l (time i))
    (lAct : activeLogged e (coinsAt e x) l (time i))
    (kOK : deepKeyOK e x h0 l (time i))
    (sM : storeMatch h0 h l (time i))
    (rec : replayRecord e c (coinsAt e x) x h0 l (time i)) :
    let w := coinsAt e x
    let u := next e c w l i
    let d := x (Online.slot i)
    let k := askKey c u
    let v := Deferred.response R h k d
    let l' := record l i u v
    let h' := if u.isSome then save R h k d else h
    nonDeepLabels e w x l' (time i + 1) ∧
    activeLogged e w l' (time i + 1) ∧
    deepKeyOK e x h0 l' (time i + 1) ∧
    storeMatch h0 h' l' (time i + 1) ∧
    replayRecord e c w x h0 l' (time i + 1) := by
  intro w u d k v l' h'
  have salt : salts w x := fun _ _ => rfl
  have hstep := deepStep e w x c h0 l i salt dc old lAct kOK
  have hresp : ∀ b, next e c w l i = some b → capKey b → (origin2 x b i ∨ deepBranchShape e x h0 i b) →
      v = (if isDeepLeaf e x i then (h0 b).getD d else d) ∧
      (h b = h0 b) ∧ (¬ isDeepLeaf e x i → h0 b = none) := by
    intro b hu hcap hshape
    have hmem : b ∈ R := all b hcap
    have hnot_in_l : ∀ j' w', time j' < time i → l j' ≠ some (b,w') :=
      deepKey_fresh_in_log e x inj h0 l i b kOK hshape
    have hh_eq : h b = h0 b := by
      cases hh0 : h0 b with
      | some val => exact sM.1 b val hh0
      | none =>
        cases hhb : h b with
        | none => rfl
        | some val =>
          obtain ⟨j',hlt,hl⟩ := (sM.2 b hh0 val).mp hhb
          exact False.elim (hnot_in_l j' val hlt hl)
    have hnd_none : ¬ isDeepLeaf e x i → h0 b = none := by
      intro hnd
      rcases hshape with ho | hb
      · have hlive : live e w l (attemptOf i) := next_some_live e c w l i hu
        have hal : attemptLive e x (attemptOf i) :=
          live_imp_attemptLive e x l i old (attemptOf i) le_rfl hlive
        exact dc.1 i b hal hnd ho
      · obtain ⟨i₀,t₀,q₀,_,hq₀,hdeep₀,dL,dR,rfl,hd⟩ := hb
        have hdisj :
            (dL = x (Online.slot (treeAt i₀ t₀ (Forest.left q₀))) ∧
              dR = x (Online.slot (treeAt i₀ t₀ (Forest.right q₀)))) ∨
            (dL = x (Online.slot (treeAt i₀ t₀ (Forest.left q₀))) ∧
              ∃ kR, origin2 x kR (treeAt i₀ t₀ (Forest.right q₀)) ∧ h0 kR = some dR) ∨
            ((∃ kL, origin2 x kL (treeAt i₀ t₀ (Forest.left q₀)) ∧ h0 kL = some dL) ∧
              dR = x (Online.slot (treeAt i₀ t₀ (Forest.right q₀)))) := by
          rcases hd with ⟨hL,hR | ⟨kR,hoR,hhR,_⟩⟩ | ⟨hR,hL | ⟨kL,hoL,hhL,_⟩⟩
          · exact Or.inl ⟨hL,hR⟩
          · exact Or.inr (Or.inl ⟨hL,kR,hoR,hhR⟩)
          · exact Or.inl ⟨hL,hR⟩
          · exact Or.inr (Or.inr ⟨⟨kL,hoL,hhL⟩,hR⟩)
        exact (dc.2.2 i₀ t₀ q₀ hq₀ hdeep₀).2 dL dR hdisj
    have hv : v = (if isDeepLeaf e x i then (h0 b).getD d else d) := by
      simp only [v,k,askKey,u,hu,Option.getD_some,Deferred.response,hh_eq,if_pos hmem]
      by_cases hdl : isDeepLeaf e x i
      · rw [if_pos hdl]
      · rw [if_neg hdl,hnd_none hdl,Option.getD_none]
    exact ⟨hv,hh_eq,hnd_none⟩
  have hpre_eq : ∀ j, time j < time i → l' j = l j := by
    intro j hlt
    exact Function.update_of_ne (show j ≠ i by rintro rfl; exact Nat.lt_irrefl _ hlt) _ _
  have hl'_self : l' i = (next e c w l i).map fun key => (key,v) := Function.update_self i _ l
  have hact_back : ∀ j, time j < time i + 1 → active e w l' j → active e w l j := by
    intro j hlt ha
    refine stable e w l l' j ?_ ha
    intro z hz
    exact (hpre_eq z (by omega)).symm
  refine ⟨?_,?_,?_,?_,?_⟩
  · -- nonDeepLabels
    intro j hlt ha hnd
    have ha0 := hact_back j hlt ha
    by_cases eq : j = i
    · subst j
      rcases hstep with ⟨_,hbad⟩ | ⟨b,hu,hcap,hshape⟩
      · exact False.elim (hbad ha0)
      · obtain ⟨hv,_,_⟩ := hresp b hu hcap hshape
        simp only [answer,hl'_self,hu,Option.map_some,Option.getD_some,hv,if_neg hnd,d]
    · have hlt' : time j < time i := by
        have hne : time j ≠ time i := fun z => eq (order.injective (Fin.ext z))
        omega
      rw [answer,hpre_eq j hlt']
      exact old j hlt' ha0 hnd
  · -- activeLogged
    intro j hlt ha
    have ha0 := hact_back j hlt ha
    by_cases eq : j = i
    · subst j
      rcases hstep with ⟨_,hbad⟩ | ⟨b,hu,_,_⟩
      · exact False.elim (hbad ha0)
      · simp only [hl'_self,hu,Option.map_some,Option.isSome_some]
    · have hlt' : time j < time i := by
        have hne : time j ≠ time i := fun z => eq (order.injective (Fin.ext z))
        omega
      rw [hpre_eq j hlt']
      exact lAct j hlt' ha0
  · -- deepKeyOK
    intro j b val hlt hl
    by_cases eq : j = i
    · subst j
      rw [hl'_self] at hl
      rcases hstep with ⟨hu,_⟩ | ⟨b',hu,hcap,hshape⟩
      · rw [hu] at hl; cases hl
      · rw [hu,Option.map_some] at hl
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hl)
        obtain ⟨hv,_,_⟩ := hresp b' hu hcap hshape
        rcases hshape with ho | hb
        · left
          refine ⟨ho,fun hnd => by rw [hv,if_neg hnd],fun hdl => by rw [hv,if_pos hdl]⟩
        · right
          have hnd : ¬ isDeepLeaf e x i := by
            obtain ⟨i₀,t₀,q₀,rfl,_⟩ := hb
            exact parent_not_deepLeaf e x i₀ t₀ q₀
          exact ⟨hb,by rw [hv,if_neg hnd]⟩
    · have hlt' : time j < time i := by
        have hne : time j ≠ time i := fun z => eq (order.injective (Fin.ext z))
        omega
      rw [hpre_eq j hlt'] at hl
      exact kOK j b val hlt' hl
  · -- storeMatch
    rcases hstep with ⟨hu,_⟩ | ⟨b,hu,hcap,hshape⟩
    · have hh' : h' = h := by simp only [h',u,hu,Option.isSome_none,Bool.false_eq_true,if_false]
      rw [hh']
      refine ⟨sM.1,fun key hk0 val => ?_⟩
      rw [sM.2 key hk0 val]
      constructor
      · rintro ⟨j,hlt,hl⟩
        exact ⟨j,by omega,by rw [hpre_eq j hlt]; exact hl⟩
      · rintro ⟨j,hlt,hl⟩
        by_cases eq : j = i
        · subst j
          rw [hl'_self,hu] at hl; cases hl
        · have hlt' : time j < time i := by
            have hne : time j ≠ time i := fun z => eq (order.injective (Fin.ext z))
            omega
          rw [hpre_eq j hlt'] at hl
          exact ⟨j,hlt',hl⟩
    · obtain ⟨hv,hhb,hnd_none⟩ := hresp b hu hcap hshape
      have hh' : h' = Function.update h b (some v) := by
        simp only [h',u,hu,Option.isSome_some,if_true,save,k,askKey,Option.getD_some,v]
      rw [hh']
      constructor
      · intro key val hk0
        by_cases eq : key = b
        · subst key
          rw [Function.update_self]
          have hdl : isDeepLeaf e x i := by
            by_contra hnd; rw [hnd_none hnd] at hk0; cases hk0
          rw [hv,if_pos hdl,hk0,Option.getD_some]
        · rw [Function.update_of_ne eq]
          exact sM.1 key val hk0
      · intro key hk0 val
        by_cases eq : key = b
        · subst key
          rw [Function.update_self,Option.some.injEq]
          constructor
          · intro hval; subst val
            exact ⟨i,Nat.lt_succ_self _,by rw [hl'_self,hu,Option.map_some]⟩
          · rintro ⟨j,hlt,hl⟩
            by_cases jeq : j = i
            · subst j
              rw [hl'_self,hu,Option.map_some] at hl
              exact (Prod.mk.inj (Option.some.inj hl)).2
            · have hlt' : time j < time i := by
                have hne : time j ≠ time i := fun z => jeq (order.injective (Fin.ext z))
                omega
              rw [hpre_eq j hlt'] at hl
              exact False.elim (deepKey_fresh_in_log e x inj h0 l i b kOK hshape j val hlt' hl)
        · rw [Function.update_of_ne eq,sM.2 key hk0 val]
          constructor
          · rintro ⟨j,hlt,hl⟩
            exact ⟨j,by omega,by rw [hpre_eq j hlt]; exact hl⟩
          · rintro ⟨j,hlt,hl⟩
            by_cases jeq : j = i
            · subst j
              rw [hl'_self,hu,Option.map_some] at hl
              exact False.elim (eq (Prod.mk.inj (Option.some.inj hl)).1.symm)
            · have hlt' : time j < time i := by
                have hne : time j ≠ time i := fun z => jeq (order.injective (Fin.ext z))
                omega
              rw [hpre_eq j hlt'] at hl
              exact ⟨j,hlt',hl⟩
  · -- replayRecord
    constructor
    · intro j hge
      have hne : j ≠ i := fun eq => by subst eq; omega
      rw [show l' j = l j from Function.update_of_ne hne _ _]
      exact rec.1 j (by omega)
    · intro j hlt
      by_cases eq : j = i
      · subst j
        have hlpre : (fun j' => if time j' < time i then l' j' else none) = l := by
          funext j'
          split_ifs with hlt'
          · exact hpre_eq j' hlt'
          · exact (rec.1 j' (by omega)).symm
        rw [hlpre,hl'_self]
        rcases hstep with ⟨hu,_⟩ | ⟨b,hu,hcap,hshape⟩
        · simp [hu]
        · obtain ⟨hv,_,_⟩ := hresp b hu hcap hshape
          simp [hu,hv,d]
      · have hlt' : time j < time i := by
          have hne : time j ≠ time i := fun z => eq (order.injective (Fin.ext z))
          omega
        have hlpre : (fun j' => if time j' < time j then l' j' else none) =
            (fun j' => if time j' < time j then l j' else none) := by
          funext j'
          split_ifs with hlt''
          · exact hpre_eq j' (hlt''.trans hlt')
          · rfl
        rw [hpre_eq j hlt',hlpre]
        exact rec.2 j hlt'

section ReplayInduction
attribute [local irreducible] next nonDeepLabels activeLogged deepKeyOK storeMatch replayRecord

theorem replayDeepAux (R : Finset Bytes) (e : Fin orderF ≃ F) (x : AllWords) (c : Request)
    (h0 : Store) (m : ℕ) (p : Fin m → Event) (l : Log) (h : Store) (r : ℕ)
    (clocked : ∀ k, time (p k) = r + k.val)
    (inj : Function.Injective x) (all : complete R) (dc : deepClear e x h0)
    (old : nonDeepLabels e (coinsAt e x) x l r) (lAct : activeLogged e (coinsAt e x) l r)
    (kOK : deepKeyOK e x h0 l r) (sM : storeMatch h0 h l r) (rec : replayRecord e c (coinsAt e x) x h0 l r) :
    let z := replaySlots R e c (coinsAt e x) m p l h (fun k => x (Online.slot (p k)))
    nonDeepLabels e (coinsAt e x) x z.1 (r + m) ∧
    activeLogged e (coinsAt e x) z.1 (r + m) ∧
    deepKeyOK e x h0 z.1 (r + m) ∧
    storeMatch h0 z.2 z.1 (r + m) ∧
    replayRecord e c (coinsAt e x) x h0 z.1 (r + m) := by
  induction m generalizing l h r with
  | zero =>
    simpa only [replaySlots,add_zero] using ⟨old,lAct,kOK,sM,rec⟩
  | succ m ih =>
    have now : time (p 0) = r := by simpa using clocked 0
    subst r
    have adv := advanceDeep R e x c h0 l h (p 0) inj all dc old lAct kOK sM rec
    rw [replaySlots,show time (p 0) + (m + 1) = time (p 0) + 1 + m by omega]
    exact ih (Fin.tail p) _ _ _ (fun k => by rw [Fin.tail,clocked,Fin.val_succ]; omega)
      adv.1 adv.2.1 adv.2.2.1 adv.2.2.2.1 adv.2.2.2.2
end ReplayInduction

/-- Full 8-attempt deep-leaf-tolerant replay theorem for `runPayment`. -/
theorem replayDeep (R : Finset Bytes) (e : Fin orderF ≃ F) (c : Request) (h0 : Store) (x : AllWords)
    (inj : Function.Injective x) (all : complete R) (dc : deepClear e x h0) :
    let z := replaySlots R e c (coinsAt e x) _ order.symm (fun _ => none) h0 (x ∘ reserve)
    nonDeepLabels e (coinsAt e x) x z.1 (8 * widthAttempt) ∧
    activeLogged e (coinsAt e x) z.1 (8 * widthAttempt) ∧
    deepKeyOK e x h0 z.1 (8 * widthAttempt) ∧
    storeMatch h0 z.2 z.1 (8 * widthAttempt) ∧
    replayRecord e c (coinsAt e x) x h0 z.1 (8 * widthAttempt) := by
  have res := replayDeepAux R e x c h0 (8 * widthAttempt) order.symm (fun _ => none)
    h0 0 (fun k => by rw [time,Equiv.apply_symm_apply,zero_add]) inj all dc
    (fun _ hlt => False.elim (Nat.not_lt_zero _ hlt))
    (fun _ hlt => False.elim (Nat.not_lt_zero _ hlt))
    (fun _ _ _ hlt => False.elim (Nat.not_lt_zero _ hlt))
    ⟨fun _ _ h => h,fun k hk0 d => ⟨(fun h => by rw [hk0] at h; cases h),
      fun ⟨_,hlt,_⟩ => False.elim (Nat.not_lt_zero _ hlt)⟩⟩
    ⟨fun _ _ => rfl,fun _ hlt => False.elim (Nat.not_lt_zero _ hlt)⟩
  simpa only [zero_add,Function.comp_def,reserve] using res

end Joint
end V2.ZK.Campaign.Seeded.Online.Wire
