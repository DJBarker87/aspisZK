import nkwallet.join.ReplayJoinNK
import nkwallet.mask.B12P14FrontierNK
import B12P14Frontier

/-!
# Split-Key Deep-Leaf-Tolerant Replay and Leaf-Key Contract (`ReplayDeepNK`)

Ports `B12P14ReplayDeep.lean` and the leaf-key invariance section of `B12P14Frontier.lean`
onto `OnlineNK` / `ReplayJoinNK` (`verdict12 := GuardSZ.check12NK`, `live12`, `neededNK`,
`nextNK`, `activeNK`, `replaySlotsNK`) and `MatchNK` (`attemptLiveNK`, `wonAttemptNK`,
`isFrontierLeafNK`, `isDeepLeafNK`, `deepAgreeNK`).
-/

noncomputable section
namespace V2.NKWallet.Join.ReplayDeepNK

open PMF
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign V2.ZK3.Campaign.Deferred V2.ZK3.Campaign.Seeded
open V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint V2.ZK3.Campaign.Seeded.Online.Wire.Attempted
open V2.ZK3.Campaign.Seeded.Online.Wire.TrialHash (aligned fields capKey complete signal sameCircle salts whenTree openSlot agreeTo enabledPast)
open V2.Coupling.NK.R3.Stop12
open V2Model.NK V2Model.NK.Rank
open V2.NKWallet.Mask.GuardSZ V2.NKWallet.Mask.AttemptedNK
open V2.NKWallet.Mask.MatchNK V2.NKWallet.Mask.FrontierNK
open V2.NKWallet.Join.OnlineNK V2.NKWallet.Join.ReplayJoinNK
open scoped Classical V2.Sound.Concrete

local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local notation "node5" => V2.ZK5.Honest.Trial.Domain.node
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
local instance : NeZero (2 * N - 1) := ⟨by decide⟩

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

attribute [local irreducible] blocksNK ColumnsNK.passes V2.ZK5.Honest.Trial.pointsOf
  V2Model.NK.Privacy.fourNK V2.ZK5.StrictRank.basis rank12NK

/-! ## 1. Stopped-decision invariance for `check12NK` -/

def decidePoolNK (e : Fin orderF ≃ F) (z : V2.ZK5.Honest.Trial.Pool) : Reason ⊕ Bool :=
  signal (check12NK3 e node5 z)

theorem stoppedDecisionNK (e : Fin orderF ≃ F) (x y : Prefix) (agree : aligned e x y) :
    decidePoolNK e (challenges x) = decidePoolNK e (challenges y) := by
  have a := sameCircle e x y agree
  unfold decidePoolNK check12NK3 check12NK
  by_cases good : circles e (challenges x).1.1 ≠ none
  · obtain ⟨same, b⟩ := fields e x y agree good
    have hbasis : V2.ZK5.StrictRank.basis e (challenges x) = V2.ZK5.StrictRank.basis e (challenges y) := by
      simp only [propext (V2.ZK5.StrictRank.determinantTest e _), same]
    have hpts : V2.ZK5.Honest.Trial.pointsOf e node5 (V2.ZK5.Honest.Trial.remaining (challenges x)) =
        V2.ZK5.Honest.Trial.pointsOf e node5 (V2.ZK5.Honest.Trial.remaining (challenges y)) := by
      simp only [V2.ZK5.Honest.Trial.pointsOf, V2.ZK5.Honest.Trial.remaining,
        V2.ZK5.Honest.Trial.component, V2.ZK5.Honest.Trial.pairAt, a, b, same]
    have hfour : V2Model.NK.Privacy.fourNK (blocksNK (V2.ZK5.Honest.Trial.pointsOf e node5 (V2.ZK5.Honest.Trial.remaining (challenges x)))) =
        V2Model.NK.Privacy.fourNK (blocksNK (V2.ZK5.Honest.Trial.pointsOf e node5 (V2.ZK5.Honest.Trial.remaining (challenges y)))) :=
      congrArg (fun p => V2Model.NK.Privacy.fourNK (blocksNK p)) hpts
    have hrank : rank12NK e node5 (challenges x) = rank12NK e node5 (challenges y) := by
      unfold rank12NK; exact congrArg ColumnsNK.passes hpts
    have hmod : V2.ZK5.Honest.Trial.model e node5 (challenges x) =
        V2.ZK5.Honest.Trial.model e node5 (challenges y) := by
      simp only [V2.ZK5.Honest.Trial.model, V2.ZK5.Honest.Trial.pointsOf,
        V2.ZK5.Honest.Trial.remaining, V2.ZK5.Honest.Trial.component,
        V2.ZK5.Honest.Trial.pairAt, a, b, same]
    dsimp only
    rw [hmod, hbasis, hfour, hrank]
    by_cases hc : (V2.ZK5.Honest.Trial.model e node5 (challenges y)).circle = none
    · simp only [hc, ite_true]
    · simp only [hc, ite_false]
      by_cases hs : (V2.ZK5.Honest.Trial.model e node5 (challenges y)).scan = none
      · simp only [hs, ite_true]
      · simp only [hs, ite_false]
        by_cases hj : V2.ZK5.StrictRank.basis e (challenges y) ∧
            V2Model.NK.Privacy.fourNK (blocksNK (V2.ZK5.Honest.Trial.pointsOf e node5 (V2.ZK5.Honest.Trial.remaining (challenges y))))
        · simp only [hj, ite_true]
          by_cases ht : rank12NK e node5 (challenges y)
          · simp only [ht, ite_true]; rfl
          · simp only [ht, ite_false]
        · simp only [hj, ite_false]
  · have z := not_not.mp good
    have l : (V2.ZK5.Honest.Trial.model e node5 (challenges x)).circle = none := z
    have r : (V2.ZK5.Honest.Trial.model e node5 (challenges y)).circle = none := a.symm.trans z
    simp only [l, r, ite_true]

def deepClearNK (e : Fin orderF ≃ F) (x : AllWords) (h0 : Store) : Prop :=
  (∀ ev k, attemptLiveNK e x (attemptOf ev) → ¬ isDeepLeafNK e x ev → origin2 x k ev → h0 k = none) ∧
  (∀ ev k d, isDeepLeafNK e x ev → origin2 x k ev → h0 k = some d → ∀ a : Fin internal, d ≠ x a) ∧
  (∀ (i : Fin 8) (t : Fin 3) (q : Parent),
    N / 2 - 1 ≤ q.val →
    isDeepLeafNK e x (treeAt i t (Forest.left q)) →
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

theorem left_right_deep_iff_NK (e : Fin orderF ≃ F) (x : AllWords) (i : Fin 8) (t : Fin 3)
    (q : Parent) :
    isDeepLeafNK e x (treeAt i t (Forest.left q)) ↔ isDeepLeafNK e x (treeAt i t (Forest.right q)) := by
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

theorem readAt_not_deepLeafNK (e : Fin orderF ≃ F) (x : AllWords) (i : Fin 8) (m : Fin 245) :
    ¬ isDeepLeafNK e x (readAt i m) := by
  rintro ⟨_,_,_,heq,_⟩; cases heq

theorem parent_not_deepLeafNK (e : Fin orderF ≃ F) (x : AllWords) (i : Fin 8) (t : Fin 3)
    (q : Parent) : ¬ isDeepLeafNK e x (treeAt i t (vertex (.inr q))) := by
  rintro ⟨_,_,u,heq,_⟩
  have h1 := (Prod.mk.inj (Sum.inl.inj heq)).2
  have h2 := vertex.injective h1
  cases h2

theorem root_not_deepLeafNK (e : Fin orderF ≃ F) (x : AllWords) (i : Fin 8) (t : Fin 3) :
    ¬ isDeepLeafNK e x (treeAt i t 0) := by
  have h0 : (0 : Vertex) = vertex (.inr ⟨0,by unfold N; omega⟩) := rfl
  rw [h0]; exact parent_not_deepLeafNK e x i t _

def deepBranchShapeNK (e : Fin orderF ≃ F) (x : AllWords) (h0 : Store) (j : Event) (k : Bytes) : Prop :=
  ∃ (i : Fin 8) (t : Fin 3) (q : Parent),
    j = treeAt i t (vertex (.inr q)) ∧ N / 2 - 1 ≤ q.val ∧
    isDeepLeafNK e x (treeAt i t (Forest.left q)) ∧
    ∃ dL dR : Digest, k = branch dL dR ∧
      ((dL = x (Online.slot (treeAt i t (Forest.left q))) ∧
        (dR = x (Online.slot (treeAt i t (Forest.right q))) ∨
         (∃ kR, origin2 x kR (treeAt i t (Forest.right q)) ∧ h0 kR = some dR ∧ ∀ a, dR ≠ x a))) ∨
       (dR = x (Online.slot (treeAt i t (Forest.right q))) ∧
        (dL = x (Online.slot (treeAt i t (Forest.left q))) ∨
         (∃ kL, origin2 x kL (treeAt i t (Forest.left q)) ∧ h0 kL = some dL ∧ ∀ a, dL ≠ x a))))

def nonDeepLabelsNK (e : Fin orderF ≃ F) (w : Coins) (x : AllWords) (l : Log) (r : ℕ) : Prop :=
  ∀ j, time j < r → activeNK e w l j → ¬ isDeepLeafNK e x j → answer l j = x (Online.slot j)

def activeLoggedNK (e : Fin orderF ≃ F) (w : Coins) (l : Log) (r : ℕ) : Prop :=
  ∀ j, time j < r → activeNK e w l j → (l j).isSome = true

def deepKeyOKNK (e : Fin orderF ≃ F) (x : AllWords) (h0 : Store) (l : Log) (r : ℕ) : Prop :=
  ∀ j k v, time j < r → l j = some (k,v) →
    (origin2 x k j ∧
      (¬ isDeepLeafNK e x j → v = x (Online.slot j)) ∧
      (isDeepLeafNK e x j → v = (h0 k).getD (x (Online.slot j)))) ∨
    (deepBranchShapeNK e x h0 j k ∧ v = x (Online.slot j))

def replayRecordNK (e : Fin orderF ≃ F) (c : Request) (w : Coins) (x : AllWords) (h0 : Store)
    (l : Log) (r : ℕ) : Prop :=
  (∀ j, r ≤ time j → l j = none) ∧
  (∀ j, time j < r →
    let lpre : Log := fun j' => if time j' < time j then l j' else none
    l j = (nextNK e c w lpre j).map fun k =>
      (k,if isDeepLeafNK e x j then (h0 k).getD (x (Online.slot j)) else x (Online.slot j)))

theorem deep_branch_ne_originNK (e : Fin orderF ≃ F) (x : AllWords) (inj : Function.Injective x)
    (h0 : Store) {j₁ j₂ : Event} {k : Bytes} (hb : deepBranchShapeNK e x h0 j₁ k) (ho : origin2 x k j₂) :
    j₁ = j₂ := by
  obtain ⟨i,t,q,rfl,_,_,dL,dR,rfl,hd⟩ := hb
  have hlen : (branch dL dR).length = 66 := by simp [branch,octets]
  have hhd : (branch dL dR).head? = some 0x52 := rfl
  have ho' := origin2_imp_origin x (branch dL dR) j₂ ho
  rcases j₂ with ⟨t',v'⟩|⟨i',m'⟩
  · obtain ⟨a,rfl⟩ := vertex.surjective v'
    cases a with
    | inl u =>
      simp only [Joint.origin,Equiv.symm_apply_apply] at ho'
      have := ho'.1; omega
    | inr q' =>
      simp only [Joint.origin,Equiv.symm_apply_apply] at ho'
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

theorem deep_branch_ne_branchNK (e : Fin orderF ≃ F) (x : AllWords) (inj : Function.Injective x)
    (h0 : Store) {j₁ j₂ : Event} {k : Bytes}
    (hb₁ : deepBranchShapeNK e x h0 j₁ k) (hb₂ : deepBranchShapeNK e x h0 j₂ k) :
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

theorem deepKey_fresh_in_logNK (e : Fin orderF ≃ F) (x : AllWords) (inj : Function.Injective x)
    (h0 : Store) (l : Log) (j : Event) (k : Bytes)
    (kOK : deepKeyOKNK e x h0 l (time j))
    (hk : origin2 x k j ∨ deepBranchShapeNK e x h0 j k) :
    ∀ j' v, time j' < time j → l j' ≠ some (k,v) := by
  intro j' v hlt hl
  have hne : j' ≠ j := fun eq => by subst eq; exact Nat.lt_irrefl _ hlt
  rcases kOK j' k v hlt hl with ⟨ho',_,_⟩ | ⟨hb',_⟩
  · rcases hk with ho | hb
    · exact hne (originInj x inj k j' j (origin2_imp_origin _ _ _ ho') (origin2_imp_origin _ _ _ ho))
    · exact hne (deep_branch_ne_originNK e x inj h0 hb ho').symm
  · rcases hk with ho | hb
    · exact hne (deep_branch_ne_originNK e x inj h0 hb' ho)
    · exact hne (deep_branch_ne_branchNK e x inj h0 hb' hb)

theorem live12_imp_attemptLiveNKNK (e : Fin orderF ≃ F) (x : AllWords) (l : Log) (ev : Event)
    (old : nonDeepLabelsNK e (coinsAt e x) x l (time ev)) :
    ∀ j : Fin 8, j ≤ attemptOf ev → live12 e (coinsAt e x) l j → attemptLiveNK e x j := by
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro hj hlj
    refine ⟨hlj.1,fun i hi => ?_⟩
    have hli : live12 e (coinsAt e x) l i := ⟨(hlj.2 i hi).1,fun k hk => hlj.2 k (hk.trans hi)⟩
    have hal : aligned e (replies l i) (fun k => x (hashAt (i,k))) := by
      intro k lt g on
      have hlt : time (readAt i k) < time ev := priorRead i k ev (Or.inl (lt_of_lt_of_le hi hj))
      refine old (readAt i k) hlt ⟨?_,fun _ => on⟩ (readAt_not_deepLeafNK e x i k)
      exact ⟨hli,g.1,g.2,fun z => False.elim (by change 221 ≤ k.val at z; omega),
        fun z => False.elim (by change 224 ≤ k.val at z; omega)⟩
    have hdec := stoppedDecisionNK e (replies l i) (fun k => x (hashAt (i,k))) hal
    have hch : challenges (fun k => x (hashAt (i,k))) = ((byQuery x).1 i).2.2 := rfl
    rw [hch] at hdec
    have hleft1 : (decidePoolNK e (challenges (replies l i))).isLeft = (verdict12 e l i).isLeft := by
      unfold decidePoolNK verdict12 check12NK3; cases check12NK e node5 (challenges (replies l i)) <;> rfl
    have hleft2 : (decidePoolNK e ((byQuery x).1 i).2.2).isLeft =
        (check12NK e node5 ((byQuery x).1 i).2.2).isLeft := by
      unfold decidePoolNK check12NK3; cases check12NK e node5 ((byQuery x).1 i).2.2 <;> rfl
    refine ⟨(hlj.2 i hi).1,?_⟩
    rw [← hleft2,← hdec,hleft1]
    exact (hlj.2 i hi).2

theorem nextNK_some_live12 (e : Fin orderF ≃ F) (c : Request) (w : Coins) (l : Log) (ev : Event)
    {b : Bytes} (hu : nextNK e c w l ev = some b) : live12 e w l (attemptOf ev) := by
  rcases ev with ⟨⟨i,t⟩,v⟩ | ⟨i,m⟩
  · unfold nextNK at hu; dsimp only at hu
    by_cases h : neededNK e w l i (if t = 2 then 200 else 0)
    · exact h.1
    · rw [if_neg h] at hu; cases hu
  · unfold nextNK at hu; dsimp only at hu
    by_cases h : neededNK e w l i m.val
    · exact h.1
    · rw [if_neg h] at hu; cases hu

attribute [local irreducible] digest octet

theorem deepStepNK (e : Fin orderF ≃ F) (w : Coins) (x : AllWords) (c : Request)
    (h0 : Store) (l : Log) (j : Event)
    (salt : salts w x) (dc : deepClearNK e x h0)
    (old : nonDeepLabelsNK e w x l (time j))
    (lAct : activeLoggedNK e w l (time j))
    (kOK : deepKeyOKNK e x h0 l (time j)) :
    (nextNK e c w l j = none ∧ ¬activeNK e w l j) ∨
    (∃ k, nextNK e c w l j = some k ∧ capKey k ∧ (origin2 x k j ∨ deepBranchShapeNK e x h0 j k)) := by
  rcases j with ⟨⟨i,t⟩,v⟩ | ⟨i,m⟩
  · by_cases gate : neededNK e w l i (whenTree t)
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
        have onL : activeNK e w l (treeAt i t (Forest.left q)) :=
          ⟨gate,fun bad => False.elim (Bool.false_ne_true bad)⟩
        have onR : activeNK e w l (treeAt i t (Forest.right q)) :=
          ⟨gate,fun bad => False.elim (Bool.false_ne_true bad)⟩
        have hkey : treeKey c w l (i,t) (vertex (.inr q)) =
            branch (answer l (treeAt i t (Forest.left q))) (answer l (treeAt i t (Forest.right q))) := by
          rw [Online.parent]; rfl
        have hcap : capKey (treeKey c w l (i,t) (vertex (.inr q))) := by
          rw [hkey]; unfold capKey; simp [branch,octets]
        refine ⟨treeKey c w l (i,t) (vertex (.inr q)),if_pos gate,hcap,?_⟩
        by_cases hdeep : isDeepLeafNK e x (treeAt i t (Forest.left q))
        · right
          have hdeepR : isDeepLeafNK e x (treeAt i t (Forest.right q)) :=
            (left_right_deep_iff_NK e x i t q).mp hdeep
          have hq : N / 2 - 1 ≤ q.val := by
            obtain ⟨_,_,u,heq,_⟩ := hdeep
            exact (left_is_leaf_iff q).mp ⟨u,(Prod.mk.inj (Sum.inl.inj heq)).2⟩
          have hchild : ∀ (ev : Event), time ev < time (treeAt i t (vertex (.inr q))) →
              activeNK e w l ev → isDeepLeafNK e x ev →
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
            · exact False.elim (parent_not_deepLeafNK e x i' t' q' (heq' ▸ hdev))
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
          have hdeepR : ¬ isDeepLeafNK e x (treeAt i t (Forest.right q)) :=
            fun hR => hdeep ((left_right_deep_iff_NK e x i t q).mpr hR)
          have hL := old _ ltL onL hdeep
          have hR := old _ ltR onR hdeepR
          simp only [origin2,treeAt,Equiv.symm_apply_apply,hkey]
          refine ⟨by simp [branch,octets],rfl,(Exchange.pieces _ _).1.trans hL,
            (Exchange.pieces _ _).2.trans hR⟩
    · left; exact ⟨if_neg gate,fun a => gate a.1⟩
  · let y := replies l i
    let s := stops e y
    by_cases g : neededNK e w l i m.val
    · have eq : nextNK e c w l (readAt i m) = pack c w l i (answer l (source i s m)) (operation s m.val) := by
        rw [readAt,nextNK,if_pos g,Online.transcript]
        dsimp only
        change _ = pack c w l i (answer l (source i (stops e (replies l i)) m))
          (operation (stops e (replies l i)) m.val)
        unfold source
        by_cases h : m.val = 0
        · rw [dif_pos h,dif_pos h]; cases operation (stops e (replies l i)) m.val <;> rfl
        · rw [dif_neg h,dif_neg h]; cases operation (stops e (replies l i)) m.val <;> rfl
      by_cases on : openSlot e y m.val
      · have which : attemptOf (source i s m) = i := by unfold source; split <;> rfl
        have prev : time (source i s m) < time (readAt i m) ∧ activeNK e w l (source i s m) := by
          unfold source
          split
          next zero =>
            have mz : m = 0 := Fin.ext zero
            refine ⟨by rw [mz,treeTime,readTime]; simp,earlierNK e w l i 0 _ (Nat.zero_le _) g,
              fun h => False.elim (Bool.false_ne_true h)⟩
          next nz =>
            have h := backwards s _ nz
            exact ⟨priorRead i _ (readAt i m) (.inr ⟨rfl,h⟩),earlierNK e w l i _ _ h.le g,
              fun _ => parentUsed s m.val on⟩
        have hnd : ¬ isDeepLeafNK e x (source i s m) := by
          unfold source
          split
          · exact root_not_deepLeafNK e x i 0
          · exact readAt_not_deepLeafNK e x i _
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
              simp only [Joint.pack,sh,Option.map_some] at hk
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

/-- One step of `replaySlotsNK` preserves all five deep-replay invariants. -/
theorem advanceDeepNK (R : Finset Bytes) (e : Fin orderF ≃ F) (x : AllWords) (c : Request)
    (h0 : Store) (l : Log) (h : Store) (i : Event)
    (inj : Function.Injective x) (all : complete R) (dc : deepClearNK e x h0)
    (old : nonDeepLabelsNK e (coinsAt e x) x l (time i))
    (lAct : activeLoggedNK e (coinsAt e x) l (time i))
    (kOK : deepKeyOKNK e x h0 l (time i))
    (sM : storeMatch h0 h l (time i))
    (rec : replayRecordNK e c (coinsAt e x) x h0 l (time i)) :
    let w := coinsAt e x
    let u := nextNK e c w l i
    let d := x (Online.slot i)
    let k := askKey c u
    let v := Deferred.response R h k d
    let l' := record l i u v
    let h' := if u.isSome then save R h k d else h
    nonDeepLabelsNK e w x l' (time i + 1) ∧
    activeLoggedNK e w l' (time i + 1) ∧
    deepKeyOKNK e x h0 l' (time i + 1) ∧
    storeMatch h0 h' l' (time i + 1) ∧
    replayRecordNK e c w x h0 l' (time i + 1) := by
  intro w u d k v l' h'
  have salt : salts w x := fun _ _ => rfl
  have hstep := deepStepNK e w x c h0 l i salt dc old lAct kOK
  have hresp : ∀ b, nextNK e c w l i = some b → capKey b → (origin2 x b i ∨ deepBranchShapeNK e x h0 i b) →
      v = (if isDeepLeafNK e x i then (h0 b).getD d else d) ∧
      (h b = h0 b) ∧ (¬ isDeepLeafNK e x i → h0 b = none) := by
    intro b hu hcap hshape
    have hmem : b ∈ R := all b hcap
    have hnot_in_l : ∀ j' w', time j' < time i → l j' ≠ some (b,w') :=
      deepKey_fresh_in_logNK e x inj h0 l i b kOK hshape
    have hh_eq : h b = h0 b := by
      cases hh0 : h0 b with
      | some val => exact sM.1 b val hh0
      | none =>
        cases hhb : h b with
        | none => rfl
        | some val =>
          obtain ⟨j',hlt,hl⟩ := (sM.2 b hh0 val).mp hhb
          exact False.elim (hnot_in_l j' val hlt hl)
    have hnd_none : ¬ isDeepLeafNK e x i → h0 b = none := by
      intro hnd
      rcases hshape with ho | hb
      · have hlive : live12 e w l (attemptOf i) := nextNK_some_live12 e c w l i hu
        have hal : attemptLiveNK e x (attemptOf i) :=
          live12_imp_attemptLiveNKNK e x l i old (attemptOf i) le_rfl hlive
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
    have hv : v = (if isDeepLeafNK e x i then (h0 b).getD d else d) := by
      simp only [v,k,askKey,u,hu,Option.getD_some,Deferred.response,hh_eq,if_pos hmem]
      by_cases hdl : isDeepLeafNK e x i
      · rw [if_pos hdl]
      · rw [if_neg hdl,hnd_none hdl,Option.getD_none]
    exact ⟨hv,hh_eq,hnd_none⟩
  have hpre_eq : ∀ j, time j < time i → l' j = l j := by
    intro j hlt
    exact Function.update_of_ne (show j ≠ i by rintro rfl; exact Nat.lt_irrefl _ hlt) _ _
  have hl'_self : l' i = (nextNK e c w l i).map fun key => (key,v) := Function.update_self i _ l
  have hact_back : ∀ j, time j < time i + 1 → activeNK e w l' j → activeNK e w l j := by
    intro j hlt ha
    refine stableNK e w l l' j ?_ ha
    intro z hz
    exact (hpre_eq z (by omega)).symm
  refine ⟨?_,?_,?_,?_,?_⟩
  · -- nonDeepLabelsNK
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
  · -- activeLoggedNK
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
  · -- deepKeyOKNK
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
          have hnd : ¬ isDeepLeafNK e x i := by
            obtain ⟨i₀,t₀,q₀,rfl,_⟩ := hb
            exact parent_not_deepLeafNK e x i₀ t₀ q₀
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
          have hdl : isDeepLeafNK e x i := by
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
              exact False.elim (deepKey_fresh_in_logNK e x inj h0 l i b kOK hshape j val hlt' hl)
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
  · -- replayRecordNK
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
attribute [local irreducible] nextNK nonDeepLabelsNK activeLoggedNK deepKeyOKNK storeMatch replayRecordNK

theorem replayDeepAuxNK (R : Finset Bytes) (e : Fin orderF ≃ F) (x : AllWords) (c : Request)
    (h0 : Store) (m : ℕ) (p : Fin m → Event) (l : Log) (h : Store) (r : ℕ)
    (clocked : ∀ k, time (p k) = r + k.val)
    (inj : Function.Injective x) (all : complete R) (dc : deepClearNK e x h0)
    (old : nonDeepLabelsNK e (coinsAt e x) x l r) (lAct : activeLoggedNK e (coinsAt e x) l r)
    (kOK : deepKeyOKNK e x h0 l r) (sM : storeMatch h0 h l r) (rec : replayRecordNK e c (coinsAt e x) x h0 l r) :
    let z := replaySlotsNK R e c (coinsAt e x) m p l h (fun k => x (Online.slot (p k)))
    nonDeepLabelsNK e (coinsAt e x) x z.1 (r + m) ∧
    activeLoggedNK e (coinsAt e x) z.1 (r + m) ∧
    deepKeyOKNK e x h0 z.1 (r + m) ∧
    storeMatch h0 z.2 z.1 (r + m) ∧
    replayRecordNK e c (coinsAt e x) x h0 z.1 (r + m) := by
  induction m generalizing l h r with
  | zero =>
    simpa only [replaySlotsNK,add_zero] using ⟨old,lAct,kOK,sM,rec⟩
  | succ m ih =>
    have now : time (p 0) = r := by simpa using clocked 0
    subst r
    have adv := advanceDeepNK R e x c h0 l h (p 0) inj all dc old lAct kOK sM rec
    rw [replaySlotsNK,show time (p 0) + (m + 1) = time (p 0) + 1 + m by omega]
    exact ih (Fin.tail p) _ _ _ (fun k => by rw [Fin.tail,clocked,Fin.val_succ]; omega)
      adv.1 adv.2.1 adv.2.2.1 adv.2.2.2.1 adv.2.2.2.2
end ReplayInduction

/-- Full 8-attempt deep-leaf-tolerant replay theorem for `runPayment`. -/
theorem replayDeepNK (R : Finset Bytes) (e : Fin orderF ≃ F) (c : Request) (h0 : Store) (x : AllWords)
    (inj : Function.Injective x) (all : complete R) (dc : deepClearNK e x h0) :
    let z := replaySlotsNK R e c (coinsAt e x) _ order.symm (fun _ => none) h0 (x ∘ reserve)
    nonDeepLabelsNK e (coinsAt e x) x z.1 (8 * widthAttempt) ∧
    activeLoggedNK e (coinsAt e x) z.1 (8 * widthAttempt) ∧
    deepKeyOKNK e x h0 z.1 (8 * widthAttempt) ∧
    storeMatch h0 z.2 z.1 (8 * widthAttempt) ∧
    replayRecordNK e c (coinsAt e x) x h0 z.1 (8 * widthAttempt) := by
  have res := replayDeepAuxNK R e x c h0 (8 * widthAttempt) order.symm (fun _ => none)
    h0 0 (fun k => by rw [time,Equiv.apply_symm_apply,zero_add]) inj all dc
    (fun _ hlt => False.elim (Nat.not_lt_zero _ hlt))
    (fun _ hlt => False.elim (Nat.not_lt_zero _ hlt))
    (fun _ _ _ hlt => False.elim (Nat.not_lt_zero _ hlt))
    ⟨fun _ _ h => h,fun k hk0 d => ⟨(fun h => by rw [hk0] at h; cases h),
      fun ⟨_,hlt,_⟩ => False.elim (Nat.not_lt_zero _ hlt)⟩⟩
    ⟨fun _ _ => rfl,fun _ hlt => False.elim (Nat.not_lt_zero _ hlt)⟩
  simpa only [zero_add,Function.comp_def,Online.reserve] using res


/-! ## 2. Leaf-key extractor `leafKeyOfNK` and `deepAgreeNK` invariance -/


def leafKeyOfNK (R : Finset Bytes) (e : Fin orderF ≃ F) (c : Request) (x : AllWords) (ev : Event) :
    Option Bytes :=
  ((replaySlotsNK R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) start (x ∘ reserve)).1 ev).map Prod.fst

theorem deepClearNK_start (e : Fin orderF ≃ F) (x : AllWords) : deepClearNK e x start :=
  ⟨fun _ _ _ _ _ => rfl,
   (fun _ _ _ _ _ h _ => by cases h),
   fun _ _ _ _ _ => ⟨by rintro ⟨⟨_, _, h⟩, _⟩; exact h rfl, fun _ _ _ => rfl⟩⟩

theorem replay_leafKey_eqNK (R : Finset Bytes) (e : Fin orderF ≃ F) (c : Request)
    (h₁ h₂ : Store) (x₁ x₂ : AllWords)
    (hagr : deepAgreeNK e x₁ x₂)
    (inj₁ : Function.Injective x₁) (inj₂ : Function.Injective x₂)
    (all : complete R) (dc₁ : deepClearNK e x₁ h₁) (dc₂ : deepClearNK e x₂ h₂) :
    let l₁ := (replaySlotsNK R e c (coinsAt e x₁) (8 * widthAttempt) order.symm (fun _ => none) h₁ (x₁ ∘ reserve)).1
    let l₂ := (replaySlotsNK R e c (coinsAt e x₂) (8 * widthAttempt) order.symm (fun _ => none) h₂ (x₂ ∘ reserve)).1
    (∀ ev, ¬ isDeepLeafNK e x₁ ev → answer l₁ ev = answer l₂ ev) ∧
    (∀ i t u, (l₁ (treeAt i t (vertex (.inl u)))).map Prod.fst =
              (l₂ (treeAt i t (vertex (.inl u)))).map Prod.fst) := by
  have hrep₁ := replayDeepNK R e c h₁ x₁ inj₁ all dc₁
  have hrep₂ := replayDeepNK R e c h₂ x₂ inj₂ all dc₂
  dsimp only at hrep₁ hrep₂ ⊢
  generalize (replaySlotsNK R e c (coinsAt e x₁) (8 * widthAttempt) order.symm (fun _ => none) h₁ (x₁ ∘ reserve)).1 = l₁ at hrep₁ ⊢
  generalize (replaySlotsNK R e c (coinsAt e x₂) (8 * widthAttempt) order.symm (fun _ => none) h₂ (x₂ ∘ reserve)).1 = l₂ at hrep₂ ⊢
  have hw : coinsAt e x₁ = coinsAt e x₂ := V2.NKWallet.Mask.FrontierNK.deepAgreeNK_coinsAt hagr
  have hdl : ∀ ev, isDeepLeafNK e x₁ ev ↔ isDeepLeafNK e x₂ ev := V2.NKWallet.Mask.FrontierNK.deepAgreeNK_isDeepLeafNK hagr
  have hslot : ∀ ev, ¬ isDeepLeafNK e x₁ ev → x₁ (Online.slot ev) = x₂ (Online.slot ev) := by
    intro ev hnd
    apply hagr
    intro ev' hd' hs
    exact hnd (by rw [Online.distinct hs.symm]; exact hd')
  have hmain : ∀ k : ℕ, k ≤ 8 * widthAttempt →
      (∀ ev, time ev < k → ¬ isDeepLeafNK e x₁ ev → answer l₁ ev = answer l₂ ev) ∧
      (∀ i t u, time (treeAt i t (vertex (.inl u))) < k →
        (l₁ (treeAt i t (vertex (.inl u)))).map Prod.fst =
        (l₂ (treeAt i t (vertex (.inl u)))).map Prod.fst) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨fun _ h => False.elim (Nat.not_lt_zero _ h),fun _ _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ k ih =>
      intro hk
      obtain ⟨ihA,ihL⟩ := ih (Nat.le_of_succ_le hk)
      have hread_eq : ∀ ev, time ev = k → ∀ i' m', time (readAt i' m') < time ev →
          answer l₁ (readAt i' m') = answer l₂ (readAt i' m') := by
        intro ev hev i' m' hlt
        exact ihA (readAt i' m') (by omega) (readAt_not_deepLeafNK e x₁ i' m')
      have hneed_eq : ∀ ev, time ev = k → ∀ i' n',
          (∀ m' : Fin 245, m'.val < n' → time (readAt i' m') < time ev) →
          (∀ j' < i', ∀ m' : Fin 245, time (readAt j' m') < time ev) →
          (neededNK e (coinsAt e x₁) (fun j' => if time j' < time ev then l₁ j' else none) i' n' ↔
           neededNK e (coinsAt e x₂) (fun j' => if time j' < time ev then l₂ j' else none) i' n') := by
        intro ev hev i' n' hm hj
        let lp₁ : Log := fun j' => if time j' < time ev then l₁ j' else none
        let lp₂ : Log := fun j' => if time j' < time ev then l₂ j' else none
        have hrep_j : ∀ j' < i', replies lp₁ j' = replies lp₂ j' := by
          intro j' hlt
          funext m'
          change answer lp₁ (readAt j' m') = answer lp₂ (readAt j' m')
          unfold answer
          simp only [lp₁,lp₂,if_pos (hj j' hlt m')]
          exact hread_eq ev hev j' m' (hj j' hlt m')
        have hagr_n : agreeTo (replies lp₁ i') (replies lp₂ i') n' := by
          intro m' hlt
          change answer lp₁ (readAt i' m') = answer lp₂ (readAt i' m')
          unfold answer
          simp only [lp₁,lp₂,if_pos (hm m' hlt)]
          exact hread_eq ev hev i' m' (hm m' hlt)
        rw [← hw]
        constructor <;> intro hn
        · have hlive : live12 e (coinsAt e x₁) lp₂ i' :=
            ⟨hn.1.1,fun j' hlt => by rw [verdict12,← hrep_j j' hlt]; exact hn.1.2 j' hlt⟩
          have hagr_s : agreeTo (replies lp₂ i') (replies lp₁ i') n' := fun m' hm' => (hagr_n m' hm').symm
          have hen := enabledPast e (replies lp₂ i') (replies lp₁ i') n' n' le_rfl hagr_s ⟨hn.2.1,hn.2.2.1⟩
          refine ⟨hlive,hen.1,hen.2,fun h221 => ?_,fun h224 => ?_⟩
          · rw [← challengePast (replies lp₁ i') (replies lp₂ i') (fun m' hm' => hagr_n m' (hm'.trans_le h221))]
            exact hn.2.2.2.1 h221
          · rw [verdict12,← challengePast (replies lp₁ i') (replies lp₂ i') (fun m' hm' => hagr_n m' (by omega))]
            exact hn.2.2.2.2 h224
        · have hlive : live12 e (coinsAt e x₁) lp₁ i' :=
            ⟨hn.1.1,fun j' hlt => by rw [verdict12,hrep_j j' hlt]; exact hn.1.2 j' hlt⟩
          have hen := enabledPast e (replies lp₁ i') (replies lp₂ i') n' n' le_rfl hagr_n ⟨hn.2.1,hn.2.2.1⟩
          refine ⟨hlive,hen.1,hen.2,fun h221 => ?_,fun h224 => ?_⟩
          · rw [challengePast (replies lp₁ i') (replies lp₂ i') (fun m' hm' => hagr_n m' (hm'.trans_le h221))]
            exact hn.2.2.2.1 h221
          · rw [verdict12,challengePast (replies lp₁ i') (replies lp₂ i') (fun m' hm' => hagr_n m' (by omega))]
            exact hn.2.2.2.2 h224
      refine ⟨?_,?_⟩
      · intro ev hlt hnd
        by_cases hlt' : time ev < k
        · exact ihA ev hlt' hnd
        · have hev : time ev = k := by omega
          have hrec₁ := hrep₁.2.2.2.2.2 ev (by omega)
          have hrec₂ := hrep₂.2.2.2.2.2 ev (by omega)
          simp only [if_neg hnd,if_neg ((hdl ev).not.mp hnd)] at hrec₁ hrec₂
          have his_eq : (nextNK e c (coinsAt e x₁) (fun j' => if time j' < time ev then l₁ j' else none) ev).isSome =
              (nextNK e c (coinsAt e x₂) (fun j' => if time j' < time ev then l₂ j' else none) ev).isSome := by
            rcases ev with ⟨⟨i,t⟩,v⟩ | ⟨i,m⟩
            · have hne := hneed_eq (treeAt i t v) hev i (whenTree t)
                (fun m' hm' => priorRead i m' (treeAt i t v) (Or.inr ⟨rfl,hm'⟩))
                (fun j' hj' m' => priorRead j' m' (treeAt i t v) (Or.inl hj'))
              change (if neededNK e (coinsAt e x₁) (fun j' => if time j' < time (treeAt i t v) then l₁ j' else none) i (whenTree t) then some _ else none).isSome =
                (if neededNK e (coinsAt e x₂) (fun j' => if time j' < time (treeAt i t v) then l₂ j' else none) i (whenTree t) then some _ else none).isSome
              by_cases hn : neededNK e (coinsAt e x₁) (fun j' => if time j' < time (treeAt i t v) then l₁ j' else none) i (whenTree t)
              · rw [if_pos hn,if_pos (hne.mp hn)]; simp only [Option.isSome_some]
              · rw [if_neg hn,if_neg (fun h' => hn (hne.mpr h'))]
            · have hne := hneed_eq (readAt i m) hev i m.val
                (fun m' hm' => priorRead i m' (readAt i m) (Or.inr ⟨rfl,hm'⟩))
                (fun j' hj' m' => priorRead j' m' (readAt i m) (Or.inl hj'))
              change (if neededNK e (coinsAt e x₁) (fun j' => if time j' < time (readAt i m) then l₁ j' else none) i m.val then Online.transcript e c (coinsAt e x₁) (fun j' => if time j' < time (readAt i m) then l₁ j' else none) i m else none).isSome =
                (if neededNK e (coinsAt e x₂) (fun j' => if time j' < time (readAt i m) then l₂ j' else none) i m.val then Online.transcript e c (coinsAt e x₂) (fun j' => if time j' < time (readAt i m) then l₂ j' else none) i m else none).isSome
              by_cases hn : neededNK e (coinsAt e x₁) (fun j' => if time j' < time (readAt i m) then l₁ j' else none) i m.val
              · rw [if_pos hn,if_pos (hne.mp hn)]
                have hagr_m : agreeTo (replies (fun j' => if time j' < time (readAt i m) then l₁ j' else none) i)
                    (replies (fun j' => if time j' < time (readAt i m) then l₂ j' else none) i) m.val := by
                  intro m' hm'
                  change answer _ (readAt i m') = answer _ (readAt i m')
                  unfold answer
                  have hltm := priorRead i m' (readAt i m) (Or.inr ⟨rfl,hm'⟩)
                  simp only [if_pos hltm]
                  exact hread_eq (readAt i m) hev i m' hltm
                have hop := operation_agreeTo e _ _ m.val hagr_m
                unfold Online.transcript
                dsimp only
                rw [hop]
                cases operation (stops e (replies (fun j' => if time j' < time (readAt i m) then l₂ j' else none) i)) m.val <;>
                  simp only [Option.isSome_some,Option.isSome_none,Option.isSome_map]
              · rw [if_neg hn,if_neg (fun h' => hn (hne.mpr h'))]
          unfold answer
          rw [hrec₁,hrec₂]
          cases hu₁ : nextNK e c (coinsAt e x₁) (fun j' => if time j' < time ev then l₁ j' else none) ev with
          | none =>
            rw [hu₁] at his_eq
            cases hu₂ : nextNK e c (coinsAt e x₂) (fun j' => if time j' < time ev then l₂ j' else none) ev with
            | none => rfl
            | some _ => rw [hu₂] at his_eq; cases his_eq
          | some _ =>
            rw [hu₁] at his_eq
            cases hu₂ : nextNK e c (coinsAt e x₂) (fun j' => if time j' < time ev then l₂ j' else none) ev with
            | none => rw [hu₂] at his_eq; cases his_eq
            | some _ => simp only [Option.map_some,Option.getD_some,hslot ev hnd]
      · intro i t u hlt
        by_cases hlt' : time (treeAt i t (vertex (.inl u))) < k
        · exact ihL i t u hlt'
        · have hev : time (treeAt i t (vertex (.inl u))) = k := by omega
          have hrec₁ := hrep₁.2.2.2.2.2 (treeAt i t (vertex (.inl u))) (by omega)
          have hrec₂ := hrep₂.2.2.2.2.2 (treeAt i t (vertex (.inl u))) (by omega)
          rw [hrec₁,hrec₂,Option.map_map,Option.map_map]
          have hne := hneed_eq (treeAt i t (vertex (.inl u))) hev i (whenTree t)
            (fun m' hm' => priorRead i m' (treeAt i t (vertex (.inl u))) (Or.inr ⟨rfl,hm'⟩))
            (fun j' hj' m' => priorRead j' m' (treeAt i t (vertex (.inl u))) (Or.inl hj'))
          have hcomp : ∀ (f : Bytes → Digest), ((Prod.fst : Bytes × Digest → Bytes) ∘ fun k => (k,f k)) = id :=
            fun _ => rfl
          rw [hcomp,hcomp,Option.map_id]
          dsimp only [id]
          change (if neededNK e (coinsAt e x₁) (fun j' => if time j' < time (treeAt i t (vertex (.inl u))) then l₁ j' else none) i (whenTree t) then some (treeKey c (coinsAt e x₁) _ (i,t) (vertex (.inl u))) else none) =
            (if neededNK e (coinsAt e x₂) (fun j' => if time j' < time (treeAt i t (vertex (.inl u))) then l₂ j' else none) i (whenTree t) then some (treeKey c (coinsAt e x₂) _ (i,t) (vertex (.inl u))) else none)
          by_cases hn : neededNK e (coinsAt e x₁) (fun j' => if time j' < time (treeAt i t (vertex (.inl u))) then l₁ j' else none) i (whenTree t)
          · rw [if_pos hn,if_pos (hne.mp hn)]
            apply congrArg some
            have hreps : replies (fun j' => if time j' < time (treeAt i t (vertex (.inl u))) then l₁ j' else none) i =
                replies (fun j' => if time j' < time (treeAt i t (vertex (.inl u))) then l₂ j' else none) i := by
              funext m'
              change answer _ (readAt i m') = answer _ (readAt i m')
              unfold answer
              dsimp only
              by_cases hltm : time (readAt i m') < time (treeAt i t (vertex (.inl u)))
              · rw [if_pos hltm,if_pos hltm]
                exact hread_eq (treeAt i t (vertex (.inl u))) hev i m' hltm
              · rw [if_neg hltm,if_neg hltm]
            simp only [treeKey,Equiv.symm_apply_apply,hw,hreps]
          · rw [if_neg hn,if_neg (fun h' => hn (hne.mpr h'))]
  obtain ⟨hA,hL⟩ := hmain (8 * widthAttempt) le_rfl
  exact ⟨fun ev => hA ev (Online.order ev).isLt,fun i t u => hL i t u (Online.order _).isLt⟩

theorem leafKeyOfNK_origin2 (R : Finset Bytes) (e : Fin orderF ≃ F) (c : Request) (x : AllWords)
    (inj : Function.Injective x) (all : complete R)
    (i : Fin 8) (t : Fin 3) (u : Leaf) {b : Bytes}
    (hb : leafKeyOfNK R e c x (treeAt i t (vertex (.inl u))) = some b) :
    origin2 x b (treeAt i t (vertex (.inl u))) ∧ capKey b := by
  have hrep := replayDeepNK R e c start x inj all (deepClearNK_start e x)
  unfold leafKeyOfNK at hb
  cases hl : (replaySlotsNK R e c (coinsAt e x) (8 * widthAttempt) Online.order.symm (fun _ => none) start (x ∘ Online.reserve)).1
      (treeAt i t (vertex (.inl u))) with
  | none => rw [hl] at hb; cases hb
  | some kv =>
    rw [hl,Option.map_some] at hb
    obtain rfl := Option.some.inj hb
    rcases hrep.2.2.1 (treeAt i t (vertex (.inl u))) kv.1 kv.2 (Online.order _).isLt hl with ⟨ho,_,_⟩ | ⟨hb',_⟩
    · refine ⟨ho,?_⟩
      simp only [origin2,treeAt,Equiv.symm_apply_apply] at ho
      unfold capKey; omega
    · obtain ⟨i',t',q',heq,_⟩ := hb'
      have hv := vertex.injective (Prod.mk.inj (Sum.inl.inj heq)).2
      cases hv

#print axioms stoppedDecisionNK
#print axioms replayDeepNK
#print axioms replay_leafKey_eqNK
#print axioms leafKeyOfNK_origin2
end V2.NKWallet.Join.ReplayDeepNK
