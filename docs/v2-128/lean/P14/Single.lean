import P14.Active
noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open PMF Sound Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest Honest Deferred
open Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 512
set_option maxHeartbeats 600000
namespace Joint
open Sound.RO.Exchange.Strict.Sequential
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩


open TrialHash
variable (e : Fin orderF ≃ F) (R : Finset Bytes) (c : Request) (h : Store)
local notation "μ" => uniformOfFintype AllWords

def hit (b : Bucket) (x : AllWords) :=
  firstProof (serialise (runPayment R e c h x).1) = true ∧ question b x

theorem paddingUsed (b : Bucket) (x : AllWords) (a : hit e R c h b x) :
    let l := (replaySlots R e c (coinsAt e x) _ order.symm (fun _ => none) h (x ∘ reserve)).1
    ∃ j k, (∀ s, ¬disclose 0 s (bottom 0 j)) ∧
      next e c (coinsAt e x) l (bottom 0 j) = some (query b k) := by
  intro l
  obtain ⟨first,j,k,eq⟩ := a
  refine ⟨j,k,privateLeaf j,?_⟩
  change firstProof (serialise (finish e (coinsAt e x) l)) = true at first
  rw [firstResult] at first
  rw [paddingKey e c _ _ _ _ (caseOfSuccess e _ _ first),eq]
  rfl

theorem changeBit (S : Finset Bytes) (all : complete R) (past : coversStore S h)
    (x : AllWords) (good : ∀ i, ¬bad S i x) :
    firstProof (serialise (runPayment R e c h x).1) = success (TrialHash.reference e x) := by
  have inj : Function.Injective x := fun i j eq => by_contra fun ne => good (i,.inl j) ⟨ne,eq⟩
  have free : TrialHash.clearAt x h 0 := by
    intro i k _ _ label
    apply past
    intro mem
    obtain ⟨j,u,eq⟩ := (TrialHash.pinned x k i label).2
    exact good (j,.inr (⟨k,mem⟩,u)) eq
  have eq : attempt e R c h x = TrialHash.reference e x := by
    unfold attempt TrialHash.reference
    split
    next ok =>
      have ok' : (material e (alloc x).1.1).ok 0 = true := ok
      rw [compareFirst e R c h _ x ok' inj all free]
      rfl
    · rfl
  have bit := matchesBit e R c h x
  rw [eq] at bit
  have inj (a b : Bool) (eq : PMF.pure a = PMF.pure b) : a = b := by
    have u := congrArg PMF.support eq
    simpa using u
  exact inj _ _ bit

def floorHit : ℝ := 1414107/2^160

attribute [local irreducible] runPayment question
theorem perPayment (S : Finset Bytes) (all : complete R) (past : coversStore S h)
    (size : S.card ≤ 2^48) (b : Bucket)
    (popular : 1414108 / 2^160 ≤ chance μ (fun x => firstOK e x ∧ question b x)) :
    floorHit ≤ chance μ (hit e R c h b) := by
  have count : Fintype.card (Failure S) = internal*(internal+S.card*6) := by
    unfold Failure
    rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,
      Fintype.card_fin,Fintype.card_fin]
  have rare : chance μ (fun x => ∃ i, bad S i x) ≤ 1/2^160 := by
    refine (coverMean _ _ (bad S) (fun _ => id) _ (atomBound S)).trans ?_
    rw [count]
    have le : (S.card:ℝ) ≤ 2^48 := by exact_mod_cast size
    unfold internal radix
    push_cast
    linarith only [le]
  have z := subdivide μ (bad := fun x => firstOK e x ∧ question b x)
    (left := hit e R c h b) (fun x p => or_iff_not_imp_right.mpr fun no =>
      ⟨(changeBit e R c h S all past x (not_exists.mp no)).trans p.1,p.2⟩) le_rfl rare
  unfold floorHit
  linarith only [z,popular]

theorem growth (w : Coins) (m : ℕ) (p : Fin m → Event) (l : Log)
    (y : Labels m radix) (S : Finset Bytes) (past : coversStore S h) :
    ∃ T, coversStore T (replaySlots R e c w m p l h y).2 ∧ T.card ≤ S.card + m := by
  induction m generalizing h S l with
  | zero => exact ⟨S,past,by simp⟩
  | succ m ih =>
    rw [replaySlots]
    let k := askKey c (next e c w l (p 0))
    obtain ⟨T,a,u⟩ := ih (if (next e c w l (p 0)).isSome then save R h k (y 0) else h)
      (Fin.tail p) (record l (p 0) (next e c w l (p 0)) (response R h k (y 0))) (Fin.tail y) (insert k S) (by
      intro d hd
      rw [Finset.mem_insert,not_or] at hd
      split
      · rw [save,Function.update_of_ne hd.1,past _ hd.2]
      · exact past _ hd.2)
    have := Finset.card_insert_le k S
    exact ⟨T,a,by omega⟩

end Joint
end V2.ZK.Campaign.Seeded.Online.Wire
