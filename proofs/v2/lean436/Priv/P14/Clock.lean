import Priv.P13.Prefix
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
def attemptOf (j : Event) := (tick j).1
def readAt (i : Fin 8) (m : Fin 245) : Event := .inr (i,m)
def treeAt (i : Fin 8) (t : Fin 3) (v : Vertex) : Event := .inl ((i,t),v)
def time (j : Event) := (order j).val
def step : Event → ℕ
  | .inl (t,_) => if t.2 = 2 then 200 else 0
  | .inr (_,m) => m.val

theorem readTime (i : Fin 8) (m : Fin 245) : time (readAt i m) =
    (if m.val < 13 then 1 else if m.val < 200 then 2 else 3)*4194303+m.val + 12583154*i.val := rfl
theorem treeTime (i : Fin 8) (t : Fin 3) (v : Vertex) : time (treeAt i t v) =
    t.val*4194303 + (if t = 0 then 0 else if t = 1 then 13 else 200) +
      (4194302-v.val) + 12583154*i.val := rfl

theorem priorRead (i : Fin 8) (k : Fin 245) (b : Event)
    (h : i < attemptOf b ∨ (i = attemptOf b ∧ k.val < step b)) :
    time (readAt i k) < time b := by
  rcases h with h|⟨rfl,h⟩
  · have lt : (tick (readAt i k)).2.val < 12583154 := (tick (readAt i k)).2.isLt
    change i.val < (tick b).1.val at h
    change (tick (readAt i k)).2.val + 12583154*i.val < (tick b).2.val + 12583154*(tick b).1.val
    omega
  · rcases b with ⟨⟨u,t⟩,v⟩|⟨u,m⟩
    · change k.val < (if t = 2 then 200 else 0) at h
      split at h
      · subst t
        change time (readAt u k) < time (treeAt u 2 v)
        rw [readTime,treeTime]
        simp only [show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,if_false]
        change _ < 2*4194303+200+(4194302-v.val)+12583154*u.val
        split_ifs <;> omega
      · omega
    · change k.val < m.val at h
      change time (readAt u k) < time (readAt u m)
      rw [readTime,readTime]
      split_ifs <;> omega

theorem challengePast (x y : Prefix) (eq : agreeTo x y 221) : challenges x = challenges y := by
  have h : x ∘ number = y ∘ number := by
    funext j
    apply eq
    rcases j with ⟨i,k⟩|k|k <;> simp only [number] <;> first | omega | have := ordinaryRange k; omega
  rw [challenges,challenges,h]

variable (e : Fin orderF ≃ F) (w : Coins)
def active (l : Log) (b : Event) :=
  needed e w l (attemptOf b) (step b) ∧
  (b.isRight = true → openSlot e (replies l (attemptOf b)) (step b))

theorem earlier (l : Log) (i : Fin 8) (m n : ℕ) (h : m ≤ n)
    (a : needed e w l i n) : needed e w l i m :=
  ⟨a.1,fun j z => a.2.1 j (z.trans h),fun z => a.2.2.1 (z.trans h),
    fun z => a.2.2.2.1 (z.trans h),fun z => a.2.2.2.2 (z.trans h)⟩

theorem stable (l s : Log) (b : Event) (same : ∀ j, time j < time b → l j = s j)
    (a : active e w s b) : active e w l b := by
  have old (i : Fin 8) (k : Fin 245)
      (h : i < attemptOf b ∨ (i = attemptOf b ∧ k.val < step b)) :
      replies l i k = replies s i k :=
    congrArg (fun v : Option (Bytes × Digest) => (v.map Prod.snd).getD 0)
      (same _ (priorRead i k b h))
  have eq : agreeTo (replies l (attemptOf b)) (replies s (attemptOf b)) (step b) :=
    fun k h => old _ k (.inr ⟨rfl,h⟩)
  have ready := enabledPast e _ _ _ _ le_rfl eq ⟨a.1.2.1,a.1.2.2.1⟩
  have late (h : 221 ≤ step b) := challengePast _ _ (fun k hk => eq k (hk.trans_le h))
  refine ⟨⟨⟨a.1.1.1,?_⟩,ready.1,ready.2,?_,?_⟩,fun h => openPast e _ _ _ eq (a.2 h)⟩
  · intro j hj
    rw [verdict,show replies l j = replies s j from funext fun k => old j k (.inl hj)]
    exact a.1.1.2 j hj
  · intro h; rw [late h]; exact a.1.2.2.2.1 h
  · intro h; rw [verdict,late (by omega)]; exact a.1.2.2.2.2 h

theorem parentUsed (s : Stops) (m : ℕ) (on : operation s m ≠ .skip) :
    operation s (parentAt s m) ≠ .skip := by
  by_cases h : m ≤ 220
  · apply TrialHash.parentOpen s m h on
  by_cases z : m = 221
  · subst m
    have key : parentAt s 221 = 206 + 2*s.scan.val := rfl
    rw [key]
    simp (disch := omega) only [operation,if_neg,dif_neg,if_pos]
    exact nofun
  apply alwaysOpen <;> unfold parentAt <;> split_ifs <;> (try omega) <;>
    unfold endAt <;> split_ifs <;> omega

end Joint
end V2.ZK.Campaign.Seeded.Online.Wire
