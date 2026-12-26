import Priv.P13.Gate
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
namespace TrialHash
open Sound.RO.Exchange.Strict.Sequential
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

def rank (j : Event) := (order j).val
def call (m : Fin 245) : Event := .inr (0,m)
def twig (t : Fin 3) (v : Vertex) : Event := .inl ((0,t),v)
def whenTree (t : Fin 3) := if t = 2 then 200 else 0
def beforeGuard (b : Event) := rank b ≤ rank (call 220)
theorem callTime (m : Fin 245) :
    rank (call m) = (if m.val < 13 then 1 else if m.val < 200 then 2 else 3)*4194303+m.val := by
  change _ + widthAttempt*0 = _
  rw [mul_zero,add_zero]; rfl
theorem treeTime (t : Fin 3) (v : Vertex) : rank (twig t v) =
    t.val*4194303 + (if t = 0 then 0 else if t = 1 then 13 else 200) + (4194302-v.val) := by
  change _ + widthAttempt*0 = _
  rw [mul_zero,add_zero]; rfl
theorem earlierCall (j k : Fin 245) : rank (call j) < rank (call k) ↔ j < k := by
  rw [callTime,callTime]; split_ifs <;> omega
theorem earlierTree (m : Fin 245) (t : Fin 3) (v : Vertex) (lt : m.val < whenTree t) :
    rank (call m) < rank (twig t v) := by
  simp only [whenTree] at lt
  split at lt
  · subst t
    rw [callTime,treeTime]
    simp only [show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,if_false]
    change _ < 2*4194303+200+(4194302-v.val)
    split_ifs <;> omega
  · omega

theorem early (j : Event) (b : beforeGuard j) :
    (∃ t v, j = twig t v) ∨ ∃ m, j = call m ∧ m.val ≤ 220 := by
  unfold beforeGuard at b
  rw [callTime] at b
  change rank j ≤ 3*4194303+220 at b
  have eq : rank j = (tick j).2.val + 12583154*(tick j).1.val := rfl
  rw [eq] at b
  rcases j with ⟨⟨i,t⟩,v⟩|⟨i,m⟩
  · have h : i.val = 0 := by change _ + 12583154*i.val ≤ _ at b; omega
    exact .inl ⟨t,v,by rw [show i = 0 from Fin.ext h]; rfl⟩
  · have h : i.val = 0 := by change _ + 12583154*i.val ≤ _ at b; omega
    rw [show i = 0 from Fin.ext h] at b ⊢
    refine .inr ⟨m,rfl,?_⟩
    change rank (call m) ≤ 3*4194303+220 at b
    rw [callTime] at b
    split_ifs at b <;> omega

variable (e : Fin orderF ≃ F) (w : Coins)
def stage : Event → ℕ
  | .inl (t,_) => whenTree t.2
  | .inr (_,m) => m.val
def active (l : Log) (b : Event) := w.ok 0 = true ∧ enabled e (replies l 0) (stage b) ∧
  (b.isRight = true → openSlot e (replies l 0) (stage b))

theorem stable (l s : Log) (b : Event)
    (same : ∀ j, rank j < rank b → l j = s j)
    (a : active e w s b) (ok : beforeGuard b) : active e w l b := by
  have agree : agreeTo (replies l 0) (replies s 0) (stage b) := by
    intro k hk
    have lt : rank (call k) < rank b := by
      rcases early b ok with ⟨t,v,rfl⟩|⟨m,rfl,_⟩
      · exact earlierTree _ _ _ hk
      · exact (earlierCall _ _).mpr hk
    exact congrArg (fun v : Option (Bytes × Digest) => (v.map Prod.snd).getD 0) (same _ lt)
  exact ⟨a.1,enabledPast e _ _ _ _ le_rfl agree a.2.1,fun h => openPast e _ _ _ agree (a.2.2 h)⟩

theorem parentOpen (s : Stops) (m : ℕ) (lt : m ≤ 220)
    (a : operation s m ≠ .skip) : operation s (parentAt s m) ≠ .skip := by
  by_cases h : m ≤ 206
  · apply alwaysOpen <;> unfold parentAt <;> split_ifs <;>
      first | (unfold beginAt; split_ifs <;> omega) |
        (unfold middleAt; split_ifs <;> omega) | (unfold endAt; split_ifs <;> omega)
  let u := 204+2*((m-205)/2)
  have le : (m-205)/2 ≤ s.scan.val := by
    simp (disch := omega) only [operation,if_neg,dif_neg,if_pos] at a
    split at a <;> first | assumption | contradiction
  have eu : parentAt s m = u := by
    simp (disch := omega) only [parentAt,endAt,if_neg,if_pos,u]
  have hi : 205 ≤ u ∧ u < 221 ∧ (u-205)/2 ≤ s.scan.val := by unfold u; omega
  rw [eu]
  simp (disch := omega) only [operation,if_neg,dif_neg,if_pos]
  exact nofun
#print axioms callTime
#print axioms treeTime
#print axioms earlierCall
#print axioms earlierTree
#print axioms early
#print axioms stable
#print axioms parentOpen
end TrialHash
end V2.ZK.Campaign.Seeded.Online.Wire
