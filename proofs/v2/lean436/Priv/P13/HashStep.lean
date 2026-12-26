import Priv.P13.Frames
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

local instance : NeZero (2*N-1) := ⟨by decide⟩
variable (e : Fin orderF ≃ F) (w : Coins) (x : AllWords) (c : Request) (l : Log)

def source (s : Stops) (m : Fin 245) :=
  if h : m.val = 0 then twig 0 0 else call ⟨parentAt s m.val,(backwards s _ h).trans m.isLt⟩

theorem callStep (m : Fin 245) (lt : m.val ≤ 220) (past : labels e w x l (rank (call m))) :
    stepOK e w x c l (call m) := by
  let y := replies l 0
  let s := stops e y
  by_cases g : needed e w l 0 m.val
  · have ga := (neededIff e w l _ lt).mp g
    have eq : next e c w l (call m) = pack c w l (answer l (source s m)) (operation s m.val) := by
      rw [call,next,if_pos g,transcript]
      dsimp only
      change _ = pack c w l (answer l (source (stops e (replies l 0)) m))
        (operation (stops e (replies l 0)) m.val)
      unfold source
      by_cases h : m.val = 0
      · rw [dif_pos h,dif_pos h]; cases operation (stops e (replies l 0)) m.val <;> rfl
      · rw [dif_neg h,dif_neg h]; cases operation (stops e (replies l 0)) m.val <;> rfl
    by_cases on : openSlot e y m.val
    · have b : beforeGuard (call m) :=
        le_of_not_gt fun h => (not_lt.mpr (show m ≤ (220 : Fin 245) from lt))
          ((earlierCall _ _).mp h)
      have prev : rank (source s m) < rank (call m) ∧ active e w l (source s m) := by
        unfold source
        split
        next zero =>
          have mz : m = 0 := Fin.ext zero
          refine ⟨by rw [mz,treeTime,callTime]; decide,ga.1,?_,fun h => False.elim (Bool.false_ne_true h)⟩
          exact enabledPast e y y 0 _ (Nat.zero_le _) (fun _ _ => rfl) ga.2
        next nz =>
          have h := backwards s _ nz
          exact ⟨(earlierCall _ _).mpr h,ga.1,enabledPast e y y _ _ h.le (fun _ _ => rfl) ga.2,
            fun _ => parentOpen s m.val lt on⟩
      have label := past _ prev.1 (prev.1.le.trans b) prev.2
      have pr (nz : m.val ≠ 0) : ∃ j, source s m = call j ∧ j.val = parentAt s m.val := by
        rw [source,dif_neg nz]; exact ⟨_,rfl,rfl⟩
      obtain ⟨k,hk,mark⟩ := frameOK c w l x m lt s _ pr on
      exact .inr ⟨k,eq.trans (by rw [label,hk]),mark⟩
    · have skip : operation s m.val = .skip := not_not.mp on
      exact .inl ⟨eq.trans (by rw [skip]; rfl),fun a => on (a.2.2 rfl)⟩
  · exact .inl ⟨if_neg g,fun a => g ((neededIff e w l _ lt).mpr ⟨a.1,a.2.1⟩)⟩

theorem nextStep (j : Event) (salt : salts w x) (ok : beforeGuard j)
    (past : labels e w x l (rank j)) : stepOK e w x c l j := by
  rcases early _ ok with ⟨t,v,rfl⟩|⟨m,rfl,lt⟩
  · exact treeStep e w x c l t v salt ok past
  · exact callStep e w x c l m lt past
#print axioms callStep
#print axioms nextStep
end TrialHash
end V2.ZK.Campaign.Seeded.Online.Wire
