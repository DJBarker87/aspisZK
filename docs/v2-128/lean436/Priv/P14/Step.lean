import Priv.P14.Frames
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
open TrialHash
open Sound.RO.Exchange.Strict.Sequential
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

local instance : NeZero (2*N-1) := ⟨by decide⟩
variable (e : Fin orderF ≃ F) (w : Coins) (x : AllWords) (c : Request) (l : Log)

def labels (r : ℕ) :=
  ∀ j, time j < r → active e w l j → answer l j = x (Online.slot j)

def stepOK (j : Event) :=
  (next e c w l j = none ∧ ¬active e w l j) ∨
  ∃ k, next e c w l j = some k ∧ origin x k j

attribute [local irreducible] digest octet
theorem treeStep (i : Fin 8) (t : Fin 3) (v : Vertex) (salt : salts w x)
    (past : labels e w x l (time (treeAt i t v))) : stepOK e w x c l (treeAt i t v) := by
  unfold salts at salt
  by_cases gate : needed e w l i (whenTree t)
  · right
    refine ⟨treeKey c w l (i,t) v,if_pos gate,?_⟩
    obtain ⟨a,rfl⟩ := vertex.surjective v
    rcases a with u|q
    · simp only [origin,treeAt,treeKey,Equiv.symm_apply_apply,salt]
      let b : Bytes := [0x10,tag (i,t)] ++
        List.ofFn (leafBytes c.arithmetic (w.expansion i) (replies l i) (i,t) u)
      let d := x (treeSlot ((i,t),.inl u))
      have len : (b ++ octets d).length = b.length+32 := by simp only [List.length_append,octets,List.length_ofFn]
      refine ⟨?_,?_⟩
      · simp only [List.length_append,List.length_cons,List.length_nil,List.length_ofFn,
          octets]; unfold Forest.width; split <;> decide
      · change digest (b ++ octets d) ((b ++ octets d).length-32) = d
        rw [len,Nat.add_sub_cancel]
        simpa only [List.append_nil] using Forest.recover b [] d
    · have lt : time (treeAt i t (left q)) < time (treeAt i t (vertex (.inr q))) := by
        rw [treeTime,treeTime]
        have eq : (vertex (.inr q)).val = q.val := rfl
        have h : q.val < 2097151 := q.isLt
        simp only [eq,left]; omega
      have on : active e w l (treeAt i t (left q)) :=
        ⟨gate,fun bad => False.elim (Bool.false_ne_true bad)⟩
      have eq := past _ lt on
      simp only [origin,treeAt,Equiv.symm_apply_apply,Online.parent]
      refine ⟨by simp [branch,octets],rfl,?_⟩
      exact (Exchange.pieces _ _).1.trans eq
  · left
    exact ⟨if_neg gate,fun a => gate a.1⟩
def source (i : Fin 8) (s : Stops) (m : Fin 245) :=
  if h : m.val = 0 then treeAt i 0 0 else readAt i ⟨parentAt s m.val,(backwards s _ h).trans m.isLt⟩

theorem callStep (i : Fin 8) (m : Fin 245) (past : labels e w x l (time (readAt i m))) :
    stepOK e w x c l (readAt i m) := by
  let y := replies l i
  let s := stops e y
  by_cases g : needed e w l i m.val
  · have eq : next e c w l (readAt i m) = pack c w l i (answer l (source i s m)) (operation s m.val) := by
      rw [readAt,next,if_pos g,transcript]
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
          refine ⟨by rw [mz,treeTime,readTime]; simp, earlier e w l i 0 _ (Nat.zero_le _) g,
            fun h => False.elim (Bool.false_ne_true h)⟩
        next nz =>
          have h := backwards s _ nz
          exact ⟨priorRead i _ (readAt i m) (.inr ⟨rfl,h⟩),earlier e w l i _ _ h.le g,
            fun _ => parentUsed s m.val on⟩
      have label := past _ prev.1 prev.2
      have pr (nz : m.val ≠ 0) : ∃ j, source i s m = readAt i j ∧ j.val = parentAt s m.val := by
        rw [source,dif_neg nz]; exact ⟨_,rfl,rfl⟩
      obtain ⟨k,hk,mark⟩ := frameOK c w l i x m s _ pr which on
      exact .inr ⟨k,eq.trans (by rw [label,hk]),mark⟩
    · have skip : operation s m.val = .skip := not_not.mp on
      exact .inl ⟨eq.trans (by rw [skip]; rfl),fun a => on (a.2 rfl)⟩
  · exact .inl ⟨if_neg g,fun a => g a.1⟩

theorem nextStep (j : Event) (salt : salts w x)
    (past : labels e w x l (time j)) : stepOK e w x c l j := by
  rcases j with ⟨⟨i,t⟩,v⟩|⟨i,m⟩
  · exact treeStep e w x c l i t v salt past
  · exact callStep e w x c l i m past
end Joint
end V2.ZK.Campaign.Seeded.Online.Wire
