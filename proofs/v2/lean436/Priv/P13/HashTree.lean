import Priv.P13.Origin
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

variable (e : Fin orderF ≃ F) (w : Coins) (x : AllWords) (c : Request) (l : Log)

def labels (r : ℕ) :=
  ∀ j, rank j < r → beforeGuard j → active e w l j → answer l j = x (Online.slot j)
def salts := ∀ t j, w.salt t j = x (treeSlot (t,.inl j))
def stepOK (j : Event) :=
  (next e c w l j = none ∧ ¬active e w l j) ∨
  ∃ k, next e c w l j = some k ∧ origin x k j

theorem neededIff (m : ℕ) (h : m ≤ 220) :
    needed e w l 0 m ↔ w.ok 0 = true ∧ enabled e (replies l 0) m := by
  simp only [needed,live,enabled,trigger,show ¬221 ≤ m by omega,show ¬224 ≤ m by omega,
    Fin.not_lt_zero,false_implies,forall_const,and_true]

attribute [local irreducible] digest octet
theorem treeStep (t : Fin 3) (v : Vertex) (salt : salts w x) (earlyV : beforeGuard (twig t v))
    (past : labels e w x l (rank (twig t v))) : stepOK e w x c l (twig t v) := by
  unfold salts at salt
  have n := neededIff e w l (whenTree t) (by unfold whenTree; split <;> decide)
  by_cases gate : needed e w l 0 (whenTree t)
  · right
    refine ⟨treeKey c w l (0,t) v,if_pos gate,?_⟩
    obtain ⟨a,rfl⟩ := vertex.surjective v
    rcases a with u|q
    · simp only [origin,twig,treeKey,Equiv.symm_apply_apply,salt]
      let b : Bytes := [0x10,tag (0,t)] ++
        List.ofFn (leafBytes c.arithmetic (w.expansion 0) (replies l 0) (0,t) u)
      let d := x (treeSlot ((0,t),.inl u))
      have len : (b ++ octets d).length = b.length+32 := by simp only [List.length_append,octets,List.length_ofFn]
      refine ⟨?_,?_⟩
      · simp only [List.length_append,List.length_cons,List.length_nil,List.length_ofFn,
          octets]; unfold Forest.width; split <;> decide
      · change digest (b ++ octets d) ((b ++ octets d).length-32) = d
        rw [len,Nat.add_sub_cancel]
        simpa only [List.append_nil] using Forest.recover b [] d
    · have lt : rank (twig t (left q)) < rank (twig t (vertex (.inr q))) := by
        rw [treeTime,treeTime]
        have eq : (vertex (.inr q)).val = q.val := rfl
        have h : q.val < 2097151 := q.isLt
        simp only [eq,left]; omega
      have on : active e w l (twig t (left q)) :=
        ⟨(n.mp gate).1,(n.mp gate).2,fun bad => False.elim (Bool.false_ne_true bad)⟩
      have eq := past _ lt (lt.le.trans earlyV) on
      simp only [origin,twig,Equiv.symm_apply_apply,Online.parent]
      refine ⟨by simp [branch,octets],rfl,?_⟩
      exact (Exchange.pieces _ _).1.trans eq
  · left
    exact ⟨if_neg gate,fun a => gate (n.mpr ⟨a.1,a.2.1⟩)⟩
#print axioms neededIff
#print axioms treeStep
end TrialHash
end V2.ZK.Campaign.Seeded.Online.Wire
