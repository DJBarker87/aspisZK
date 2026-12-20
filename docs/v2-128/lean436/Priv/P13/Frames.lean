import Priv.P13.HashTree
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

theorem shapeOK (s : Stops) (m r : ℕ) (hm : m ≤ 220)
    (h : operation s m = .absorb r) : ∃ tag n, Exchange.shape r = some (tag,n) ∧ bytesIn r n = n := by
  have b : r ≤ 27 ∨ 30 ≤ r ∧ r ≤ 34 := by
    have loc := valid s ⟨m,by omega⟩
    change locates m _ (operation s m) at loc
    rw [h] at loc
    have z := loc.1
    unfold locateRow at z
    split_ifs at z <;> omega
  have check : ∀ i : Fin 35, i.val ≤ 27 ∨ 30 ≤ i.val →
      ((Exchange.shape i.val).map (fun (_,n) => decide (bytesIn i.val n = n))).getD false = true := by decide
  have ok := check ⟨r,by omega⟩ (by simp only; omega)
  simp only at ok
  cases eq : Exchange.shape r with
  | none => rw [eq] at ok; contradiction
  | some p =>
    rw [eq] at ok
    exact ⟨p.1,p.2,rfl,of_decide_eq_true ok⟩

variable (c : Request) (w : Coins) (l : Log)
theorem lengths (r n : ℕ) : (body c w l 0 r n).length = bytesIn r n := by
  have wd (j) : (words c w l 0 r j).length = j*4 := lengthOf _ 4 (fun _ => rfl)
  simp only [body,bytesIn,apply_ite List.length,List.length_append,octets,
    List.length_ofFn,List.length_replicate,wd]

def pack (d : Digest) : Op → Option Bytes
  | .start => some (initialKey c.publicInput ++ octets d)
  | .reseedAt => some (reseed ++ octets d)
  | .readAt z => some (octets d ++ z)
  | .absorb r => (Exchange.shape r).map fun (tag,n) =>
      octets d ++ [0,(160+r).toUInt8] ++ tag ++ le32 n ++ body c w l 0 r n
  | .skip => none

attribute [local irreducible] initialKey digest body
theorem frameOK (x : AllWords) (m : Fin 245) (hm : m.val ≤ 220)
    (s : Stops) (p : Event) (pr : m.val ≠ 0 → ∃ j, p = call j ∧ j.val = parentAt s m.val)
    (on : operation s m.val ≠ .skip) :
    ∃ k, pack c w l (x (Online.slot p)) (operation s m.val) = some k ∧ marked x k m := by
  let d := x (Online.slot p)
  have loc := valid s m
  cases h : operation s m.val <;> rw [h] at loc
  · refine ⟨_,rfl,.start,p,?_,?_,?_,loc⟩
    · simp only [extent,List.length_append,initLength,octets,List.length_ofFn]
    · intro bad
      simp only [List.length_append,initLength,octets,List.length_ofFn] at bad; omega
    · exact recoverOp c.publicInput ⟨[],[],s⟩ d .start _ rfl
  · refine ⟨_,rfl,.reseedAt,p,?_,?_,?_,loc⟩
    · simp only [extent,List.length_append,octets,List.length_ofFn]; rfl
    · exact fun _ => (by decide : (some (85 : UInt8)) ≠ some 82)
    · exact recoverOp c.publicInput ⟨[],[],s⟩ d .reseedAt _ rfl
  · rename_i r
    obtain ⟨tag,n,sh,sz⟩ := shapeOK s _ _ hm h
    let tail := [0,(160+r).toUInt8] ++ tag ++ le32 n ++ body c w l 0 r n
    have enc : pack c w l d (.absorb r) = some (octets d ++ tail) := by
      simp only [pack,sh,Option.map_some,tail,List.append_assoc]
    have len : extent (.absorb r) (octets d ++ tail).length := by
      simp only [extent,tail,List.length_append,octets,List.length_ofFn,List.length_cons,
        List.length_nil,le32,lengths,sz]
      convert shapeLen r tag n loc.2 sh using 1
      omega
    refine ⟨_,enc,.absorb r,p,len,fun bad => by have := (markSize _ _ len).2.2.2 bad; contradiction,
      Forest.recover [] tail d,loc.1,loc.2,?_⟩
    rw [List.getElem?_append_right (by simp [octets])]
    simp only [octets,List.length_ofFn]; rfl
  · rename_i z
    have nz : m.val ≠ 0 := by intro a; rw [a] at h; contradiction
    obtain ⟨j,rfl,eq⟩ := pr nz
    have ext : extent (.readAt z) (octets d ++ z).length :=
      rangeOf c.publicInput ⟨[],[],s⟩ d _ _ _ loc _ rfl
    refine ⟨_,rfl,.readAt z,_,ext,fun bad => by have := (markSize _ _ ext).2.2.2 bad; contradiction,
      Forest.recover [] z d,j,rfl,by rw [eq]; exact loc.1,?_⟩
    rw [← show (octets d).length = 32 from List.length_ofFn,List.drop_left]
  · contradiction
#print axioms shapeOK
#print axioms lengths
#print axioms frameOK
end TrialHash
end V2.ZK.Campaign.Seeded.Online.Wire
