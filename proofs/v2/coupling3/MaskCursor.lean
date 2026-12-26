import Window
import MaskOrder
import CounterBridge

noncomputable section
namespace V2.Coupling.Mask
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine3 ProverRefine4 ZK3.Hybrid.Lazy
open Forest.Derivation.Extended.Schedule PrivateDraws
open aspis_prover.state_only_hiding
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 550000

variable (H : MultiRho3.Hash) (d : Digest)
local notation "O" => (block ∘ H)

def digestAt (k : ℕ) := H (legacy ++ octets d ++ ProverRefine2.le64 k)
def pairs (i : Fin 21345) : Pair := fun j => digestAt H d (2*i.val+j.val)
def rest (pos : ℕ) : Route.Stream := fun j => Route.flatten (pairs H d) (pos+j)

theorem refill (c : U64) :
    maskExpanderBlockSpec O (block d) c = block (digestAt H d c.val) := by
  have dom : ProverRefine2.bytes MASK_EXPAND_DOMAIN.val = legacy := by
    rw [mask_expand_domain_eq]; rfl
  rw [maskExpanderBlockSpec,key_three]
  simp only [Array.val_to_slice,dom,← octets_value,roundtrip,u64_word_bytes]
  rfl

theorem atWord (k : ℕ) (j : Fin 8) (pos : ℕ)
    (addr : pos = 8*k+j.val) (bounds : pos < 16*21345) :
    rest H d pos 0 = blockLowWords (block (digestAt H d k)) j := by
  let i : Fin 21345 := ⟨k/2,by omega⟩
  let u : Fin 2 := ⟨k%2,by omega⟩
  have eq : pos = 16*i.val+(finProdFinEquiv (u,j)).val := by
    change pos = 16*(k/2)+(j.val + 8*(k%2))
    omega
  have pair : pairs H d i u = digestAt H d k := by
    unfold pairs
    rw [show 2*i.val+u.val = k from Nat.div_add_mod k 2]
  rw [rest,Nat.add_zero,eq,Route.flattenAt]
  apply Fin.ext
  rw [PrivateDraws.low,pair]
  simp only [blockLowWords]
  rw [← limbs,roundtrip]; rfl

structure Cursor (s : Expander) (pos : ℕ) : Prop where
  seed : s.seed = block d
  bound : s.word.val ≤ 8
  loc : s.counter.val*8 + s.word.val = pos+8
  data : s.word.val < 8 → s.block = block (digestAt H d (s.counter.val-1))

theorem initial : Cursor H d (start (block d)) 0 :=
  ⟨rfl,by change 8 ≤ 8; omega,rfl,by change 8 < 8 → _; omega⟩

theorem step (s : Expander) (pos : ℕ) (cur : Cursor H d s pos) (bound : pos < 16*21345) :
    ∃ w t, SeedExpander.next_word (pureDigest32 O) s = .ok (w,t) ∧
      (w &&& 2147483647#u32).val = (rest H d pos 0).val ∧ Cursor H d t (pos+1) := by
  obtain ⟨c,b,i,st⟩ : ∃ c b i, stepBlock O s = (c,b,i) := ⟨_,_,_,rfl⟩
  have loc := cur.loc
  have small := cur.bound
  have info : i.val < 8 ∧ c.val*8+i.val = pos+8 ∧
      b = block (digestAt H d (c.val-1)) := by
    unfold stepBlock at st
    split at st
    · rename_i he
      have e : s.word.val = 8 := congrArg UScalar.val he
      cases st
      have inc : (core.num.U64.wrapping_add s.counter 1#u64).val = s.counter.val+1 := by
        change (U64.wrapping_add s.counter 1#u64).val = _
        rw [U64.wrapping_add_val_eq,UScalar.size_def]
        exact Nat.mod_eq_of_lt (by change s.counter.val+1 < 2^64; omega)
      rw [cur.seed,refill,inc,Nat.add_sub_cancel]
      change 0 < 8 ∧ (s.counter.val+1)*8+0 = pos+8 ∧ _
      exact ⟨by decide,by omega,rfl⟩
    · rename_i he
      have ne : s.word.val ≠ 8 := fun e => he (UScalar.val_eq_imp _ _ e)
      cases st
      exact ⟨by omega,loc,cur.data (by omega)⟩
  obtain ⟨hi,hc,hb⟩ := info
  obtain ⟨w,hw,hval⟩ := next O s c b i st hi
  have inc : (i.wrapping_add 1#usize).val = i.val+1 := by
    rw [Usize.wrapping_add_val_eq,UScalar.size_def]
    exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change i.val+1 ≤ _; omega))
  refine ⟨w,_,hw,?_,cur.seed,?_,?_,fun _ => hb⟩
  · rw [hval,hb,atWord H d (c.val-1) ⟨i.val,hi⟩ pos (by dsimp; omega) bound]
  · dsimp only; omega
  · dsimp only; omega

#print axioms step
end V2.Coupling.Mask
