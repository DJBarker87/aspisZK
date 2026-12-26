import Sampler13
import Tree13

namespace V2.KeysProof.R13.Stream
open Aeneas Aeneas.Std Result ControlFlow AspisIdentity13
abbrev Block := Array U8 32#usize
abbrev Words := Array U32 10#usize

structure Cursor where
  counter : U32
  block : Block
  index : Usize

def initial : Cursor := ⟨0#u32, Array.repeat 32#usize 0#u8, 8#usize⟩

def byte (b : Block) (j : Nat) : U32 := UScalar.cast .U32 (b.val[j]?.getD 0#u8)
def masked (b : Block) (i : Nat) : U32 :=
  (byte b (4*i) ||| U32.wrapping_shl (byte b (4*i+1)) 8#u32 |||
    U32.wrapping_shl (byte b (4*i+2)) 16#u32 |||
    U32.wrapping_shl (byte b (4*i+3)) 24#u32) &&& 2147483647#u32

variable {D : Type} (api : Digest32 D) (seed : Block) (digest : D)

/-- At index eight, fetch the next counter block and resume at its first word. -/
inductive Ready : Cursor → Cursor → Prop
  | existing (s : Cursor) (lt : s.index.val < 8) : Ready s s
  | refill (s : Cursor) (b : Block) (endBlock : s.index = 8#usize)
      (read : identity_block_24 api seed s.counter digest = .ok b) :
      Ready s ⟨core.num.U32.wrapping_add s.counter 1#u32, b, 0#usize⟩

def advance (s : Cursor) : Cursor := {s with index := Usize.wrapping_add s.index 1#usize}
def value (s : Cursor) := masked s.block s.index.val

inductive Next : Cursor → U32 → Cursor → Prop
  | accept {s t} (r : Ready api seed digest s t) (lt : value t < 2147483647#u32) :
      Next s (value t) (advance t)
  | reject {s t u x} (r : Ready api seed digest s t) (bad : ¬ value t < 2147483647#u32)
      (more : Next (advance t) x u) : Next s x u

private theorem atByte (b : Block) (i : Usize) (k : Nat) (eq : i.val = k) (lt : k < 32) :
    Array.index_usize b i = .ok (b.val[k]?.getD 0#u8) := by
  have h : i.val < b.val.length := by rw [b.property,eq]; exact lt
  simp [Array.index_usize, ← eq, List.getElem?_eq_getElem h]

private theorem step {s t} (r : Ready api seed digest s t) (i : Usize) (out : Words) :
    derive_identity_key_24_with_digest_loop0_loop0.body api seed digest i out
      s.counter s.block s.index false =
      if value t < 2147483647#u32 then (do
        let a ← Array.update out i (value t)
        Result.ok (cont (a,t.counter,t.block,(advance t).index,true)))
      else .ok (cont (out,t.counter,t.block,(advance t).index,false)) := by
  have lt : t.index.val < 8 := by cases r with
    | existing lt => exact lt
    | refill => exact Nat.zero_lt_succ _
  have sz : 32 < UScalar.size .Usize := UScalar.hSize 32#usize
  have mul : (Usize.wrapping_mul 4#usize t.index).val = 4 * t.index.val := by
    rw [Usize.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]
  have add (j : Usize) (h : j.val ≤ 3) :
      (Usize.wrapping_add (Usize.wrapping_mul 4#usize t.index) j).val = 4 * t.index.val + j.val := by
    rw [Usize.wrapping_add_val_eq,mul,Nat.mod_eq_of_lt (by omega)]
  have b0 := atByte t.block _ _ mul (by omega)
  have b1 := atByte t.block _ (4*t.index.val+1) (add 1#usize (by decide)) (by omega)
  have b2 := atByte t.block _ (4*t.index.val+2) (add 2#usize (by decide)) (by omega)
  have b3 := atByte t.block _ (4*t.index.val+3) (add 3#usize (by decide)) (by omega)
  unfold derive_identity_key_24_with_digest_loop0_loop0.body P
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases r with
  | existing lt =>
    simp only [ite_eq_right (show s.index ≠ 8#usize by scalar_tac), lift, bind_ok, uncurry, b0,b1,b2,b3]
    rfl
  | refill b e h =>
    dsimp only at b0 b1 b2 b3
    simp only [ite_eq_left e, h, lift, bind_ok, uncurry, b0,b1,b2,b3]
    rfl

theorem next {s t x} (r : Next api seed digest s x t) (i : Usize) (out : Words)
    (lt : i.val < 10) :
    ∃ a : Words, a.val = out.val.set i.val x ∧
      derive_identity_key_24_with_digest_loop0_loop0 api seed digest out
        s.counter s.block s.index i false = .ok ((a : Words),t.counter,t.block,t.index) := by
  induction r with
  | @accept s t r good =>
    obtain ⟨a,h,d⟩ : ∃ a : Words, Array.update out i (value t) = .ok a ∧ a.val = out.val.set i.val (value t) := by
      simp [Array.update, out.property, lt, Array.from_val]
    refine ⟨a,d,?_⟩
    unfold derive_identity_key_24_with_digest_loop0_loop0
    rw [loop.eq_1]
    simp only [step _ _ _ r, ite_eq_left good, h, bind_ok]
    rw [loop.eq_1]
    simp only [derive_identity_key_24_with_digest_loop0_loop0.body, ↓reduceIte, bind_ok]
    rfl
  | reject r bad more ih =>
    obtain ⟨a,d,h⟩ := ih
    refine ⟨a,d,?_⟩
    unfold derive_identity_key_24_with_digest_loop0_loop0
    rw [loop.eq_1]
    simp only [step _ _ _ r, ite_eq_right bad, bind_ok]
    exact h

/-- Finite traces of the counter stream. Every accepted word advances
the cursor, even at a limb boundary. -/
inductive Reads : Cursor → List U32 → Prop
  | nil (s) : Reads s []
  | cons {s t x xs} (r : Next api seed digest s x t) (more : Reads t xs) : Reads s (x :: xs)

theorem fill {s xs} (r : Reads api seed digest s xs) (i : Usize) (out : Words)
    (size : i.val + xs.length = 10) :
    ∃ a : Words, a.val = out.val.take i.val ++ xs ∧
      derive_identity_key_24_with_digest_loop0 api seed digest out
        s.counter s.block s.index i = .ok a := by
  induction r generalizing i out with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at size
    refine ⟨out, ?_, ?_⟩
    · rw [List.append_nil, List.take_of_length_le (by rw [out.property]; exact size.ge)]
    unfold derive_identity_key_24_with_digest_loop0
    rw [loop.eq_1]
    simp only [derive_identity_key_24_with_digest_loop0.body,
      ite_eq_right (show ¬ i < 10#usize by scalar_tac), bind_ok]
  | @cons s t x xs first more ih =>
    simp only [List.length_cons] at size
    have lt : i.val < 10 := by omega
    obtain ⟨a,data,h⟩ := next api seed digest first i out lt
    have inc : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      have sz : 32 < UScalar.size .Usize := UScalar.hSize 32#usize
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨b,eq,hb⟩ := ih (Usize.wrapping_add i 1#usize) a (by omega)
    refine ⟨b,?_,?_⟩
    · have hi : i.val < out.val.length := by rw [out.property]; exact lt
      rw [eq, inc, data, List.take_succ_eq_append_getElem (by simp [lt]),
        List.getElem_set_self, List.take_set_of_le (by omega), List.append_assoc]
      rfl
    unfold derive_identity_key_24_with_digest_loop0
    rw [loop.eq_1]
    unfold derive_identity_key_24_with_digest_loop0 at hb
    simp only [derive_identity_key_24_with_digest_loop0.body, lift, bind_ok] at hb ⊢
    simp only [ite_eq_left (show i < 10#usize from lt),
      h, bind_ok, uncurry]
    exact hb

theorem sampler {xs : List U32} (r : Reads api seed digest initial xs) (size : xs.length = 10) :
    ∃ a : Words, a.val = xs ∧ derive_identity_key_24_with_digest api seed digest = .ok a := by
  obtain ⟨a,eq,h⟩ := fill api seed digest r 0#usize (Array.repeat 10#usize M31.ZERO)
    (by exact (Nat.zero_add _).trans size)
  exact ⟨a,eq,h⟩

/-- Index the deterministic sampler by the same byte sequence as HKDF. -/
def input (m : B32) : Block :=
  Array.make 32#usize (List.ofFn fun i => U8.ofNatCore (m i).val (m i).isLt) (by simp)

theorem input_bytes (m : B32) : (input m).val.map (fun b => b.val) = toBytes m := by
  simp only [input, Array.make, Array.from_val, toBytes, List.map_ofFn, Function.comp_def, U8.ofNatCore, UScalar.ofNatCore_val_eq]

noncomputable section
open scoped Classical
def run (b : B32) := derive_identity_key_24_with_digest api (input b) digest

/-- This projection is used only under a successful finite stream witness. -/
def key (b : B32) : Words :=
  if h : ∃ a, run api digest b = .ok a then Classical.choose h else Array.repeat 10#usize 0#u32

theorem corresponding (b : B32) {xs : List U32}
    (r : Reads api (input b) digest initial xs) (size : xs.length = 10) :
    run api digest b = .ok (key api digest b) ∧ (key api digest b).val = xs := by
  obtain ⟨a,eq,hit⟩ := sampler api (input b) digest r size
  have h : ∃ a, run api digest b = .ok a := ⟨a,hit⟩
  have e : run api digest b = .ok (key api digest b) := by
    rw [key, dite_eq_left h]
    exact Classical.choose_spec h
  have w := e.symm.trans hit
  rw [Result.ok.injEq] at w
  exact ⟨e, by rw [w,eq]⟩

open AspisTree13
theorem derivedAddress (H : Bytes → Bytes → B32) (own : Words → Words) (encode : Words → Bytes)
    (m : B32) (d : U32) (bound : d.val < maxAddress) {xs : List U32}
    (r : Reads api (input (nkSeedAddr H (prkS H (spendRoot H m)) d.val)) digest initial xs)
    (size : xs.length = 10) :
    ∃ a : Words, a.val = xs ∧
      run api digest (nkSeedAddr H (prkS H (spendRoot H m)) d.val) = .ok a ∧
      nk_addr copySeed (primitives H (key api digest) own encode) m d = .ok (some a) := by
  obtain ⟨runEq,words⟩ := corresponding api digest _ r size
  exact ⟨_,words,runEq,by rw [address,ite_eq_left bound]⟩

#print axioms next
#print axioms sampler
#print axioms input_bytes
#print axioms derivedAddress
end
end V2.KeysProof.R13.Stream
