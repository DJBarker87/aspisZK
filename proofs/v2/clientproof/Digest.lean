import AspisV2Client.Funs
import f10.Canonical

namespace V2.ClientProof
open Aeneas Aeneas.Std AspisV2Client aspis_statement.poseidon24 f5w24_prover.client_wallet
open Funds5P.InitState (array_index_usize_eq usize_wrapping_add_val)
set_option maxRecDepth 4096
set_option autoImplicit false
set_option maxHeartbeats 500000

abbrev Words := Array U32 10#usize
abbrev Raw := Array U8 40#usize

def word (d : Raw) (i : Nat) :=
  core.num.U32.from_le_bytes (Array.make 4#usize
    [d.val[4*i]?.getD 0#u8, d.val[4*i+1]?.getD 0#u8,
     d.val[4*i+2]?.getD 0#u8, d.val[4*i+3]?.getD 0#u8])

def canonical (d : Raw) := ∀ j < 10, (word d j).val < 2147483647
def agrees (d : Raw) (a : Words) (n : Nat) := ∀ j < n, a.val[j]? = some (word d j)

private theorem atByte (d : Raw) (i : Usize) (k : Nat) (eq : i.val = k) (lt : k < 40) :
    Array.index_usize d i = .ok (d.val[k]?.getD 0#u8) := by
  apply array_index_usize_eq
  rw [eq,List.getElem?_eq_getElem (by rw [d.property]; exact lt)]
  rfl

private theorem step (d : Raw) (v : Words) (i : Usize) (lt : i.val < 10) :
    decode_digest24_canonical_loop.body d v i =
      if word d i.val ≥ 2147483647#u32 then .ok (.done (.Err ()))
      else (do
        let a ← Array.update v i (word d i.val)
        Result.ok (.cont (a, Usize.wrapping_add i 1#usize))) := by
  have sz : 40 < UScalar.size .Usize := UScalar.hSize 40#usize
  have mul : (Usize.wrapping_mul 4#usize i).val = 4 * i.val := by
    rw [Usize.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]
  have add (r : Usize) (h : r.val ≤ 3) :
      (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) r).val = 4 * i.val + r.val := by
    rw [Usize.wrapping_add_val_eq,mul,Nat.mod_eq_of_lt (by omega)]
  have yes : i < POSEIDON24_DIGEST_ELEMS := by unfold POSEIDON24_DIGEST_ELEMS; exact lt
  unfold decode_digest24_canonical_loop.body aspis_core.field.P
  simp only [yes,↓reduceIte,lift,bind_ok,
    atByte d _ _ mul (by omega),
    atByte d _ (4*i.val+1) (add 1#usize (by decide)) (by omega),
    atByte d _ (4*i.val+2) (add 2#usize (by decide)) (by omega),
    atByte d _ (4*i.val+3) (add 3#usize (by decide)) (by omega)]
  rfl

private theorem read (d : Raw) (n : Nat) (v : Words) (i : Usize)
    (rem : n + i.val = 10) (old : agrees d v i.val)
    (clean : ∀ j < i.val, (word d j).val < 2147483647) :
    (canonical d ∧ ∃ a, agrees d a 10 ∧ decode_digest24_canonical_loop d v i = .ok (.Ok a)) ∨
    (¬canonical d ∧ decode_digest24_canonical_loop d v i = .ok (.Err ())) := by
  induction n generalizing v i with
  | zero =>
    have stop : i.val = 10 := by omega
    left
    refine ⟨by unfold canonical; rwa [stop] at clean, v, by rwa [stop] at old, ?_⟩
    unfold decode_digest24_canonical_loop
    rw [loop.eq_1]
    simp only [decode_digest24_canonical_loop.body,POSEIDON24_DIGEST_ELEMS,
      ite_eq_right (show ¬i < 10#usize from Nat.not_lt.mpr stop.ge),bind_ok]
  | succ n ih =>
    have lt : i.val < 10 := by omega
    have next := usize_wrapping_add_val i 1#usize (by scalar_tac)
    change (Usize.wrapping_add i 1#usize).val = i.val + 1 at next
    unfold decode_digest24_canonical_loop
    rw [loop.eq_1]
    simp only [step d v i lt]
    by_cases bad : word d i.val ≥ 2147483647#u32
    · right
      exact ⟨fun h => Nat.not_lt.mpr bad (h _ lt), by simp only [bad,ite_true,bind_ok]⟩
    have good : (word d i.val).val < 2147483647 := Nat.lt_of_not_ge bad
    have write : ∃ w : Words, Array.update v i (word d i.val) = .ok w ∧
        w.val = v.val.set i.val (word d i.val) := by
      simp [Array.update,v.property,lt,Array.from_val]
    obtain ⟨w, hw, data⟩ := write
    simp only [bad,ite_false,hw,bind_ok]
    apply ih w (Usize.wrapping_add i 1#usize) (by omega)
    · intro j hj
      rw [data,List.getElem?_set]
      by_cases e : i.val = j
      · subst j
        simp [lt,v.property]
      · simpa [e,Ne.symm e] using old j (by omega)
    · intro j hj
      by_cases e : i.val = j
      · exact e ▸ good
      · exact clean j (by omega)

theorem digest (d : Raw) :
    (canonical d ∧ ∃ a, agrees d a 10 ∧ dg24 d = .ok (.Ok a)) ∨
    (¬ canonical d ∧ dg24 d = .ok (.Err ())) :=
  read d 10 (Array.repeat 10#usize aspis_core.field.M31.ZERO) 0#usize rfl
    (fun _ h => by simp at h) (fun _ h => by simp at h)

theorem pool_decoder (d : Raw) :
    dg24 d = AspisV2Pool.aspis_statement.poseidon24.decode_digest24_canonical d := by
  with_unfolding_all rfl

#print axioms digest
#print axioms pool_decoder
end V2.ClientProof
