import compose4.PoolData

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace V2.Compose.Step3
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.aspis_statement.poseidon24
open V2.Funds5P.InitState V2.Funds10.Sample Pool

private theorem update {v : Array U8 40#usize} {i : Usize} {n : Nat}
    (e : i.val = n) (lt : n < 40) (b : U8) :
    ∃ w, Array.update v i b = .ok w ∧ w.val = v.val.set n b := by
  simp [Array.update,e, v.property, lt]

/-- One loop iteration has four in-bounds writes. Use its list effect
at each of the ten positions instead of unfolding the full loop. -/
theorem word {d : Array U32 10#usize} {v result : Array U8 40#usize} {i : Usize}
    (j : Usize) (out : Array U8 40#usize) (m : U32) (a b c f : U8)
    (lt : i.val < 10) (succ : i.val + 1 = j.val)
    (input : d.val[i.val]? = some m)
    (bytes : (core.num.U32.to_le_bytes m).val = [a,b,c,f])
    (effect : (((v.val.set (4*i.val) a).set (4*i.val+1) b).set (4*i.val+2) c).set
      (4*i.val+3) f = out.val)
    (tail : encode_digest24_canonical_loop d out j = .ok result) :
    encode_digest24_canonical_loop d v i = .ok result := by
  have sz : 40 < UScalar.size .Usize := UScalar.hSize 40#usize
  have mul : (Usize.wrapping_mul 4#usize i).val = 4 * i.val := by
    rw [Usize.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]
  have add (r : Usize) (h : r.val ≤ 3) :
      (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) r).val = 4 * i.val + r.val := by
    rw [Usize.wrapping_add_val_eq,mul,Nat.mod_eq_of_lt (by omega)]
  have next : Usize.wrapping_add i 1#usize = j := by
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_add_val_eq,UScalar.ofNatCore_val_eq,succ,Nat.mod_eq_of_lt (UScalar.hSize j)]
  obtain ⟨v1,w1,h1⟩ := update (v := v) mul (by omega) a
  obtain ⟨v2,w2,h2⟩ := update (v := v1) (add 1#usize (by decide)) (by change 4*i.val+1 < 40; omega) b
  obtain ⟨v3,w3,h3⟩ := update (v := v2) (add 2#usize (by decide)) (by change 4*i.val+2 < 40; omega) c
  obtain ⟨v4,w4,h4⟩ := update (v := v3) (add 3#usize (by decide)) (by change 4*i.val+3 < 40; omega) f
  have last : v4 = out := by
    apply (Array.eq_iff _ _).mpr
    rw [h4,h3,h2,h1]
    exact effect
  subst v4
  let t := core.num.U32.to_le_bytes m
  have body : encode_digest24_canonical_loop.body d v i = .ok (.cont (out,j)) := by
    unfold encode_digest24_canonical_loop.body
    have yes : i < POSEIDON24_DIGEST_ELEMS := by unfold POSEIDON24_DIGEST_ELEMS; exact lt
    simp only [ite_eq_left yes,array_index_usize_eq d i m input,bind_ok,lift,
      array_index_usize_eq (core.num.U32.to_le_bytes m) 0#usize a (by rw [show t.val = _ from bytes]; rfl),
      array_index_usize_eq (core.num.U32.to_le_bytes m) 1#usize b (by rw [show t.val = _ from bytes]; rfl),
      array_index_usize_eq (core.num.U32.to_le_bytes m) 2#usize c (by rw [show t.val = _ from bytes]; rfl),
      array_index_usize_eq (core.num.U32.to_le_bytes m) 3#usize f (by rw [show t.val = _ from bytes]; rfl),w1,w2,w3,w4,next]
  unfold encode_digest24_canonical_loop
  rw [loop]
  simp only [body,bind_ok]
  exact tail

theorem done (d : Array U32 10#usize) (v : Array U8 40#usize) :
    encode_digest24_canonical_loop d v 10#usize = .ok v := by
  unfold encode_digest24_canonical_loop
  rw [loop]
  simp [encode_digest24_canonical_loop.body,POSEIDON24_DIGEST_ELEMS]

#print axioms word
end V2.Compose.Step3
