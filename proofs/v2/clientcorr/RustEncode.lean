import RustDigest

namespace V2.WalletWire
open Aeneas Aeneas.Std AspisV2Client aspis_statement.poseidon24 f5w24_prover.client_wallet
open ClientProof (Raw Words agrees canonical word)
open Funds5P.InitState (array_index_usize_eq)
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

private theorem fromTo (w : U32) : core.num.U32.from_le_bytes (core.num.U32.to_le_bytes w) = w := by
  apply UScalar.eq_of_val_eq
  unfold core.num.U32.from_le_bytes
  simp only [UScalar.val, BitVec.toNat_cast]
  have hm : List.map U8.bv (core.num.U32.to_le_bytes w).val = w.bv.toLEBytes := by
    simp only [core.num.U32.to_le_bytes, Array.from_val, List.map_map]
    exact List.map_id' _
  rw [hm, BitVec.fromLEBytes_toLEBytes (by decide), BitVec.toNat_cast]

private theorem sameArray {α : Type} {n : Usize} (a b : Std.Array α n) (h : a.val = b.val) : a = b := by
  exact Aeneas.Std.Array.ext a b h

private theorem byteWrite (b : Std.Array U8 4#usize) (r : Usize) (hr : r.val < 4)
    (a : Raw) (i : Usize) (p : Nat) (atPos : i.val = p) (lt : p < 40) :
    ∃ x u, Array.index_usize b r = .ok x ∧ Array.update a i x = .ok u ∧
      u.val[p]? = b.val[r.val]? ∧ ∀ j < p, u.val[j]? = a.val[j]? := by
  have inb : r.val < b.val.length := by rw [b.property]; exact hr
  let x := b.val[r.val]
  have hx : b.val[r.val]? = some x := List.getElem?_eq_getElem _
  obtain ⟨u,e,d⟩ : ∃ u : Raw, Array.update a i x = .ok u ∧ u.val = a.val.set i.val x := by
    simp [Array.update,atPos,lt,a.property,Array.from_val]
  refine ⟨x,u,array_index_usize_eq _ _ _ hx,e,?_,?_⟩
  · rw [d,atPos,List.getElem?_set_self (by rw [a.property]; exact lt),hx]
  · intro j hj
    rw [d,List.getElem?_set_ne (by omega)]

private theorem writeStep (a : Words) (b : Raw) (i : Usize) (hi : i.val < 10)
    (old : agrees b a i.val) :
    ∃ t : Raw, encode_digest24_canonical_loop.body a b i =
      .ok (.cont (t,Usize.wrapping_add i 1#usize)) ∧ agrees t a (i.val+1) := by
  have ha : i.val < a.val.length := by rw [a.property]; exact hi
  let m := a.val[i.val]
  have hm : a.val[i.val]? = some m := List.getElem?_eq_getElem _
  let w := core.num.U32.to_le_bytes m
  let p := Usize.wrapping_mul 4#usize i
  have sz : 40 < UScalar.size .Usize := UScalar.hSize 40#usize
  have pos : p.val = 4*i.val := by
    rw [Usize.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]
  have next (j : Usize) (h : j.val ≤ 3) :
      (Usize.wrapping_add p j).val = 4*i.val+j.val := by
    rw [Usize.wrapping_add_val_eq,pos,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨x0,b0,h0,e0,k0,r0⟩ := byteWrite w 0#usize (by decide) b p _ pos (by omega)
  obtain ⟨x1,b1,h1,e1,k1,r1⟩ := byteWrite w 1#usize (by decide) b0 _ (4*i.val+1)
    (next 1#usize (by decide)) (by omega)
  obtain ⟨x2,b2,h2,e2,k2,r2⟩ := byteWrite w 2#usize (by decide) b1 _ (4*i.val+2)
    (next 2#usize (by decide)) (by omega)
  obtain ⟨x3,t,h3,e3,k3,r3⟩ := byteWrite w 3#usize (by decide) b2 _ (4*i.val+3)
    (next 3#usize (by decide)) (by omega)
  refine ⟨t,?_,?_⟩
  · have lt : i < POSEIDON24_DIGEST_ELEMS := by unfold POSEIDON24_DIGEST_ELEMS; exact hi
    unfold encode_digest24_canonical_loop.body
    simp only [lt,↓reduceIte,array_index_usize_eq _ _ _ hm,bind_ok,lift]
    dsimp only [w,p] at h0 h1 h2 h3 e0 e1 e2 e3
    simp only [h0,h1,h2,h3,e0,e1,e2,e3,bind_ok]
  · intro j hj
    by_cases e : j = i.val
    · subst j
      rw [hm,word]
      refine congrArg some (Eq.trans (congrArg core.num.U32.from_le_bytes ?_) (fromTo m)).symm
      apply sameArray
      rw [Array.make_val,r3 _ (by omega),r2 _ (by omega),r1 _ (by omega),k0,
        r3 _ (by omega),r2 _ (by omega),k1,r3 _ (by omega),k2,k3]
      change [w.val[0]?.getD _,w.val[1]?.getD _,w.val[2]?.getD _,w.val[3]?.getD _] = w.val
      have len : w.val.length = 4 := w.property
      generalize w.val = l at *
      rcases l with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_|_⟩⟩⟩⟩ <;> simp_all only [List.length_cons,List.length_nil,
        Nat.reduceAdd,Nat.zero_ne_add_one] <;> first | rfl | omega
    · have prev (k : Nat) (hk : k < 4*i.val) : t.val[k]? = b.val[k]? := by
        rw [r3 _ (by omega),r2 _ (by omega),r1 _ (by omega),r0 _ hk]
      rw [old j (by omega),word,word,prev _ (by omega),prev _ (by omega),
        prev _ (by omega),prev _ (by omega)]

private theorem writes (a : Words) (n : Nat) (b : Raw) (i : Usize)
    (lim : n + i.val = 10) (old : agrees b a i.val) :
    ∃ d : Raw, encode_digest24_canonical_loop a b i = .ok d ∧ agrees d a 10 := by
  unfold encode_digest24_canonical_loop
  rw [loop.eq_1]
  induction n generalizing b i with
  | zero =>
    have stop : i.val = 10 := by omega
    refine ⟨b,?_,by rwa [stop] at old⟩
    simp only [encode_digest24_canonical_loop.body,POSEIDON24_DIGEST_ELEMS,
      ite_eq_right (show ¬i < 10#usize from Nat.not_lt.mpr stop.ge), bind_ok]
  | succ n ih =>
    obtain ⟨t,step,more⟩ := writeStep a b i (by omega) old
    have inc : (Usize.wrapping_add i 1#usize).val = i.val+1 := by
      have sz : 40 < UScalar.size .Usize := UScalar.hSize 40#usize
      rw [Usize.wrapping_add_val_eq,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]
    simp only [step,bind_ok]
    rw [loop.eq_1]
    exact ih t _ (by rw [inc]; omega) (by rw [inc]; exact more)

theorem clientRoundTrip (a : Words) (v : Digest)
    (matchWords : ∀ j : Fin 10, (a.val[j.val]?.getD 0#u32).val = (v j).val.val) :
    ∃ d : Raw, encode_digest24_canonical a = .ok d ∧ bytes d = digest.put v ∧
      dg24 d = .ok (.Ok a) := by
  obtain ⟨d,e,hw⟩ := writes a 10 (Array.repeat 40#usize 0#u8) 0#usize rfl (by intro j hj; simp at hj)
  have h (j : Fin 10) : (word d j.val).val = (v j).val.val := by
    have t := matchWords j
    rw [hw _ j.isLt] at t
    exact t
  refine ⟨d,e,(digest.exactBytes _ _).mp ((coordinates d v).mpr h),?_⟩
  rcases ClientProof.digest d with ⟨_,x,hx,ok⟩ | ⟨bad,_⟩
  · have eq : x = a := by
      apply sameArray
      apply List.ext_getElem?
      intro i
      by_cases lt : i < 10
      · rw [hw i lt,hx i lt]
      · rw [List.getElem?_eq_none (by rw [x.property]; exact Nat.le_of_not_lt lt),
          List.getElem?_eq_none (by rw [a.property]; exact Nat.le_of_not_lt lt)]
    exact eq ▸ ok
  · exfalso
    apply bad
    intro i hi
    rw [h ⟨i,hi⟩]
    exact (v ⟨i,hi⟩).property

#print axioms clientRoundTrip
end V2.WalletWire
