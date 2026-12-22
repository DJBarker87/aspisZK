import Packing
namespace V2.ClientProof
open Aeneas Aeneas.Std AspisV2Client aspis_statement.poseidon24
open V2.Funds.BoundedCollision
open Perm (StateCanonical State24 state24OfArray digest24OfArray DigestCanonical digestOfState24)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

theorem cleanOfCanonical (d : Words) (h : DigestCanonical d) : Clean d.val := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
  exact h ⟨j,by rw [d.property] at hj; exact hj⟩

theorem canonicalOfClean (d : Words) (h : Clean d.val) : DigestCanonical d := by
  intro i
  exact h _ (List.getElem_mem _)

def squeeze (s : State24) (d : M24) : Digest24 := packed (Perm.permute24 (bump s 0 d))

theorem saltStep (s : State) (d : U32) (cs : StateCanonical s) (cd : d.val < P24) :
    ∃ t v, derive_salt_state_from_nullifier_state_24 s d = .ok t ∧
      extract_packed_salt_24 t = .ok v ∧ DigestCanonical v ∧
      digest24OfArray v = squeeze (state24OfArray s) d.val := by
  obtain ⟨a,v,u,ha,hv,hu,_,eu⟩ := addLane s 0#usize d (by decide) cs cd
  obtain ⟨t,ht,ct,et⟩ := permutation u
  obtain ⟨w,hw,ew,cw⟩ := extract t
  refine ⟨t,w,?_,hw,cw ct,?_⟩
  · rw [derive_salt_state_from_nullifier_state_24,ha,bind_ok,hv,bind_ok,hu,bind_ok,ht]
  rw [ew,et,eu]; rfl

def nf (k s : Words) := sponge 0x41530002 (k.val ++ s.val)

theorem nullifierState (k s : Words) (hk : Clean k.val) (hs : Clean s.val) :
    ∃ t, derive_nullifier_state_24 k s = .ok t ∧ StateCanonical t ∧ state24OfArray t = nf k s := by
  obtain ⟨x,ex,run⟩ := pack20 k s
  have e : x.to_slice.val = k.val ++ s.val := by simp [Array.to_slice,ex]
  have clean : Clean x.to_slice.val := by
    rw [e]; intro a h; exact (List.mem_append.mp h).elim (hk a) (hs a)
  have n : x.to_slice.val.length = 20 := by rw [e,List.length_append,k.property,s.property]; rfl
  obtain ⟨t,ht,ct,et⟩ := hashState x.to_slice aspis_statement.spend.DOMAIN_NULLIFIER
    (by unfold aspis_statement.spend.DOMAIN_NULLIFIER; decide) clean (by omega) (by omega)
  refine ⟨t,run.trans ht,ct,?_⟩
  rw [et,e,nf]
  unfold aspis_statement.spend.DOMAIN_NULLIFIER
  rfl

theorem d1 (k s : Words) (hk : Clean k.val) (hs : Clean s.val) :
    ∃ c r, f5w24_prover.client_wallet.salts k s = .ok (c,r) ∧
      DigestCanonical c ∧ DigestCanonical r ∧
      digest24OfArray c = squeeze (nf k s) 0x41530007 ∧
      digest24OfArray r = squeeze (nf k s) 0x41530008 := by
  obtain ⟨t,ht,ct,et⟩ := nullifierState k s hk hs
  obtain ⟨u,c,hu,hc,cc,ec⟩ := saltStep t DOMAIN_CHANGE_SALT ct (by unfold DOMAIN_CHANGE_SALT; decide)
  obtain ⟨v,r,hv,hr,cr,er⟩ := saltStep t DOMAIN_RECIPIENT_SALT ct (by unfold DOMAIN_RECIPIENT_SALT; decide)
  refine ⟨c,r,?_,cc,cr,?_,?_⟩
  · simp only [f5w24_prover.client_wallet.salts,derive_output_salts_24,ht,bind_ok,
      output_salts_from_state_24,hu,hv,hc,hr]
  · rw [ec,et]; unfold DOMAIN_CHANGE_SALT; rfl
  rw [er,et]; unfold DOMAIN_RECIPIENT_SALT; rfl

theorem hashDigest (s : Slice U32) (dom : U32) (hd : dom.val < P24)
    (clean : Clean s.val) (lo : 0 < s.val.length) (hi : s.val.length ≤ 24) :
    ∃ v, hash_fields_24 dom s = .ok v ∧ DigestCanonical v ∧
      digest24OfArray v = digestOfState24 (sponge dom.val s.val) := by
  obtain ⟨t,ht,ct,et⟩ := hashState s dom hd clean lo hi
  obtain ⟨v,hv,ev,cv⟩ := firstTen_spec t
  refine ⟨v,?_,cv ct,by rw [ev,et]⟩
  rw [hash_fields_24,ht,bind_ok]
  exact hv

theorem owner (k : Words) (hk : Clean k.val) :
    ∃ v, derive_owner_key_24 k = .ok v ∧ DigestCanonical v ∧
      digest24OfArray v = digestOfState24 (sponge 0x41530001 k.val) := by
  have e : k.to_slice.val = k.val := by simp [Array.to_slice]
  obtain ⟨v,hv,cv,ev⟩ := hashDigest k.to_slice aspis_statement.spend.DOMAIN_OWNER_KEY
    (by unfold aspis_statement.spend.DOMAIN_OWNER_KEY; decide) (by rw [e]; exact hk)
    (by rw [e,k.property]; decide) (by rw [e,k.property]; decide)
  refine ⟨v,?_,cv,?_⟩
  · rw [derive_owner_key_24,lift,bind_ok,hv]
  rw [ev,e]; unfold aspis_statement.spend.DOMAIN_OWNER_KEY; rfl

private theorem setTail (l r : List U32) (i : Nat) (v : U32) :
    (l ++ r).set (l.length+i) v = l ++ r.set i v := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, Nat.succ_add, List.cons_append, List.set_cons_succ, ih, List.cons_append]

theorem lastTwo {n : Usize} (x : Array U32 n) (pre : List U32) (a b : Usize) (v w : U32)
    (e : x.val = pre ++ [0#u32,0#u32]) (ha : a.val = pre.length) (hb : b.val = pre.length+1) :
    ∃ y z, Array.update x a v = .ok y ∧ Array.update y b w = .ok z ∧
      z.val = pre ++ [v,w] := by
  have lt : a.val < x.val.length := by rw [e,List.length_append]; simp [ha]
  have wr : ∃ y, Array.update x a v = .ok y ∧ y.val = x.val.set a.val v := by
    simp [Array.update,List.getElem?_eq_getElem lt,Array.from_val]
  obtain ⟨y,hy,ey⟩ := wr
  rw [e,ha] at ey
  have ey := ey.trans (setTail pre [0#u32,0#u32] 0 v)
  change y.val = pre ++ [v,0#u32] at ey
  have lt' : b.val < y.val.length := by rw [ey,List.length_append]; simp [hb]
  have wr' : ∃ z, Array.update y b w = .ok z ∧ z.val = y.val.set b.val w := by
    simp [Array.update,List.getElem?_eq_getElem lt',Array.from_val]
  obtain ⟨z,hz,ez⟩ := wr'
  rw [ey,hb] at ez
  exact ⟨y,z,hy,hz,ez.trans (setTail pre [v,0#u32] 1 w)⟩

theorem commitment (k s : Words) (v a : U32) (hk : Clean k.val) (hs : Clean s.val)
    (hv : v.val < P24) (ha : a.val < P24) :
    ∃ out, note_commitment_24 k v a s = .ok out ∧ DigestCanonical out ∧
      digest24OfArray out = digestOfState24 (sponge 0x41530003 (k.val ++ s.val ++ [v,a])) := by
  obtain ⟨x,ex,run⟩ := pack22 k s
  have n : (k.val ++ s.val).length = 20 := by rw [List.length_append,k.property,s.property]; rfl
  unfold aspis_core.field.M31.ZERO at ex
  obtain ⟨y,z,hy,hz,ez⟩ := lastTwo x (k.val ++ s.val) 20#usize 21#usize v a ex
    (by rw [n]; rfl) (by rw [n]; rfl)
  have e : z.to_slice.val = k.val ++ s.val ++ [v,a] := by simp [Array.to_slice,ez]
  have clean : Clean z.to_slice.val := by
    rw [e]; intro m h
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with (h|h)|rfl|rfl
    · exact hk m h
    · exact hs m h
    · exact hv
    exact ha
  have len : z.to_slice.val.length = 22 := by rw [e,List.length_append,n]; rfl
  obtain ⟨out,hout,co,eo⟩ := hashDigest z.to_slice aspis_statement.spend.DOMAIN_NOTE
    (by unfold aspis_statement.spend.DOMAIN_NOTE; decide) clean (by omega) (by omega)
  refine ⟨out,?_,co,?_⟩
  · rw [run,hy,bind_ok,hz,bind_ok,hout]
  rw [eo,e]; unfold aspis_statement.spend.DOMAIN_NOTE; rfl

#print axioms d1
#print axioms commitment
#print axioms owner
end V2.ClientProof
