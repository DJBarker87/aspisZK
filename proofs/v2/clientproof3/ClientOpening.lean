import ClientWalk
noncomputable section
namespace V2.ClientProof.Construction
open Aeneas Aeneas.Std AspisV2Client aspis_statement.pool_v1.f5w24_trace
open aspis_statement.pool_v1.f5w24_types aspis_statement.poseidon24
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
open V2.ClientProof.Matrix V2.Funds.BoundedCollision
open Perm (DigestCanonical digest24OfArray StateCanonical state24OfArray digestOfState24)
open V2.ClientProof.Interval (inc number more ended)

abbrev Input := PairInputNoteWitness24
def chosen (x : Input) := if x.selected_second then x.pair_leaf.second_commitment
  else x.pair_leaf.first_commitment
def other (x : Input) := if x.selected_second then x.pair_leaf.first_commitment
  else x.pair_leaf.second_commitment
def occ (x : Input) := decide (x.pair_leaf.second_occupied ≠ 0#u32)
def slot (x : Input) := core.convert.num.FromU32Bool.from x.selected_second
def root (x : Input) :=
  walk x.super_root_siblings.val (upperBit x.input_lane) 3 0#usize
    (walk x.membership_siblings.val (localBit x.membership_index) 20 0#usize (Path.leaf x.pair_leaf))

structure Opening (x : Input) (a : U32) (anchor nullifier : Words) : Prop where
  key : DigestCanonical x.nullifier_key
  salt : DigestCanonical x.salt
  first : DigestCanonical x.pair_leaf.first_commitment
  second : DigestCanonical x.pair_leaf.second_commitment
  bit : x.pair_leaf.second_occupied = 0#u32 ∨ x.pair_leaf.second_occupied = 1#u32
  occupied : x.selected_second → x.pair_leaf.second_occupied = 1#u32
  commitment : ∀ o, DigestCanonical o →
    digest24OfArray o = digestOfState24 (sponge 0x41530001 x.nullifier_key.val) →
    note o x.salt x.value a = digest24OfArray (chosen x)
  siblings : members x.membership_siblings
  upper : members x.super_root_siblings
  membership : root x = anchor
  serial : digestOfState24 (nf x.nullifier_key x.salt) = digest24OfArray nullifier

variable {x : Input} {a : U32} {anchor nullifier : Words}

theorem Opening.canonical (h : Opening x a anchor nullifier) : x.pair_leaf.second_occupied.val < P24 := by
  rcases h.bit with e|e <;> rw [e] <;> decide

theorem openNote (h : Opening x a anchor nullifier) (t : CTrace) (g : Good t)
    (cv : x.value.val < P24) (ca : a.val < P24) :
    ∃ o t₁ inp t₂, write_sponge_24 t 0#usize aspis_statement.spend.DOMAIN_OWNER_KEY
      x.nullifier_key.to_slice = .ok (o,t₁) ∧ note_input_24 o x.salt x.value a = .ok inp ∧
      write_sponge_24 t₁ 1#usize aspis_statement.spend.DOMAIN_NOTE inp.to_slice =
        .ok (chosen x,t₂) ∧ Good t₂ := by
  have e : x.nullifier_key.to_slice.val = x.nullifier_key.val := by simp [Array.to_slice]
  have len : x.nullifier_key.to_slice.val.length = 10 := by rw [e,x.nullifier_key.property]; rfl
  obtain ⟨o,u,ho,gu,co,eo⟩ := spongeWrite t 0#usize aspis_statement.spend.DOMAIN_OWNER_KEY
    x.nullifier_key.to_slice g (by decide) (fun _ => by decide)
    (by unfold aspis_statement.spend.DOMAIN_OWNER_KEY; decide)
    (by rw [e]; exact cleanOfCanonical _ h.key) (by omega) (by omega)
  obtain ⟨inp,d,v,hi,hd,gv,cd,ed⟩ := writeNote u 1#usize o x.salt x.value a gu
    (by decide) co h.salt cv ca
  have c : DigestCanonical (chosen x) := by unfold chosen; split; exact h.second; exact h.first
  have eq := sameWords cd c (ed.trans (h.commitment o co (by
    rw [eo,e]; unfold aspis_statement.spend.DOMAIN_OWNER_KEY; rfl)))
  exact ⟨o,u,inp,v,ho,hi,by rw [hd,eq],gv⟩

theorem openPair (h : Opening x a anchor nullifier) (t : CTrace) (g : Good t) :
    ∃ u v, ordered_24 (chosen x) (other x) (slot x) =
        .ok (x.pair_leaf.first_commitment,x.pair_leaf.second_commitment) ∧
      write_path_aux_24 t 0#usize (slot x) (chosen x) x.pair_leaf.first_commitment
        x.pair_leaf.second_commitment = .ok u ∧
      write_pair_leaf_24 u 4#usize x.pair_leaf.first_commitment x.pair_leaf.second_commitment
        (occ x) = .ok (Path.leaf x.pair_leaf,v) ∧ Good v ∧ DigestCanonical (Path.leaf x.pair_leaf) := by
  have c : DigestCanonical (chosen x) := by unfold chosen; split; exact h.second; exact h.first
  have small : (slot x).val < P24 := by unfold slot; cases x.selected_second <;> with_unfolding_all decide
  obtain ⟨u,e,f⟩ := pathAux t 0#usize _ _ _ _ g (by decide) small (cleanOfCanonical _ c)
    (cleanOfCanonical _ h.first) (cleanOfCanonical _ h.second)
  obtain ⟨d,v,hv,gv,cd,ed⟩ := leaf u 4#usize _ _ (occ x) f (by decide)
    (cleanOfCanonical _ h.first) (cleanOfCanonical _ h.second)
  obtain ⟨_,cl,el⟩ := (Path.leafHash x.pair_leaf).choose_spec
  refine ⟨u,v,?_,e,by rw [hv,sameWords cd cl (ed.trans el.symm)]; rfl,gv,cl⟩
  rw [ordered]
  unfold orient chosen other slot
  cases x.selected_second <;> with_unfolding_all rfl

abbrev Common := core.result.Result (Words × Words × Words × State) Unit × CTrace

def finishInput (t : CTrace) (x : Input) (r d : Words) : Result Common := do
  let w ← nfWords x.nullifier_key x.salt
  let (s,u) ← write_sponge_state_24 t 25#usize aspis_statement.spend.DOMAIN_NULLIFIER w.to_slice
  let n ← firstTen s
  .ok (.Ok (r,n,d,s),u)

theorem finishOpen (h : Opening x a anchor nullifier) (t : CTrace) (g : Good t)
    (cn : DigestCanonical nullifier) :
    ∃ s u, finishInput t x anchor (chosen x) = .ok (.Ok (anchor,nullifier,chosen x,s),u) ∧
      Good u ∧ StateCanonical s ∧ state24OfArray s = nf x.nullifier_key x.salt := by
  obtain ⟨w,ew,hw⟩ := input20 x.nullifier_key x.salt
  have e : w.to_slice.val = x.nullifier_key.val ++ x.salt.val := by simp [Array.to_slice,ew]
  have len : w.to_slice.val.length = 20 := by rw [e,List.length_append,x.nullifier_key.property,x.salt.property]; rfl
  obtain ⟨s,u,hs,gu,cs,es⟩ := spongeState t 25#usize aspis_statement.spend.DOMAIN_NULLIFIER
    w.to_slice g (by decide) (fun _ => by decide) (by unfold aspis_statement.spend.DOMAIN_NULLIFIER; decide)
    (by rw [e]; exact appendClean (cleanOfCanonical _ h.key) (cleanOfCanonical _ h.salt))
    (by omega) (by omega)
  have eq : state24OfArray s = nf x.nullifier_key x.salt := by
    rw [es,e]; unfold aspis_statement.spend.DOMAIN_NULLIFIER; rfl
  obtain ⟨n,hn,en,c⟩ := firstTen_spec s
  rw [eq] at en
  have nn := sameWords (c cs) cn (en.trans h.serial)
  exact ⟨s,u,by simp only [finishInput,hw,hs,hn,nn,bind_ok,uncurry],gu,cs,eq⟩

#print axioms openNote
#print axioms openPair
#print axioms finishOpen
end V2.ClientProof.Construction
