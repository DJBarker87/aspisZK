import ClientOccupancy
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

abbrev Output := OutputNoteWitness24
structure OutputOpening (x : Input) (a : U32) (o : Output) (domain : U32) (cm : Words) : Prop where
  key : DigestCanonical o.owner_key
  commitment : ∀ d, DigestCanonical d →
    digest24OfArray d = squeeze (nf x.nullifier_key x.salt) domain.val →
    note o.owner_key d o.value a = digest24OfArray cm

structure Send (p : PrivateTransferPublic24) (x : Input) (r c : Output) (s : Snapshot) : Prop where
  fields : PublicFields p.pool p.deployment_domain p.fee_payout_token_account p.fee_amount
    p.asset_id p.anchor_root p.nullifier p.change_commitment
  recipient : Forest.clean p.recipient_commitment
  amounts : Amounts x.value r.value c.value p.fee_amount
  opening : Opening x p.asset_id p.anchor_root p.nullifier
  payment : OutputOpening x p.asset_id r DOMAIN_RECIPIENT_SALT p.recipient_commitment
  change : OutputOpening x p.asset_id c DOMAIN_CHANGE_SALT p.change_commitment
  live : Live s

structure Withdraw (p : WithdrawalPublic24) (x : Input) (c : Output) (s : Snapshot) : Prop where
  fields : PublicFields p.pool p.deployment_domain p.fee_payout_token_account p.fee_amount
    p.asset_id p.anchor_root p.nullifier p.change_commitment
  destination : p.destination_token_account ≠ blank
  amounts : Amounts x.value p.amount c.value p.fee_amount
  opening : Opening x p.asset_id p.anchor_root p.nullifier
  change : OutputOpening x p.asset_id c DOMAIN_CHANGE_SALT p.change_commitment
  live : Live s

def ValidInput : Args → Prop
  | .send p x r c s _ _ => Send p x r c s
  | .withdraw p x c s _ _ => Withdraw p x c s

theorem amountsSmall {x y z f : U32} (h : Amounts x y z f) :
    x.val < P24 ∧ y.val < P24 ∧ z.val < P24 ∧ y.val ≤ x.val := by
  obtain ⟨_,l,e⟩ := h
  unfold P24
  omega

theorem saveValues (t : CTrace) (x y z f : U32) (g : Good t) (h : Amounts x y z f) :
    ∃ u, write_value_aux_24 t (Array.make 3#usize [x,y,z]) = .ok u ∧ Good u := by
  obtain ⟨cx,cy,cz,le⟩ := amountsSmall h
  refine valueAux t _ g ?_ ?_
  · simp [Clean,Array.make,Array.from_val,cx,cy,cz]
  intro a b
  simp [Array.index_usize,Array.make,Array.from_val]
  rintro rfl rfl
  exact le

theorem writeOutput {x : Input} {a dom : U32} {o : Output} {cm : Words}
    (h : OutputOpening x a o dom cm) (t : CTrace) (k : Usize) (d : Words)
    (g : Good t) (room : k.val+1 < 57) (ca : a.val < P24) (cv : o.value.val < P24)
    (cc : Forest.clean cm) (cd : DigestCanonical d)
    (ed : digest24OfArray d = squeeze (nf x.nullifier_key x.salt) dom.val) :
    ∃ inp u, note_input_24 o.owner_key d o.value a = .ok inp ∧
      write_sponge_24 t k aspis_statement.spend.DOMAIN_NOTE inp.to_slice = .ok (cm,u) ∧ Good u := by
  obtain ⟨inp,y,u,hi,hw,gu,cy,ey⟩ := writeNote t k o.owner_key d o.value a g room h.key cd cv ca
  exact ⟨inp,u,hi,by rw [hw,sameWords cy (cleanPublic cc) (ey.trans (h.commitment d cd ed))],gu⟩

theorem finishPayment (x : Input) (y z f : U32) (s : Snapshot) (t : CTrace)
    (l r : Words) (b : Bool) (g : Good t) (cl : DigestCanonical l) (cr : DigestCanonical r)
    (amt : Amounts x.value y z f) (bit : x.pair_leaf.second_occupied.val < P24) (hs : Live s) :
    ∃ pair v w u after out,
      write_pair_leaf_24 t 33#usize l r b = .ok (pair,v) ∧
      write_value_aux_24 v (Array.make 3#usize [x.value,y,z]) = .ok w ∧
      write_input_occupancy_24 w x.pair_leaf.second_occupied x.selected_second = .ok u ∧
      build_late_append_24 u s pair = .ok (.Ok after,out) ∧ Good out ∧ Occupancy out x := by
  obtain ⟨pair,v,hv,gv,c,_⟩ := leaf t 33#usize l r b g (by decide) (cleanOfCanonical _ cl)
    (cleanOfCanonical _ cr)
  obtain ⟨w,hw,gw⟩ := saveValues v _ _ _ _ gv amt
  obtain ⟨u,hu,gu,o⟩ := mark x w gw bit
  obtain ⟨after,out,ho,go⟩ := finalRows s hs x u pair gu c o
  exact ⟨pair,v,w,u,after,out,hv,hw,hu,ho,go⟩

#print axioms saveValues
#print axioms writeOutput
#print axioms finishPayment
end V2.ClientProof.Construction
