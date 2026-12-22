import Certificate14
namespace V2.Prover14
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP
open V2.Prover9 V2.Prover10 V2.Prover11 V2.Prover7 V2.Prover8.Witness V2.Compose
open V2.Prover7.Withdrawal (stmt recovered statement master)
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.ZK3.Campaign.Seeded.Online hiding body
open V2.Prover12 aspis_core.field.decic f5w24_prover f5w24_one_tx alloc.vec
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
attribute [local irreducible] log proofVec body cert sha256Real Prover9.replayCall Prover9.sumCall
  AtSum V2.Prover12.recorded Opening.batch


namespace Back
private theorem copied {dst src out : Slice U8}
    (h : core.slice.Slice.copy_from_slice core.marker.CopyU8 dst src = .ok out) :
    out.val.length = dst.val.length := by
  unfold core.slice.Slice.copy_from_slice at h
  split at h
  · rename_i eq
    rw [← Result.ok_injective h]
    exact congrArg UScalar.val eq.symm
  · simp at h

private theorem step {A : Type} {x : Result A} {k : A → Exec (Vec U8)}
    {out : Vec U8} {p : Prop} (h : ∀ b, k b = .ok (.Ok out) → p) :
    Aeneas.Std.bind x k = .ok (.Ok out) → p := by
  intro e
  obtain ⟨b,_,rest⟩ := V2.Prover8.Term.bind_result e
  exact h b rest

local macro "passB " n:num " as " x:ident : tactic =>
  `(tactic| iterate $n
      refine step ?_
      intro $x:ident)

local macro "goB " n:num : tactic =>
  `(tactic| (
    passB $n as x
    cases x
    case Break r =>
      intro run
      cases r with
      | Ok z => cases z
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run))

theorem preserves {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (s : Slice U8) (out : Vec U8) :
    build_certificate_and_hints_f5 inst stmt s hash = .ok (.Ok out) →
      out.val.take 64472 = s.val := by
  unfold build_certificate_and_hints_f5
  rw [fmt_off_certificate,bind_ok]
  split
  · intro e
    cases Result.ok_injective e
  rename_i size
  simp at size
  have n : s.val.length = 64472 := size
  let pb := UScalar.ofNatCore 65372 (usize_lt_pow_big _ (by decide))
  let buf0 := Vec.with_capacity U8 pb
  obtain ⟨b1,e1,v1⟩ := vec_extend_u8 buf0 s (by simp [buf0,Vec.with_capacity,Vec.new,n])
  have l1 : b1.val.length = 64472 := by rw [v1]; simp [buf0,Vec.with_capacity,Vec.new,n]
  have pbv : pb.val = 65372 := rfl
  obtain ⟨b2,e2,v2⟩ := vec_resize_u8_ok b1 pb 0#u8 (by rw [l1,pbv]; decide) (by rw [pbv]; decide)
  have pad : b2.val = s.val ++ List.replicate 900 0#u8 := by
    rw [v2,l1,pbv,v1]; simp [buf0,Vec.with_capacity,Vec.new]
  have l2 : b2.val.length = 65372 := by rw [pad,List.length_append,List.length_replicate,n]
  dsimp only [buf0,pb] at e1 e2
  rw [fmt_proof_bytes,bind_ok]
  dsimp only
  rw [e1,bind_ok,e2,bind_ok]
  passB 1 as pair
  cases pair
  goB 1
  goB 2
  goB 2
  goB 6
  goB 2
  passB 1 as triple
  rcases triple with ⟨_,_,_⟩
  passB 1 as b
  cases b
  case true => intro e; cases Result.ok_injective e
  goB 6
  goB 6
  goB 2
  passB 10 as x
  cases x
  passB 4 as y
  obtain ⟨s6,back,ec,lc,vc⟩ := vec_index_mut_range_u8_ok b2
    (UScalar.ofNatCore 64472 (usize_lt_pow_big _ (by decide)))
    (UScalar.ofNatCore 64952 (usize_lt_pow_big _ (by decide))) (by decide) (by rw [l2]; decide)
  rw [fmt_off_geometry,bind_ok,ec,prod_bind_ok]
  intro run
  obtain ⟨c,hc,rest⟩ := V2.Prover8.Term.bind_result run
  have len := (copied hc).trans lc
  have cval : (back c).val = b2.val.take 64472 ++ c.val ++ b2.val.drop 64952 := vc c len
  have l3 : (back c).val.length = 65372 := by
    rw [cval,List.length_append,List.length_append,List.length_take,List.length_drop,l2,len]
    decide
  obtain ⟨s9,write,eh,lh,vh⟩ := vec_index_mut_range_from_u8_ok (back c)
    (UScalar.ofNatCore 64952 (usize_lt_pow_big _ (by decide))) (by rw [l3]; decide)
  rw [eh,prod_bind_ok] at rest
  obtain ⟨w,hw,final⟩ := V2.Prover8.Term.bind_result rest
  have eq := core.result.Result.Ok.inj (Result.ok_injective final)
  subst out
  rw [vh w ((copied hw).trans lh),UScalar.ofNatCore_val_eq,
    List.take_append_of_le_length (by rw [List.length_take,l3]; decide),List.take_take]
  change (back c).val.take 64472 = _
  rw [cval,List.take_append_of_le_length (by rw [List.length_append,List.length_take,l2]; omega),
    List.take_append_of_le_length (by rw [List.length_take,l2]; decide),List.take_take,
    pad,List.take_append_of_le_length (by rw [n]; decide),List.take_of_length_le (by rw [n]; decide)]

#print axioms preserves
end Back
end
end V2.Prover14
