import nkwallet.join.Builder15NK
noncomputable section
namespace V2.Coupling.NK.Fifteen
open Aeneas Aeneas.Std AspisV2Prover AspisV2ProverPin8 alloc.vec AspisV2ProverPin8.f5w24_one_tx
open aspis_statement.pool_v1.f5w24_types V2.ProverRefine4.NK V2.Prover13.NK
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option autoImplicit false

private theorem copy (dst src : Slice U8) (hlen : dst.val.length = src.val.length) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 dst src = Result.ok src := by
  unfold core.slice.Slice.copy_from_slice
  have h : dst.length = src.length := hlen
  simp [h]

private theorem copied {dst src out : Slice U8}
    (h : core.slice.Slice.copy_from_slice core.marker.CopyU8 dst src = .ok out) :
    dst.val.length = src.val.length ∧ out = src := by
  unfold core.slice.Slice.copy_from_slice at h
  split at h
  · rename_i eq
    exact ⟨congrArg UScalar.val eq,(Result.ok_injective h).symm⟩
  · simp at h

private theorem deref (v : Vec U8) : (Vec.deref v).val = v.val := by
  simp [Vec.deref]

variable (buf c g : Vec U8) (s : Slice U8)
theorem writes (n : s.val.length = 64472) (padded : buf.val = s.val ++ List.replicate 900 0#u8)
    (bytes : List U8) :
    (∃ out, write15 64472#usize buf c g = .ok (.Ok out) ∧ out.val = bytes) ↔
      c.val.length = 480 ∧ g.val.length = 420 ∧ bytes = s.val ++ c.val ++ g.val := by
  have l2 : buf.val.length = 65372 := by rw [padded,List.length_append,List.length_replicate,n]
  obtain ⟨s6,back,ec,lc,vc⟩ := vec_index_mut_range_u8_ok buf 64472#usize 64952#usize
    (by decide) (by rw [l2]; decide)
  unfold write15
  rw [fmt_off_geometry,bind_ok,ec,prod_bind_ok]
  dsimp only
  by_cases hc : s6.val.length = (Vec.deref c).val.length
  · rw [copy _ _ hc,bind_ok]
    have len : c.val.length = 480 := by rw [deref,lc] at hc; exact hc.symm
    have v := vc (Vec.deref c) (hc.symm.trans lc)
    rw [deref] at v
    have l3 : (back (Vec.deref c)).val.length = 65372 := by
      rw [v,List.length_append,List.length_append,List.length_take,List.length_drop,l2,len]
      decide
    obtain ⟨s9,write,eh,lh,vh⟩ := vec_index_mut_range_from_u8_ok (back (Vec.deref c))
      64952#usize (by rw [l3]; decide)
    rw [eh,prod_bind_ok]
    by_cases hg : s9.val.length = (Vec.deref g).val.length
    · have size : g.val.length = 420 := by rw [deref,lh,l3] at hg; exact hg.symm
      rw [copy _ _ hg,bind_ok]
      have last := vh (Vec.deref g) (hg.symm.trans lh)
      have first : buf.val.take 64472 = s.val := by
        rw [padded,List.take_append_of_le_length (by rw [n]),List.take_of_length_le (by rw [n])]
      have upto : (s.val ++ c.val).length = 64952 := by rw [List.length_append,n,len]
      rw [v,deref] at last
      change (write (Vec.deref g)).val =
        (buf.val.take 64472 ++ c.val ++ buf.val.drop 64952).take 64952 ++ g.val at last
      rw [first,← upto,List.take_left] at last
      constructor
      · rintro ⟨out,run,rfl⟩
        cases core.result.Result.Ok.inj (Result.ok_injective run)
        exact ⟨len,size,last⟩
      · rintro ⟨_,_,rfl⟩
        exact ⟨_,rfl,last⟩
    · constructor
      · rintro ⟨out,run,_⟩
        obtain ⟨_,eq,_⟩ := V2.Prover8.Term.NK.bind_result run
        exact (hg (copied eq).1).elim
      · rintro ⟨_,size,_⟩
        exact (hg (by rw [lh,l3,deref,size]; decide)).elim
  · constructor
    · rintro ⟨out,run,_⟩
      obtain ⟨_,eq,_⟩ := V2.Prover8.Term.NK.bind_result run
      exact (hc (copied eq).1).elim
    · rintro ⟨len,_,_⟩
      exact (hc (by rw [lc,deref,len]; decide)).elim

theorem certificate {H : Type} (alg : aspis_core.digest.Digest32 H)
    (p : PairForestTerminalStatement24) (h : H) (bytes : List U8) :
    (∃ out, build_certificate_and_hints_f5 alg p s h = .ok (.Ok out) ∧ out.val = bytes) ↔
    ∃ b cert hints, materials15 alg p s h = .ok (.Ok (b,cert,hints)) ∧
      cert.val.length = 480 ∧ hints.val.length = 420 ∧ bytes = s.val ++ cert.val ++ hints.val := by
  have split := factor alg p s h
  unfold factors at split
  rw [split]
  constructor
  · rintro ⟨out,run,val⟩
    obtain ⟨m,hm,e⟩ := V2.Prover8.Term.NK.bind_result run
    cases m with
    | Err => cases Result.ok_injective e
    | Ok t =>
      obtain ⟨b,u,v⟩ := t
      obtain ⟨n,pad⟩ := padding alg p s h hm
      exact ⟨b,u,v,hm,(writes b u v s n pad bytes).mp ⟨out,e,val⟩⟩
  · rintro ⟨b,u,v,hm,rest⟩
    obtain ⟨n,pad⟩ := padding alg p s h hm
    rw [hm,bind_ok]
    exact (writes b u v s n pad bytes).mpr rest
#print axioms writes
#print axioms certificate
end V2.Coupling.NK.Fifteen
