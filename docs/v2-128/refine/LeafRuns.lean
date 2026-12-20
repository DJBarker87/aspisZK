import HostAcceptance
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section
theorem leaf_runs (H : Bytes → Block) (hash : SHA H) (s : SolanaDigest)
    (q : Slice U8) (hq : q.val.length = 928) (out : Block) :
    let keys := leafKeys (bytes q.val)
    Returns H (Observed.batch_leaf_into_f5 s 0#usize q out) (H keys.1) [keys.1] ∧
    Returns H (Observed.batch_leaf_into_f5 s 1#usize q out) (H keys.2.1) [keys.2.1] ∧
    Returns H (Observed.batch_leaf_into_f5 s 2#usize q out) (H keys.2.2) [keys.2.2] := by
  have head : ∃ u, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      q { «end» := 512#usize } = Result.ok u ∧ bytes u.val = (bytes q.val).take 512 := by
    simp [core.slice.index.SliceIndexRangeToUsizeSlice.index,Slice.length,hq,bytes]
  obtain ⟨a,ea,va⟩ := head
  obtain ⟨b,eb,vb⟩ := leaf_slice q 672#usize 704#usize (by decide) (by rw [hq]; decide)
  obtain ⟨c,ec,vc⟩ := leaf_slice q 512#usize 672#usize (by decide) (by rw [hq]; decide)
  obtain ⟨u,eu,vu⟩ := leaf_slice q 704#usize 736#usize (by decide) (by rw [hq]; decide)
  obtain ⟨v,ev,vv⟩ := leaf_slice q 736#usize 928#usize (by decide) (by rw [hq]; decide)
  have call (p : Parts) (o : Block) (a : Block) (ks : List Bytes) :
      Returns H (askInto s p o) a ks ↔ H (keyBytes p) = a ∧ [keyBytes p] = ks := by
    have e := identify_calls (askDigest s p) H [keyBytes p] (.ok (H (keyBytes p))) 0 (fun _ _ => rfl)
    rw [Returns,askInto,e,show (askDigest s p).erase = Result.ok (H (keyBytes p)) from hash p,Result.ok.injEq]
  simp only [Observed.batch_leaf_into_f5,UScalar.ofNatCore_val_eq,first_len,second_len,fold_offset,folded_len,
    returns_ok,Aeneas.Std.lift,usize_wrapping_add_eq 512#usize 160#usize 672#usize (by decide),
    usize_wrapping_add_eq 672#usize 32#usize 704#usize (by decide),
    usize_wrapping_add_eq 672#usize 64#usize 736#usize (by decide),
    usize_wrapping_add_eq 736#usize 160#usize 896#usize (by decide),
    usize_wrapping_add_eq 896#usize 32#usize 928#usize (by decide),
    ea,eb,ec,eu,ev,call,key_three,key_two,va,vb,vc,vu,vv,aspis_core.r0.merkle.C1_TAG,
    aspis_core.r0.merkle.C2_TAG]
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

theorem take_call {H : Bytes → Block} (h : SHA H) {α β : Type} {p : Plan α} {a ks}
    (ev : Returns H p a ks) {f : α → Plan β} {b ls} (run : Returns H (p >>= f) b ls) :
    ∃ ts, Returns H (f a) b ts ∧ ls = ks ++ ts := by
  obtain ⟨v,ts,e,r,eq⟩ := (returns_bind h).mp run
  rw [ev.1,Result.ok.injEq] at e
  subst v
  exact ⟨ts,r,by rw [eq,ev.2]⟩

#print axioms leaf_runs
#print axioms take_call
end
end V2.Refine
