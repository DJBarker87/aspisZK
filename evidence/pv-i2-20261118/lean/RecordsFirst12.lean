import RecordsRange12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def RecordsFirst12 (selected : Bool) (other : Aeneas.Std.Array U32 8#usize)
    (bits : Aeneas.Std.Array U32 24#usize) (sibs : Aeneas.Std.Array (Aeneas.Std.Array U32 8#usize) 24#usize) : Prop :=
  bits[0]! = core.convert.num.FromU32Bool.from selected ∧ sibs[0]! = other

theorem records_first_loop12 (platform : I1.PlatformWord64) a dirs selected membership other bits sibs result
    (h : records_loop {start:=0#u32,«end»:=24#u32} a dirs selected membership other bits sibs = ok result) :
    RecordsFirst12 selected other result.1 result.2 := by
  apply I1.loop_return_invariant
    (fun s => records_loop.body a dirs selected other s.1 s.2.1 s.2.2.1 s.2.2.2)
    (fun s => s.1.end.val=24 ∧ s.1.start.val≤24 ∧
      (1≤s.1.start.val → RecordsFirst12 selected other s.2.2.1 s.2.2.2))
    (fun out => RecordsFirst12 selected other out.1 out.2)
    ?_ ({start:=0#u32,«end»:=24#u32},membership,bits,sibs) ⟨rfl,by simp,by intro h; simp at h⟩ result h
  rintro ⟨iter,membership,bits,sibs⟩ ⟨hend,hstart,old⟩ cf hh
  dsimp only at hend hstart old
  unfold records_loop.body at hh
  obtain ⟨⟨o,next⟩,hn,hh⟩ := I1.bind_returns _ _ _ hh
  cases o with
  | none =>
    cases Result.ok_injective hh
    have last := range24_none12 iter next hend hstart hn
    exact old (by omega)
  | some k =>
    obtain ⟨ek,en,ee,elt⟩ := range24_some12 iter next k hend hstart hn
    have kb : k.val < 24 := by have ev := congrArg UScalar.val ek; omega
    have kv : (UScalar.cast .Usize k).val=k.val := by
      simp only [UScalar.cast_val_eq,UScalarTy.Usize_numBits_eq,platform]
      rw [Nat.mod_eq_of_lt (by omega)]
    simp only [lift,bind_ok] at hh
    obtain ⟨⟨mw,it,bit,sib⟩,choice,hh⟩ := I1.bind_returns _ _ _ hh
    have info : it=next ∧ (k.val=0 → bit=core.convert.num.FromU32Bool.from selected ∧ sib=other) := by
      by_cases zero : k.val=0
      · have ez : UScalar.cast .Usize k = 0#usize := UScalar.eq_of_val_eq (by rw [kv]; exact zero)
        simp only [ez,↓reduceIte,lift,bind_ok] at choice
        cases Result.ok_injective choice
        exact ⟨rfl,by intro _; exact ⟨rfl,rfl⟩⟩
      · have ez : UScalar.cast .Usize k ≠ 0#usize := by intro h; have hv := congrArg UScalar.val h; rw [kv] at hv; exact zero hv
        simp only [ez,↓reduceIte] at choice
        obtain ⟨⟨mw',bit',sib'⟩,rest,choice⟩ := I1.bind_returns _ _ _ choice
        cases Result.ok_injective choice
        exact ⟨rfl,by intro h; exact False.elim (zero h)⟩
    have first := info.2
    simp only [Aeneas.Std.uncurry,lift,bind_ok] at hh
    obtain ⟨bits',hbit,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨rawsib,hraw,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨sibs',hsib,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    rw [info.1]
    dsimp only
    refine ⟨by simpa only [ee] using hend,by omega,?_⟩
    intro progressed
    by_cases zero : k.val=0
    · obtain ⟨eb,es⟩ := first zero
      have ez : UScalar.cast .Usize k = 0#usize := UScalar.eq_of_val_eq (by rw [kv]; exact zero)
      have br := update_read_written bits bits' (UScalar.cast .Usize k) bit (by rw [kv]; simpa [Array.length] using kb) hbit
      have sr := update_read_written sibs sibs' (UScalar.cast .Usize k) rawsib (by rw [kv]; simpa [Array.length] using kb) hsib
      have raw := raw_identity12 sib rawsib hraw
      exact ⟨by simpa only [kv,zero,eb] using br,by simpa only [kv,zero,raw,es] using sr⟩
    · obtain ⟨br,sr⟩ := old (by have ev := congrArg UScalar.val ek; omega)
      have bf := update_read_frame bits bits' (UScalar.cast .Usize k) bit 0 (by rw [kv]; exact zero) hbit
      have sf := update_read_frame sibs sibs' (UScalar.cast .Usize k) rawsib 0 (by rw [kv]; exact zero) hsib
      exact ⟨bf.trans br,sf.trans sr⟩

#print axioms records_first_loop12
end I2
