import KeyPacking
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_format

def at21 {α : Type} [Inhabited α] (x : Array α 21#usize) (j : Fin 21) :=
  x.val[j.val]?.getD default

def readyKeys (x : RowKeys) (f : Fin 21 → ℕ) (n : ℕ) :=
  ∀ j : Fin 21, j.val < n → (at21 x j).val = f j

theorem key_write (x : RowKeys) (f : Fin 21 → ℕ) (i : Usize) (hi : i.val < 21)
    (old : readyKeys x f i.val) (v : U64) (value : v.val = f ⟨i.val,hi⟩) :
    readyKeys (put x i v) f (inc i).val := by
  intro j hj
  rw [opening_inc i hi] at hj
  by_cases eq : j.val = i.val
  · have e : j = ⟨i.val,hi⟩ := Fin.ext eq
    subst j
    simp [at21,put,Aeneas.Std.Array.set,List.getElem?_set,hi,value]
  · have hold := old j (by omega)
    simpa [at21,put,Aeneas.Std.Array.set,eq,Ne.symm eq] using hold

def packedRows (q : Keys) (j : Fin 21) := 256*(at21 q j).val + j.val

theorem row_fill (q : Keys) (x : RowKeys) (i : Usize) (hi : i.val ≤ 21)
    (ok : readyKeys x (packedRows q) i.val) :
    ∃ y, merged_keys_f5_loop0 (openRange i) q x = Result.ok y ∧ readyKeys y (packedRows q) 21 := by
  generalize hf : 21-i.val = fuel
  induction fuel generalizing i x with
  | zero =>
    have e : i = 21#usize := UScalar.val_eq_imp _ _ (show i.val = 21 by omega)
    subst i
    have done : core.iter.range.IteratorRange.next core.iter.range.StepUsize (openRange 21#usize) =
        Result.ok (none,openRange 21#usize) := by
      simp [core.iter.range.IteratorRange.next,openRange,core.iter.range.StepUsize,
        core.iter.range.UScalarStep,core.cmp.PartialOrdUsize,core.cmp.impls.PartialOrdUsize.lt]
    refine ⟨x,?_,ok⟩
    unfold merged_keys_f5_loop0
    rw [loop]
    simp only [merged_keys_f5_loop0.body,done,bind_ok,Aeneas.Std.uncurry]
  | succ n ih =>
    have lt : i.val < 21 := by omega
    have nxt := opening_inc i lt
    let v := rowCode (get21 q i) i
    have step : merged_keys_f5_loop0.body q (openRange i) x =
        Result.ok (.cont (openRange (inc i),put x i v)) := by
      simp only [merged_keys_f5_loop0.body,next_opening i lt,bind_ok,bind_lift,
        get_ok q i lt,put_ok x i _ lt,Aeneas.Std.uncurry,v,rowCode,pack]
    have extend := key_write x _ i lt ok v (row_code _ _ lt)
    obtain ⟨y,tail,ready⟩ := ih _ (inc i) (by omega) extend (by omega)
    refine ⟨y,?_,ready⟩
    unfold merged_keys_f5_loop0 at tail ⊢
    rw [loop]
    simp only [step,bind_ok]
    exact tail

theorem merged_rows (q : Keys) :
    ∃ y p, merged_keys_f5 q = Result.ok y ∧
      ∀ j : Fin 21, (at21 y j).val = packedRows q ((p : Fin 21 ≃ Fin 21) j) := by
  obtain ⟨x,fill,ok⟩ := row_fill q (Array.repeat 21#usize 0#u64) 0#usize
    (by decide) (fun j hj => (Nat.not_lt_zero j.val hj).elim)
  obtain ⟨y,run,p,perm⟩ := three_passes x 0#usize (by decide)
  refine ⟨y,p,?_,fun j => (congrArg UScalar.val (perm j)).trans (ok _ (p j).isLt)⟩
  unfold openRange at fill
  simp only [merged_keys_f5,QUERIES,fill,bind_ok]
  exact run

#print axioms key_write
#print axioms row_fill
#print axioms merged_rows
end
end V2.Refine
