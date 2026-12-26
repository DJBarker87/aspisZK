import SelectorsRefine
import LeadingPowers

namespace V2.Refine.OnlineProof
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24
open V2.Sound.IOP.Payment V2.Refine
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false

/-! ## Section 1: Constants tables & representation predicates -/

abbrev Vector24 := V2.Sound.IOP.Payment.State

def Represents24 (s : State24) (v : Vector24) : Prop :=
  valid24 s ∧ ∀ j : Fin 24, absF (laneAt s j) = v j.val

def Represents6 (s : Array Quintic 6#usize) (v : Vector24) : Prop :=
  ∀ j : Fin 6, ∃ q, s.val[j.val]? = some q ∧ CanonF q ∧ absF q = V2.Sound.IOP.Payment.pack v j.val

def ConstantRow (s : Lanes U32) (n : ℕ) : Prop :=
  s.val.map (fun x => x.val) = fullConstants[n]?.getD []

private theorem initial_table :
    ConstantRow initial0 0 ∧ ConstantRow initial1 1 ∧
    ConstantRow initial2 2 ∧ ConstantRow initial3 3 := by
  simp only [ConstantRow, initial0, initial1, initial2, initial3, fullConstants, EXTERNAL_INITIAL_24,
    Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, List.map_cons, List.map_nil,
    UScalar.ofNatCore_val_eq, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    and_self]

private theorem final_table :
    ConstantRow final0 4 ∧ ConstantRow final1 5 ∧
    ConstantRow final2 6 ∧ ConstantRow final3 7 := by
  simp only [ConstantRow, final0, final1, final2, final3, fullConstants, EXTERNAL_FINAL_24,
    Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, List.map_cons, List.map_nil,
    UScalar.ofNatCore_val_eq, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    and_self]

private theorem constant_value {s : Lanes U32} {n : ℕ} (h : ConstantRow s n) (i : Fin 24) :
    algebraMap M F (absM31 (laneAt s i)) = extRC n i.val := by
  have hi : i.val < s.val.length := by rw [s.property]; exact i.isLt
  unfold ConstantRow at h
  simp only [extRC, ← h, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
    Option.getD_some, absM31, laneAt, map_natCast]

private def rc24 (n : ℕ) : U32 := INTERNAL_24.val[n]?.getD default

private theorem rc24_read (i : Usize) (hi : i.val < 22) :
    Array.index_usize INTERNAL_24 i = Result.ok (rc24 i.val) := by
  have lt : i.val < INTERNAL_24.val.length := by rw [INTERNAL_24.property]; exact hi
  simp [rc24, Array.index_usize, List.getElem?_eq_getElem lt]

private theorem rc24_canon (i : ℕ) (hi : i < 22) : CanonM31 (rc24 i) := by
  have all : INTERNAL_24.val.all (fun v => decide (v.val < p)) = true := by
    rw [INTERNAL_24]; decide
  rw [List.all_eq_true] at all
  have lt : i < INTERNAL_24.val.length := by rw [INTERNAL_24.property]; exact hi
  simp only [rc24, List.getElem?_eq_getElem lt, Option.getD_some]
  unfold CanonM31
  exact of_decide_eq_true (all _ (List.getElem_mem _))

private theorem rc24_value (i : ℕ) (hi : i < 22) : algebraMap M F (absM31 (rc24 i)) = intRC i := by
  have table : INTERNAL_24.val.map (fun v => v.val) = partialConstants := by
    rw [INTERNAL_24]; rfl
  have lt : i < INTERNAL_24.val.length := by rw [INTERNAL_24.property]; exact hi
  simp only [rc24, intRC, ← table, List.getElem?_map, List.getElem?_eq_getElem lt,
    Option.map_some, Option.getD_some, absM31, map_natCast]

private theorem rc24_assert (i : Usize) (hi : i.val < 22) :
    massert (i < 22#usize) = Result.ok () := by
  simp [massert, show i < 22#usize from hi]

/-! ## Section 2: Group packing (`external_linear_packed_24_f.closure`) -/

private theorem packed_group (s : State24) (v : Vector24) (hs : Represents24 s v)
    (g : Usize) (hg : g.val < 6) :
    ∃ q, external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut
      s g = Result.ok (q, s) ∧ CanonF q ∧ absF q = V2.Sound.IOP.Payment.pack v g.val := by
  let i := Usize.wrapping_mul 4#usize g
  let j := Usize.wrapping_add i 4#usize
  have lim : 24 < UScalar.size .Usize := UScalar.hSize 24#usize
  have ei : i.val = 4 * g.val := by
    rw [show i = _ from rfl, Usize.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq,
      Nat.mod_eq_of_lt (by omega)]
  have ej : j.val = 4 * g.val + 4 := by
    rw [show j = _ from rfl, Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, ei,
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨u, eu, ru⟩ := array_range_ok s i j (by omega) (by simp only [UScalar.ofNatCore_val_eq]; omega)
  have read (k : Usize) (hk : k.val < 4) :
      ∃ q, Slice.index_usize u k = Result.ok q ∧ CanonF q ∧ absF q = v (4 * g.val + k.val) := by
    have lt : 4 * g.val + k.val < 24 := by omega
    let t : Fin 24 := ⟨4 * g.val + k.val, lt⟩
    refine ⟨laneAt s t, ?_, hs.1 t, hs.2 t⟩
    have size : 4 * g.val + k.val < s.val.length := by rw [s.property]; exact lt
    apply slice_index_of_getElem? u k
    rw [ru, List.getElem?_take_of_lt (by omega), List.getElem?_drop, ei,
      List.getElem?_eq_getElem size]
    rfl
  obtain ⟨a, ea, ca, va⟩ := read 0#usize (by decide)
  obtain ⟨b, eb, cb, vb⟩ := read 1#usize (by decide)
  obtain ⟨c, ec, cc, vc⟩ := read 2#usize (by decide)
  obtain ⟨d, ed, cd, vd⟩ := read 3#usize (by decide)
  obtain ⟨q, eq, cq, rq⟩ := pack_base4_refines u a b c d ea eb ec ed ca cb cc cd
  refine ⟨q, ?_, cq, ?_⟩
  · unfold j i at eu
    simp only [external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut,
      eu, eq, bind_ok, bind_lift]
  · simp only [rq, va, vb, vc, vd, V2.Sound.IOP.Payment.pack, Fin.sum_univ_four, UScalar.ofNatCore_val_eq,
      Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl, pow_zero, one_mul,
      pow_one, add_zero]

private theorem packing_groups (s : State24) (v : Vector24) (hs : Represents24 s v) :
    ∃ a, core.array.from_fn 6#usize
      external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic s =
        Result.ok a ∧ Represents6 a v := by
  let inst := external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic
  let post := fun (j : ℕ) (p : Quintic × State24) => p.2 = s ∧ CanonF p.1 ∧ absF p.1 = V2.Sound.IOP.Payment.pack v j
  have hspec := core.array.from_fn.spec_stateless 6#usize inst s (post := post)
    (by
      intro i hi
      obtain ⟨q, eq, cq, rq⟩ := packed_group s v hs i hi
      change Aeneas.Std.WP.spec (inst.call_mut s i) (post i.val)
      have e : inst.call_mut s i = Result.ok (q, s) := eq
      rw [e]
      exact (Aeneas.Std.WP.spec_ok _).mpr ⟨rfl, cq, rq⟩)
    (fun _ _ hp => hp.1)
  rcases outcome (core.array.from_fn 6#usize inst s) with hdiv | ⟨e, hfail⟩ | ⟨a, hok⟩
  · rw [hdiv, Aeneas.Std.WP.spec_div] at hspec; exact False.elim hspec
  · rw [hfail, Aeneas.Std.WP.spec_fail] at hspec; exact False.elim hspec
  · rw [hok, Aeneas.Std.WP.spec_ok] at hspec
    refine ⟨a, hok, fun j => ?_⟩
    have lt : j.val < a.val.length := by rw [a.property]; exact j.isLt
    exact ⟨a.val[j.val], List.getElem?_eq_getElem lt, (hspec j.val lt).2⟩

private theorem packing_groups_quad (s : State24) (v : Vector24) (hs : Represents24 s v) :
    ∃ a, core.array.from_fn 6#usize
      eval_quad_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic s =
        Result.ok a ∧ Represents6 a v := by
  let inst := eval_quad_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic
  let post := fun (j : ℕ) (p : Quintic × State24) => p.2 = s ∧ CanonF p.1 ∧ absF p.1 = V2.Sound.IOP.Payment.pack v j
  have hspec := core.array.from_fn.spec_stateless 6#usize inst s (post := post)
    (by
      intro i hi
      obtain ⟨q, eq, cq, rq⟩ := packed_group s v hs i hi
      have e : inst.call_mut s i = Result.ok (q, s) := eq
      rw [e]
      exact (Aeneas.Std.WP.spec_ok _).mpr ⟨rfl, cq, rq⟩)
    (fun _ _ hp => hp.1)
  rcases outcome (core.array.from_fn 6#usize inst s) with hdiv | ⟨e, hfail⟩ | ⟨a, hok⟩
  · rw [hdiv, Aeneas.Std.WP.spec_div] at hspec; exact False.elim hspec
  · rw [hfail, Aeneas.Std.WP.spec_fail] at hspec; exact False.elim hspec
  · rw [hok, Aeneas.Std.WP.spec_ok] at hspec
    refine ⟨a, hok, fun j => ?_⟩
    have lt : j.val < a.val.length := by rw [a.property]; exact j.isLt
    exact ⟨a.val[j.val], List.getElem?_eq_getElem lt, (hspec j.val lt).2⟩

/-! ## Section 3: External linear layer (`external_linear_lazy_24_f`) -/

private abbrev W := ℕ → U64
private def evalW (w : W) : F := eval5 (w 0).val (w 1).val (w 2).val (w 3).val (w 4).val
private def GoodW (w : W) (n : ℕ) (v : F) : Prop :=
  (∀ k < 5, (w k).val ≤ n * 2147483647) ∧ evalW w = v
private def liftW (q : Quintic) : W := fun k => UScalar.cast .U64 (limb q k)
private def addW (x y : W) : W := fun k => U64.wrapping_add (x k) (y k)
private def twiceW (x : W) : W := fun k => U64.wrapping_mul 2#u64 (x k)

private theorem replaceW {w u : W} {n : ℕ} {v : F} (h : GoodW w n v) (e : ∀ k < 5, u k = w k) :
    GoodW u n v := by
  refine ⟨fun k hk => by rw [e k hk]; exact h.1 k hk, ?_⟩
  rw [← h.2, evalW, evalW, e 0 (by decide), e 1 (by decide), e 2 (by decide),
    e 3 (by decide), e 4 (by decide)]

private theorem liftedW {q : Quintic} (h : CanonF q) : GoodW (liftW q) 1 (absF q) := by
  refine ⟨?_, ?_⟩
  · intro k hk
    have a : CanonM31 (limb q k) := by
      obtain ⟨a, b, c, d, e⟩ := h
      interval_cases k <;> assumption
    exact (addend a).1
  · have e (x : U32) : (UScalar.cast .U64 x).val = x.val := core.convert.num.FromU64U32.from_val_eq x
    simp only [evalW, liftW, absF, absM31, e]

private theorem addedW {x y : W} {m n : ℕ} {u v : F} (a : GoodW x m u) (b : GoodW y n v)
    (lt : m + n ≤ 64) : GoodW (addW x y) (m + n) (u + v) := by
  have e (k : ℕ) (hk : k < 5) : (addW x y k).val = (x k).val + (y k).val :=
    u64_add_no_wrap _ _ (by have := a.1 k hk; have := b.1 k hk; omega)
  refine ⟨fun k hk => by rw [e _ hk, Nat.add_mul]; exact Nat.add_le_add (a.1 k hk) (b.1 k hk), ?_⟩
  rw [← a.2, ← b.2, evalW, e 0 (by decide), e 1 (by decide), e 2 (by decide),
    e 3 (by decide), e 4 (by decide)]
  simp only [Nat.cast_add, eval5_add, evalW]

private theorem doubledW {x : W} {u : F} (a : GoodW x 1 u) : GoodW (twiceW x) 2 (u + u) := by
  apply replaceW (addedW a a (by decide))
  intro i _
  apply UScalar.val_eq_imp
  simp only [twiceW, addW, U64.wrapping_mul_val_eq, U64.wrapping_add_val_eq,
    UScalar.ofNatCore_val_eq, two_mul]

private def mixW (p q r s : Quintic) (j : ℕ) : W :=
  let a := liftW p
  let b := liftW q
  let c := liftW r
  let d := liftW s
  let u := addW a b
  let v := addW c d
  let h := addW u v
  match j with
  | 0 => addW (addW h b) u
  | 1 => addW (addW h b) (twiceW c)
  | 2 => addW (addW h d) v
  | _ => addW (addW h d) (twiceW a)

private def mixF (z : Vector24) (i : ℕ) : F :=
  let j := 4 * (i / 4)
  let a := z j
  let b := z (j + 1)
  let c := z (j + 2)
  let d := z (j + 3)
  match i % 4 with
  | 0 => 2 * a + 3 * b + c + d
  | 1 => a + 2 * b + 3 * c + d
  | 2 => a + b + 2 * c + 3 * d
  | _ => 3 * a + b + c + 2 * d

private theorem mix_good {p q r s : Quintic} {z : Vector24} {g : ℕ}
    (hp : CanonF p) (hq : CanonF q) (hr : CanonF r) (hs : CanonF s)
    (ep : absF p = z (4 * g)) (eq : absF q = z (4 * g + 1))
    (er : absF r = z (4 * g + 2)) (es : absF s = z (4 * g + 3))
    (j : ℕ) (hj : j < 4) : GoodW (mixW p q r s j) 7 (mixF z (4 * g + j)) := by
  have a := liftedW hp
  have b := liftedW hq
  have c := liftedW hr
  have d := liftedW hs
  have u := addedW a b (by decide)
  have v := addedW c d (by decide)
  have h := addedW u v (by decide)
  have l := addedW h b (by decide)
  have t := addedW h d (by decide)
  unfold mixF
  rw [show (4 * g + j) / 4 = g by omega, show (4 * g + j) % 4 = j by omega]
  interval_cases j
  · have e := addedW l u (by decide)
    rw [ep, eq, er, es] at e
    refine ⟨e.1, e.2.trans ?_⟩
    change _ = 2 * z (4 * g) + 3 * z (4 * g + 1) + z (4 * g + 2) + z (4 * g + 3); ring
  · have e := addedW l (doubledW c) (by decide)
    rw [ep, eq, er, es] at e
    refine ⟨e.1, e.2.trans ?_⟩
    change _ = z (4 * g) + 2 * z (4 * g + 1) + 3 * z (4 * g + 2) + z (4 * g + 3); ring
  · have e := addedW t v (by decide)
    rw [ep, eq, er, es] at e
    refine ⟨e.1, e.2.trans ?_⟩
    change _ = z (4 * g) + z (4 * g + 1) + 2 * z (4 * g + 2) + 3 * z (4 * g + 3); ring
  · have e := addedW t (doubledW a) (by decide)
    rw [ep, eq, er, es] at e
    refine ⟨e.1, e.2.trans ?_⟩
    change _ = 3 * z (4 * g) + z (4 * g + 1) + z (4 * g + 2) + 2 * z (4 * g + 3); ring

private abbrev Wide5 := Array U64 5#usize
private abbrev Grid (n : Usize) := Array Wide5 n
private abbrev Tiles := Grid 24#usize
private abbrev Totals := Grid 4#usize

private def rowW {n : Usize} (a : Grid n) (j : ℕ) : Wide5 := a.val[j]?.getD default
private def atW {n : Usize} (a : Grid n) (j : ℕ) : W := limb (rowW a j)
private def changeW {n : Usize} (a : Grid n) (i k : Usize) (v : U64) : Grid n :=
  Aeneas.Std.Array.set a i (Aeneas.Std.Array.set (rowW a i.val) k v)

private theorem read_row_w {n : Usize} (a : Grid n) (i : Usize) (hi : i.val < n.val) :
    Array.index_usize a i = Result.ok (rowW a i.val) := by
  have he : i.val < a.val.length := by rw [a.property]; exact hi
  simp [Array.index_usize, rowW, List.getElem?_eq_getElem he]

private theorem read_mut_w {n : Usize} (a : Grid n) (i : Usize) (hi : i.val < n.val) :
    Array.index_mut_usize a i = Result.ok (rowW a i.val, Aeneas.Std.Array.set a i) := by
  simp [Array.index_mut_usize, read_row_w _ _ hi]

private theorem read_w (a : Wide5) (k : Usize) (hk : k.val < 5) :
    Array.index_usize a k = Result.ok (limb a k.val) := by
  have he : k.val < a.val.length := by rw [a.property]; exact hk
  simp [Array.index_usize, limb, List.getElem?_eq_getElem he]

private theorem write_w (a : Wide5) (k : Usize) (hk : k.val < 5) (v : U64) :
    Array.update a k v = Result.ok (Aeneas.Std.Array.set a k v) := by
  have he : k.val < a.val.length := by rw [a.property]; exact hk
  simp [Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem he]

private theorem read_change {n : Usize} (a : Grid n) (i k : Usize) (hi : i.val < n.val)
    (hk : k.val < 5) (v : U64) (j t : ℕ) :
    atW (changeW a i k v) j t = if j = i.val ∧ t = k.val then v else atW a j t := by
  by_cases e : j = i.val
  · subst j
    have er : rowW (changeW a i k v) i.val = Aeneas.Std.Array.set (rowW a i.val) k v := by
      simp [rowW, changeW, Aeneas.Std.Array.set, hi]
    by_cases eq : t = k.val <;> simp [atW, er, limb, Aeneas.Std.Array.set, hk, eq, Ne.symm]
  · have er : rowW (changeW a i k v) j = rowW a j := by
      simp [rowW, changeW, Aeneas.Std.Array.set, Ne.symm e]
    simp [atW, er, e]

private def write4 {n : Usize} (a : Grid n) (i j l m k : Usize) (w : ℕ → W) : Grid n :=
  let u := changeW a i k (w 0 k.val)
  let v := changeW u j k (w 1 k.val)
  let x := changeW v l k (w 2 k.val)
  changeW x m k (w 3 k.val)

private theorem four_changes {n : Usize} (a : Grid n) (i j l m k : Usize) (w : ℕ → W)
    (ej : j.val = i.val + 1) (el : l.val = i.val + 2) (em : m.val = i.val + 3)
    (hi : i.val + 4 ≤ n.val) (hk : k.val < 5) (u t : ℕ) :
    atW (write4 a i j l m k w) u t =
      if i.val ≤ u ∧ u < i.val + 4 ∧ t = k.val then w (u - i.val) t else atW a u t := by
  unfold write4
  rw [read_change _ _ _ (by omega) hk, read_change _ _ _ (by omega) hk,
    read_change _ _ _ (by omega) hk, read_change _ _ _ (by omega) hk]
  by_cases h : t = k.val
  · subst t
    by_cases e : i.val ≤ u ∧ u < i.val + 4
    · have b : u - i.val < 4 := by omega
      generalize he : u - i.val = r at *
      interval_cases r <;> split_ifs <;> first | rfl | omega
    · split_ifs <;> first | rfl | omega
  · simp [h]

private theorem offset4 (i : Usize) (hi : i.val + 4 ≤ 24) (j : Usize) (hj : j.val ≤ 3) :
    (Usize.wrapping_add i j).val = i.val + j.val := by
  have lim : 24 < UScalar.size .Usize := UScalar.hSize 24#usize
  rw [Usize.wrapping_add_val_eq, Nat.mod_eq_of_lt (by omega)]

private def raw4 (x : Tiles) (i k : Usize) (w : ℕ → W) : Tiles :=
  write4 x i (Usize.wrapping_add i 1#usize) (Usize.wrapping_add i 2#usize)
    (Usize.wrapping_add i 3#usize) k w

private def sum4 (y : Totals) (k : Usize) (w : ℕ → W) : Totals :=
  write4 y 0#usize 1#usize 2#usize 3#usize k (fun j => addW (atW y j) (w j))

private theorem mix_step (a b c d : Quintic) (x : Tiles) (y : Totals) (i k : Usize)
    (hi : i.val + 4 ≤ 24) (hk : k.val < 5) :
    let w := mixW a b c d
    external_linear_lazy_24_f_loop0_loop0.body i a b c d x y k =
      Result.ok (.cont (raw4 x i k w, sum4 y k w, Usize.wrapping_add k 1#usize)) := by
  have h0 : i.val < (24#usize).val := by simp; omega
  have h1 : (Usize.wrapping_add i 1#usize).val < (24#usize).val := by
    rw [offset4 _ hi _ (by decide)]; simp; omega
  have h2 : (Usize.wrapping_add i 2#usize).val < (24#usize).val := by
    rw [offset4 _ hi _ (by decide)]; simp; omega
  have h3 : (Usize.wrapping_add i 3#usize).val < (24#usize).val := by
    rw [offset4 _ hi _ (by decide)]; simp; omega
  have e0 : (0#usize).val < (4#usize).val := by decide
  have e1 : (1#usize).val < (4#usize).val := by decide
  have e2 : (2#usize).val < (4#usize).val := by decide
  have e3 : (3#usize).val < (4#usize).val := by decide
  simp only [external_linear_lazy_24_f_loop0_loop0.body, show k < 5#usize from hk,
    ↓reduceIte, V2.Refine.read_at _ _ hk, read_mut_w _ _ h0, read_mut_w _ _ h1, read_mut_w _ _ h2,
    read_mut_w _ _ h3, read_mut_w _ _ e0, read_mut_w _ _ e1, read_mut_w _ _ e2, read_mut_w _ _ e3,
    read_row_w _ _ e0, read_row_w _ _ e1, read_row_w _ _ e2, read_row_w _ _ e3, read_w _ _ hk,
    write_w _ _ hk, bind_ok, bind_lift, Aeneas.Std.uncurry]
  have other (t : Totals) (m : Usize) (u : Wide5) (j : ℕ) (e : j ≠ m.val) :
      rowW (Aeneas.Std.Array.set t m u) j = rowW t j := by
    simp [rowW, Aeneas.Std.Array.set, Ne.symm e]
  simp only [raw4, sum4, write4, changeW, atW, mixW, addW, twiceW, liftW,
    other _ 0#usize _ (1#usize).val (by decide), other _ 0#usize _ (2#usize).val (by decide),
    other _ 0#usize _ (3#usize).val (by decide), other _ 1#usize _ (2#usize).val (by decide),
    other _ 1#usize _ (3#usize).val (by decide), other _ 2#usize _ (3#usize).val (by decide)]
  rfl

private theorem mix_inner (a b c d : Quintic) (x : Tiles) (y : Totals) (i k : Usize)
    (hi : i.val + 4 ≤ 24) :
    let w := mixW a b c d
    ∃ u v, external_linear_lazy_24_f_loop0_loop0 x y i a b c d k = Result.ok (u, v) ∧
      (∀ j t, t < 5 → atW u j t = if i.val ≤ j ∧ j < i.val + 4 ∧ k.val ≤ t then
        w (j - i.val) t else atW x j t) ∧
      (∀ j < 4, ∀ t < 5, atW v j t = if k.val ≤ t then
        addW (atW y j) (w j) t else atW y j t) := by
  intro w
  generalize hf : 5 - k.val = m
  induction m generalizing k x y with
  | zero =>
    have done : ¬ k < 5#usize := by change ¬ k.val < 5; omega
    refine ⟨x, y, ?_, fun j t ht => (ite_eq_right (by omega)).symm,
      fun j hj t ht => (ite_eq_right (by omega)).symm⟩
    unfold external_linear_lazy_24_f_loop0_loop0
    rw [loop]
    simp only [external_linear_lazy_24_f_loop0_loop0.body, done, ↓reduceIte, bind_ok]
  | succ m ih =>
    have hk : k.val < 5 := by omega
    have next := next_val k 5#usize hk
    obtain ⟨u, v, ev, ru, rv⟩ := ih (raw4 x i k w) (sum4 y k w) (Usize.wrapping_add k 1#usize) (by omega)
    refine ⟨u, v, ?_, ?_, ?_⟩
    · unfold external_linear_lazy_24_f_loop0_loop0 at ev ⊢
      rw [loop]
      simp only [mix_step _ _ _ _ _ _ _ _ hi hk, bind_ok]
      exact ev
    · intro j t ht
      rw [ru _ _ ht, raw4, four_changes _ _ _ _ _ _ _
        (offset4 _ hi _ (by decide)) (offset4 _ hi _ (by decide)) (offset4 _ hi _ (by decide)) hi hk, next]
      split_ifs <;> first | rfl | omega
    · intro j hj t ht
      have e := four_changes y 0#usize 1#usize 2#usize 3#usize k (fun z => addW (atW y z) (w z))
        rfl rfl rfl (by decide) hk j t
      change atW (sum4 y k w) j t = _ at e
      simp only [UScalar.ofNatCore_val_eq, Nat.zero_le, Nat.zero_add, hj, true_and, Nat.sub_zero] at e
      rw [rv j hj t ht, next]
      simp only [addW] at e ⊢
      rw [e]
      split_ifs <;> first | rfl | omega

private def MixAccum (x : Tiles) (y : Totals) (z : Vector24) (g : ℕ) : Prop :=
  (∀ j < 4 * g, GoodW (atW x j) 7 (mixF z j)) ∧
  ∀ j < 4, GoodW (atW y j) (7 * g) (∑ t ∈ Finset.range g, mixF z (4 * t + j))

private theorem accum_step (s : State24) (z : Vector24) (hs : Represents24 s z)
    (x : Tiles) (y : Totals) (g : Usize) (hg : g.val < 6) (acc : MixAccum x y z g.val) :
    ∃ u v, external_linear_lazy_24_f_loop0.body s x y g =
      Result.ok (.cont (u, v, Usize.wrapping_add g 1#usize)) ∧ MixAccum u v z (g.val + 1) := by
  let i := Usize.wrapping_mul 4#usize g
  have lim : 24 < UScalar.size .Usize := UScalar.hSize 24#usize
  have ei : i.val = 4 * g.val := by
    rw [show i = _ from rfl, Usize.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq,
      Nat.mod_eq_of_lt (by omega)]
  have hi : i.val + 4 ≤ 24 := by omega
  have read (k : Usize) (p : ℕ) (h : k.val = p) (lt : p < 24) :
      ∃ a, Array.index_usize s k = Result.ok a ∧ CanonF a ∧ absF a = z p := by
    have b : k.val < 24 := by omega
    exact ⟨_, lane_read _ _ b, hs.1 _, (hs.2 _).trans (congrArg z h)⟩
  obtain ⟨a, ea, ca, va⟩ := read i _ ei (by omega)
  obtain ⟨b, eb, cb, vb⟩ := read (Usize.wrapping_add i 1#usize) (4 * g.val + 1)
    (by rw [offset4 _ hi _ (by decide), ei]; rfl) (by omega)
  obtain ⟨c, ec, cc, vc⟩ := read (Usize.wrapping_add i 2#usize) (4 * g.val + 2)
    (by rw [offset4 _ hi _ (by decide), ei]; rfl) (by omega)
  obtain ⟨d, ed, cd, vd⟩ := read (Usize.wrapping_add i 3#usize) (4 * g.val + 3)
    (by rw [offset4 _ hi _ (by decide), ei]; rfl) (by omega)
  obtain ⟨u, v, ev, ru, rv⟩ := mix_inner a b c d x y i 0#usize hi
  have good := mix_good ca cb cc cd va vb vc vd
  refine ⟨u, v, ?_, ?_, ?_⟩
  · unfold i at ea eb ec ed ev
    simp only [external_linear_lazy_24_f_loop0.body, show g < 6#usize from hg,
      ↓reduceIte, bind_ok, bind_lift, ea, eb, ec, ed, ev, Aeneas.Std.uncurry]
  · intro j hj
    by_cases old : j < 4 * g.val
    · apply replaceW (acc.1 _ old)
      intro t ht; rw [ru _ _ ht, ite_eq_right (by omega)]
    have hv := good (j - i.val) (by omega)
    rw [show 4 * g.val + (j - i.val) = j by omega] at hv
    apply replaceW hv
    intro t ht; rw [ru _ _ ht, ite_eq_left ⟨by omega, by omega, Nat.zero_le _⟩]
  · intro j hj
    rw [Finset.sum_range_succ, show 7 * (g.val + 1) = 7 * g.val + 7 by omega]
    apply replaceW (addedW (acc.2 j hj) (good _ hj) (by omega))
    intro t ht
    simp only [rv j hj t ht, UScalar.ofNatCore_val_eq, Nat.zero_le, ↓reduceIte]

private theorem accum_loop (s : State24) (z : Vector24) (hs : Represents24 s z)
    (x : Tiles) (y : Totals) (g : Usize) (hg : g.val ≤ 6) (acc : MixAccum x y z g.val) :
    ∃ u v, external_linear_lazy_24_f_loop0 s x y g = Result.ok (u, v) ∧ MixAccum u v z 6 := by
  generalize hf : 6 - g.val = n
  induction n generalizing x y g with
  | zero =>
    have stop : ¬ g < 6#usize := by change ¬ g.val < 6; omega
    rw [show g.val = 6 by omega] at acc
    refine ⟨x, y, ?_, acc⟩
    unfold external_linear_lazy_24_f_loop0; rw [loop]
    simp only [external_linear_lazy_24_f_loop0.body, stop, ↓reduceIte, bind_ok]
  | succ n ih =>
    have lt : g.val < 6 := by omega
    have next := next_val g 6#usize lt
    obtain ⟨a, b, step, ok⟩ := accum_step s z hs x y g lt acc
    rw [← next] at ok
    obtain ⟨u, v, e, h⟩ := ih a b (Usize.wrapping_add g 1#usize) (by omega) ok (by omega)
    refine ⟨u, v, ?_, h⟩
    unfold external_linear_lazy_24_f_loop0 at e ⊢; rw [loop]
    simp only [step, bind_ok]; exact e

private def zeroGrid (n : Usize) : Grid n := Array.repeat n (Array.repeat 5#usize 0#u64)

private theorem mix_start (z : Vector24) : MixAccum (zeroGrid 24#usize) (zeroGrid 4#usize) z 0 := by
  refine ⟨fun j hj => by omega, ?_⟩
  intro j hj
  have zero (t : ℕ) (ht : t < 5) : atW (zeroGrid 4#usize) j t = 0#u64 := by
    simp only [atW, limb, rowW, zeroGrid, Array.repeat_val, List.getElem?_replicate,
      UScalar.ofNatCore_val_eq, hj, ht, ↓reduceIte, Option.getD_some]
  apply replaceW (w := fun _ => 0#u64) _ zero
  exact ⟨fun k _ => by simp, by simp [evalW, eval5]⟩

private theorem finish_step (x : Tiles) (y : Totals) (z : Vector24) (acc : MixAccum x y z 6) :
    applies24 (external_linear_lazy_24_f_loop1.body x y) (fun j _ => V2.Sound.IOP.Payment.external z j.val) 24#usize := by
  constructor
  · intro s i hs hi
    have lo : (i &&& 3#usize).val = i.val % 4 := usize_and_3 i
    have lt : (i &&& 3#usize).val < (4#usize).val := by rw [lo]; exact Nat.mod_lt _ (by decide)
    let w := addW (atW x i.val) (atW y (i.val % 4))
    have h : GoodW w 49 (V2.Sound.IOP.Payment.external z i.val) := by
      have h1 := addedW (acc.1 i.val hi) (acc.2 (i.val % 4) (by omega)) (by decide)
      rw [← Fin.sum_univ_eq_sum_range] at h1
      exact h1
    have bound (k : ℕ) (hk : k < 5) : (w k).val ≤ 4611686009837453316 :=
      le_trans (h.1 k hk) (by decide)
    obtain ⟨a, ea, ca, ra⟩ := red1_refines _ (bound 0 (by decide))
    obtain ⟨b, eb, cb, rb⟩ := red1_refines _ (bound 1 (by decide))
    obtain ⟨c, ec, cc, rc⟩ := red1_refines _ (bound 2 (by decide))
    obtain ⟨d, ed, cd, rd⟩ := red1_refines _ (bound 3 (by decide))
    obtain ⟨e, ee, ce, re⟩ := red1_refines _ (bound 4 (by decide))
    refine lane_update hs hi (five a b c d e) ⟨ca, cb, cc, cd, ce⟩ ?_ ?_
    · rw [abs_five, ra, rb, rc, rd, re]; exact h.2
    intro t et
    unfold five at et
    unfold w addW atW at ea eb ec ed ee
    simp only [external_linear_lazy_24_f_loop1.body, hi, ↓reduceIte, read_row_w _ _ hi,
      read_row_w _ _ lt, lo, idx0, idx1, idx2, idx3, idx4, ea, eb, ec, ed, ee, bind_lift, bind_ok, et]
  · intro s i hi
    simp only [external_linear_lazy_24_f_loop1.body, hi, ↓reduceIte]

private theorem external_linear_refines (s : State24) (z : Vector24) (hs : Represents24 s z) :
    ∃ u, external_linear_lazy_24_f s = Result.ok u ∧ Represents24 u (V2.Sound.IOP.Payment.external z) := by
  obtain ⟨u, v, ev, h⟩ := accum_loop s z hs _ _ 0#usize (by decide) (mix_start z)
  obtain ⟨a, ea, ca, ra⟩ := lane_layer (finish_step u v z h) s hs.1
  refine ⟨a, ?_, ca, ra⟩
  unfold zeroGrid at ev
  simp only [external_linear_lazy_24_f, ev, bind_ok, Aeneas.Std.uncurry]
  exact ea

private theorem packed_linear_refines {s : State24} {v : Vector24} (e : Represents24 s v) :
    ∃ a u, external_linear_packed_24_f s = Result.ok (a, u) ∧ Represents6 a (V2.Sound.IOP.Payment.external v) ∧
      Represents24 u (V2.Sound.IOP.Payment.external v) := by
  obtain ⟨u, eu, cu⟩ := external_linear_refines s v e
  obtain ⟨a, ea, ca⟩ := packing_groups u _ cu
  exact ⟨a, u, by simp only [external_linear_packed_24_f, eu, ea, bind_ok], ca, cu⟩

theorem eval_full_24_f_refines (s : State24) (z l : Vector24) (a b c : Quintic)
    (hs : Represents24 s z) (ha : CanonF a) (hb : CanonF b) (hc : CanonF c)
    (va : absF a = l 1) (vb : absF b = l 9) (vc : absF c = l 10) :
    ∃ out, eval_full_24_f s (Array.make 3#usize [a, b, c]) = Result.ok out ∧
      Represents6 out (externalRound (fullRC l 1) (externalRound (fullRC l 0) z)) := by
  obtain ⟨u, eu, cu, ru⟩ := nonlinear_layer s a b c hs.1 ha hb hc
  obtain ⟨_, _, h2, h3⟩ := initial_table
  obtain ⟨h4, h5, h6, h7⟩ := final_table
  have first : Represents24 u (fun i => (z i + fullRC l 0 i) ^ 5) := by
    refine ⟨cu, fun j => ?_⟩
    rw [ru, nonlinear24, shift24, hs.2, va, vb, vc, constant_value h2, constant_value h4, constant_value h6]
    simp only [fullRC, add_assoc]
  obtain ⟨v, ev, cv⟩ := external_linear_refines u _ first
  obtain ⟨w, ew, cw, rw'⟩ := full_second v a b c cv.1 ha hb hc
  have second : Represents24 w (fun i => (externalRound (fullRC l 0) z i + fullRC l 1 i) ^ 5) := by
    refine ⟨cw, fun j => ?_⟩
    rw [rw', second24, shift24, cv.2, va, vb, vc, constant_value h3, constant_value h5, constant_value h7]
    simp only [fullRC, externalRound, add_assoc]
  obtain ⟨out, t, et, ct, _⟩ := packed_linear_refines second
  exact ⟨out, by simp only [eval_full_24_f, eu, ev, ew, et, bind_ok, Aeneas.Std.uncurry], ct⟩

theorem eval_leading_24_f_refines (s u : State24) (z flipped : Vector24)
    (hs : Represents24 s z) (hu : Represents24 u flipped) :
    ∃ out, eval_leading_24_f s u = Result.ok out ∧
      Represents6 out (full 1 (full 0 (V2.Sound.IOP.Payment.external fun i => if i < 14 then z i + flipped i else z i))) := by
  obtain ⟨a, ea, ca, ra⟩ := leading_rate s u hs.1 hu.1
  have rate : Represents24 a (fun i => if i < 14 then z i + flipped i else z i) :=
    ⟨ca, fun j => by rw [ra, hs.2, hu.2]⟩
  obtain ⟨b, eb, cb⟩ := external_linear_refines a _ rate
  obtain ⟨c, ec, cc, rc⟩ := leading_first b cb.1
  obtain ⟨h0, h1, _⟩ := initial_table
  let v := V2.Sound.IOP.Payment.external fun i => if i < 14 then z i + flipped i else z i
  have first : Represents24 c (fun i => (v i + extRC 0 i) ^ 5) := by
    refine ⟨cc, fun j => ?_⟩
    rw [rc, lead24, cb.2, constant_value h0]
  obtain ⟨d, ed, cd⟩ := external_linear_refines c _ first
  obtain ⟨e, ee, ce, re⟩ := leading_second d cd.1
  have second : Represents24 e (fun i => (full 0 v i + extRC 1 i) ^ 5) := by
    refine ⟨ce, fun j => ?_⟩
    rw [re, lead24, cd.2, constant_value h1]; rfl
  obtain ⟨out, t, et, ct, _⟩ := packed_linear_refines second
  exact ⟨out, by simp only [eval_leading_24_f, ea, eb, ec, ed, ee, et, bind_ok, Aeneas.Std.uncurry], ct⟩

/-! ## Section 4: Internal linear layer & rounds -/

private def sumStep (a : Wide5) (q : Quintic) : Wide5 :=
  let w := addW (limb a) (liftW q)
  five (w 0) (w 1) (w 2) (w 3) (w 4)

private theorem sum_untouched (a : Wide5) (i : Usize) (v : U64) (j : ℕ) (ne : i.val ≠ j) :
    limb (Aeneas.Std.Array.set a i v) j = limb a j := by
  simp [limb, Aeneas.Std.Array.set, ne]

private theorem sum_store (s : Wide5) (a b c d e : U64) :
    (Aeneas.Std.Array.set (Aeneas.Std.Array.set (Aeneas.Std.Array.set (Aeneas.Std.Array.set
      (Aeneas.Std.Array.set s 0#usize a) 1#usize b) 2#usize c) 3#usize d) 4#usize e) =
      five a b c d e := by
  rw [← expand_five s]
  apply Aeneas.Std.Array.ext
  simp only [Aeneas.Std.Array.set_val_eq, UScalar.ofNatCore_val_eq, five, Array.make_val]
  rfl

private theorem sum_step (s : State24) (a : Wide5) (i : Usize) (hi : i.val < 24) :
    internal_linear_lazy_24_f_loop0.body s a i =
      Result.ok (.cont (sumStep a (laneAt s ⟨i.val, hi⟩), inc i)) := by
  simp only [internal_linear_lazy_24_f_loop0.body, show i < 24#usize from hi,
    ↓reduceIte, lane_read _ _ hi, bind_ok, bind_lift, idx0, idx1, idx2, idx3, idx4,
    write_w _ 0#usize (by decide), write_w _ 1#usize (by decide), write_w _ 2#usize (by decide),
    write_w _ 3#usize (by decide), write_w _ 4#usize (by decide)]
  simp only [sum_untouched _ 0#usize _ 1 (by decide), sum_untouched _ 0#usize _ 2 (by decide),
    sum_untouched _ 0#usize _ 3 (by decide), sum_untouched _ 0#usize _ 4 (by decide),
    sum_untouched _ 1#usize _ 2 (by decide), sum_untouched _ 1#usize _ 3 (by decide),
    sum_untouched _ 1#usize _ 4 (by decide), sum_untouched _ 2#usize _ 3 (by decide),
    sum_untouched _ 2#usize _ 4 (by decide), sum_untouched _ 3#usize _ 4 (by decide), sum_store]
  rfl

private theorem internal_sum_loop (s : State24) (z : Vector24) (hs : Represents24 s z)
    (a : Wide5) (i : Usize) (hi : i.val ≤ 24)
    (ha : GoodW (limb a) i.val (∑ j ∈ Finset.range i.val, z j)) :
    ∃ u, internal_linear_lazy_24_f_loop0 s a i = Result.ok u ∧
      GoodW (limb u) 24 (∑ j : Fin 24, z j.val) := by
  generalize hf : 24 - i.val = n
  induction n generalizing a i with
  | zero =>
    have stop : ¬ i < 24#usize := by change ¬ i.val < 24; omega
    rw [show i.val = 24 by omega, ← Fin.sum_univ_eq_sum_range] at ha
    refine ⟨a, ?_, ha⟩
    unfold internal_linear_lazy_24_f_loop0; rw [loop]
    simp only [internal_linear_lazy_24_f_loop0.body, stop, ↓reduceIte, bind_ok]
  | succ n ih =>
    have lt : i.val < 24 := by omega
    have next : (inc i).val = i.val + 1 := next_val i 24#usize lt
    let j : Fin 24 := ⟨i.val, lt⟩
    have step : GoodW (limb (sumStep a (laneAt s j))) (inc i).val
        (∑ k ∈ Finset.range (inc i).val, z k) := by
      rw [next, Finset.sum_range_succ, ← show absF (laneAt s j) = z i.val from hs.2 j]
      apply replaceW (addedW ha (liftedW (hs.1 j)) (by omega))
      intro k hk; interval_cases k <;> rfl
    obtain ⟨u, run, ok⟩ := ih _ (inc i) (by omega) step (by omega)
    refine ⟨u, ?_, ok⟩
    unfold internal_linear_lazy_24_f_loop0 at run ⊢; rw [loop]
    simp only [sum_step _ _ _ lt, bind_ok]; exact run

private theorem internal_sum (s : State24) (z : Vector24) (hs : Represents24 s z) :
    ∃ u, internal_linear_lazy_24_f_loop0 s (Array.repeat 5#usize 0#u64) 0#usize = Result.ok u ∧
      GoodW (limb u) 24 (∑ j : Fin 24, z j.val) := by
  apply internal_sum_loop s z hs _ _ (by decide)
  apply replaceW (w := fun _ => 0#u64)
  · exact ⟨fun k _ => by simp, by simp [evalW, eval5]⟩
  · intro k hk; interval_cases k <;> rfl

private def firstTerm (a : U64) (q : U32) : U64 :=
  U64.wrapping_sub (U64.wrapping_add a (U64.wrapping_mul 2#u64 P_U64))
    (U64.wrapping_mul 2#u64 (UScalar.cast .U64 q))

private def shiftedTerm (sh : U32) (a : U64) (q : U32) : U64 :=
  U64.wrapping_add a (U64.wrapping_shl (UScalar.cast .U64 q) sh)

private def Diagonal (f : U64 → U32 → U64) (t : M) : Prop :=
  ∀ (a : U64) (q : U32), a.val ≤ 24 * 2147483647 → CanonM31 q →
    ∃ v, red1 (f a q) = Result.ok v ∧ CanonM31 v ∧ absM31 v = (a.val : M) + t * absM31 q

private theorem first_term : Diagonal firstTerm (-2) := by
  intro a q ha hq
  have qsmall : q.val < 2147483647 := hq
  have cast : (UScalar.cast .U64 q).val = q.val := core.convert.num.FromU64U32.from_val_eq q
  have val : (firstTerm a q).val = a.val + 2 * p - 2 * q.val := by
    have hp : (U64.wrapping_mul 2#u64 P_U64).val = 2 * p := by rw [P_U64]; decide
    have h : (U64.wrapping_mul 2#u64 (UScalar.cast .U64 q)).val = 2 * q.val := by
      rw [u64_mul_no_wrap _ _ (by rw [cast, UScalar.ofNatCore_val_eq]; omega), cast]; rfl
    have sum := u64_add_no_wrap a (U64.wrapping_mul 2#u64 P_U64)
      (by rw [hp]; change a.val + 2 * 2147483647 < _; omega)
    rw [firstTerm, u64_sub_no_wrap _ _ (by rw [sum, hp, h]; change _ ≤ a.val + 2 * 2147483647; omega),
      sum, hp, h]
  have le : 2 * q.val ≤ a.val + 2 * p := by change _ ≤ a.val + 2 * 2147483647; omega
  obtain ⟨v, run, cv, eq⟩ := red1_refines (firstTerm a q)
    (by rw [val]; change a.val + 2 * 2147483647 - _ ≤ _; omega)
  refine ⟨v, run, cv, ?_⟩
  rw [eq, val, Nat.cast_sub le, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self]
  simp [absM31, sub_eq_add_neg]

private theorem shifted_term (sh : U32) (small : sh.val ≤ 22) :
    Diagonal (shiftedTerm sh) (2 ^ sh.val) := by
  intro a q ha hq
  have bound : q.val * 2 ^ sh.val ≤ 2147483647 * 4194304 :=
    Nat.mul_le_mul (show q.val ≤ 2147483647 from Nat.le_of_lt hq)
      (Nat.pow_le_pow_right (by decide : 0 < 2) small)
  have val : (U64.wrapping_shl (UScalar.cast .U64 q) sh).val = q.val * 2 ^ sh.val := by
    change ((UScalar.cast .U64 q).bv <<< (sh.val % 64)).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (show sh.val < 64 by omega), Nat.shiftLeft_eq]
    change ((UScalar.cast .U64 q).val * 2 ^ sh.val) % 18446744073709551616 = _
    rw [show (UScalar.cast .U64 q).val = q.val from core.convert.num.FromU64U32.from_val_eq q,
      Nat.mod_eq_of_lt (by omega)]
  have sum : (shiftedTerm sh a q).val = a.val + q.val * 2 ^ sh.val := by
    rw [shiftedTerm, u64_add_no_wrap _ _ (by rw [val]; omega), val]
  obtain ⟨v, run, cv, eq⟩ := red1_refines (shiftedTerm sh a q) (by rw [sum]; omega)
  exact ⟨v, run, cv, by rw [eq, sum, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]; rfl⟩

private theorem diagonal_lane {f : U64 → U32 → U64} {t : M} (diag : Diagonal f t)
    {sums : Wide5} {total : F} (sum : GoodW (limb sums) 24 total) {q : Quintic} (can : CanonF q) :
    ∃ a b c d e, red1 (f (limb sums 0) (limb q 0)) = Result.ok a ∧
      red1 (f (limb sums 1) (limb q 1)) = Result.ok b ∧
      red1 (f (limb sums 2) (limb q 2)) = Result.ok c ∧
      red1 (f (limb sums 3) (limb q 3)) = Result.ok d ∧
      red1 (f (limb sums 4) (limb q 4)) = Result.ok e ∧
      CanonF (five a b c d e) ∧
      absF (five a b c d e) = total + algebraMap M F t * absF q := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := can
  obtain ⟨a, e0, c0, r0⟩ := diag _ _ (sum.1 0 (by decide)) h0
  obtain ⟨b, e1, c1, r1⟩ := diag _ _ (sum.1 1 (by decide)) h1
  obtain ⟨c, e2, c2, r2⟩ := diag _ _ (sum.1 2 (by decide)) h2
  obtain ⟨d, e3, c3, r3⟩ := diag _ _ (sum.1 3 (by decide)) h3
  obtain ⟨e, e4, c4, r4⟩ := diag _ _ (sum.1 4 (by decide)) h4
  refine ⟨a, b, c, d, e, e0, e1, e2, e3, e4, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  rw [abs_five, r0, r1, r2, r3, r4, eval5_add, ← sum.2, evalW, absF]
  simp only [eval5, map_mul]; ring

private theorem shift_table (i : Usize) (hi : i.val < 23) :
    ∃ v, Array.index_usize INTERNAL_SHIFTS_24 i = Result.ok v ∧
      (core.convert.num.FromU32U8.from v).val = i.val := by
  have tab : ∀ j : Fin 23, (core.convert.num.FromU32U8.from
      (INTERNAL_SHIFTS_24.val[j.val]'(by rw [INTERNAL_SHIFTS_24.property]; exact j.isLt))).val = j.val := by
    simp only [INTERNAL_SHIFTS_24, Array.make_val]; decide
  have lt : i.val < INTERNAL_SHIFTS_24.val.length := by rw [INTERNAL_SHIFTS_24.property]; exact hi
  exact ⟨_, by simp [Array.index_usize, List.getElem?_eq_getElem lt], tab ⟨i.val, hi⟩⟩

private def shiftedMap (total : F) : LaneMap := fun j x => total + 2 ^ (j.val - 1) * x

private theorem shift_step {sums : Wide5} {total : F} (sum : GoodW (limb sums) 24 total)
    {s : State24} (hs : valid24 s) {i : Usize} (pos : 1 ≤ i.val) (hi : i < 24#usize) :
    Updates (internal_linear_lazy_24_f_loop1.body sums) (shiftedMap total) s i := by
  have lt : i.val < 24 := hi
  have sub : (Usize.wrapping_sub i 1#usize).val = i.val - 1 := by
    rw [usize_sub_val_le (by simp only [UScalar.ofNatCore_val_eq]; omega)]
    simp only [UScalar.ofNatCore_val_eq]
  obtain ⟨v, ev, rv⟩ := shift_table _ (by rw [sub]; omega)
  rw [sub] at rv
  obtain ⟨a, b, c, d, e, ea, eb, ec, ed, ee, can, val⟩ := diagonal_lane
    (shifted_term (core.convert.num.FromU32U8.from v) (by rw [rv]; omega)) sum (hs ⟨i.val, lt⟩)
  refine lane_update hs lt _ can ?_ ?_
  · rw [val, rv, map_pow, map_ofNat]; rfl
  intro t et
  unfold five at et
  unfold shiftedTerm at ea eb ec ed ee
  simp only [internal_linear_lazy_24_f_loop1.body, hi, ↓reduceIte, ev, lane_read _ _ lt,
    idx0, idx1, idx2, idx3, idx4, ea, eb, ec, ed, ee, bind_lift, bind_ok, et]

private theorem shift_loop {sums : Wide5} {total : F} (sum : GoodW (limb sums) 24 total)
    (s : State24) (hs : valid24 s) (i : Usize) (pos : 1 ≤ i.val) :
    ∃ y, internal_linear_lazy_24_f_loop1 s sums i = Result.ok y ∧ valid24 y ∧
      ∀ j, absF (laneAt y j) = if i.val ≤ j.val then
        shiftedMap total j (absF (laneAt s j)) else absF (laneAt s j) := by
  generalize hf : 24 - i.val = m
  induction m generalizing s i with
  | zero =>
    have done : ¬ i < 24#usize := by change ¬ i.val < 24; omega
    refine ⟨s, ?_, hs, fun j => by rw [ite_eq_right (by omega)]⟩
    unfold internal_linear_lazy_24_f_loop1; rw [loop]
    simp only [internal_linear_lazy_24_f_loop1.body, done, ↓reduceIte, bind_ok]
  | succ m ih =>
    have hi : i.val < 24 := by omega
    have next := next_val i 24#usize hi
    obtain ⟨v, ev, cv, rv⟩ := shift_step sum hs pos hi
    obtain ⟨y, ey, cy, ry⟩ := ih v cv (Usize.wrapping_add i 1#usize) (by omega) (by omega)
    refine ⟨y, ?_, cy, ?_⟩
    · unfold internal_linear_lazy_24_f_loop1 at ey ⊢; rw [loop]
      simp only [ev, bind_ok]; exact ey
    · intro j; rw [ry, rv, next]; split_ifs <;> first | rfl | omega

private def internalLinear (z : Vector24) : Vector24 :=
  let total := ∑ j : Fin 24, z j.val
  fun i => if i = 0 then total - 2 * z 0 else total + 2 ^ (i - 1) * z i

private theorem internal_linear_refines (s : State24) (z : Vector24) (hs : Represents24 s z) :
    ∃ y, internal_linear_lazy_24_f s = Result.ok y ∧ Represents24 y (internalLinear z) := by
  obtain ⟨sums, es, sum⟩ := internal_sum s z hs
  obtain ⟨a, b, c, d, e, ea, eb, ec, ed, ee, can, val⟩ := diagonal_lane first_term sum (hs.1 ⟨(0#usize).val, by decide⟩)
  obtain ⟨u, eu, ru⟩ := lane_write s 0#usize (by decide) (five a b c d e)
  have cu : valid24 u := by intro j; rw [ru]; split; exact can; exact hs.1 j
  obtain ⟨y, ey, cy, ry⟩ := shift_loop sum u cu 1#usize (by decide)
  refine ⟨y, ?_, cy, ?_⟩
  · unfold firstTerm at ea eb ec ed ee
    simp only [internal_linear_lazy_24_f, es, lane_read _ 0#usize (by decide),
      idx0, idx1, idx2, idx3, idx4, ea, eb, ec, ed, ee, bind_lift, bind_ok,
      write_at _ 0#usize _ (by decide), write_at _ 1#usize _ (by decide),
      write_at _ 2#usize _ (by decide), write_at _ 3#usize _ (by decide),
      write_at _ 4#usize _ (by decide), write_all, eu, ey]
  · intro j
    rw [ry, ru]
    simp only [UScalar.ofNatCore_val_eq, internalLinear, shiftedMap]
    by_cases h : j.val = 0
    · rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_left h, val, hs.2, map_neg, map_ofNat]
      simp [sub_eq_add_neg]
    · rw [ite_eq_left (by omega), ite_eq_right h, ite_eq_right h, hs.2]

private theorem internal_round_refines (s : State24) (z : Vector24) (q c : Quintic) (u k : F)
    (hs : Represents24 s z) (hq : CanonF q) (hc : CanonF c) (eq : absF q = u) (ec : absF c = k) :
    ∃ a b t y, Quintic.add q c = Result.ok a ∧ Quintic.pow5 a = Result.ok b ∧
      Array.update s 0#usize b = Result.ok t ∧ internal_linear_lazy_24_f t = Result.ok y ∧
      Represents24 y (internalRound k z u) := by
  obtain ⟨a, ea, ca, ra⟩ := f_add q c hq hc
  obtain ⟨b, eb, cb, rb⟩ := power_five a ca
  obtain ⟨t, et, rt⟩ := lane_write s 0#usize (by decide) b
  have ht : Represents24 t (fun i => if i = 0 then (u + k) ^ 5 else z i) := by
    constructor
    · intro j; rw [rt]; split; exact cb; exact hs.1 j
    · intro j; rw [rt]; simp only [UScalar.ofNatCore_val_eq, apply_ite absF, rb, ra, eq, ec, hs.2]
  obtain ⟨y, ey, ry⟩ := internal_linear_refines _ _ ht
  exact ⟨a, b, t, y, ea, eb, et, ey, ry⟩

/-! ## Section 5: `m31_dot`, `eval_double_24_f`, `eval_quad_24_f` -/

private theorem m31_dot_loop_refines (x : Slice Quintic) (w : Slice U32)
    (xv : ℕ → F) (wv : ℕ → F) (hlen : x.val.length = w.val.length)
    (hx : ∀ j < x.val.length, ∃ q, x.val[j]? = some q ∧ CanonF q ∧ absF q = xv j)
    (hw : ∀ j < w.val.length, ∃ m, w.val[j]? = some m ∧ CanonM31 m ∧ algebraMap M F (absM31 m) = wv j)
    (dot : ScalarDot) (n : ℕ) (v : F) (hdot : ScalarDotVal dot n v)
    (i : Usize) (hi : i.val ≤ x.val.length) (hroom : n + (x.val.length - i.val) < UScalar.size .Usize) :
    ∃ out, m31_dot_loop x w dot i = Result.ok out ∧
      ScalarDotVal out (n + (x.val.length - i.val))
        (v + ∑ j : Fin x.val.length, if i.val ≤ j.val then xv j.val * wv j.val else 0) := by
  have hS := usize_size_ge
  induction hd : x.val.length - i.val generalizing dot n v i with
  | zero =>
    have stop : ¬ (i < Slice.len x) := by change ¬ (i.val < x.val.length); omega
    refine ⟨dot, ?_, ?_⟩
    · unfold m31_dot_loop; rw [loop]; simp [m31_dot_loop.body, stop]
    · rw [Finset.sum_eq_zero (fun j _ => ite_eq_right (by omega)), add_zero, add_zero]; exact hdot
  | succ rem ih =>
    have hilt : i.val < x.val.length := by omega
    have hcond : i < Slice.len x := hilt
    obtain ⟨qi, hqi, cqi, vqi⟩ := hx i.val hilt
    obtain ⟨mi, hmi, cmi, vmi⟩ := hw i.val (by omega)
    obtain ⟨dot1, edot1, hdot1⟩ := scalar_dot_push hdot (by omega) cqi cmi
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      have hlen_lt : x.val.length < UScalar.size .Usize := by
        simpa [Slice.len_val] using UScalar.hSize (Slice.len x)
      rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; change i.val + 1 < UScalar.size .Usize; omega)]; rfl
    obtain ⟨out, eout, hout⟩ := ih dot1 (n + 1) _ hdot1 (Usize.wrapping_add i 1#usize)
      (by omega) (by omega) (by omega)
    refine ⟨out, ?_, ?_⟩
    · have hbody : m31_dot_loop.body x w dot i = Result.ok (.cont (dot1, Usize.wrapping_add i 1#usize)) := by
        simp only [m31_dot_loop.body, hcond, ↓reduceIte,
          slice_index_of_getElem? x i hqi, slice_index_of_getElem? w i hmi, edot1, bind_lift, bind_ok]
      unfold m31_dot_loop; rw [loop]; simp only [hbody, bind_ok]; exact eout
    · have hsplit : (∑ j : Fin x.val.length, if i.val ≤ j.val then xv j.val * wv j.val else 0) =
          xv i.val * wv i.val +
          ∑ j : Fin x.val.length, if i.val + 1 ≤ j.val then xv j.val * wv j.val else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨i.val, hilt⟩ : Fin x.val.length))]
        simp only [le_refl, ↓reduceIte]; congr 1
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨i.val, hilt⟩ : Fin x.val.length))]
        simp only [show ¬ (i.val + 1 ≤ i.val) by omega, ↓reduceIte, add_zero]
        apply Finset.sum_congr rfl; intro j hj
        have hne : j.val ≠ i.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        by_cases hc : i.val ≤ j.val
        · rw [ite_eq_left hc, ite_eq_left (by omega)]
        · rw [ite_eq_right hc, ite_eq_right (by omega)]
      rw [show n + (rem + 1) = n + 1 + rem by omega, hsplit, ← add_assoc]
      simpa only [vqi, vmi, hi1] using hout

private theorem m31_dot3_refines (a b c : Quintic) (i j k : U32)
    (ha : CanonF a) (hb : CanonF b) (hc : CanonF c)
    (hi : CanonM31 i) (hj : CanonM31 j) (hk : CanonM31 k) :
    ∃ z, m31_dot (Array.to_slice (Array.make 3#usize [a, b, c]))
      (Array.to_slice (Array.make 3#usize [i, j, k])) = Result.ok z ∧ CanonF z ∧
      absF z = absF a * algebraMap M F (absM31 i) + absF b * algebraMap M F (absM31 j) +
        absF c * algebraMap M F (absM31 k) := by
  have hS := usize_size_ge
  let xs := Array.to_slice (Array.make 3#usize [a, b, c])
  let ws := Array.to_slice (Array.make 3#usize [i, j, k])
  have hxl : xs.val.length = 3 := rfl
  have hwl : ws.val.length = 3 := rfl
  obtain ⟨d0, ed0, hd0⟩ := scalar_dot_init
  obtain ⟨d1, ed1, hd1⟩ := m31_dot_loop_refines xs ws
    (fun idx => if idx = 0 then absF a else if idx = 1 then absF b else absF c)
    (fun idx => if idx = 0 then algebraMap M F (absM31 i) else if idx = 1 then algebraMap M F (absM31 j) else algebraMap M F (absM31 k))
    rfl
    (fun idx hidx => by rw [hxl] at hidx; interval_cases idx; exact ⟨a, rfl, ha, rfl⟩; exact ⟨b, rfl, hb, rfl⟩; exact ⟨c, rfl, hc, rfl⟩)
    (fun idx hidx => by rw [hwl] at hidx; interval_cases idx; exact ⟨i, rfl, hi, rfl⟩; exact ⟨j, rfl, hj, rfl⟩; exact ⟨k, rfl, hk, rfl⟩)
    d0 0 0 hd0 0#usize (Nat.zero_le _) (by rw [hxl]; omega)
  obtain ⟨z, ez, cz, vz⟩ := scalar_dot_finish hd1
  refine ⟨z, by simp only [m31_dot, ed0, ed1, ez, bind_ok, xs, ws], cz, ?_⟩
  rw [vz, zero_add]
  have hsum : (∑ t : Fin xs.val.length, if (0#usize).val ≤ t.val then
      (if t.val = 0 then absF a else if t.val = 1 then absF b else absF c) *
      (if t.val = 0 then algebraMap M F (absM31 i) else if t.val = 1 then algebraMap M F (absM31 j) else algebraMap M F (absM31 k)) else 0) =
      absF a * algebraMap M F (absM31 i) + absF b * algebraMap M F (absM31 j) +
      absF c * algebraMap M F (absM31 k) := by
    change ∑ t : Fin 3, _ = _
    rw [Fin.sum_univ_three]; simp
  exact hsum

private theorem m31_dot4_refines (a b c d : Quintic) (i j k l : U32)
    (ha : CanonF a) (hb : CanonF b) (hc : CanonF c) (hd : CanonF d)
    (hi : CanonM31 i) (hj : CanonM31 j) (hk : CanonM31 k) (hl : CanonM31 l) :
    ∃ z, m31_dot (Array.to_slice (Array.make 4#usize [a, b, c, d]))
      (Array.to_slice (Array.make 4#usize [i, j, k, l])) = Result.ok z ∧ CanonF z ∧
      absF z = absF a * algebraMap M F (absM31 i) + absF b * algebraMap M F (absM31 j) +
        absF c * algebraMap M F (absM31 k) + absF d * algebraMap M F (absM31 l) := by
  have hS := usize_size_ge
  let xs := Array.to_slice (Array.make 4#usize [a, b, c, d])
  let ws := Array.to_slice (Array.make 4#usize [i, j, k, l])
  have hxl : xs.val.length = 4 := rfl
  have hwl : ws.val.length = 4 := rfl
  obtain ⟨d0, ed0, hd0⟩ := scalar_dot_init
  obtain ⟨d1, ed1, hd1⟩ := m31_dot_loop_refines xs ws
    (fun idx => if idx = 0 then absF a else if idx = 1 then absF b else if idx = 2 then absF c else absF d)
    (fun idx => if idx = 0 then algebraMap M F (absM31 i) else if idx = 1 then algebraMap M F (absM31 j)
      else if idx = 2 then algebraMap M F (absM31 k) else algebraMap M F (absM31 l))
    rfl
    (fun idx hidx => by rw [hxl] at hidx; interval_cases idx; exact ⟨a, rfl, ha, rfl⟩; exact ⟨b, rfl, hb, rfl⟩; exact ⟨c, rfl, hc, rfl⟩; exact ⟨d, rfl, hd, rfl⟩)
    (fun idx hidx => by rw [hwl] at hidx; interval_cases idx; exact ⟨i, rfl, hi, rfl⟩; exact ⟨j, rfl, hj, rfl⟩; exact ⟨k, rfl, hk, rfl⟩; exact ⟨l, rfl, hl, rfl⟩)
    d0 0 0 hd0 0#usize (Nat.zero_le _) (by rw [hxl]; omega)
  obtain ⟨z, ez, cz, vz⟩ := scalar_dot_finish hd1
  refine ⟨z, by simp only [m31_dot, ed0, ed1, ez, bind_ok, xs, ws], cz, ?_⟩
  rw [vz, zero_add]
  have hsum : (∑ t : Fin xs.val.length, if (0#usize).val ≤ t.val then
      (if t.val = 0 then absF a else if t.val = 1 then absF b else if t.val = 2 then absF c else absF d) *
      (if t.val = 0 then algebraMap M F (absM31 i) else if t.val = 1 then algebraMap M F (absM31 j)
        else if t.val = 2 then algebraMap M F (absM31 k) else algebraMap M F (absM31 l)) else 0) =
      absF a * algebraMap M F (absM31 i) + absF b * algebraMap M F (absM31 j) +
      absF c * algebraMap M F (absM31 k) + absF d * algebraMap M F (absM31 l) := by
    change ∑ t : Fin 4, _ = _
    rw [Fin.sum_univ_four]; simp
  exact hsum

private theorem double_weight (a b c : Quintic) (l : Vector24)
    (ha : CanonF a) (hb : CanonF b) (hc : CanonF c)
    (va : absF a = l 6) (vb : absF b = l 7) (vc : absF c = l 8) (j : ℕ) (hj : j < 2) :
    ∃ cst, m31_dot (Array.to_slice (Array.make 3#usize [a, b, c]))
      (Array.to_slice (Array.make 3#usize [rc24 (16 + j), rc24 (18 + j), rc24 (20 + j)])) = Result.ok cst ∧
      CanonF cst ∧ absF cst = doubleRC l j := by
  obtain ⟨v, e, cv, rv⟩ := m31_dot3_refines a b c (rc24 (16 + j)) (rc24 (18 + j)) (rc24 (20 + j))
    ha hb hc (rc24_canon _ (by omega)) (rc24_canon _ (by omega)) (rc24_canon _ (by omega))
  refine ⟨v, e, cv, ?_⟩
  rw [rv, va, vb, vc, rc24_value (16 + j) (by omega), rc24_value (18 + j) (by omega),
    rc24_value (20 + j) (by omega)]
  rfl

private theorem quad_weight (a b c d : Quintic) (l : Vector24)
    (ha : CanonF a) (hb : CanonF b) (hc : CanonF c) (hd : CanonF d)
    (va : absF a = l 2) (vb : absF b = l 3) (vc : absF c = l 4) (vd : absF d = l 5)
    (j : ℕ) (hj : j < 4) :
    ∃ cst, m31_dot (Array.to_slice (Array.make 4#usize [a, b, c, d]))
      (Array.to_slice (Array.make 4#usize [rc24 (0 + j), rc24 (4 + j), rc24 (8 + j), rc24 (12 + j)])) = Result.ok cst ∧
      CanonF cst ∧ absF cst = quadRC l j := by
  obtain ⟨v, e, cv, rv⟩ := m31_dot4_refines a b c d (rc24 (0 + j)) (rc24 (4 + j)) (rc24 (8 + j)) (rc24 (12 + j))
    ha hb hc hd (rc24_canon _ (by omega)) (rc24_canon _ (by omega)) (rc24_canon _ (by omega)) (rc24_canon _ (by omega))
  refine ⟨v, e, cv, ?_⟩
  rw [rv, va, vb, vc, vd, rc24_value (0 + j) (by omega), rc24_value (4 + j) (by omega),
    rc24_value (8 + j) (by omega), rc24_value (12 + j) (by omega)]
  simp only [quadRC, Nat.zero_add]

private theorem read_first (s : State24) : Array.index_usize s 0#usize = Result.ok (laneAt s 0) :=
  lane_read s _ (by decide)

theorem eval_double_24_f_refines (s : State24) (z l : Vector24) (a b c : Quintic)
    (hs : Represents24 s z) (ha : CanonF a) (hb : CanonF b) (hc : CanonF c)
    (va : absF a = l 6) (vb : absF b = l 7) (vc : absF c = l 8) :
    ∃ out, eval_double_24_f s (Array.make 3#usize [a, b, c]) = Result.ok out ∧
      Represents6 out (twoRounds (doubleRC l) z) := by
  obtain ⟨k, e0, c0, v0⟩ := double_weight a b c l ha hb hc va vb vc 0 (by decide)
  obtain ⟨m, e1, c1, v1⟩ := double_weight a b c l ha hb hc va vb vc 1 (by decide)
  obtain ⟨_, _, _, t, ea, eb, ec, ed, ht⟩ := internal_round_refines s z _ k _ _ hs (hs.1 0) c0 (hs.2 0) v0
  obtain ⟨_, _, _, u, ef, eg, eh, ei, hu⟩ := internal_round_refines t _ _ m _ _ ht (ht.1 0) c1 (ht.2 0) v1
  obtain ⟨out, run, ok⟩ := packing_groups u _ hu
  refine ⟨out, ?_, ok⟩
  simp only [Nat.reduceAdd] at e0 e1
  simp only [eval_double_24_f, bind_lift, bind_ok,
      rc24_assert 16#usize (by decide), rc24_read 16#usize (by decide),
      rc24_assert 17#usize (by decide), rc24_read 17#usize (by decide),
      rc24_assert 18#usize (by decide), rc24_read 18#usize (by decide),
      rc24_assert 19#usize (by decide), rc24_read 19#usize (by decide),
      rc24_assert 20#usize (by decide), rc24_read 20#usize (by decide),
      rc24_assert 21#usize (by decide), rc24_read 21#usize (by decide),
      UScalar.ofNatCore_val_eq, e0, e1, read_first, ea, eb, ec, ed, ef, eg, eh, ei]
  exact run

theorem eval_quad_24_f_refines (s : State24) (z l : Vector24) (a b c d x y t : Quintic)
    (hs : Represents24 s z) (ha : CanonF a) (hb : CanonF b) (hc : CanonF c) (hd : CanonF d)
    (va : absF a = l 2) (vb : absF b = l 3) (vc : absF c = l 4) (vd : absF d = l 5)
    (hx : CanonF x) (hy : CanonF y) (ht : CanonF t)
    (vx : absF x = z 24) (vy : absF y = z 25) (vt : absF t = z 26) :
    ∃ out q, eval_quad_24_f s (Array.make 3#usize [x, y, t]) (Array.make 4#usize [a, b, c, d]) =
        Result.ok (out, q) ∧ Represents6 out (fourRounds (quadRC l) z).1 ∧
      CanonF q ∧ absF q = V2.Sound.IOP.Payment.pack (fourRounds (quadRC l) z).2 0 := by
  obtain ⟨k0, e0, c0, v0⟩ := quad_weight a b c d l ha hb hc hd va vb vc vd 0 (by decide)
  obtain ⟨k1, e1, c1, v1⟩ := quad_weight a b c d l ha hb hc hd va vb vc vd 1 (by decide)
  obtain ⟨k2, e2, c2, v2⟩ := quad_weight a b c d l ha hb hc hd va vb vc vd 2 (by decide)
  obtain ⟨k3, e3, c3, v3⟩ := quad_weight a b c d l ha hb hc hd va vb vc vd 3 (by decide)
  obtain ⟨_, _, _, s1, a0, b0, d0, f0, h1⟩ := internal_round_refines s z _ _ _ _ hs (hs.1 0) c0 (hs.2 0) v0
  obtain ⟨r0, er0, cr0, vr0⟩ := f_sub x (laneAt s1 0) hx (h1.1 0)
  obtain ⟨_, _, _, s2, a1, b1, d1, f1, h2⟩ := internal_round_refines s1 _ _ _ _ _ h1 hx c1 vx v1
  obtain ⟨r1, er1, cr1, vr1⟩ := f_sub y (laneAt s2 0) hy (h2.1 0)
  obtain ⟨_, _, _, s3, a2, b2, d2, f2, h3⟩ := internal_round_refines s2 _ _ _ _ _ h2 hy c2 vy v2
  obtain ⟨r2, er2, cr2, vr2⟩ := f_sub t (laneAt s3 0) ht (h3.1 0)
  obtain ⟨_, _, _, s4, a3, b3, d3, f3, h4⟩ := internal_round_refines s3 _ _ _ _ _ h3 ht c3 vt v3
  obtain ⟨out, run, ok⟩ := packing_groups_quad s4 _ h4
  obtain ⟨q, eq, cq, rq⟩ := pack_base4_refines
    (Array.to_slice (Array.make 4#usize [r0, r1, r2, Quintic.ZERO]))
    r0 r1 r2 Quintic.ZERO rfl rfl rfl rfl cr0 cr1 cr2 canon_quintic_zero
  refine ⟨out, q, ?_, ok, cq, ?_⟩
  · let aux := Array.make 3#usize [x, y, t]
    have ex : Array.index_usize aux 0#usize = Result.ok x := rfl
    have ey : Array.index_usize aux 1#usize = Result.ok y := rfl
    have et : Array.index_usize aux 2#usize = Result.ok t := rfl
    unfold aux at ex ey et
    simp only [Nat.reduceAdd] at e0 e1 e2 e3
    simp only [eval_quad_24_f, bind_lift, bind_ok,
        rc24_assert 0#usize (by decide), rc24_read 0#usize (by decide),
        rc24_assert 1#usize (by decide), rc24_read 1#usize (by decide),
        rc24_assert 2#usize (by decide), rc24_read 2#usize (by decide),
        rc24_assert 3#usize (by decide), rc24_read 3#usize (by decide),
        rc24_assert 4#usize (by decide), rc24_read 4#usize (by decide),
        rc24_assert 5#usize (by decide), rc24_read 5#usize (by decide),
        rc24_assert 6#usize (by decide), rc24_read 6#usize (by decide),
        rc24_assert 7#usize (by decide), rc24_read 7#usize (by decide),
        rc24_assert 8#usize (by decide), rc24_read 8#usize (by decide),
        rc24_assert 9#usize (by decide), rc24_read 9#usize (by decide),
        rc24_assert 10#usize (by decide), rc24_read 10#usize (by decide),
        rc24_assert 11#usize (by decide), rc24_read 11#usize (by decide),
        rc24_assert 12#usize (by decide), rc24_read 12#usize (by decide),
        rc24_assert 13#usize (by decide), rc24_read 13#usize (by decide),
        rc24_assert 14#usize (by decide), rc24_read 14#usize (by decide),
        rc24_assert 15#usize (by decide), rc24_read 15#usize (by decide),
        UScalar.ofNatCore_val_eq, e0, e1, e2, e3, read_first, ex, ey, et,
        a0, b0, d0, f0, er0, a1, b1, d1, f1, er1, a2, b2, d2, f2, er2, a3, b3, d3, f3, run, eq]
  · rw [rq, vr0, vr1, vr2, vx, vy, vt, h1.2 0, h2.2 0, h3.2 0, absF_zero]
    simp only [V2.Sound.IOP.Payment.pack, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, Nat.mul_zero, zero_add, pow_zero, one_mul, pow_one,
      mul_zero, add_zero, fourRounds]

/-! ## Section 6: `sum_products4` & `evaluate_poseidon24_quad_f` -/

private theorem sum_products4_refines {a b c d u v w t : Quintic}
    (ca : CanonF a) (cb : CanonF b) (cc : CanonF c) (cd : CanonF d)
    (cu : CanonF u) (cv : CanonF v) (cw : CanonF w) (ct : CanonF t) :
    ∃ z, sum_products4 (Array.make 4#usize [a, b, c, d]) (Array.make 4#usize [u, v, w, t]) =
      Result.ok z ∧ CanonF z ∧
      absF z = absF a * absF u + absF b * absF v + absF c * absF w + absF d * absF t := by
  obtain ⟨d0, ed0, hd0⟩ := dense_init
  obtain ⟨d1, ed1, hd1⟩ := dense_step hd0 (by unfold Refine.cap; decide) ca cu
  obtain ⟨d2, ed2, hd2⟩ := dense_step hd1 (by unfold Refine.cap; decide) cb cv
  obtain ⟨d3, ed3, hd3⟩ := dense_step hd2 (by unfold Refine.cap; decide) cc cw
  obtain ⟨d4, ed4, hd4⟩ := dense_step hd3 (by unfold Refine.cap; decide) cd ct
  obtain ⟨z, ez, cz, vz⟩ := dense_done hd4
  let x := Array.make 4#usize [a, b, c, d]
  let y := Array.make 4#usize [u, v, w, t]
  have hx0 : Array.index_usize x 0#usize = Result.ok a := rfl
  have hx1 : Array.index_usize x 1#usize = Result.ok b := rfl
  have hx2 : Array.index_usize x 2#usize = Result.ok c := rfl
  have hx3 : Array.index_usize x 3#usize = Result.ok d := rfl
  have hy0 : Array.index_usize y 0#usize = Result.ok u := rfl
  have hy1 : Array.index_usize y 1#usize = Result.ok v := rfl
  have hy2 : Array.index_usize y 2#usize = Result.ok w := rfl
  have hy3 : Array.index_usize y 3#usize = Result.ok t := rfl
  dsimp only [x, y] at hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3
  refine ⟨z, ?_, cz, by rw [vz, zero_add]⟩
  simp only [sum_products4, ed0, hx0, hy0, ed1, hx1, hy1, ed2, hx2, hy2, ed3, hx3, hy3, ed4, ez, bind_ok]

private def SevenPrefix (out : Array Quintic 7#usize) (v : Vector24) (n : ℕ) : Prop :=
  ∀ i < n, ∃ a, out.val[i]? = some a ∧ CanonF a ∧ absF a = v i

private theorem seven_extend {out : Array Quintic 7#usize} {v : Vector24} {g : Usize} (lt : g.val < 7)
    (before : SevenPrefix out v g.val) {q : Quintic} (cq : CanonF q) (eq : absF q = v g.val) :
    ∃ u, Array.update out g q = Result.ok u ∧ SevenPrefix u v (g.val + 1) := by
  obtain ⟨u, eu, gu_eq, gu_ne⟩ := array_update_ok out g q (by simp only [UScalar.ofNatCore_val_eq]; omega)
  refine ⟨u, eu, fun i hi => ?_⟩
  by_cases h : i = g.val
  · subst h; exact ⟨q, gu_eq, cq, eq⟩
  · rw [gu_ne i h]; exact before i (by omega)

private theorem residual_at {arr : Array Quintic 6#usize} {v : Vector24} (h : Represents6 arr v)
    {target : Quintic} (ct : CanonF target) {g : Usize} (lt : g.val < 6) :
    ∃ q r, Array.index_usize arr g = Result.ok q ∧ Quintic.sub target q = Result.ok r ∧
      CanonF r ∧ absF r = absF target - V2.Sound.IOP.Payment.pack v g.val := by
  obtain ⟨q, hq, cq, vq⟩ := h ⟨g.val, lt⟩
  obtain ⟨r, er, cr, vr⟩ := f_sub target q ct cq
  exact ⟨q, r, array_index_of_getElem? arr g hq, er, cr, by rw [vr, vq]⟩

private theorem eval_poseidon_loop_refines
    {nextState : State24} {next z flipped l : Vector24}
    {lead fullOut quadOut dbl : Array Quintic 6#usize} {a b c d : Quintic} {blk : Multiplier}
    (hn : Represents24 nextState next)
    (hl : Represents6 lead (full 1 (full 0 (V2.Sound.IOP.Payment.external fun i => if i < 14 then z i + flipped i else z i))))
    (hf : Represents6 fullOut (externalRound (fullRC l 1) (externalRound (fullRC l 0) z)))
    (hq : Represents6 quadOut (fourRounds (quadRC l) z).1)
    (hd : Represents6 dbl (twoRounds (doubleRC l) z))
    (ca : CanonF a) (cb : CanonF b) (cc : CanonF c) (cd : CanonF d)
    (va : absF a = l 0) (vb : absF b = l 1 + l 9 + l 10)
    (vc : absF c = l 2 + l 3 + l 4 + l 5) (vd : absF d = l 6 + l 7 + l 8)
    (hblk : built blk)
    (out : Array Quintic 7#usize) (g : Usize) (le : g.val ≤ 6)
    (prior : SevenPrefix out (evaluatePoseidon24Quad l (absF blk.value) z next flipped) g.val) :
    ∃ u, evaluate_poseidon24_quad_f_loop nextState lead fullOut quadOut dbl
        (Array.make 4#usize [a, b, c, d]) blk out g = Result.ok u ∧
      SevenPrefix u (evaluatePoseidon24Quad l (absF blk.value) z next flipped) 6 := by
  generalize bound : 6 - g.val = n
  induction n generalizing out g with
  | zero =>
    have stop : ¬ g < 6#usize := by change ¬ g.val < 6; omega
    refine ⟨out, ?_, by rw [show g.val = 6 by omega] at prior; exact prior⟩
    unfold evaluate_poseidon24_quad_f_loop; rw [loop]
    simp only [evaluate_poseidon24_quad_f_loop.body, stop, ↓reduceIte, bind_ok]
  | succ n ih =>
    have lt : g.val < 6 := by omega
    have nextG : (inc g).val = g.val + 1 := next_val g 6#usize lt
    obtain ⟨target, read, ct, rt⟩ := packed_group nextState next hn g lt
    simp only [external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut,
      bind_lift] at read
    obtain ⟨sl, es, read⟩ := bind_result read
    obtain ⟨q, eq, read⟩ := bind_result read
    simp only [Result.ok.injEq, Prod.mk.injEq] at read
    rw [read.1] at eq
    obtain ⟨_, _, i0, e0, c0, v0⟩ := residual_at hl ct lt
    obtain ⟨_, _, i1, e1, c1, v1⟩ := residual_at hf ct lt
    obtain ⟨_, _, i2, e2, c2, v2⟩ := residual_at hq ct lt
    obtain ⟨_, _, i3, e3, c3, v3⟩ := residual_at hd ct lt
    obtain ⟨_, ep, cp, rp⟩ := sum_products4_refines ca cb cc cd c0 c1 c2 c3
    obtain ⟨u, eu, cu, ru⟩ := prepared_mul blk _ hblk cp
    have value : absF u = evaluatePoseidon24Quad l (absF blk.value) z next flipped g.val := by
      rw [ru, rp, mul_comm, va, vb, vc, vd, v0, v1, v2, v3, rt, evaluatePoseidon24Quad, ite_eq_left lt]
      rfl
    obtain ⟨out', wr, after⟩ := seven_extend (g := g) (by omega) prior cu value
    have hbody : evaluate_poseidon24_quad_f_loop.body nextState lead fullOut quadOut dbl
        (Array.make 4#usize [a, b, c, d]) blk out g = Result.ok (.cont (out', inc g)) := by
      simp only [evaluate_poseidon24_quad_f_loop.body, show g < 6#usize from lt, ↓reduceIte,
        bind_lift, bind_ok, es, eq, i0, i1, i2, i3, e0, e1, e2, e3, ep, eu, wr]
    obtain ⟨t, rest, fin⟩ := ih out' (inc g) (by omega) (by rw [nextG]; exact after) (by omega)
    refine ⟨t, ?_, fin⟩
    unfold evaluate_poseidon24_quad_f_loop at rest ⊢; rw [loop]
    simp only [hbody, bind_ok]; exact rest

theorem evaluate_poseidon24_quad_f_refines
    (openings : Poseidon24QuadOpeningsF) (selectors : Poseidon24SelectorsF)
    (z next flipped l : Vector24)
    (hz : ∀ k < 24, ∃ q, openings.z.val[k]? = some q ∧ CanonF q ∧ absF q = z k)
    (hn : ∀ k < 24, ∃ q, openings.succ_z.val[k]? = some q ∧ CanonF q ∧ absF q = next k)
    (hf : ∀ k < 24, ∃ q, openings.xor12_z.val[k]? = some q ∧ CanonF q ∧ absF q = flipped k)
    (haux : ∀ k < 3, ∃ q, openings.aux.val[k]? = some q ∧ CanonF q ∧ absF q = z (24 + k))
    (cb : CanonF selectors.block)
    (hloc : ∀ k < 11, ∃ q, selectors.local.val[k]? = some q ∧ CanonF q ∧ absF q = l k) :
    ∃ out, evaluate_poseidon24_quad_f openings selectors = Result.ok out ∧
      ∀ g : Fin 7, ∃ q, out.val[g.val]? = some q ∧ CanonF q ∧
        absF q = evaluatePoseidon24Quad l (absF selectors.block) z next flipped g.val := by
  have toRep {arr : State24} {v : Vector24}
      (h : ∀ k < 24, ∃ q, arr.val[k]? = some q ∧ CanonF q ∧ absF q = v k) : Represents24 arr v := by
    refine ⟨fun j => ?_, fun j => ?_⟩
    · obtain ⟨q, hq, cq, _⟩ := h j.val j.isLt
      have hlt : j.val < arr.val.length := by rw [arr.property]; exact j.isLt
      have heq : arr.val[j.val] = q := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hq)
      simpa [laneAt, heq] using cq
    · obtain ⟨q, hq, _, vq⟩ := h j.val j.isLt
      have hlt : j.val < arr.val.length := by rw [arr.property]; exact j.isLt
      have heq : arr.val[j.val] = q := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hq)
      simpa [laneAt, heq] using vq
  have hs := toRep hz
  have hns := toRep hn
  have hfs := toRep hf
  obtain ⟨ax0, hax0, cax0, vax0⟩ := haux 0 (by decide)
  obtain ⟨ax1, hax1, cax1, vax1⟩ := haux 1 (by decide)
  obtain ⟨ax2, hax2, cax2, vax2⟩ := haux 2 (by decide)
  have haux_eq : openings.aux = Array.make 3#usize [ax0, ax1, ax2] := by
    apply Aeneas.Std.Array.ext
    have hlen : openings.aux.val.length = 3 := openings.aux.property
    rcases List.length_eq_three.mp hlen with ⟨u0, u1, u2, hu⟩
    rw [hu] at hax0 hax1 hax2 ⊢
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hax0 hax1 hax2
    subst hax0 hax1 hax2; rfl
  have rl (k : Usize) (hk : k.val < 11) :
      ∃ q, Array.index_usize selectors.local k = Result.ok q ∧ CanonF q ∧ absF q = l k.val := by
    obtain ⟨q, hq, cq, vq⟩ := hloc k.val hk
    exact ⟨q, array_index_of_getElem? selectors.local k hq, cq, vq⟩
  obtain ⟨q0, e0, c0, v0⟩ := rl 0#usize (by decide)
  obtain ⟨q1, e1, c1, v1⟩ := rl 1#usize (by decide)
  obtain ⟨q2, e2, c2, v2⟩ := rl 2#usize (by decide)
  obtain ⟨q3, e3, c3, v3⟩ := rl 3#usize (by decide)
  obtain ⟨q4, e4, c4, v4⟩ := rl 4#usize (by decide)
  obtain ⟨q5, e5, c5, v5⟩ := rl 5#usize (by decide)
  obtain ⟨q6, e6, c6, v6⟩ := rl 6#usize (by decide)
  obtain ⟨q7, e7, c7, v7⟩ := rl 7#usize (by decide)
  obtain ⟨q8, e8, c8, v8⟩ := rl 8#usize (by decide)
  obtain ⟨q9, e9, c9, v9⟩ := rl 9#usize (by decide)
  obtain ⟨q10, e10, c10, v10⟩ := rl 10#usize (by decide)
  simp only [UScalar.ofNatCore_val_eq] at v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  obtain ⟨_, a1, h1, r1⟩ := f_add q1 q9 c1 c9
  obtain ⟨b, a2, h2, r2⟩ := f_add _ q10 h1 c10
  obtain ⟨_, a3, h3, r3⟩ := f_add q2 q3 c2 c3
  obtain ⟨_, a4, h4, r4⟩ := f_add _ q4 h3 c4
  obtain ⟨c, a5, h5, r5⟩ := f_add _ q5 h4 c5
  obtain ⟨_, a6, h6, r6⟩ := f_add q6 q7 c6 c7
  obtain ⟨d, a7, h7, r7⟩ := f_add _ q8 h6 c8
  obtain ⟨lead, el, rl'⟩ := eval_leading_24_f_refines openings.z openings.xor12_z z flipped hs hfs
  obtain ⟨fo, ef, rf⟩ := eval_full_24_f_refines openings.z z l q1 q9 q10 hs c1 c9 c10 v1 v9 v10
  obtain ⟨qo, aux, eq, rq, ca, ra⟩ := eval_quad_24_f_refines openings.z z l q2 q3 q4 q5 ax0 ax1 ax2
    hs c2 c3 c4 c5 v2 v3 v4 v5 cax0 cax1 cax2 (by simpa using vax0) (by simpa using vax1) (by simpa using vax2)
  obtain ⟨dbl, ed, rd⟩ := eval_double_24_f_refines openings.z z l q6 q7 q8 hs c6 c7 c8 v6 v7 v8
  obtain ⟨blk, eb, vb, hb⟩ := build_multiplier selectors.block cb
  obtain ⟨out1, run, pre⟩ := eval_poseidon_loop_refines hns rl' rf rq rd
    c0 h2 h5 h7 v0 (by rw [r2, r1, v1, v9, v10]) (by rw [r5, r4, r3, v2, v3, v4, v5])
    (by rw [r7, r6, v6, v7, v8]) hb (Array.repeat 7#usize Quintic.ZERO) 0#usize (by decide)
    (fun i hi => False.elim (Nat.not_lt_zero i hi))
  obtain ⟨qm, eqm, cqm, vqm⟩ := f_mul c aux h5 ca
  obtain ⟨qp, eqp, cqp, vqp⟩ := prepared_mul blk qm hb cqm
  have hlast : absF qp = evaluatePoseidon24Quad l (absF blk.value) z next flipped 6 := by
    rw [vqp, vqm, r5, r4, r3, v2, v3, v4, v5, ra, mul_comm]; rfl
  obtain ⟨out2, eu, hok⟩ := seven_extend (g := 6#usize) (by decide) pre cqp hlast
  rw [vb] at hok
  refine ⟨out2, ?_, fun g => hok g.val g.isLt⟩
  simp only [evaluate_poseidon24_quad_f, bind_ok, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10,
    a1, a2, a3, a4, a5, a6, a7, el, ef, haux_eq, eq, ed, eb, run, eqm, eqp, eu, Aeneas.Std.uncurry]

#print axioms eval_full_24_f_refines
#print axioms eval_leading_24_f_refines
#print axioms eval_double_24_f_refines
#print axioms eval_quad_24_f_refines
#print axioms evaluate_poseidon24_quad_f_refines
end
end V2.Refine.OnlineProof
