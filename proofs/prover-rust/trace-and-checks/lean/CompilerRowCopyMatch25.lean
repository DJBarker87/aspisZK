import CompilerRowCopyForestLink25
namespace I3
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_hiding
open I2
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
local instance : Inhabited PoolV1PairTupleLimbV1 := ⟨.Zero⟩
local instance : Inhabited PoolV1PairCopyLinkV1 :=
  ⟨⟨0#u16,0#u32,.OwnerOutput,.One,⟨0#u16,Array.repeat 16#usize .Zero⟩,⟨0#u16,Array.repeat 16#usize .Zero⟩⟩⟩

/-- A `COPY_PATTERNS` entry describes the sixteen limbs of an endpoint tuple: a used lane carries
the pattern's column and offset (and reads the merged bank of the tuple row), a padding lane is
zero. -/
def PatternDescribes25 (pat : aspis_statement.pool_v1.pair_forest_copy_terminal.CompiledPoolV1PairForestPattern)
    (t : PoolV1PairCopyTupleV1) : Prop :=
  ∀ lane : Nat, lane < 16 → match t.limbs[lane]! with
    | .Zero => pat.kinds[lane]!.val = 0 ∧ pat.columns[lane]!.val = 0 ∧ pat.offsets[lane]!.val = 0
    | .Cell src off => pat.kinds[lane]!.val = 1 ∧ pat.columns[lane]!.val = src.cell.column.val ∧
        pat.offsets[lane]!.val = off.val ∧ src.cell.row = t.row ∧ src.bank = registryBankKind t.row.val

def WeightCode25 : PoolV1PairCopyWeightV1 → Nat × Nat
  | .One => (0,0)
  | .PrivateTransferOnly => (1,0)
  | .WithdrawalOnly => (2,0)
  | .AppendCurrentLeft l => (3,l.val)
  | .AppendCurrentRight l => (4,l.val)

/-- The terminal constant `e` (tag, weight code, rows, patterns) describes the registry link. -/
def LinkMatches25 (e : CopyLink) (link : PoolV1PairCopyLinkV1) : Prop :=
  link.tag.val = e.tag.val ∧ WeightCode25 link.weight = (e.weight_kind.val,e.weight_level.val) ∧
  link.producer.row = e.producer.row ∧ PatternDescribes25 copyPatterns[e.producer.pattern.val]! link.producer ∧
  link.consumer.row = e.consumer.row ∧ PatternDescribes25 copyPatterns[e.consumer.pattern.val]! link.consumer

theorem u8_27_25 (f : U8) : f = 27#u8 ↔ f.val = 27 :=
  ⟨fun h => by subst h; rfl,fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩
theorem u8_28_25 (f : U8) : f = 28#u8 ↔ f.val = 28 :=
  ⟨fun h => by subst h; rfl,fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩
theorem u8_1_25 (f : U8) : f = 1#u8 ↔ f.val = 1 :=
  ⟨fun h => by subst h; rfl,fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩

theorem weight_code_of_kind25 (r : PoolV1PairCopyRowLinkV1) :
    WeightCode25 (wOfKind25 r.kind) = ((params25 r).wk,(params25 r).wl) := by
  cases hk : r.kind <;> simp only [wOfKind25,params25,hk,WeightCode25,u8_27_25,u8_28_25,u8_1_25] <;>
    first
    | rfl
    | (split_ifs <;> simp_all)

theorem pattern_describes25 (platform : I1.PlatformWord64)
    (pat : aspis_statement.pool_v1.pair_forest_copy_terminal.CompiledPoolV1PairForestPattern)
    (row start count : Usize) (tweak : Bool) (t : PoolV1PairCopyTupleV1)
    (hr : row.val < 1024) (hc : count.val ≤ 16) (h8 : tweak = false ∨ count = 8#usize)
    (hs : start.val + count.val ≤ 200)
    (hp : ∀ i, i < 16 → pat.kinds[i]!.val = (if i < count.val then 1 else 0) ∧
      pat.columns[i]!.val = (if i < count.val then start.val + i else 0) ∧
      pat.offsets[i]!.val = (if i < count.val then (if tweak = true ∧ i = 7 then 1051521018 else 0) else 0))
    (h : aspis_statement.pool_v1.pair_forest_trace.tuple_cells row start count tweak = ok t) :
    PatternDescribes25 pat t := by
  obtain ⟨limbs,hl,ht⟩ := tuple_cells_bank row start count tweak t h
  have hreads : ∀ lane : Usize, lane.val < 16 → t.limbs[lane.val]! =
      if lane.val < count.val then pathTupleLimb row start tweak (registryBankKind row.val) lane else .Zero := by
    rcases h8 with h8 | h8
    · subst h8
      exact tuple_cells_read12 platform row start count t hc h
    · subst h8
      intro lane hl
      have := tuple_cells8_read platform row start tweak t h lane hl
      simpa using this
  have rowcast : (UScalar.cast .U16 row).val = row.val := small_u16_cast12 row hr
  intro lane hlane
  have iv := usizen9_val lane (by omega)
  have rd := hreads (usizen9 lane) (by rw [iv]; exact hlane)
  rw [iv] at rd
  rw [rd]
  have hp' := hp lane hlane
  by_cases hlt : lane < count.val
  · simp only [hlt,↓reduceIte] at hp' ⊢
    simp only [pathTupleLimb]
    have hstart : (Usize.wrapping_add start (usizen9 lane)).val = start.val + lane := by
      rw [wrap_add_small platform start (usizen9 lane) (by rw [iv]; omega), iv]
    have hrt : t.row = UScalar.cast .U16 row := by rw [ht]
    refine ⟨hp'.1,?_,?_,?_,?_⟩
    · rw [hp'.2.1]
      simp only [UScalar.cast_val_eq,hstart,UScalarTy.numBits]
      omega
    · rw [hp'.2.2]
      split_ifs with h1 h2 h2
      · rfl
      · simp_all [iv]
      · simp_all [iv]
      · simp [aspis_core.field.M31.ZERO]
    · rw [hrt]
    · rw [hrt,rowcast]
  · simp only [hlt,↓reduceIte] at hp' ⊢
    exact hp'

theorem link_matches25 (platform : I1.PlatformWord64) (e : CopyLink) (s : PoolV1PairCopyRowLinkV1) (k : Nat)
    (hk : k < 136) (link : PoolV1PairCopyLinkV1) (hl : LinkIs25 s (u16n9 k) link)
    (he : entryOk25 e s k = true) (hrp : s.producer_row.val < 1024) (hrc : s.consumer_row.val < 1024)
    (hpc : (params25 s).pc.val ≤ 16 ∧ (params25 s).cc.val ≤ 16)
    (h8 : ((params25 s).pt = false ∨ (params25 s).pc = 8#usize) ∧ ((params25 s).ct = false ∨ (params25 s).cc = 8#usize))
    (hst : (params25 s).ps.val + (params25 s).pc.val ≤ 200 ∧ (params25 s).cs.val + (params25 s).cc.val ≤ 200) :
    LinkMatches25 e link := by
  obtain ⟨hid,htag,hkind,hw,hprod,hcons⟩ := hl
  simp only [entryOk25,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ht,hwk⟩,hwl⟩,hprow⟩,hcrow⟩,hpp⟩,hcp⟩,hppat⟩,hcpat⟩ := he
  have pok := patterns_ok25
  simp only [List.all_eq_true,List.mem_range,PatternIs25,Bool.and_eq_true,decide_eq_true_eq] at pok
  have pdesc : ∀ (p : Nat) (hp : p < 14) (row : U16) (hrow : row.val < 1024) (ps pc : Usize) (pt : Bool) (t : PoolV1PairCopyTupleV1),
      patParams25 p = (ps.val,pc.val,pt) → pc.val ≤ 16 → (pt = false ∨ pc = 8#usize) → ps.val + pc.val ≤ 200 →
      aspis_statement.pool_v1.pair_forest_trace.tuple_cells (UScalar.cast .Usize row) ps pc pt = ok t →
      PatternDescribes25 copyPatterns[p]! t := by
    intro p hp row hrow ps pc pt t hpar hpc h8' hst' htc
    have hpi := pok p hp
    rw [hpar] at hpi
    apply pattern_describes25 platform _ (UScalar.cast .Usize row) ps pc pt t (by rw [cast_usize_val25]; exact hrow) hpc h8' hst' _ htc
    intro i hi
    have := hpi i hi
    exact ⟨this.1.1,this.1.2,this.2⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have hu : (u16n9 k).val = k := by simp [u16n9]; omega
    have hf : (core.convert.num.FromU32U16.from (u16n9 k)).val = k := by
      rw [core.convert.num.FromU32U16.from_val_eq,hu]
    rw [htag,ht]
    unfold tagOf25 POOL_V1_PAIR_COPY_TAG_BASE_V1
    simp only [U32.wrapping_add,UScalar.wrapping_add_val_eq,hf,UScalar.size_def,UScalarTy.numBits,
      show (1124073472#u32).val = 1124073472 from rfl]
    omega
  · rw [hw,weight_code_of_kind25,← hwk,← hwl]
  · obtain ⟨limbs,hl',hte⟩ := tuple_cells_bank _ _ _ _ _ hprod
    rw [hte]
    dsimp only
    rw [u16_usize_roundtrip10]
    exact hprow.symm
  · exact pdesc _ hpp _ hrp _ _ _ _ hppat hpc.1 h8.1 hst.1 hprod
  · obtain ⟨limbs,hl',hte⟩ := tuple_cells_bank _ _ _ _ _ hcons
    rw [hte]
    dsimp only
    rw [u16_usize_roundtrip10]
    exact hcrow.symm
  · exact pdesc _ hcp _ hrc _ _ _ _ hcpat hpc.2 h8.2 hst.2 hcons

#print axioms weight_code_of_kind25
#print axioms pattern_describes25
#print axioms link_matches25
end I3
