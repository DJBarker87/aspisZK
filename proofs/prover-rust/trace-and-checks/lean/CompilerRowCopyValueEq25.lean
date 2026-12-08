import CompilerRowCopyLink25
import CompilerRowCopyMemberLoop25
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_hiding
open I2
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
local instance : Inhabited PoolV1PairTupleLimbV1 := ⟨.Zero⟩
local instance : Inhabited PoolV1PairCopyLinkV1 :=
  ⟨⟨0#u16,0#u32,.OwnerOutput,.One,⟨0#u16,Array.repeat 16#usize .Zero⟩,⟨0#u16,Array.repeat 16#usize .Zero⟩⟩⟩

/-- Trace cell at row `r0`, column `col`, in the bank the registry reads for that row. -/
def cellAt25 (trace : PoolV1PairForestTraceV1) (r0 col : Nat) : aspis_core.field.M31 :=
  ((bankByKind trace.stable.c1 trace.late (registryBankKind r0))[col]!).val[r0]!

/-- Opening readback restricted to the copy cells actually used at row `r0`: for every terminal link
endpoint on row `r0` and every used lane `k`, the opening lane `start+k` evaluates to the trace cell. -/
def CopyOpen25 (trace : PoolV1PairForestTraceV1) (z : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat) : Prop :=
  ∀ i, i < 136 → (∀ ps pc pt, patParams25 (copyLinks[i]!).producer.pattern.val = (ps,pc,pt) →
      (copyLinks[i]!).producer.row.val = r0 → ∀ k, k < pc →
        (z (ps+k)).eval x = baseToQ (absM31 (cellAt25 trace r0 (ps+k)))) ∧
    (∀ ps pc pt, patParams25 (copyLinks[i]!).consumer.pattern.val = (ps,pc,pt) →
      (copyLinks[i]!).consumer.row.val = r0 → ∀ k, k < pc →
        (z (ps+k)).eval x = baseToQ (absM31 (cellAt25 trace r0 (ps+k))))

/-- The terminal's `tag + pattern` at a Boolean row equals the compiler's compressed endpoint value. -/
theorem side_value_eq25 (platform : I1.PlatformWord64) (trace : PoolV1PairForestTraceV1)
    (hs : I1.BankShape trace.stable.c1) (hl : I1.BankShape trace.late)
    (lambda : aspis_core.field.QM31) (hlam : CanonQM31 lambda) (z : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (hpow : ∀ k, k < 16 → absQM31 (patternPowerTable lambda)[k]! = (absQM31 lambda)^(k+1))
    (r0 : Nat)
    (p : Nat) (hp : p < 14) (row start count : Usize) (tweak : Bool) (t : PoolV1PairCopyTupleV1)
    (hpar : patParams25 p = (start.val,count.val,tweak)) (hr : row.val = r0) (hr1024 : r0 < 1024)
    (hc : count.val ≤ 16) (h8 : tweak = false ∨ count = 8#usize) (hst : start.val + count.val ≤ 16)
    (tagE tag : aspis_core.field.M31) (htag : tagE.val = tag.val) (tagc : CanonM31 tag)
    (hopen : ∀ k, k < count.val → (z (start.val + k)).eval x = baseToQ (absM31 (cellAt25 trace r0 (start.val + k))))
    (h : aspis_statement.pool_v1.pair_forest_trace.tuple_cells row start count tweak = ok t) :
    baseToQ (absM31 tagE) + (compressedPatternPolynomial lambda z p).eval x =
      absQM31 (successfulValue (linkCompressRes trace tag t lambda)) := by
  have hpat : PatternIs25 copyPatterns[p]! start.val count.val tweak = true := by
    have pok := patterns_ok25
    simp only [List.all_eq_true,List.mem_range] at pok
    have := pok p hp
    rwa [hpar] at this
  rw [pattern_eval25 lambda z x hpow p hp start.val count.val tweak hpar hpat]
  obtain ⟨q,hq,qc,qe⟩ := side_compress_model25 platform trace hs hl lambda hlam tag tagc row start count tweak t
    (by omega) hc h8 hst h
  rw [successfulValue_eq _ q hq,qe]
  have htg : absM31 tagE = absM31 tag := by unfold absM31; rw [htag]
  rw [htg]
  refine congrArg (fun y => baseToQ (absM31 tag) + y) (Finset.sum_congr rfl ?_)
  intro k hk
  have hk' := Finset.mem_range.mp hk
  by_cases hkc : k < count.val
  · simp only [hkc,↓reduceIte]
    rw [hopen k hkc,hr,map_add]
    rfl
  · simp only [hkc,↓reduceIte]
    simp

theorem registry_ok25 (platform : I1.PlatformWord64)
    (contents : StdVecTryReserveExactContents) (success : StdVecTryReserveExactRows72Success)
    (registry : alloc.vec.Vec PoolV1PairCopyLinkV1)
    (h : build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok registry)) :
    ∀ k, k < 136 → ∃ s link e, forestModelRows10[k]? = some s ∧ registry.val[k]? = some link ∧
      copyLinks.val[k]? = some e ∧ LinkIs25 s (u16n9 k) link ∧ entryOk25 e s k = true ∧
      LinkMatches25 e link := by
  obtain ⟨hlen,hall⟩ := registry_equals_copy_links25 platform contents success registry h
  intro k hk
  obtain ⟨s,link,e,hsk,hrk,hek,hl25,hm⟩ := hall k hk
  refine ⟨s,link,e,hsk,hrk,hek,hl25,?_,hm⟩
  have tab := copy_links_table25
  simp only [List.all_eq_true,List.mem_range] at tab
  have tabk := tab k hk
  have hel : copyLinks.val.length = 136 := by
    have := copyLinks.property
    simpa using this
  have hk' : k < copyLinks.val.length := by omega
  have hegt : copyLinks.val[k]? = some (copyLinks.val[k]'hk') := List.getElem?_eq_getElem hk'
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,hsk,hegt] at tabk
  simp only [Option.getD_some] at tabk
  have : e = copyLinks.val[k]'hk' := by
    rw [hegt] at hek
    exact (Option.some.inj hek).symm
  rw [this]
  exact tabk

/-- Per registry link: the terminal's pattern values and weight at a Boolean row equal the compiler's
compressed endpoint values and weight. -/
theorem link_values25 (platform : I1.PlatformWord64)
    (contents : StdVecTryReserveExactContents) (success : StdVecTryReserveExactRows72Success)
    (registry : alloc.vec.Vec PoolV1PairCopyLinkV1)
    (h : build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok registry))
    (trace : PoolV1PairForestTraceV1) (hs : I1.BankShape trace.stable.c1) (hl : I1.BankShape trace.late)
    (append : U64) (lambda : aspis_core.field.QM31) (hlam : CanonQM31 lambda)
    (variant : CopyVariant) (hvar : VariantEq25 trace.variant variant)
    (z : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (hpow : ∀ k, k < 16 → absQM31 (patternPowerTable lambda)[k]! = (absQM31 lambda)^(k+1))
    (r0 : Nat) (hr0 : r0 < 1024)
    (hopen : CopyOpen25 trace z x r0) :
    ∀ k, k < 136 → ∃ link e, registry.val[k]? = some link ∧ copyLinks.val[k]? = some e ∧
      (e.producer.row.val = r0 → baseToQ (absM31 e.tag) +
        (compressedPatternPolynomial lambda z e.producer.pattern.val).eval x =
          absQM31 (successfulValue (linkCompressRes trace link.tag link.producer lambda))) ∧
      (e.consumer.row.val = r0 → baseToQ (absM31 e.tag) +
        (compressedPatternPolynomial lambda z e.consumer.pattern.val).eval x =
          absQM31 (successfulValue (linkCompressRes trace link.tag link.consumer lambda))) ∧
      copyLinkWeight e append variant = baseToQ (absM31 (linkW trace append link)) ∧
      link.producer.row.val = e.producer.row.val ∧ link.consumer.row.val = e.consumer.row.val := by
  intro k hk
  obtain ⟨s,link,e,hsk,hrk,hek,hl25,hok,hm⟩ := registry_ok25 platform contents success registry h k hk
  obtain ⟨hid,htag,hkind,hw,hprod,hcons⟩ := hl25
  obtain ⟨⟨hc1,hc2⟩,⟨h81,h82⟩,⟨hst1,hst2⟩⟩ := params25_side s
  obtain ⟨hmt,hmw,hmpr,_,hmcr,_⟩ := hm
  have hu : (u16n9 k).val < 1000 := by simp [u16n9]; omega
  have he : copyLinks[k]! = e := by
    rw [Array.getElem!_Nat_eq,List.getElem!_eq_getElem?_getD,hek]
    rfl
  have tagc : CanonM31 link.tag := by rw [htag]; exact tag_canon25 _ hu
  simp only [entryOk25,Bool.and_eq_true,decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,hprow⟩,hcrow⟩,hpp⟩,hcp⟩,hppat⟩,hcpat⟩ := hok
  refine ⟨link,e,hrk,hek,?_,?_,?_,?_,?_⟩
  · intro hr
    have hrv : (UScalar.cast .Usize s.producer_row).val = r0 := by
      rw [cast_usize_val25,← hprow]; exact hr
    have h1 := (hopen k hk).1 (params25 s).ps.val (params25 s).pc.val (params25 s).pt
      (by rw [he]; exact hppat) (by rw [he]; exact hr)
    exact side_value_eq25 platform trace hs hl lambda hlam z x hpow r0 _ hpp _ _ _ _ _ hppat hrv hr0
      hc1 h81 hst1 e.tag link.tag hmt.symm tagc h1 hprod
  · intro hr
    have hrv : (UScalar.cast .Usize s.consumer_row).val = r0 := by
      rw [cast_usize_val25,← hcrow]; exact hr
    have h1 := (hopen k hk).2 (params25 s).cs.val (params25 s).cc.val (params25 s).ct
      (by rw [he]; exact hcpat) (by rw [he]; exact hr)
    exact side_value_eq25 platform trace hs hl lambda hlam z x hpow r0 _ hcp _ _ _ _ _ hcpat hrv hr0
      hc2 h82 hst2 e.tag link.tag hmt.symm tagc h1 hcons
  · unfold copyLinkWeight
    rw [weight_corr25 e link append trace.variant variant hmw hvar]
    rfl
  · rw [hmpr]
  · rw [hmcr]

#print axioms side_value_eq25
#print axioms registry_ok25
#print axioms link_values25
end I3
