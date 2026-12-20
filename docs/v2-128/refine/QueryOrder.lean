import PermutedMerges
import SourceLog

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
set_option maxRecDepth 4096

open V2.Sound.IOP
variable {D : Geometry M F G} {layout : Layout M F G Bytes}
    {pay : Payment.Public} {att : Attempt D Q}
    {H : Bytes → Block} {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
local notation "m" => Record.excluded

def QueryPacking (D : Geometry M F G) (packing : Packing (v2 basisF) (Game D m)) :=
  ∀ w : (Game D m .queries).coins, ((packing .queries).symm w (0 : Fin 1) : Sample) = w

theorem order_rows (D : Geometry M F G) (w : Coins D m)
    (q : Keys) (lines : Fin 21 → Line₁)
    (ids : ∀ j, (at21 q j).val = (line (lines j)).val)
    (same : (w .queries : Sample).val.map lineIndex = (seen q 21#usize).toFinset) :
    ∃ perm : Rows, ∀ j, IOP.index D m w j = lines (perm j) := by
  have mem (j : Fin 21) : lineIndex (IOP.index D m w j) ∈ (seen q 21#usize).toFinset := by
    rw [← same]
    exact Finset.mem_map.mpr ⟨_,(IOP.order (w .queries) j).property,rfl⟩
  have find (j : Fin 21) : ∃ i, IOP.index D m w j = lines i := by
    have h := List.mem_toFinset.mp (mem j)
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem h
    have lt : i < 21 := by
      rw [seen,List.length_take] at hi
      change i < min 21 _ at hi
      omega
    have get : at21 q ⟨i,lt⟩ = lineIndex (IOP.index D m w j) := by
      unfold seen at hi
      rw [at21,← List.getElem?_take_of_lt (show i < (21#usize).val from lt),
        List.getElem?_eq_getElem hi]
      exact eq
    refine ⟨⟨i,lt⟩,line.injective (Fin.ext ?_)⟩
    exact (congrArg UScalar.val get.symm).trans (ids _)
  choose f hf using find
  have inj : Function.Injective f := by
    intro i j eq
    apply (IOP.order (w .queries)).injective
    apply Subtype.ext
    exact (hf i).trans ((congrArg lines eq).trans (hf j).symm)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),hf⟩

theorem query_order {q : Keys} {lines : Fin 21 → Line₁} {stops : Stops}
    {x claims data : Bytes} {z : Digest} {log : Recorded t basisF l}
    (ord : OrderedStates t Q) (uniq : Uncontested basisF t Q)
    (ok : parseProof t (script log) x claims stops data = some z)
    (scan : ScanTest t (absorbed t (script log) 34) stops.scan q)
    (ids : ∀ j, (at21 q j).val = (line (lines j)).val)
    (packing : Packing (v2 basisF) (Game D m)) (query : QueryPacking D packing)
    (success : ∀ i, (Online.readCoins basisF D packing t log i).isSome)
    (leaves : Leaves Bytes) :
    let a := Online.attempt basisF D packing t log success leaves
    ∃ perm : Rows, ∀ j, IOP.index D m a.w j = lines (perm j) := by
  intro a
  obtain ⟨set,hit,same⟩ := scan
  have h := query_read ord uniq ok (q := set) hit
  have g := (Online.execution basisF D packing t log success leaves).groups .queries
    (by decide) (by decide)
  let pos := (script log .queries 0).pos
  let read := Partial.scan 64 (Partial.unpack (probe basisF t pos .queries (0 : Fin 1))) ∅
  change read = some set.val at h
  change read = some (((packing .queries).symm (a.w .queries) (0 : Fin 1) : Sample).val) at g
  rw [query] at g
  apply order_rows D a.w q lines ids
  rwa [Option.some.inj (g.symm.trans h)]

#print axioms order_rows
#print axioms query_order
end
end V2.Refine.OnlineProof
