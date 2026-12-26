import WireRoots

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
variable {D : Geometry M F G} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
local notation "m" => Record.excluded

/-- Distinct authenticated leaf preimages in the trace do not collide. -/
def LeafInjective (t : Trace) : Prop :=
  ∀ {x y d}, (x, d) ∈ t → (y, d) ∈ t → leaf x → leaf y → x = y

theorem lines_injective (D : Geometry M F G) (w : Coins D m)
    (lines : Fin 21 → Line₁) (perm : Rows)
    (align : ∀ j, IOP.index D m w j = lines (perm j)) :
    Function.Injective lines := by
  intro i j eq
  have inj : Function.Injective (fun k => IOP.index D m w k) := by
    intro a b hab
    exact (IOP.order (w .queries)).injective (Subtype.ext hab)
  have h : perm.symm i = perm.symm j := by
    apply inj
    dsimp only
    rw [align, align, Equiv.apply_symm_apply, Equiv.apply_symm_apply, eq]
  exact perm.symm.injective h

theorem folded_leaves_consistent {x : Bytes} {lines : Fin 21 → Line₁} {sorted : Rows}
    {root : Digest} {a : Layers}
    (merge : Merge t (fun j => (lines (sorted j)).1.val)
      (fun j => (openingsAt x (sorted j)).2.2) root a)
    (nocol : LeafInjective t) :
    ∀ j₁ j₂ : Fin 21, (lines j₁).1 = (lines j₂).1 →
      (openingsAt x j₁).2.2 = (openingsAt x j₂).2.2 := by
  intro j₁ j₂ eq
  have h₁ := merge.leaves (sorted.symm j₁)
  have h₂ := merge.leaves (sorted.symm j₂)
  simp only [Equiv.apply_symm_apply] at h₁ h₂
  rw [eq] at h₁
  exact nocol h₁.2 h₂.2 h₁.1 h₂.1

theorem leaves_from_consistent {x : Bytes} {lines : Fin 21 → Line₁}
    (inj : Function.Injective lines)
    (foldEq : ∀ j₁ j₂, (lines j₁).1 = (lines j₂).1 →
      (openingsAt x j₁).2.2 = (openingsAt x j₂).2.2) :
    ∃ leaves : Leaves Bytes, LeavesAt x lines leaves := by
  let first : Line₁ → Bytes := fun i =>
    if h : ∃ j, lines j = i then (openingsAt x h.choose).1 else []
  let second : Line₁ → Bytes := fun i =>
    if h : ∃ j, lines j = i then (openingsAt x h.choose).2.1 else []
  let folded : Line₂ → Bytes := fun i =>
    if h : ∃ j, (lines j).1 = i then (openingsAt x h.choose).2.2 else []
  refine ⟨⟨first, second, folded⟩, fun j => ?_⟩
  have h1 : ∃ k, lines k = lines j := ⟨j, rfl⟩
  have h2 : ∃ k, (lines k).1 = (lines j).1 := ⟨j, rfl⟩
  have eq1 : h1.choose = j := inj h1.choose_spec
  have eq2 : (openingsAt x h2.choose).2.2 = (openingsAt x j).2.2 :=
    foldEq h2.choose j h2.choose_spec
  simp only [first, second, folded, dite_eq_left h1, dite_eq_left h2, eq1, eq2]

theorem source_leaves (h : SHA H) (src : Source H pub o b s ks r)
    {stops : Stops} {data : Bytes} {z : Digest} {l : List (Fin (pin3Ks ks).reverse.length)}
    {log : Recorded (Refine.history (pin3H H) (pin3Ks ks)) basisF l}
    (ord : OrderedStates (Refine.history (pin3H H) (pin3Ks ks)) (pin3Ks ks).reverse.length)
    (uniq : Uncontested basisF (Refine.history (pin3H H) (pin3Ks ks)) (pin3Ks ks).reverse.length)
    (nocol : LeafInjective (Refine.history (pin3H H) (pin3Ks ks)))
    (ok : parseProof (Refine.history (pin3H H) (pin3Ks ks)) (script log)
      (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data = some z)
    (scan : ScanTest (Refine.history (pin3H H) (pin3Ks ks))
      (absorbed (Refine.history (pin3H H) (pin3Ks ks)) (script log) 34)
      stops.scan r.p.queries)
    (packing : Packing (v2 basisF) (Game D m)) (query : QueryPacking D packing)
    (success : ∀ i, (Online.readCoins basisF D packing
      (Refine.history (pin3H H) (pin3Ks ks)) log i).isSome) :
    ∃ leaves : Leaves Bytes, LeavesAt (bytes b.val) r.lines leaves := by
  obtain ⟨pre, mid, order, _, _, trees⟩ := src.phases
  have len := src.wire.1.1
  rw [bytes_length] at len
  rw [Observed.back_merged_merkle_f5] at trees
  obtain ⟨sorted, _, _, _, _, _, _, _, _, _, merges⟩ :=
    exact_openings h s b (by omega) r.p r.root r.lines src.sample.1 trees (pre ++ mid)
  rw [← order] at merges
  obtain ⟨_, _, _, _, _, foldMerge, _, _, _⟩ := merges
  have foldMerge' := merge_mapTrace foldMerge
  rw [mapTrace_history] at foldMerge'
  obtain ⟨perm, align⟩ := query_order ord uniq ok scan src.sample.1 packing query success
    ⟨fun _ => [], fun _ => [], fun _ => []⟩
  exact leaves_from_consistent (lines_injective D _ r.lines perm align)
    (folded_leaves_consistent foldMerge' nocol)

#print axioms lines_injective
#print axioms folded_leaves_consistent
#print axioms leaves_from_consistent
#print axioms source_leaves
end
end V2.Refine.OnlineProof
