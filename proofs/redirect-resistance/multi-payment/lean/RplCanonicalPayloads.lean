/- PROVENANCE: codex/pv-ms-rr-20261202 at 102dfb93ee64c09ce6dda3accc608dee4226315b,
evidence/ms-embed-20261130/lean/RrCanonicalPayloads.lean,
SHA-256 322158389273bdec842b45c7dd2e21f32c434c3777fd6d7dd67ce430ec430389.
Port for the Rpl-only file boundary: namespace ManySpend.Rr becomes
ManySpend.RplCanonical; statements and proofs otherwise unchanged. -/
import SimConsReplay
import AspisRRObligationConcreteGrammar
import R1MixedLeafEncoding
import R1FoldedLeafCodec

/-! Canonical shared encodings for the simulator's opened payloads.
All inputs are canonical residues by their Fin types, including all eight
limbs of folded values. No relation between labels and hashes is assumed. -/
noncomputable section
open Classical
namespace ManySpend.RplCanonical
open PTOP.LateRowsPivot
open PTOP PTOP.ComposeReadback50P PTOP.ComposeArithmetic23P PTOP.ProtocolRecords
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1.RetainedFieldByteCodec AspisR1.RetainedExactLimbCodec
open AspisR1.ExactLeafFieldCodec AspisR1.MixedLeafEncoding
open AspisR1.FoldedLeafCodec AspisR1.WideExactLimbCodec
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

/-- Same four bytes, with the canonical exact-field element made explicit. -/
theorem m31_shared_bytes (v : F4) :
    encodeM31 (m31ResidueEquiv v) = le v.val 4 := by
  unfold encodeM31
  rw [m31ResidueEquiv.symm_apply_apply]
  change List.ofFn (encodeM31LE v) = _
  apply List.ext_getElem
  · simp [le]
  · intro i hi hi'
    have hi4 : i < 4 := by simpa using hi
    interval_cases i <;>
      norm_num [encodeM31LE, encodeWordLE, m31AsRawWord, le] <;> rfl

/-- The shared QM31 encoder and the public four-limb byte encoder agree. -/
theorem qm31_shared_bytes (v : Q4) :
    encodeQM31 (qm31ExactLimbEquiv v) = rawQ23 v := by
  unfold encodeQM31
  rw [qm31ExactLimbEquiv.symm_apply_apply]
  change List.ofFn (encodeQM31LE v) = _
  have hm (w : F4) : List.ofFn (encodeM31LE w) = le w.val 4 := by
    simpa only [encodeM31, m31ResidueEquiv.symm_apply_apply,
      AspisR1.ListFieldCodec.encodeM31Bytes] using m31_shared_bytes w
  change List.ofFn (fun j : Fin (4*4) => encodeM31LE (v (finProdFinEquiv.symm j).1)
    (finProdFinEquiv.symm j).2) = _
  rw [List.ofFn_mul]
  simp only [List.ofFn_eq_map, List.flatMap_map, Function.comp_def] at hm ⊢
  have pair (i j : Fin 4) :
      finProdFinEquiv.symm (⟨i.val*4+j.val, by omega⟩ : Fin (4*4)) = (i,j) := by
    apply finProdFinEquiv.injective
    rw [_root_.Equiv.apply_symm_apply]
    apply Fin.ext
    change i.val*4+j.val = j.val+4*i.val
    omega
  simp only [pair]
  change (List.finRange 4).flatMap (fun i =>
    (List.finRange 4).map (fun j => encodeM31LE (v i) j)) = _
  simp only [hm, rawQ23]

/-- Eight canonical limbs, paired in the shared wide-field order. -/
def sharedWide (v : E5) : Wide := pairExactEquiv
  (fun i : Fin 4 => v (Fin.castAdd 4 i), fun i : Fin 4 => v (Fin.natAdd 4 i))

theorem wide_shared_bytes (v : E5) :
    encodeWide (sharedWide v) = rawE23 v := by
  unfold encodeWide sharedWide
  rw [pairExactEquiv.symm_apply_apply]
  rw [AspisR1.StrictWideByteCodec.encodeWideLE, List.ofFn_fin_append]
  have hq (q : Q4) : List.ofFn (encodeQM31LE q) = rawQ23 q := by
    simpa only [encodeQM31, qm31ExactLimbEquiv.symm_apply_apply,
      AspisR1.ListFieldCodec.encodeQM31Bytes] using qm31_shared_bytes q
  rw [hq, hq]
  change _ = (List.ofFn v).flatMap (fun x => le x.val 4)
  have split : (List.ofFn v).flatMap (fun x => le x.val 4) =
      (List.ofFn (fun i : Fin 4 => v (Fin.castAdd 4 i))).flatMap (fun x => le x.val 4) ++
      (List.ofFn (fun i : Fin 4 => v (Fin.natAdd 4 i))).flatMap (fun x => le x.val 4) := by
    conv_lhs => rw [← Fin.append_castAdd_natAdd (m := 4) (n := 4) (f := v)]
    rw [List.ofFn_fin_append, List.flatMap_append]
  rw [split]
  simp only [rawQ23, List.ofFn_eq_map, List.flatMap_map, Function.comp_def]


section Payloads
variable {F E : Type} [Field F] [Field E]
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)

def sharedC1 (O : Originals F 22) (i : Fin 22) : C1 := fun s =>
  (fun l => m31ResidueEquiv ((rep.symm (O i s ⟨l.val, by omega⟩)) 0),
    qm31ExactLimbEquiv (rep.symm (O i s 28)))

def sharedC2 (O : Originals F 22) (i : Fin 22) : C2 := fun s l =>
  qm31ExactLimbEquiv (rep.symm (O i s (if l = 0 then 26 else 27)))

theorem c1_shared (O : Originals F 22) (i : Fin 22) :
    c1fromOrig50 rep O i = encodeC1 (sharedC1 rep O i) := by
  simp only [c1fromOrig50, encodeC1, sharedC1, List.ofFn_eq_map, List.flatMap_map,
    Function.comp_def, encodeC1Slot, m31_shared_bytes, qm31_shared_bytes]

theorem c2_shared (O : Originals F 22) (i : Fin 22) :
    c2fromOrig50 rep O i = encodeC2 (sharedC2 rep O i) := by
  simp only [c2fromOrig50, encodeC2, List.ofFn_eq_map, List.flatMap_map, Function.comp_def]
  congr 1
  funext s
  simp only [encodeC2Slot, List.ofFn_succ, List.ofFn_zero,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  change _ = encodeQM31 (qm31ExactLimbEquiv (rep.symm (O i s 26))) ++
    encodeQM31 (qm31ExactLimbEquiv (rep.symm (O i s 27)))
  rw [qm31_shared_bytes, qm31_shared_bytes]

theorem folded_shared (v : Fin 4 → E5) :
    (encodeE23 v).val = encodeFolded (fun s => sharedWide (v s)) := by
  simp only [encodeE23, encodeFolded, AspisR1.FixedWidthDecoder.encode,
    List.ofFn_eq_map, List.flatMap_map, Function.comp_def, wide_shared_bytes, rawE23]

/-- Every opening, including each folded leaf, is in the shared encoder image. -/
theorem openings_canonical (qs : List Nat) (tr : PTOP.ComposeFactor33P.Block33 → Nat → State)
    (D : Full F E 10 64 22) (q : QueryOpening8) (hq : q ∈ openingsOf50 rep ext qs tr D) :
    (∃ v : C1, q.c1.leaf.payload = encodeC1 v) ∧
    (∃ v : C2, q.c2.leaf.payload = encodeC2 v) ∧
    (∃ v : Folded, q.folded.leaf.payload = encodeFolded v) := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
  refine ⟨⟨sharedC1 rep _ i, c1_shared rep _ i⟩,
    ⟨sharedC2 rep _ i, c2_shared rep _ i⟩,
    ⟨fun s => sharedWide (ext.symm (D.2.2.2.2.2.2.2 i s)), ?_⟩⟩
  change (encodeE23 (fun s : Fin 4 => ext.symm (D.2.2.2.2.2.2.2 i s))).val = _
  exact folded_shared (fun s : Fin 4 => ext.symm (D.2.2.2.2.2.2.2 i s))

/-- There are exactly 66 leaf occurrences; shared slots may repeat. -/
theorem opened_leaf_count (qs : List Nat) (tr : PTOP.ComposeFactor33P.Block33 → Nat → State)
    (D : Full F E 10 64 22) :
    ((openingsOf50 rep ext qs tr D).flatMap (fun q => [q.c1.leaf, q.c2.leaf, q.folded.leaf])).length = 66 := by
  simp [openingsOf50, List.length_flatMap, List.sum_ofFn]

end Payloads
end ManySpend.RplCanonical
#print axioms ManySpend.RplCanonical.m31_shared_bytes
#print axioms ManySpend.RplCanonical.qm31_shared_bytes
#print axioms ManySpend.RplCanonical.wide_shared_bytes
#print axioms ManySpend.RplCanonical.c1_shared
#print axioms ManySpend.RplCanonical.c2_shared
#print axioms ManySpend.RplCanonical.folded_shared
#print axioms ManySpend.RplCanonical.openings_canonical
#print axioms ManySpend.RplCanonical.opened_leaf_count
