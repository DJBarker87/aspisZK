import AspisHonestEncodingCanonical
import AspisHonestCompactReadback
import AspisHonestAuthenticationJoin

/-! Full 55815-byte stored proof assembly and forward parseSummed readback.
All field regions have typed canonical encodings. Node slots and certificate
are fixed-width data; authentication and certificate equations are separate. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestStoredProof
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 AspisR1.OraclePortCompactDraft
open SemanticCoefficientCodec HonestCompactValues HonestCompactAssembly
open MixedLeafEncoding FoldedLeafCodec
attribute [local instance] Classical.propDecidable

def header : Bytes := AspisOneTx.summedMagic ++ [2] ++ List.replicate 7 0

theorem header_length : header.length = 16 := rfl

def wides {n : Nat} (x : Fin n → AspisWideTower.WideExact) : Bytes :=
  FixedWidthDecoder.encode encodeWide x

theorem wides_length {n : Nat} (x : Fin n → AspisWideTower.WideExact) :
    (wides x).length = 32*n := by
  simp [wides, FixedWidthDecoder.encode, List.length_flatMap, encodeWide_length, Function.comp_def, Nat.mul_comm]

theorem wides_canonical {n : Nat} (x : Fin n → AspisWideTower.WideExact) :
    canonical (wides x) := HonestEncodingCanonical.flatMap _ HonestEncodingCanonical.wide _

def front (r0 r2 : State) (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → LowWide) (b y1 : Fin 29 → LowWide)
    (inactive : Fin 8 → AspisWideTower.WideExact) (polys : Fin 71 → AspisWideTower.WideExact) : Bytes :=
  header ++ bytes r0 ++ storedSemantic p a b ++ compactValues y1 ++ wides inactive ++ bytes r2 ++ wides polys

theorem front_length (r0 r2 : State) (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → LowWide) (b y1 : Fin 29 → LowWide)
    (inactive : Fin 8 → AspisWideTower.WideExact) (polys : Fin 71 → AspisWideTower.WideExact) :
    (front r0 r2 p a b y1 inactive polys).length = 10055 := by
  simp only [front, List.length_append, header_length, bytes_length,
    HonestCompactReadback.storedSemantic_length, compactValues_length, wides_length]

/-- Slice all parser-checked pre-opening regions without inspecting values. -/
theorem front_read (r0 r2 : State) (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → LowWide) (b y1 : Fin 29 → LowWide)
    (inactive : Fin 8 → AspisWideTower.WideExact) (polys : Fin 71 → AspisWideTower.WideExact)
    (extra : Bytes) :
    let f := front r0 r2 p a b y1 inactive polys ++ extra
    slice f 48 6983 = storedSemantic p a b ∧
    slice f 7031 464 = compactValues y1 ∧
    slice f 7495 256 = wides inactive ∧
    slice f 7783 2272 = wides polys := by
  simp [front, slice, List.append_assoc, List.drop_append, List.take_append,
    header_length, bytes_length, HonestCompactReadback.storedSemantic_length,
    compactValues_length, wides_length, -List.ofFn_succ]

def wire (f : Bytes) (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded)
    (s : Nat → Nat → State) (n0 n1 : Fin (32*296) → Fin 256)
    (n2 : Fin (32*254) → Fin 256) (cert : Fin 384 → Fin 256) : Bytes :=
  HonestMergedWire.wire f (HonestPackedOpenings.region c1 c2 v s)
    (List.ofFn n0) (List.ofFn n1) (List.ofFn n2) (List.ofFn cert)

theorem length (r0 r2 : State) (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → LowWide) (b y1 : Fin 29 → LowWide)
    (inactive : Fin 8 → AspisWideTower.WideExact) (polys : Fin 71 → AspisWideTower.WideExact)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (cert : Fin 384 → Fin 256) :
    (wire (front r0 r2 p a b y1 inactive polys) c1 c2 v s n0 n1 n2 cert).length = 55815 := by
  have h := HonestAuthenticationJoin.wire_length _ _ _ _ _ (List.ofFn cert) (front_length r0 r2 p a b y1 inactive polys)
    (HonestPackedOpenings.region_length c1 c2 v s) (show (List.ofFn n0).length = _ from List.length_ofFn)
    (show (List.ofFn n1).length = _ from List.length_ofFn) (show (List.ofFn n2).length = _ from List.length_ofFn)
  simpa only [wire, List.length_ofFn, Nat.reduceAdd] using h

theorem parsed (r0 r2 : State) (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → LowWide) (b y1 : Fin 29 → LowWide)
    (inactive : Fin 8 → AspisWideTower.WideExact) (polys : Fin 71 → AspisWideTower.WideExact)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (cert : Fin 384 → Fin 256) :
    let w := wire (front r0 r2 p a b y1 inactive polys) c1 c2 v s n0 n1 n2 cert
    AspisOneTx.parseSummed w = some ⟨w, SemanticPrefixCodec.encodeFull p ++
      [HonestCompactRows.header 25 ++ FixedWidthDecoder.encode encodeLow a,
       HonestCompactRows.header 26 ++ FixedWidthDecoder.encode encodeLow b]⟩ := by
  dsimp only
  let f := front r0 r2 p a b y1 inactive polys
  let w := wire f c1 c2 v s n0 n1 n2 cert
  have hl : w.length = 55815 := length ..
  have hh : AspisOneTx.acceptsSummed w = true := by
    apply (AspisOneTx.acceptsSummed_iff w).mpr
    refine ⟨hl,?_,?_,?_⟩ <;>
      simp [w, wire, HonestMergedWire.wire, f, front, header, AspisOneTx.summedMagic,
        List.append_assoc, List.take_append, List.drop_append, -List.ofFn_succ]
  have slices := front_read r0 r2 p a b y1 inactive polys
    (HonestPackedOpenings.region c1 c2 v s ++
      (List.ofFn n0 ++ List.ofFn n1 ++ List.ofFn n2 ++ List.ofFn cert))
  have slices' : slice w 48 6983 = storedSemantic p a b ∧
      slice w 7031 464 = compactValues y1 ∧ slice w 7495 256 = wides inactive ∧
      slice w 7783 2272 = wides polys := by
    simpa only [w, wire, HonestMergedWire.wire, f, List.append_assoc] using slices
  have scanw : scan w := by
    refine ⟨slices'.2.1 ▸ compactValues_canonical y1,
      slices'.2.2.1 ▸ wides_canonical inactive, slices'.2.2.2 ▸ wides_canonical polys,?_⟩
    intro j hj
    have hj' : j < 22 := List.mem_range.mp hj
    have ho := HonestPackedOpenings.opening_read c1 c2 v s f
      (List.ofFn n0 ++ (List.ofFn n1 ++ (List.ofFn n2 ++ List.ofFn cert)))
      (front_length ..) [] ⟨j,hj'⟩
    have ho' : slice w (10055+j*832) 832 = HonestPackedOpenings.block c1 c2 v s ⟨j,hj'⟩ := by
      simpa only [w, wire, HonestMergedWire.wire, OraclePortSelectedDraft.opening, List.append_assoc] using ho
    rw [ho']
    exact HonestEncodingCanonical.packed c1 c2 v s _
  rw [AspisOneTx.parseSummed, hh]
  simp only [Bool.true_eq_false, ite_false]
  rw [ite_eq_right (not_not_intro scanw), slices'.1, storedSemantic_parse]
  rfl

#print axioms header_length
#print axioms wides_length
#print axioms wides_canonical
#print axioms front_length
#print axioms front_read
#print axioms length
#print axioms parsed
end AspisRefine.HonestStoredProof
