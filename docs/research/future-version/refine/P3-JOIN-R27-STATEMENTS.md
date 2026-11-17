# Round 27 exact declarations and hypotheses

All are mathematical/model helper results. None is source refinement, model
acceptance, pinned-proof provenance or a security theorem. Quantified data are
transparent construction parameters. Generic field/carrier instances and local
mathematical preconditions are recorded verbatim below; no oracle, Checks,
semantic endpoint, collision-free or runtime premise is added to the target.

## AspisHonestFinalSumcheck

Source SHA256 `df692c6049213cdfd66e7ddf0a427fc900d2d5258467078b1910cfa1a56895f3`; clean attempt `P1-PARSE-r27-final-2`.

`lean/refine/AspisHonestFinalSumcheck.lean:15`

Recovers any degree-at-most-two polynomial from its true boundary sum, constant and quadratic coefficients. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem quadratic_reconstruct (p : E[X]) (hp : p.natDegree ≤ 2) :
    proverPoly (p.eval 0 + p.eval 1) (p.coeff 0) (p.coeff 2) = p
```

`lean/refine/AspisHonestFinalSumcheck.lean:41`

Proves the honest binary certificate has exactly the challenge-list length. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem rounds_length (iota : K →+* E) (rs : List K) (f u : Nat → E) :
    (rounds iota rs f u).length = rs.length
```

`lean/refine/AspisHonestFinalSumcheck.lean:47`

Proves the honest binary certificate retains exactly the supplied challenge sequence. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem challenges_read (iota : K →+* E) (rs : List K) (f u : Nat → E) :
    (rounds iota rs f u).map Prod.fst = rs
```

`lean/refine/AspisHonestFinalSumcheck.lean:53`

Derives the finalClaim equation from the independently computed initial sum by list induction. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem honest_final (iota : K →+* E) (rs : List K) (f u : Nat → E) :
    finalClaim iota (rounds iota rs f u)
      (∑ j ∈ range (2^rs.length), f j * u j) =
      foldAll iota rs f 0 * foldAll iota rs u 0
```

Definitions and complete symbolic proof bodies (auditable statement context):

```lean
import AspisFinalSumcheckModel
import Mathlib.Algebra.Polynomial.Degree.Support

/-! Causal forward binary sumcheck messages in the model's (c0,c2) format.
The verifier derives c1 from the independently computed true initial sum.
The proof is symbolic in the round count and vector functions. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestFinalSumcheck
open AspisFuture.StageD Polynomial Finset
open scoped BigOperators
variable {K E : Type} [Field K] [Field E]
attribute [local instance] Classical.propDecidable

theorem quadratic_reconstruct (p : E[X]) (hp : p.natDegree ≤ 2) :
    proverPoly (p.eval 0 + p.eval 1) (p.coeff 0) (p.coeff 2) = p := by
  have h : p = C (p.coeff 0) + C (p.coeff 1) * X + C (p.coeff 2) * X^2 := by
    have hh := p.as_sum_range_C_mul_X_pow' (by omega : p.natDegree < 3)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero,
      mul_one, zero_add, pow_one] using hh
  have he0 := congrArg (fun q : E[X] => q.eval 0) h
  have he1 := congrArg (fun q : E[X] => q.eval 1) h
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega : 2 ≠ 0),
    one_pow, mul_zero, mul_one, add_zero] at he0 he1
  unfold proverPoly
  rw [he0, he1]
  rw [show p.coeff 0 + (p.coeff 0 + p.coeff 1 + p.coeff 2) - p.coeff 0 -
    p.coeff 0 - p.coeff 2 = p.coeff 1 by ring]
  calc
    C (p.coeff 2) * X^2 + C (p.coeff 1) * X + C (p.coeff 0) =
      C (p.coeff 0) + C (p.coeff 1) * X + C (p.coeff 2) * X^2 := by ring
    _ = p := h.symm

def rounds (iota : K →+* E) : List K → (Nat → E) → (Nat → E) → List (K × E × E)
  | [], _, _ => []
  | r :: rs, f, u =>
    let p := roundPoly (2^rs.length) f u
    (r, p.coeff 0, p.coeff 2) :: rounds iota rs (fold (iota r) f) (fold (iota r) u)

theorem rounds_length (iota : K →+* E) (rs : List K) (f u : Nat → E) :
    (rounds iota rs f u).length = rs.length := by
  induction rs generalizing f u with
  | nil => rfl
  | cons r rs ih => exact congrArg Nat.succ (ih _ _)

theorem challenges_read (iota : K →+* E) (rs : List K) (f u : Nat → E) :
    (rounds iota rs f u).map Prod.fst = rs := by
  induction rs generalizing f u with
  | nil => rfl
  | cons r rs ih => exact congrArg (List.cons r) (ih _ _)

theorem honest_final (iota : K →+* E) (rs : List K) (f u : Nat → E) :
    finalClaim iota (rounds iota rs f u)
      (∑ j ∈ range (2^rs.length), f j * u j) =
      foldAll iota rs f 0 * foldAll iota rs u 0 := by
  induction rs generalizing f u with
  | nil => simp only [rounds, finalClaim, List.length_nil, pow_zero,
      Finset.sum_range_one, foldAll]
  | cons r rs ih =>
    have hs := roundPoly_sum (2^rs.length) f u
    have hp := quadratic_reconstruct (roundPoly (2^rs.length) f u)
      (roundPoly_natDegree_le _ _ _)
    have he := congrArg (fun p : E[X] => p.eval (iota r)) hp
    rw [hs, roundPoly_eval] at he
    change finalClaim iota (rounds iota rs (fold (iota r) f) (fold (iota r) u))
      ((proverPoly (∑ j ∈ range (2^(rs.length+1)), f j*u j)
        ((roundPoly (2^rs.length) f u).coeff 0)
        ((roundPoly (2^rs.length) f u).coeff 2)).eval (iota r)) = _
    rw [show 2^(rs.length+1) = 2 * 2^rs.length by rw [pow_succ'], he]
    exact ih _ _

#print axioms quadratic_reconstruct
#print axioms rounds_length
#print axioms challenges_read
#print axioms honest_final
end AspisRefine.HonestFinalSumcheck

```

## AspisHonestMerkleTree

Source SHA256 `48eab51052dfe8e1bef7491a898935a608795f516285506e51619dc41aeccfaa`; clean attempt `P1-PARSE-r27-merkle-3`.

`lean/refine/AspisHonestMerkleTree.lean:34`

Proves the symbolic full binary tree contains exactly the supplied leaf function at each route. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem fromLeaves_read (n : Nat) (leaves : (Fin n → Fin 2) → List Byte)
    (r : Fin n → Fin 2) : leafAt (fromLeaves n leaves) r = leaves r
```

`lean/refine/AspisHonestMerkleTree.lean:49`

Proves composition of ordered bottom-up authentication paths. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem fold_append (hash : List Byte → Digest) {a b : List (Fin 2)}
    (p : Path a) (q : Path b) (d : Digest) :
    foldPath hash (appendPath p q) d = foldPath hash q (foldPath hash p d)
```

`lean/refine/AspisHonestMerkleTree.lean:63`

Proves each constructed binary authentication path reaches the recursively constructed root. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem path_root (hash : List Byte → Digest) :
    ∀ {n : Nat} (t : Tree n) (r : Fin n → Fin 2),
    foldPath hash (path hash t r) (hash (leafAt t r)) = root hash t
```

`lean/refine/AspisHonestMerkleTree.lean:85`

Proves path length equals the route dimension. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem slots_length {n : Nat} (r : Fin n → Fin 2) : (slots r).length = n
```

`lean/refine/AspisHonestMerkleTree.lean:92`

Proves the existing binary leaf/path oracle program returns that constructed root for arbitrary hash data. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem honest_program (hash : List Byte → Digest) {n : Nat} (t : Tree n)
    (r : Fin n → Fin 2) :
    (eval hash (leafProgram (path hash t r) (leafAt t r))).2 = root hash t
```

`lean/refine/AspisHonestMerkleTree.lean:98`

Specializes forward path/program correctness to depth 18 without enumerating a tree. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem depth18_program (hash : List Byte → Digest)
    (leaves : (Fin 18 → Fin 2) → List Byte) (r : Fin 18 → Fin 2) :
    (slots r).length = 18 ∧
    (eval hash (leafProgram (path hash (fromLeaves 18 leaves) r) (leaves r))).2 =
      root hash (fromLeaves 18 leaves)
```

Definitions and complete symbolic proof bodies (auditable statement context):

```lean
import BinMerkleProgram

/-! Forward authentication paths of complete binary trees. Trees and paths
stay symbolic. No injectivity, collision freedom, recorded-table recovery or
acceptance assumption is used. Sparse-table serialization remains separate. -/
set_option autoImplicit false
namespace AspisRefine.HonestMerkleTree
open AspisR1.BinMerkle32Path AspisR1.BinMerkleProgram
open AspisV8R19.MemoizedProgramLaw

inductive Tree : Nat → Type where
  | leaf (bytes : List Byte) : Tree 0
  | node {n : Nat} (children : Fin 2 → Tree n) : Tree (n+1)

def root (hash : List Byte → Digest) : {n : Nat} → Tree n → Digest
  | _, .leaf bs => hash bs
  | _, .node children => hash (nodeInput (fun s => root hash (children s)))

def route {n : Nat} (i : Fin 2) (tail : Fin n → Fin 2) : Fin (n+1) → Fin 2 :=
  Fin.cases i tail

def slots : {n : Nat} → (Fin n → Fin 2) → List (Fin 2)
  | 0, _ => []
  | n+1, r => slots (fun i : Fin n => r i.succ) ++ [r 0]

def leafAt : {n : Nat} → Tree n → (Fin n → Fin 2) → List Byte
  | _, .leaf bs, _ => bs
  | n+1, .node children, r => leafAt (children (r 0)) (fun i : Fin n => r i.succ)

def fromLeaves : (n : Nat) → ((Fin n → Fin 2) → List Byte) → Tree n
  | 0, leaves => .leaf (leaves Fin.elim0)
  | n+1, leaves => .node (fun s => fromLeaves n (fun r => leaves (Fin.cons s r)))

theorem fromLeaves_read (n : Nat) (leaves : (Fin n → Fin 2) → List Byte)
    (r : Fin n → Fin 2) : leafAt (fromLeaves n leaves) r = leaves r := by
  induction n with
  | zero =>
    have h : (Fin.elim0 : Fin 0 → Fin 2) = r := by funext i; exact i.elim0
    exact congrArg leaves h
  | succ n ih =>
    change leafAt (fromLeaves n (fun tail => leaves (Fin.cons (r 0) tail))) (Fin.tail r) = _
    rw [ih, Fin.cons_self_tail]

def appendPath {a b : List (Fin 2)} (p : Path a) (q : Path b) : Path (a ++ b) :=
  match p with
  | .nil => q
  | .cons siblings tail => .cons siblings (appendPath tail q)

theorem fold_append (hash : List Byte → Digest) {a b : List (Fin 2)}
    (p : Path a) (q : Path b) (d : Digest) :
    foldPath hash (appendPath p q) d = foldPath hash q (foldPath hash p d) := by
  induction p generalizing d with
  | nil => rfl
  | cons siblings tail ih => exact ih _

def path (hash : List Byte → Digest) :
    {n : Nat} → (t : Tree n) → (r : Fin n → Fin 2) → Path (slots r)
  | _, .leaf _, _ => .nil
  | n+1, .node children, r =>
      appendPath (path hash (children (r 0)) (fun i : Fin n => r i.succ))
        (.cons (slot := r 0) (fun s => root hash (children s)) .nil)

theorem path_root (hash : List Byte → Digest) :
    ∀ {n : Nat} (t : Tree n) (r : Fin n → Fin 2),
    foldPath hash (path hash t r) (hash (leafAt t r)) = root hash t := by
  intro n t
  induction t with
  | leaf bs => intro r; rfl
  | @node n children ih =>
    intro r
    change foldPath hash
      (appendPath (path hash (children (r 0)) (fun i : Fin n => r i.succ))
        (.cons (slot := r 0) (fun s => root hash (children s)) .nil))
      (hash (leafAt (children (r 0)) (fun i : Fin n => r i.succ))) = _
    rw [fold_append, ih]
    change hash (nodeInput (fillChild (r 0) (fun s => root hash (children s))
      (root hash (children (r 0))))) = _
    have hfill : fillChild (r 0) (fun s => root hash (children s))
        (root hash (children (r 0))) = fun s => root hash (children s) := by
      funext s
      simp only [fillChild, Function.update_eq_self]
    rw [hfill]
    rfl

theorem slots_length {n : Nat} (r : Fin n → Fin 2) : (slots r).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [slots, List.length_append, List.length_singleton] using
      congrArg (fun x => x+1) (ih (fun i => r i.succ))

theorem honest_program (hash : List Byte → Digest) {n : Nat} (t : Tree n)
    (r : Fin n → Fin 2) :
    (eval hash (leafProgram (path hash t r) (leafAt t r))).2 = root hash t := by
  rw [eval_leafProgram]
  exact path_root hash t r

theorem depth18_program (hash : List Byte → Digest)
    (leaves : (Fin 18 → Fin 2) → List Byte) (r : Fin 18 → Fin 2) :
    (slots r).length = 18 ∧
    (eval hash (leafProgram (path hash (fromLeaves 18 leaves) r) (leaves r))).2 =
      root hash (fromLeaves 18 leaves) := by
  refine ⟨slots_length r, ?_⟩
  rw [← fromLeaves_read 18 leaves r]
  exact honest_program hash (fromLeaves 18 leaves) r

#print axioms fromLeaves_read
#print axioms fold_append
#print axioms path_root
#print axioms slots_length
#print axioms honest_program
#print axioms depth18_program
end AspisRefine.HonestMerkleTree

```

## AspisHonestOpeningAlpha

Source SHA256 `77badc78fe84472b438190198e8ea138504436cc22948995937541ff025d69b9`; clean attempt `P1-PARSE-r27-alpha-3`.

`lean/refine/AspisHonestOpeningAlpha.lean:14`

Identifies the selected alpha lookup in a length-25 challenge array. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem alpha_ofFn {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod AspisCircleGroupOrder.P) K]
    (ch : Fin 25 → K) (j : Fin 10) :
    SelectedOpeningFunctionals.alpha (List.ofFn ch) j = ch ⟨15+j.val, by omega⟩
```

`lean/refine/AspisHonestOpeningAlpha.lean:25`

Proves that the auxiliary low weight prefix exposes exactly the supplied alpha vector. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem low_alpha (a : Fin 10 → LowWide) :
    SelectedOpeningFunctionals.alpha ((List.ofFn (lowPrefix a)).map Subtype.val) =
      fun j => (a j).val
```

`lean/refine/AspisHonestOpeningAlpha.lean:38`

Proves the existing selected semantic challenge vector exposes that same alpha vector. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem actual_alpha (lam chi : WideExact) (zc : Fin 10 → WideExact) (a : Fin 10 → LowWide) :
    SelectedOpeningFunctionals.alpha
      (List.ofFn (HonestSelectedSerialized.challenges lam chi zc a)) = fun j => (a j).val
```

`lean/refine/AspisHonestOpeningAlpha.lean:44`

Identifies the weight constructor with the actual semantic-prefix functionals without restricting earlier lambda/zc data. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem functionals_actual (lam chi : WideExact) (zc : Fin 10 → WideExact)
    (a : Fin 10 → LowWide) (z0 z1 : WideExact) :
    HonestOpeningClaims.F (HonestOpeningRows.rows (List.ofFn (lowPrefix a)) z0 z1) =
      SelectedOpeningFunctionals.functionals
        (List.ofFn (HonestSelectedSerialized.challenges lam chi zc a))
        (HonestOpeningRows.circles z0 z1) ∧
    HonestOpeningClaims.F0 (HonestOpeningRows.rows (List.ofFn (lowPrefix a)) z0 z1) =
      SelectedOpeningFunctionals.rawBase
        (List.ofFn (HonestSelectedSerialized.challenges lam chi zc a))
        (HonestOpeningRows.circles z0 z1)
```

Definitions and complete symbolic proof bodies (auditable statement context):

```lean
import AspisHonestOpeningRows
import AspisHonestSelectedSerialized

/-! Bind the functional challenge slice to the constructed semantic prefix.
Only rows 15--24 matter for these rows. Earlier semantic challenges remain
arbitrary; the low prefix below is a weight-construction device, not a new
oracle-answer prescription. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestOpeningAlpha
open AspisR1 AspisWideTower SemanticCoefficientCodec
attribute [local instance] Classical.propDecidable

theorem alpha_ofFn {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod AspisCircleGroupOrder.P) K]
    (ch : Fin 25 → K) (j : Fin 10) :
    SelectedOpeningFunctionals.alpha (List.ofFn ch) j = ch ⟨15+j.val, by omega⟩ := by
  unfold SelectedOpeningFunctionals.alpha
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    dite_eq_left (show 15+j.val < 25 by omega), Option.getD_some]

def lowPrefix (a : Fin 10 → LowWide) : Fin 25 → LowWide := fun i =>
  if h : 15 ≤ i.val then a ⟨i.val-15, by omega⟩ else ⟨0, rfl⟩

theorem low_alpha (a : Fin 10 → LowWide) :
    SelectedOpeningFunctionals.alpha ((List.ofFn (lowPrefix a)).map Subtype.val) =
      fun j => (a j).val := by
  funext j
  rw [List.map_ofFn, alpha_ofFn]
  change (lowPrefix a ⟨15+j.val, by omega⟩).val = (a j).val
  unfold lowPrefix
  rw [dite_eq_left (show 15 ≤ 15+j.val by omega)]
  congr 2
  apply Fin.ext
  change 15+j.val-15 = j.val
  omega

theorem actual_alpha (lam chi : WideExact) (zc : Fin 10 → WideExact) (a : Fin 10 → LowWide) :
    SelectedOpeningFunctionals.alpha
      (List.ofFn (HonestSelectedSerialized.challenges lam chi zc a)) = fun j => (a j).val := by
  funext j
  rw [alpha_ofFn, HonestSelectedSerialized.alpha_challenges]

theorem functionals_actual (lam chi : WideExact) (zc : Fin 10 → WideExact)
    (a : Fin 10 → LowWide) (z0 z1 : WideExact) :
    HonestOpeningClaims.F (HonestOpeningRows.rows (List.ofFn (lowPrefix a)) z0 z1) =
      SelectedOpeningFunctionals.functionals
        (List.ofFn (HonestSelectedSerialized.challenges lam chi zc a))
        (HonestOpeningRows.circles z0 z1) ∧
    HonestOpeningClaims.F0 (HonestOpeningRows.rows (List.ofFn (lowPrefix a)) z0 z1) =
      SelectedOpeningFunctionals.rawBase
        (List.ofFn (HonestSelectedSerialized.challenges lam chi zc a))
        (HonestOpeningRows.circles z0 z1) := by
  have hf := HonestOpeningRows.functionals_read (List.ofFn (lowPrefix a)) z0 z1
  have hr : SelectedOpeningFunctionals.rows ((List.ofFn (lowPrefix a)).map Subtype.val)
      (HonestOpeningRows.circles z0 z1) =
      SelectedOpeningFunctionals.rows
        (List.ofFn (HonestSelectedSerialized.challenges lam chi zc a))
        (HonestOpeningRows.circles z0 z1) := by
    unfold SelectedOpeningFunctionals.rows
    rw [low_alpha, actual_alpha]
  constructor
  · exact hf.1.trans (congrArg (RawFunctionalWeights.rawFunctionals (RingHom.id WideExact)) hr)
  · exact hf.2.trans (congrArg (RawFunctionalWeights.rawBaseFunctional (RingHom.id WideExact)) hr)

#print axioms alpha_ofFn
#print axioms low_alpha
#print axioms actual_alpha
#print axioms functionals_actual
end AspisRefine.HonestOpeningAlpha

```

## AspisHonestOpeningClaims

Source SHA256 `af1df7bc234e671a771dff12229c4d093dab42d7e25249105bef5b9f034ac04c`; clean attempt `P1-PARSE-r27-claims-4`.

`lean/refine/AspisHonestOpeningClaims.lean:35`

Identifies a typed low dot product with the existing raw linear map. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem lowDot_read {n : Nat} (a b : Fin n → LowWide) :
    (lowDot a b).val = RawFunctionalWeights.rowMap (RingHom.id WideExact)
      (fun i => (b i).val) (fun i => (a i).val)
```

`lean/refine/AspisHonestOpeningClaims.lean:42`

Identifies each constructed low claim with evaluation of its raw functional. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem value_read (m : Coeffs) (r : Rows) (j : Fin 6) (l : Fin 29) :
    (value m r j l).val = F r j (tuple m l)
```

`lean/refine/AspisHonestOpeningClaims.lean:57`

Reads each of the three point-major blocks from row 25. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem point_read (m : Coeffs) (r : Rows) (j : Fin 3) (l : Fin 29) :
    CircleRecordCodec.pointClaims (row25 m r) j l = value m r ⟨j.val, by omega⟩ l
```

`lean/refine/AspisHonestOpeningClaims.lean:64`

Reads the retained fourth, extra-claim block from row 25. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem extra_read (m : Coeffs) (r : Rows) (l : Fin 29) :
    CircleRecordCodec.extra (row25 m r) l = value m r 3 l
```

`lean/refine/AspisHonestOpeningClaims.lean:71`

Identifies all six constructed claim vectors with their raw functional evaluations. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem Y_read (m : Coeffs) (r : Rows) (j : Fin 6) (l : Fin 29) :
    SelectedOpeningClaims.Y (row25 m r) (row26 m r) (row27 m r) j l =
      F r j (tuple m l)
```

`lean/refine/AspisHonestOpeningClaims.lean:90`

Derives the weighted claim/dot-product identity by linearity on arbitrary functional data. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem functional_claim {K : Type} [Field K] [Fintype K] [DecidableEq K] (m : Fin 29 → Fin 1024 → K)
    (f : Fin 6 → (Fin 1024 → K) →ₗ[K] K) (f0 : (Fin 1024 → K) →ₗ[K] K)
    (gamma kappa : K) :
    JointFunctionalBinding.claimedValue (fun j l => f j (m l))
      (f0 (JointFunctionalBinding.batch gamma m)) gamma kappa =
      RoundPairing.dot (JointFunctionalBinding.batch gamma m)
        (FunctionalWeights.weights f f0 kappa)
```

`lean/refine/AspisHonestOpeningClaims.lean:104`

Instantiates that identity for the constructed low payloads and batch. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem claimed_dot (m : Coeffs) (r : Rows) (gamma kappa : WideExact) :
    JointFunctionalBinding.claimedValue
      (SelectedOpeningClaims.Y (row25 m r) (row26 m r) (row27 m r))
      (row28 m r gamma) gamma kappa =
      RoundPairing.dot (batch m gamma) (FunctionalWeights.weights (F r) (F0 r) kappa)
```

Definitions and complete symbolic proof bodies (auditable statement context):

```lean
import AspisHonestPolynomialCodec
import R1SelectedOpeningClaims
import R1RawFunctionalWeights
import R1FunctionalWeights

/-! Forward honest opening values from low-field coefficient and weight data.
The seven raw weight rows are data, not claims or check hypotheses. Their
identification with the selected transcript functionals is a later join. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestOpeningClaims
open AspisR1 AspisWideTower SemanticCoefficientCodec
open scoped BigOperators
attribute [local instance] Classical.propDecidable

abbrev Coeffs := Fin 29 → Fin 1024 → LowWide
abbrev Rows := Fin 7 → Fin 1024 → LowWide

def tuple (m : Coeffs) : Fin 29 → Fin 1024 → WideExact := fun l i => (m l i).val

def raw (r : Rows) : Fin 7 → Fin 1024 → WideExact := fun j i => (r j i).val

def F (r : Rows) : Fin 6 → (Fin 1024 → WideExact) →ₗ[WideExact] WideExact := RawFunctionalWeights.rawFunctionals (RingHom.id WideExact) (raw r)
def F0 (r : Rows) : (Fin 1024 → WideExact) →ₗ[WideExact] WideExact := RawFunctionalWeights.rawBaseFunctional (RingHom.id WideExact) (raw r)

def lowDot {n : Nat} (a b : Fin n → LowWide) : LowWide :=
  ⟨∑ i : Fin n, (a i).val * (b i).val, by
    apply (HonestPolynomialCodec.low_mem_iff _).mp
    apply HonestPolynomialCodec.lowField.sum_mem
    intro i _
    exact HonestPolynomialCodec.lowField.mul_mem
      ((HonestPolynomialCodec.low_mem_iff _).mpr (a i).property)
      ((HonestPolynomialCodec.low_mem_iff _).mpr (b i).property)⟩

theorem lowDot_read {n : Nat} (a b : Fin n → LowWide) :
    (lowDot a b).val = RawFunctionalWeights.rowMap (RingHom.id WideExact)
      (fun i => (b i).val) (fun i => (a i).val) := rfl

def value (m : Coeffs) (r : Rows) (j : Fin 6) (l : Fin 29) : LowWide :=
  lowDot (m l) (r ⟨j.val+1, by omega⟩)

theorem value_read (m : Coeffs) (r : Rows) (j : Fin 6) (l : Fin 29) :
    (value m r j l).val = F r j (tuple m l) := by
  unfold value F RawFunctionalWeights.rawFunctionals raw tuple
  exact lowDot_read (m l) (r ⟨j.val+1, by omega⟩)

attribute [local irreducible] F F0 tuple raw lowDot

def row25 (m : Coeffs) (r : Rows) : CircleRecordCodec.Payload 0 := fun i =>
  value m r ⟨i.val / 29, by have := i.isLt; change i.val < 116 at this; omega⟩
    ⟨i.val % 29, Nat.mod_lt _ (by omega)⟩

def row26 (m : Coeffs) (r : Rows) : CircleRecordCodec.Payload 1 := value m r 4

def row27 (m : Coeffs) (r : Rows) : OpeningRecordCodec.Payload .gamma := value m r 5

theorem point_read (m : Coeffs) (r : Rows) (j : Fin 3) (l : Fin 29) :
    CircleRecordCodec.pointClaims (row25 m r) j l = value m r ⟨j.val, by omega⟩ l := by
  unfold CircleRecordCodec.pointClaims row25
  congr 1 <;> apply Fin.ext <;> dsimp
  · have := l.isLt; omega
  · have := l.isLt; omega

theorem extra_read (m : Coeffs) (r : Rows) (l : Fin 29) :
    CircleRecordCodec.extra (row25 m r) l = value m r 3 l := by
  unfold CircleRecordCodec.extra row25
  congr 1 <;> apply Fin.ext <;> dsimp
  · have := l.isLt; omega
  · have := l.isLt; omega

theorem Y_read (m : Coeffs) (r : Rows) (j : Fin 6) (l : Fin 29) :
    SelectedOpeningClaims.Y (row25 m r) (row26 m r) (row27 m r) j l =
      F r j (tuple m l) := by
  fin_cases j
  · change (CircleRecordCodec.pointClaims (row25 m r) 0 l).val = _
    rw [point_read]; exact value_read m r 0 l
  · change (CircleRecordCodec.pointClaims (row25 m r) 1 l).val = _
    rw [point_read]; exact value_read m r 1 l
  · change (CircleRecordCodec.pointClaims (row25 m r) 2 l).val = _
    rw [point_read]; exact value_read m r 2 l
  · rw [SelectedOpeningClaims.Y_extra, extra_read]; exact value_read m r 3 l
  · exact value_read m r 4 l
  · exact value_read m r 5 l

def batch (m : Coeffs) (gamma : WideExact) := JointFunctionalBinding.batch gamma (tuple m)

def row28 (m : Coeffs) (r : Rows) (gamma : WideExact) : OpeningRecordCodec.Payload .kappa :=
  F0 r (batch m gamma)

theorem functional_claim {K : Type} [Field K] [Fintype K] [DecidableEq K] (m : Fin 29 → Fin 1024 → K)
    (f : Fin 6 → (Fin 1024 → K) →ₗ[K] K) (f0 : (Fin 1024 → K) →ₗ[K] K)
    (gamma kappa : K) :
    JointFunctionalBinding.claimedValue (fun j l => f j (m l))
      (f0 (JointFunctionalBinding.batch gamma m)) gamma kappa =
      RoundPairing.dot (JointFunctionalBinding.batch gamma m)
        (FunctionalWeights.weights f f0 kappa) := by
  rw [FunctionalWeights.dot_weights]
  unfold JointFunctionalBinding.claimedValue
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [JointFunctionalBinding.linear_batch]

theorem claimed_dot (m : Coeffs) (r : Rows) (gamma kappa : WideExact) :
    JointFunctionalBinding.claimedValue
      (SelectedOpeningClaims.Y (row25 m r) (row26 m r) (row27 m r))
      (row28 m r gamma) gamma kappa =
      RoundPairing.dot (batch m gamma) (FunctionalWeights.weights (F r) (F0 r) kappa) := by
  have hy : SelectedOpeningClaims.Y (row25 m r) (row26 m r) (row27 m r) =
      fun j l => F r j (tuple m l) := funext (fun j => funext (Y_read m r j))
  rw [hy]
  exact functional_claim (tuple m) (F r) (F0 r) gamma kappa

#print axioms lowDot_read
#print axioms value_read
#print axioms point_read
#print axioms extra_read
#print axioms Y_read
#print axioms functional_claim
#print axioms claimed_dot
end AspisRefine.HonestOpeningClaims

```

## AspisHonestOpeningConstruction

Source SHA256 `158de112b17f0ccb38d00dfa9c4736a140ba06663abab8494f36aea94c827c49`; clean attempt `P1-PARSE-r27-construction-4`.

`lean/refine/AspisHonestOpeningConstruction.lean:20`

Identifies the placed typed low coefficients with the embedded M31 coefficient tuple at rowEquiv. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem tuple_read (d : HonestSpend.Data) :
    tuple (coeffs d) = fun c i => ExactBaseProjection.embed (HonestCommittedWords.coeffs d rowEquiv c i)
```

`lean/refine/AspisHonestOpeningConstruction.lean:23`

Identifies their complete encoded word with the previously constructed literal C1/C2 word. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem word_read (d : HonestSpend.Data) :
    (fun c => exactInitialEncoder (tuple (coeffs d) c)) = HonestCommittedWords.word d rowEquiv
```

`lean/refine/AspisHonestOpeningConstruction.lean:34`

Identifies generic D18 point functional evaluations with honest row-space semantic claims. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem point_functional {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod AspisCircleGroupOrder.P) K]
    (m : Fin 29 → Fin 1024 → K) (a : Fin 10 → K)
    (extra : Fin 1024 → K) (circle : Fin 2 → Fin 1024 → K) (j : Fin 3) (l : Fin 29) :
    RawFunctionalWeights.rawFunctionals (RingHom.id K)
      (SemanticOpening.rows R0P.copyInactiveRows (SemanticTransport.points a) extra circle)
      ⟨j.val, by omega⟩ (m l) =
      R0P.SemSource.honestClaims (R0P.SemSource.rowsOf rowEquiv m) a j l
```

`lean/refine/AspisHonestOpeningConstruction.lean:49`

Identifies the generic extra functional with the existing honest Libra claim. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem extra_functional {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod AspisCircleGroupOrder.P) K]
    (m : Fin 29 → Fin 1024 → K) (a : Fin 10 → K)
    (circle : Fin 2 → Fin 1024 → K) (l : Fin 29) :
    RawFunctionalWeights.rawFunctionals (RingHom.id K)
      (SemanticOpening.rows R0P.copyInactiveRows (SemanticTransport.points a)
        (R0P.SemSource.libraWeight a) circle) 3 (m l) =
      R0P.Mask.honestExtra rowEquiv (R0P.SemSource.rowsOf rowEquiv m) a l
```

`lean/refine/AspisHonestOpeningConstruction.lean:62`

Instantiates all six selected functional values on the placed trace coefficients. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem honest_claims (d : HonestSpend.Data) (cs : List SemanticCoefficientCodec.LowWide)
    (z0 z1 gamma kappa alpha0 alpha1 : WideExact) (root : State) (j : Fin 6) (l : Fin 29) :
    SelectedOpeningClaims.Y (data d cs z0 z1 gamma kappa alpha0 alpha1 root).row25
      (data d cs z0 z1 gamma kappa alpha0 alpha1 root).row26
      (data d cs z0 z1 gamma kappa alpha0 alpha1 root).row27 j l =
      SelectedOpeningFunctionals.functionals (cs.map Subtype.val) (HonestOpeningRows.circles z0 z1)
        j (tuple (coeffs d) l)
```

`lean/refine/AspisHonestOpeningConstruction.lean:73`

Identifies its three constructed point vectors with honest semantic point claims. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem honest_point_claims (d : HonestSpend.Data) (cs : List SemanticCoefficientCodec.LowWide)
    (z0 z1 gamma kappa alpha0 alpha1 : WideExact) (root : State) (j : Fin 3) (l : Fin 29) :
    SelectedOpeningClaims.Y (data d cs z0 z1 gamma kappa alpha0 alpha1 root).row25
      (data d cs z0 z1 gamma kappa alpha0 alpha1 root).row26
      (data d cs z0 z1 gamma kappa alpha0 alpha1 root).row27 ⟨j.val, by omega⟩ l =
      R0P.SemSource.honestClaims (R0P.SemSource.rowsOf rowEquiv (tuple (coeffs d)))
        (SelectedOpeningFunctionals.alpha (cs.map Subtype.val)) j l
```

`lean/refine/AspisHonestOpeningConstruction.lean:83`

Identifies its constructed extra vector with the honest row-space extra claim. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem honest_extra_claims (d : HonestSpend.Data) (cs : List SemanticCoefficientCodec.LowWide)
    (z0 z1 gamma kappa alpha0 alpha1 : WideExact) (root : State) (l : Fin 29) :
    SelectedOpeningClaims.Y (data d cs z0 z1 gamma kappa alpha0 alpha1 root).row25
      (data d cs z0 z1 gamma kappa alpha0 alpha1 root).row26
      (data d cs z0 z1 gamma kappa alpha0 alpha1 root).row27 3 l =
      R0P.Mask.honestExtra rowEquiv (R0P.SemSource.rowsOf rowEquiv (tuple (coeffs d)))
        (SelectedOpeningFunctionals.alpha (cs.map Subtype.val)) l
```

`lean/refine/AspisHonestOpeningConstruction.lean:93`

Instantiates the proved local pairing equations on the placed trace coefficients. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem honest_pairing (d : HonestSpend.Data) (cs : List SemanticCoefficientCodec.LowWide)
    (z0 z1 gamma kappa alpha0 alpha1 : WideExact) (root : State) :
    MatchingSupport.AcceptedPairing (HonestOpeningMatches.matching (coeffs d)
      (HonestOpeningRows.rows cs z0 z1) gamma kappa alpha0 alpha1 root)
```

`lean/refine/AspisHonestOpeningConstruction.lean:99`

Binds all six placed claim vectors to the existing constructed semantic challenge slice. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem selected_claims (d : HonestSpend.Data) (lam chi : WideExact)
    (zc : Fin 10 → WideExact) (a : Fin 10 → SemanticCoefficientCodec.LowWide)
    (z0 z1 gamma kappa alpha0 alpha1 : WideExact) (root : State) (j : Fin 6) (l : Fin 29) :
    SelectedOpeningClaims.Y
      (data d (List.ofFn (HonestOpeningAlpha.lowPrefix a)) z0 z1 gamma kappa alpha0 alpha1 root).row25
      (data d (List.ofFn (HonestOpeningAlpha.lowPrefix a)) z0 z1 gamma kappa alpha0 alpha1 root).row26
      (data d (List.ofFn (HonestOpeningAlpha.lowPrefix a)) z0 z1 gamma kappa alpha0 alpha1 root).row27 j l =
      SelectedOpeningFunctionals.functionals
        (List.ofFn (HonestSelectedSerialized.challenges lam chi zc a))
        (HonestOpeningRows.circles z0 z1) j (tuple (coeffs d) l)
```

`lean/refine/AspisHonestOpeningConstruction.lean:113`

Instantiates both all-index ordered encoder-fold matching equations on the placed data. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem honest_fold_joins (d : HonestSpend.Data) (cs : List SemanticCoefficientCodec.LowWide)
    (z0 z1 gamma kappa alpha0 alpha1 : WideExact) (root : State) (i : Fin 262144) :
    MatchingSupport.match0 (HonestOpeningMatches.matching (coeffs d)
      (HonestOpeningRows.rows cs z0 z1) gamma kappa alpha0 alpha1 root) i ∧
    MatchingSupport.match1 (HonestOpeningMatches.matching (coeffs d)
      (HonestOpeningRows.rows cs z0 z1) gamma kappa alpha0 alpha1 root) i
```

`lean/refine/AspisHonestOpeningConstruction.lean:122`

Instantiates FirstBatch, exactly six rounds and the model FinalCheck on the placed data, with no check premise. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem honest_final_checks (d : HonestSpend.Data) (cs : List SemanticCoefficientCodec.LowWide)
    (z0 z1 gamma kappa alpha0 alpha1 : WideExact) (root : State)
    (q : Fin 22 → Fin 262144) (rho lam : QM31Exact) (ch : Fin 6 → QM31Exact) :
    let dd
```

`lean/refine/AspisHonestOpeningConstruction.lean:137`

Constructs literal rows 25--30 with the actual words/V and proves strict staged readback after a constructed 25-row prefix. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem honest_opening_rows_read (d : HonestSpend.Data)
    (cs : List SemanticCoefficientCodec.LowWide) (z0 z1 gamma kappa alpha0 alpha1 : WideExact)
    (root initialRoot : State) (p : SemanticPrefixCodec.Full)
    (semanticCh : Fin 25 → WideExact) (states : Fin 25 → State)
    (ch : Fin 6 → LiteralTranscript.Challenge) :
    let opening
```

Definitions and complete symbolic proof bodies (auditable statement context):

```lean
import AspisHonestOpeningAlpha
import AspisHonestOpeningFinalChecks
import AspisHonestOpeningReader
import AspisHonestCommittedWords

/-! Opening claims and staged readers on the placed trace's coefficients.
This constructs values and words, not a stored input or an oracle transcript. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestOpeningConstruction
open AspisR1 AspisWideTower AspisWide.InitialEncoder AspisV8R19.SourceDuplexStep
open AspisV8R15.ExactTowerBase
open HonestOpeningClaims HonestOpeningFolds
attribute [local instance] Classical.propDecidable
attribute [local irreducible] MatchingSupport.AcceptedPairing

def coeffs (d : HonestSpend.Data) : Coeffs := fun c i =>
  HonestPlacedSerialization.cells d c (rowEquiv.symm i)

theorem tuple_read (d : HonestSpend.Data) :
    tuple (coeffs d) = fun c i => ExactBaseProjection.embed (HonestCommittedWords.coeffs d rowEquiv c i) := rfl

theorem word_read (d : HonestSpend.Data) :
    (fun c => exactInitialEncoder (tuple (coeffs d) c)) = HonestCommittedWords.word d rowEquiv := by
  rw [HonestCommittedWords.word_encoded, tuple_read]

def data (d : HonestSpend.Data) (cs : List SemanticCoefficientCodec.LowWide)
    (z0 z1 gamma kappa alpha0 alpha1 : WideExact) (root : State) : SelectedOpeningData.Payloads :=
  payloads (coeffs d) (HonestOpeningRows.rows cs z0 z1) gamma kappa alpha0 alpha1 root

def readerData (p : SelectedOpeningData.Payloads) : HonestOpeningReader.Data :=
  ⟨p.row25, p.row26, p.row27, p.row28, p.row29, p.row30⟩

theorem point_functional {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod AspisCircleGroupOrder.P) K]
    (m : Fin 29 → Fin 1024 → K) (a : Fin 10 → K)
    (extra : Fin 1024 → K) (circle : Fin 2 → Fin 1024 → K) (j : Fin 3) (l : Fin 29) :
    RawFunctionalWeights.rawFunctionals (RingHom.id K)
      (SemanticOpening.rows R0P.copyInactiveRows (SemanticTransport.points a) extra circle)
      ⟨j.val, by omega⟩ (m l) =
      R0P.SemSource.honestClaims (R0P.SemSource.rowsOf rowEquiv m) a j l := by
  change RawFunctionalWeights.rowMap (RingHom.id K)
    (SemanticOpening.rows R0P.copyInactiveRows (SemanticTransport.points a) extra circle
      ⟨j.val+1, by omega⟩) (m l) = _
  rw [SemanticOpening.rows_point, SemanticOpening.rowMap_id_eq_dot,
    dot_tensorPoint_eq_openingWeight, SemanticTransport.reversePoint_points]
  rfl

theorem extra_functional {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod AspisCircleGroupOrder.P) K]
    (m : Fin 29 → Fin 1024 → K) (a : Fin 10 → K)
    (circle : Fin 2 → Fin 1024 → K) (l : Fin 29) :
    RawFunctionalWeights.rawFunctionals (RingHom.id K)
      (SemanticOpening.rows R0P.copyInactiveRows (SemanticTransport.points a)
        (R0P.SemSource.libraWeight a) circle) 3 (m l) =
      R0P.Mask.honestExtra rowEquiv (R0P.SemSource.rowsOf rowEquiv m) a l := by
  change RawFunctionalWeights.rowMap (RingHom.id K) (R0P.SemSource.libraWeight a) (m l) = _
  rw [SemanticOpening.rowMap_id_eq_dot]
  unfold R0P.Mask.honestExtra
  rw [R0P.SemSource.coeffsOf_rowsOf]

theorem honest_claims (d : HonestSpend.Data) (cs : List SemanticCoefficientCodec.LowWide)
    (z0 z1 gamma kappa alpha0 alpha1 : WideExact) (root : State) (j : Fin 6) (l : Fin 29) :
    SelectedOpeningClaims.Y (data d cs z0 z1 gamma kappa alpha0 alpha1 root).row25
      (data d cs z0 z1 gamma kappa alpha0 alpha1 root).row26
      (data d cs z0 z1 gamma kappa alpha0 alpha1 root).row27 j l =
      SelectedOpeningFunctionals.functionals (cs.map Subtype.val) (HonestOpeningRows.circles z0 z1)
        j (tuple (coeffs d) l) := by
  exact (Y_read (coeffs d) (HonestOpeningRows.rows cs z0 z1) j l).trans
    (congrArg (fun f => f j (tuple (coeffs d) l))
      (HonestOpeningRows.functionals_read cs z0 z1).1)

theorem honest_point_claims (d : HonestSpend.Data) (cs : List SemanticCoefficientCodec.LowWide)
    (z0 z1 gamma kappa alpha0 alpha1 : WideExact) (root : State) (j : Fin 3) (l : Fin 29) :
    SelectedOpeningClaims.Y (data d cs z0 z1 gamma kappa alpha0 alpha1 root).row25
      (data d cs z0 z1 gamma kappa alpha0 alpha1 root).row26
      (data d cs z0 z1 gamma kappa alpha0 alpha1 root).row27 ⟨j.val, by omega⟩ l =
      R0P.SemSource.honestClaims (R0P.SemSource.rowsOf rowEquiv (tuple (coeffs d)))
        (SelectedOpeningFunctionals.alpha (cs.map Subtype.val)) j l :=
  (honest_claims d cs z0 z1 gamma kappa alpha0 alpha1 root ⟨j.val, by omega⟩ l).trans
    (point_functional (tuple (coeffs d)) _ _ _ j l)

theorem honest_extra_claims (d : HonestSpend.Data) (cs : List SemanticCoefficientCodec.LowWide)
    (z0 z1 gamma kappa alpha0 alpha1 : WideExact) (root : State) (l : Fin 29) :
    SelectedOpeningClaims.Y (data d cs z0 z1 gamma kappa alpha0 alpha1 root).row25
      (data d cs z0 z1 gamma kappa alpha0 alpha1 root).row26
      (data d cs z0 z1 gamma kappa alpha0 alpha1 root).row27 3 l =
      R0P.Mask.honestExtra rowEquiv (R0P.SemSource.rowsOf rowEquiv (tuple (coeffs d)))
        (SelectedOpeningFunctionals.alpha (cs.map Subtype.val)) l :=
  (honest_claims d cs z0 z1 gamma kappa alpha0 alpha1 root 3 l).trans
    (extra_functional (tuple (coeffs d)) _ _ l)

theorem honest_pairing (d : HonestSpend.Data) (cs : List SemanticCoefficientCodec.LowWide)
    (z0 z1 gamma kappa alpha0 alpha1 : WideExact) (root : State) :
    MatchingSupport.AcceptedPairing (HonestOpeningMatches.matching (coeffs d)
      (HonestOpeningRows.rows cs z0 z1) gamma kappa alpha0 alpha1 root) :=
  HonestOpeningMatches.pairing _ _ _ _ _ _ _

theorem selected_claims (d : HonestSpend.Data) (lam chi : WideExact)
    (zc : Fin 10 → WideExact) (a : Fin 10 → SemanticCoefficientCodec.LowWide)
    (z0 z1 gamma kappa alpha0 alpha1 : WideExact) (root : State) (j : Fin 6) (l : Fin 29) :
    SelectedOpeningClaims.Y
      (data d (List.ofFn (HonestOpeningAlpha.lowPrefix a)) z0 z1 gamma kappa alpha0 alpha1 root).row25
      (data d (List.ofFn (HonestOpeningAlpha.lowPrefix a)) z0 z1 gamma kappa alpha0 alpha1 root).row26
      (data d (List.ofFn (HonestOpeningAlpha.lowPrefix a)) z0 z1 gamma kappa alpha0 alpha1 root).row27 j l =
      SelectedOpeningFunctionals.functionals
        (List.ofFn (HonestSelectedSerialized.challenges lam chi zc a))
        (HonestOpeningRows.circles z0 z1) j (tuple (coeffs d) l) :=
  (Y_read (coeffs d) (HonestOpeningRows.rows (List.ofFn (HonestOpeningAlpha.lowPrefix a)) z0 z1)
    j l).trans (congrArg (fun f => f j (tuple (coeffs d) l))
      (HonestOpeningAlpha.functionals_actual lam chi zc a z0 z1).1)

theorem honest_fold_joins (d : HonestSpend.Data) (cs : List SemanticCoefficientCodec.LowWide)
    (z0 z1 gamma kappa alpha0 alpha1 : WideExact) (root : State) (i : Fin 262144) :
    MatchingSupport.match0 (HonestOpeningMatches.matching (coeffs d)
      (HonestOpeningRows.rows cs z0 z1) gamma kappa alpha0 alpha1 root) i ∧
    MatchingSupport.match1 (HonestOpeningMatches.matching (coeffs d)
      (HonestOpeningRows.rows cs z0 z1) gamma kappa alpha0 alpha1 root) i :=
  ⟨HonestOpeningMatches.match_first _ _ _ _ _ _ _ i,
    HonestOpeningMatches.match_second _ _ _ _ _ _ _ i⟩

theorem honest_final_checks (d : HonestSpend.Data) (cs : List SemanticCoefficientCodec.LowWide)
    (z0 z1 gamma kappa alpha0 alpha1 : WideExact) (root : State)
    (q : Fin 22 → Fin 262144) (rho lam : QM31Exact) (ch : Fin 6 → QM31Exact) :
    let dd := HonestOpeningMatches.matching (coeffs d) (HonestOpeningRows.rows cs z0 z1)
      gamma kappa alpha0 alpha1 root
    AspisAcceptance.FirstBatch (algebraMap QM31Exact WideExact) rho dd q ∧
    (HonestOpeningFinalChecks.rounds6 (algebraMap QM31Exact WideExact) ch dd q rho lam).length = 6 ∧
    AspisAcceptance.FinalCheck (algebraMap QM31Exact WideExact)
      (HonestOpeningFinalChecks.rounds6 (algebraMap QM31Exact WideExact) ch dd q rho lam)
      (dd.p1.eval dd.alpha1)
      (AspisFuture.StageD.rhs2Of (algebraMap QM31Exact WideExact) rho
        (QueryResidualBridge.values dd q)) lam rho dd q :=
  HonestOpeningFinalChecks.constructed_checks (coeffs d) (HonestOpeningRows.rows cs z0 z1)
    gamma kappa alpha0 alpha1 root q rho lam ch

theorem honest_opening_rows_read (d : HonestSpend.Data)
    (cs : List SemanticCoefficientCodec.LowWide) (z0 z1 gamma kappa alpha0 alpha1 : WideExact)
    (root initialRoot : State) (p : SemanticPrefixCodec.Full)
    (semanticCh : Fin 25 → WideExact) (states : Fin 25 → State)
    (ch : Fin 6 → LiteralTranscript.Challenge) :
    let opening := readerData (data d cs z0 z1 gamma kappa alpha0 alpha1 root)
    LiteralOpeningStages.readSecond
      (HonestOpeningReader.rows
        (HonestSemanticReader.messages p initialRoot
          (HonestCommittedWords.c1 d rowEquiv) (HonestCommittedWords.c2 d rowEquiv) semanticCh states)
        opening (V (coeffs d) gamma alpha0) ch) =
      some ⟨⟨⟨⟨opening.row25, opening.row26, opening.row27⟩, opening.row28⟩, opening.row29⟩,
        opening.row30⟩ := by
  apply HonestOpeningReader.readSecond
  exact List.length_ofFn

#print axioms tuple_read
#print axioms word_read
#print axioms point_functional
#print axioms extra_functional
#print axioms honest_claims
#print axioms honest_point_claims
#print axioms honest_extra_claims
#print axioms honest_pairing
#print axioms selected_claims
#print axioms honest_fold_joins
#print axioms honest_final_checks
#print axioms honest_opening_rows_read
end AspisRefine.HonestOpeningConstruction

```

## AspisHonestOpeningFinalChecks

Source SHA256 `0959167e5c9ffefc6f9c33362e3c86aaabdb26286aca324aaa78ace940e284d2`; clean attempt `P1-PARSE-r27-checks-2`.

`lean/refine/AspisHonestOpeningFinalChecks.lean:20`

Derives FirstBatch from explicit per-query first-fold matching; the concrete constructor supplies those matches. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem first_batch_of_matching (iota : K →+* E) (rho : K)
    (d : MatchingSupport.Data E) (q : Fin 22 → Fin 262144)
    (hm : ∀ i, MatchingSupport.match0 d (q i)) : FirstBatch iota rho d q
```

`lean/refine/AspisHonestOpeningFinalChecks.lean:30`

Derives equality of the true query-weight sum and actual rhs2 from explicit second-fold matches. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem query_claim_of_matching (iota : K →+* E) (rho : K)
    (d : MatchingSupport.Data E) (q : Fin 22 → Fin 262144)
    (hm : ∀ i, MatchingSupport.match1 d (q i)) :
    Swg iota d q rho = rhs2Of iota rho (QueryResidualBridge.values d q)
```

`lean/refine/AspisHonestOpeningFinalChecks.lean:41`

Identifies the independent combined-vector sum with the existing claim0 of the two true sums. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem initial_sum (iota : K →+* E) (d : MatchingSupport.Data E)
    (q : Fin 22 → Fin 262144) (rho lam : K) :
    (∑ j ∈ Finset.range 64, natVec d.f j * uvecg iota d q rho lam j) =
      claim0 iota (SWg d) (Swg iota d q rho) lam
```

`lean/refine/AspisHonestOpeningFinalChecks.lean:58`

Specializes the honest round constructor to exactly six rounds. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem rounds6_length (iota : K →+* E) (ch : Fin 6 → K) (d : MatchingSupport.Data E)
    (q : Fin 22 → Fin 262144) (rho lam : K) :
    (rounds6 iota ch d q rho lam).length = 6
```

`lean/refine/AspisHonestOpeningFinalChecks.lean:63`

Proves the unchanged model FinalCheck for the independently computed true relation/query sums. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem true_sums_final (iota : K →+* E) (ch : Fin 6 → K) (d : MatchingSupport.Data E)
    (q : Fin 22 → Fin 262144) (rho lam : K) :
    FinalCheck iota (rounds6 iota ch d q rho lam) (SWg d) (Swg iota d q rho) lam rho d q
```

`lean/refine/AspisHonestOpeningFinalChecks.lean:74`

Transports true sums to the actual claim fields from the explicitly exposed local pairing and matching equations. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem actual_claims_final (iota : K →+* E) (ch : Fin 6 → K) (d : MatchingSupport.Data E)
    (q : Fin 22 → Fin 262144) (rho lam : K)
    (hp : MatchingSupport.AcceptedPairing d) (hm : ∀ i, MatchingSupport.match1 d (q i)) :
    FinalCheck iota (rounds6 iota ch d q rho lam) (d.p1.eval d.alpha1)
      (rhs2Of iota rho (QueryResidualBridge.values d q)) lam rho d q
```

`lean/refine/AspisHonestOpeningFinalChecks.lean:86`

Discharges the local helper equations and constructs FirstBatch, six rounds and FinalCheck with data parameters only. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem constructed_checks (m : Coeffs) (r : Rows) (gamma kappa alpha0 alpha1 : WideExact)
    (root : AspisV8R19.SourceDuplexStep.State) (q : Fin 22 → Fin 262144)
    (rho lam : QM31Exact) (ch : Fin 6 → QM31Exact) :
    let d
```

Definitions and complete symbolic proof bodies (auditable statement context):

```lean
import AspisHonestOpeningMatches
import AspisHonestFinalSumcheck
import AspisAcceptanceAlgebra

/-! Forward first-batch and six-round final equations for the constructed
opening values. Generic transport helpers expose their algebraic premises;
the final constructor discharges them using the honest folds and pairing.
No check, acceptance, noncollision, runtime or sampling premise is supplied. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestOpeningFinalChecks
open AspisR1 AspisAcceptance AspisFuture.StageD
open AspisCircleGroupOrder
open scoped BigOperators
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E]
  [DecidableEq E] [Algebra (ZMod P) E]
attribute [local instance] Classical.propDecidable

omit [Fintype K] in
theorem first_batch_of_matching (iota : K →+* E) (rho : K)
    (d : MatchingSupport.Data E) (q : Fin 22 → Fin 262144)
    (hm : ∀ i, MatchingSupport.match0 d (q i)) : FirstBatch iota rho d q := by
  unfold FirstBatch
  apply Finset.sum_eq_zero
  intro i _
  rw [(AspisPairResidual.firstResidual_eq_zero_iff d q i).mpr (hm i), mul_zero]

variable [Algebra (ZMod P) K]

theorem query_claim_of_matching (iota : K →+* E) (rho : K)
    (d : MatchingSupport.Data E) (q : Fin 22 → Fin 262144)
    (hm : ∀ i, MatchingSupport.match1 d (q i)) :
    Swg iota d q rho = rhs2Of iota rho (QueryResidualBridge.values d q) := by
  have hr (i : Fin 22) : QueryResidualBridge.residuals d q i = 0 := sub_eq_zero.mpr (hm i)
  have h := query_identity iota rho 64 (natVec d.f) (basisE iota q) (QueryResidualBridge.values d q)
  rw [secondResidual_eq_neg iota d q 64 rfl] at h
  simp only [hr, neg_zero, mul_zero, Finset.sum_const_zero] at h
  exact sub_eq_zero.mp h

omit [Fintype K] in
theorem initial_sum (iota : K →+* E) (d : MatchingSupport.Data E)
    (q : Fin 22 → Fin 262144) (rho lam : K) :
    (∑ j ∈ Finset.range 64, natVec d.f j * uvecg iota d q rho lam j) =
      claim0 iota (SWg d) (Swg iota d q rho) lam := by
  unfold uvecg SWg Swg claim0
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

def rounds6 (iota : K →+* E) (ch : Fin 6 → K) (d : MatchingSupport.Data E)
    (q : Fin 22 → Fin 262144) (rho lam : K) : List (K × E × E) :=
  HonestFinalSumcheck.rounds iota (List.ofFn ch) (natVec d.f) (uvecg iota d q rho lam)

omit [Fintype K] in
theorem rounds6_length (iota : K →+* E) (ch : Fin 6 → K) (d : MatchingSupport.Data E)
    (q : Fin 22 → Fin 262144) (rho lam : K) :
    (rounds6 iota ch d q rho lam).length = 6 := by
  rw [rounds6, HonestFinalSumcheck.rounds_length, List.length_ofFn]

theorem true_sums_final (iota : K →+* E) (ch : Fin 6 → K) (d : MatchingSupport.Data E)
    (q : Fin 22 → Fin 262144) (rho lam : K) :
    FinalCheck iota (rounds6 iota ch d q rho lam) (SWg d) (Swg iota d q rho) lam rho d q := by
  have h := HonestFinalSumcheck.honest_final iota (List.ofFn ch) (natVec d.f) (uvecg iota d q rho lam)
  rw [List.length_ofFn, show 2^6 = 64 from rfl, initial_sum] at h
  unfold FinalCheck rounds6
  rw [HonestFinalSumcheck.challenges_read]
  exact h.trans (congrArg (fun x => foldAll iota (List.ofFn ch) (natVec d.f) 0 * x)
    (foldAll_add_mul iota (List.ofFn ch) (natVec (relW d))
      (qweight iota rho (basisE iota q)) (iota lam) 0))

theorem actual_claims_final (iota : K →+* E) (ch : Fin 6 → K) (d : MatchingSupport.Data E)
    (q : Fin 22 → Fin 262144) (rho lam : K)
    (hp : MatchingSupport.AcceptedPairing d) (hm : ∀ i, MatchingSupport.match1 d (q i)) :
    FinalCheck iota (rounds6 iota ch d q rho lam) (d.p1.eval d.alpha1)
      (rhs2Of iota rho (QueryResidualBridge.values d q)) lam rho d q := by
  have hrel : SWg d = d.p1.eval d.alpha1 := (relation_sum 64 rfl d).trans hp.1.symm
  have h := true_sums_final iota ch d q rho lam
  rw [hrel, query_claim_of_matching iota rho d q hm] at h
  exact h

open AspisWideTower AspisV8R15.ExactTowerBase HonestOpeningClaims HonestOpeningFolds

theorem constructed_checks (m : Coeffs) (r : Rows) (gamma kappa alpha0 alpha1 : WideExact)
    (root : AspisV8R19.SourceDuplexStep.State) (q : Fin 22 → Fin 262144)
    (rho lam : QM31Exact) (ch : Fin 6 → QM31Exact) :
    let d := HonestOpeningMatches.matching m r gamma kappa alpha0 alpha1 root
    FirstBatch (algebraMap QM31Exact WideExact) rho d q ∧
    (rounds6 (algebraMap QM31Exact WideExact) ch d q rho lam).length = 6 ∧
    FinalCheck (algebraMap QM31Exact WideExact)
      (rounds6 (algebraMap QM31Exact WideExact) ch d q rho lam)
      (d.p1.eval d.alpha1)
      (rhs2Of (algebraMap QM31Exact WideExact) rho (QueryResidualBridge.values d q)) lam rho d q :=
  ⟨first_batch_of_matching _ _ _ _ (fun i => HonestOpeningMatches.match_first m r gamma kappa alpha0 alpha1 root (q i)),
    rounds6_length _ _ _ _ _ _,
    actual_claims_final _ _ _ _ _ _ (HonestOpeningMatches.pairing m r gamma kappa alpha0 alpha1 root)
      (fun i => HonestOpeningMatches.match_second m r gamma kappa alpha0 alpha1 root (q i))⟩

#print axioms first_batch_of_matching
#print axioms query_claim_of_matching
#print axioms initial_sum
#print axioms rounds6_length
#print axioms true_sums_final
#print axioms actual_claims_final
#print axioms constructed_checks
end AspisRefine.HonestOpeningFinalChecks

```

## AspisHonestOpeningFolds

Source SHA256 `27ab37204273879acad93774afbecf581713ff5d7ac30858fc4991f9d8305d99`; clean attempt `P1-PARSE-r27-folds-7`.

`lean/refine/AspisHonestOpeningFolds.lean:23`

Reads coefficient indices zero and four symbolically from an abstract seven-entry payload. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem coefficients_boundary (p : WideExact[X]) :
    coefficients p 0 + coefficients p 4 = p.coeff 0 + p.coeff 4
```

`lean/refine/AspisHonestOpeningFolds.lean:26`

Reconstructs a degree-at-most-six polynomial from its seven coefficients. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem polynomial_read (p : WideExact[X]) (hp : p.natDegree ≤ 6) :
    OpeningPolynomialView.polynomial (coefficients p) = p
```

`lean/refine/AspisHonestOpeningFolds.lean:58`

Identifies the first serialized opening polynomial with the true first round polynomial. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem first_read (m : Coeffs) (r : Rows) (gamma kappa : WideExact) :
    OpeningPolynomialView.firstPolynomial (first m r gamma kappa) =
      RoundPairing.roundPolynomial (n
```

`lean/refine/AspisHonestOpeningFolds.lean:63`

Identifies the second serialized opening polynomial with the true polynomial after the first ordered primal/dual fold. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem second_read (m : Coeffs) (r : Rows) (gamma kappa alpha0 : WideExact)
    (root : AspisV8R19.SourceDuplexStep.State) :
    OpeningPolynomialView.secondPolynomial (second m r gamma kappa alpha0 root) =
      RoundPairing.roundPolynomial (n
```

`lean/refine/AspisHonestOpeningFolds.lean:69`

Derives the two-round evaluation and both boundary identities generically over a field. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem two_round_identities {K : Type} [Field K]
    (q w : Fin 1024 → K) (alpha0 alpha1 : K) :
    (RoundPairing.roundPolynomial (n
```

`lean/refine/AspisHonestOpeningFolds.lean:87`

Proves all three existing coefficient checks for the constructed first/second/final payloads. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem coefficient_checks (m : Coeffs) (r : Rows) (gamma kappa alpha0 alpha1 : WideExact)
    (root : AspisV8R19.SourceDuplexStep.State) :
    SelectedOpeningPairing.coefficientChecks (payloads m r gamma kappa alpha0 alpha1 root)
      (F r) (F0 r) gamma kappa alpha0 alpha1
```

`lean/refine/AspisHonestOpeningFolds.lean:113`

Proves the first honest encoded word folds to the constructed V word. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem first_fold (m : Coeffs) (gamma alpha0 : WideExact) :
    FirstFold.foldWord alpha0 (exactInitialEncoder (batch m gamma)) = V m gamma alpha0
```

Definitions and complete symbolic proof bodies (auditable statement context):

```lean
import AspisHonestOpeningClaims
import R1SelectedOpeningPairing
import Wide.EncoderLinearity
import R1LiteralTranscript
import R1FirstFold
import R1FoldCoefficientBridge

/-! Honest ordered OCA coefficient folds and opening polynomial payloads.
All equations follow from symbolic round algebra; no check is an input. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestOpeningFolds
open AspisR1 AspisWideTower Polynomial
open AspisPool.AlgorithmicCircleDecoderV7 AspisWide.InitialEncoder AspisWide.FinalEncoder
open HonestOpeningClaims
open scoped BigOperators
attribute [local instance] Classical.propDecidable
attribute [local irreducible] RoundPairing.roundPolynomial RoundPairing.quarter
  RoundPairing.dot RoundPairing.primalFold RoundPairing.dualFold

def coefficients (p : WideExact[X]) : Fin 7 → WideExact := fun i => p.coeff i.val

theorem coefficients_boundary (p : WideExact[X]) :
    coefficients p 0 + coefficients p 4 = p.coeff 0 + p.coeff 4 := rfl

theorem polynomial_read (p : WideExact[X]) (hp : p.natDegree ≤ 6) :
    OpeningPolynomialView.polynomial (coefficients p) = p := by
  unfold OpeningPolynomialView.polynomial coefficients
  rw [Fin.sum_univ_eq_sum_range (fun j : Nat => C (p.coeff j) * X ^ j)]
  exact (p.as_sum_range_C_mul_X_pow' (by omega : p.natDegree < 7)).symm

def weights (r : Rows) (kappa : WideExact) : Fin 1024 → WideExact := FunctionalWeights.weights (F r) (F0 r) kappa

def first (m : Coeffs) (r : Rows) (gamma kappa : WideExact) : OpeningRecordCodec.Payload .first :=
  coefficients (RoundPairing.roundPolynomial (n := 256) (batch m gamma) (weights r kappa))

def q1 (m : Coeffs) (gamma alpha0 : WideExact) : Fin 256 → WideExact :=
  RoundPairing.primalFold (n := 256) alpha0 (batch m gamma)

def w1 (r : Rows) (kappa alpha0 : WideExact) : Fin 256 → WideExact :=
  RoundPairing.dualFold (n := 256) alpha0 (weights r kappa)

def second (m : Coeffs) (r : Rows) (gamma kappa alpha0 : WideExact)
    (root : AspisV8R19.SourceDuplexStep.State) : OpeningRecordCodec.Payload .second :=
  (root, coefficients (RoundPairing.roundPolynomial (n := 64) (q1 m gamma alpha0) (w1 r kappa alpha0)))

def final (m : Coeffs) (gamma alpha0 alpha1 : WideExact) : OpeningRecordCodec.Payload .final :=
  RoundPairing.primalFold (n := 64) alpha1 (q1 m gamma alpha0)

def V (m : Coeffs) (gamma alpha0 : WideExact) : LiteralTranscript.VWord :=
  exactFinalEncoder (q1 m gamma alpha0)

def payloads (m : Coeffs) (r : Rows) (gamma kappa alpha0 alpha1 : WideExact)
    (root : AspisV8R19.SourceDuplexStep.State) : SelectedOpeningData.Payloads :=
  ⟨row25 m r, row26 m r, row27 m r, row28 m r gamma,
    first m r gamma kappa, second m r gamma kappa alpha0 root, final m gamma alpha0 alpha1⟩

theorem first_read (m : Coeffs) (r : Rows) (gamma kappa : WideExact) :
    OpeningPolynomialView.firstPolynomial (first m r gamma kappa) =
      RoundPairing.roundPolynomial (n := 256) (batch m gamma) (weights r kappa) :=
  polynomial_read _ (RoundPairing.round_degree (n := 256) _ _)

theorem second_read (m : Coeffs) (r : Rows) (gamma kappa alpha0 : WideExact)
    (root : AspisV8R19.SourceDuplexStep.State) :
    OpeningPolynomialView.secondPolynomial (second m r gamma kappa alpha0 root) =
      RoundPairing.roundPolynomial (n := 64) (q1 m gamma alpha0) (w1 r kappa alpha0) :=
  polynomial_read _ (RoundPairing.round_degree (n := 64) _ _)

theorem two_round_identities {K : Type} [Field K]
    (q w : Fin 1024 → K) (alpha0 alpha1 : K) :
    (RoundPairing.roundPolynomial (n := 64) (RoundPairing.primalFold (n := 256) alpha0 q)
      (RoundPairing.dualFold (n := 256) alpha0 w)).eval alpha1 =
      RoundPairing.dot (RoundPairing.primalFold (n := 64) alpha1 (RoundPairing.primalFold (n := 256) alpha0 q))
        (RoundPairing.dualFold (n := 64) alpha1 (RoundPairing.dualFold (n := 256) alpha0 w)) ∧
    ((RoundPairing.roundPolynomial (n := 64) (RoundPairing.primalFold (n := 256) alpha0 q)
      (RoundPairing.dualFold (n := 256) alpha0 w)).coeff 0 +
      (RoundPairing.roundPolynomial (n := 64) (RoundPairing.primalFold (n := 256) alpha0 q)
      (RoundPairing.dualFold (n := 256) alpha0 w)).coeff 4 =
      RoundPairing.quarter * (RoundPairing.roundPolynomial (n := 256) q w).eval alpha0) ∧
    ((RoundPairing.roundPolynomial (n := 256) q w).coeff 0 + (RoundPairing.roundPolynomial (n := 256) q w).coeff 4 =
      RoundPairing.quarter * RoundPairing.dot q w) :=
  ⟨RoundPairing.round_eval (n := 64) _ _ _,
    (RoundPairing.round_boundary (n := 64) _ _).trans
      (congrArg (fun x : K => RoundPairing.quarter * x) (RoundPairing.round_eval (n := 256) alpha0 q w).symm),
    RoundPairing.round_boundary (n := 256) q w⟩

theorem coefficient_checks (m : Coeffs) (r : Rows) (gamma kappa alpha0 alpha1 : WideExact)
    (root : AspisV8R19.SourceDuplexStep.State) :
    SelectedOpeningPairing.coefficientChecks (payloads m r gamma kappa alpha0 alpha1 root)
      (F r) (F0 r) gamma kappa alpha0 alpha1 := by
  have h0 := first_read m r gamma kappa
  have h1 := second_read m r gamma kappa alpha0 root
  have he0 := (OpeningPolynomialView.polynomial_eval (n := 7)
    (first m r gamma kappa) alpha0).symm.trans
    (congrArg (fun p : WideExact[X] => p.eval alpha0) h0)
  have he1 := (OpeningPolynomialView.polynomial_eval (n := 7)
    (second m r gamma kappa alpha0 root).2 alpha1).symm.trans
    (congrArg (fun p : WideExact[X] => p.eval alpha1) h1)
  have ht := two_round_identities (batch m gamma) (weights r kappa) alpha0 alpha1
  unfold SelectedOpeningPairing.coefficientChecks
  dsimp only [payloads] at *
  dsimp only [q1, w1, weights] at he0 he1 ht
  refine ⟨he1.trans ht.1, ?_, ?_⟩
  · exact (coefficients_boundary
      (RoundPairing.roundPolynomial (n := 64) (q1 m gamma alpha0) (w1 r kappa alpha0))).trans
      (ht.2.1.trans (congrArg (fun x : WideExact => RoundPairing.quarter * x) he0.symm))
  · have hc := (SelectedOpeningClaims.parts_weighted_sum (row25 m r) (row26 m r)
      (row27 m r) (row28 m r gamma) gamma kappa).trans (claimed_dot m r gamma kappa)
    exact (coefficients_boundary
      (RoundPairing.roundPolynomial (n := 256) (batch m gamma) (weights r kappa))).trans
      (ht.2.2.trans (congrArg (fun x : WideExact => RoundPairing.quarter * x) hc.symm))

theorem first_fold (m : Coeffs) (gamma alpha0 : WideExact) :
    FirstFold.foldWord alpha0 (exactInitialEncoder (batch m gamma)) = V m gamma alpha0 := by
  exact (FirstFold.fold_encoded alpha0 (batch m gamma)).trans
    (congrArg exactFinalEncoder
      (FoldCoefficientBridge.coefficientFoldLayer_eq_primalFold (n := 256) alpha0 (batch m gamma)))

#print axioms coefficients_boundary
#print axioms polynomial_read
#print axioms first_read
#print axioms second_read
#print axioms two_round_identities
#print axioms coefficient_checks
#print axioms first_fold
end AspisRefine.HonestOpeningFolds

```

## AspisHonestOpeningMatches

Source SHA256 `0fe0a122bb5fdb231d096a29aaf1e82f53caff1ae0410e0c87e3b2751aed77e1`; clean attempt `P1-PARSE-r27-matches-1`.

`lean/refine/AspisHonestOpeningMatches.lean:16`

Proves 29-lane batching commutes with the initial encoder. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem batched_encoded (q : Fin 29 → InitialMessage K) (gamma : K) :
    TwoFoldExtraction.batchedWord (fun c => exactInitialEncoder (q c)) gamma =
      exactInitialEncoder (JointFunctionalBinding.batch gamma q)
```

`lean/refine/AspisHonestOpeningMatches.lean:21`

Derives the second-fold matching equation at every parent index. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem second_matching (q : Fin 256 → K) (alpha : K) (i : Fin 65536) :
    AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
      (SecondFoldRestoration.channels (exactFinalEncoder q)) alpha i =
      ConcreteProjection.secondEncoder (RoundPairing.primalFold (n
```

`lean/refine/AspisHonestOpeningMatches.lean:36`

Proves the first matching predicate at every index for the constructed data. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem match_first (m : Coeffs) (r : Rows) (gamma kappa alpha0 alpha1 : WideExact)
    (root : AspisV8R19.SourceDuplexStep.State) (i : Fin 262144) :
    MatchingSupport.match0 (matching m r gamma kappa alpha0 alpha1 root) i
```

`lean/refine/AspisHonestOpeningMatches.lean:44`

Proves the second matching predicate at every index for the constructed data. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem match_second (m : Coeffs) (r : Rows) (gamma kappa alpha0 alpha1 : WideExact)
    (root : AspisV8R19.SourceDuplexStep.State) (i : Fin 262144) :
    MatchingSupport.match1 (matching m r gamma kappa alpha0 alpha1 root) i
```

`lean/refine/AspisHonestOpeningMatches.lean:49`

Derives the existing three local AcceptedPairing field equations for the constructed data. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem pairing (m : Coeffs) (r : Rows) (gamma kappa alpha0 alpha1 : WideExact)
    (root : AspisV8R19.SourceDuplexStep.State) :
    MatchingSupport.AcceptedPairing (matching m r gamma kappa alpha0 alpha1 root)
```

Definitions and complete symbolic proof bodies (auditable statement context):

```lean
import AspisHonestOpeningFolds
import AspisHonestSecondFold
import Wide.EncoderLinearity

/-! Both ordered encoder-fold joins for the constructed opening data, at every
index. No matching set, bad-set exclusion, check or acceptance is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestOpeningMatches
open AspisR1 AspisPool.AlgorithmicCircleDecoderV7 AspisWide.InitialEncoder
open AspisWide.FinalEncoder AspisWide.Agreement
open AspisWideTower HonestOpeningClaims HonestOpeningFolds
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  [Algebra (ZMod AspisCircleGroupOrder.P) K]

theorem batched_encoded (q : Fin 29 → InitialMessage K) (gamma : K) :
    TwoFoldExtraction.batchedWord (fun c => exactInitialEncoder (q c)) gamma =
      exactInitialEncoder (JointFunctionalBinding.batch gamma q) :=
  (exactInitialEncoder_messageCurve q gamma).symm

theorem second_matching (q : Fin 256 → K) (alpha : K) (i : Fin 65536) :
    AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
      (SecondFoldRestoration.channels (exactFinalEncoder q)) alpha i =
      ConcreteProjection.secondEncoder (RoundPairing.primalFold (n := 64) alpha q) i :=
  (FoldCoefficientBridge.curveValue_eq_coefficientFoldValue
    (SecondFoldRestoration.channels (exactFinalEncoder q)) alpha i).trans
    (congrFun (HonestSecondFold.fold_encoded q alpha) i)

def W (m : Coeffs) : Fin 29 → InitialWord WideExact := fun c => exactInitialEncoder (tuple m c)

def matching (m : Coeffs) (r : Rows) (gamma kappa alpha0 alpha1 : WideExact)
    (root : AspisV8R19.SourceDuplexStep.State) : MatchingSupport.Data WideExact :=
  SelectedOpeningData.data (payloads m r gamma kappa alpha0 alpha1 root)
    (W m) (V m gamma alpha0) (F r) (F0 r) gamma kappa alpha0 alpha1

theorem match_first (m : Coeffs) (r : Rows) (gamma kappa alpha0 alpha1 : WideExact)
    (root : AspisV8R19.SourceDuplexStep.State) (i : Fin 262144) :
    MatchingSupport.match0 (matching m r gamma kappa alpha0 alpha1 root) i := by
  change FirstFold.foldWord alpha0 (TwoFoldExtraction.batchedWord (W m) gamma) i = V m gamma alpha0 i
  rw [show TwoFoldExtraction.batchedWord (W m) gamma = exactInitialEncoder (batch m gamma) from
    batched_encoded (tuple m) gamma]
  exact congrFun (first_fold m gamma alpha0) i

theorem match_second (m : Coeffs) (r : Rows) (gamma kappa alpha0 alpha1 : WideExact)
    (root : AspisV8R19.SourceDuplexStep.State) (i : Fin 262144) :
    MatchingSupport.match1 (matching m r gamma kappa alpha0 alpha1 root) i :=
  second_matching (q1 m gamma alpha0) alpha1 (AspisR1.parentIndex i)

theorem pairing (m : Coeffs) (r : Rows) (gamma kappa alpha0 alpha1 : WideExact)
    (root : AspisV8R19.SourceDuplexStep.State) :
    MatchingSupport.AcceptedPairing (matching m r gamma kappa alpha0 alpha1 root) :=
  (SelectedOpeningPairing.acceptedPairing_iff_coefficientChecks
    (payloads m r gamma kappa alpha0 alpha1 root) (W m) (V m gamma alpha0)
    (F r) (F0 r) gamma kappa alpha0 alpha1).2
      (coefficient_checks m r gamma kappa alpha0 alpha1 root)

#print axioms batched_encoded
#print axioms second_matching
#print axioms match_first
#print axioms match_second
#print axioms pairing
end AspisRefine.HonestOpeningMatches

```

## AspisHonestOpeningRows

Source SHA256 `e62d54a75d8e2551bfbe805313911ea7f0d4c442fa93f0c2c14c30b361ae8fab`; clean attempt `P1-PARSE-r27-rows-4`.

`lean/refine/AspisHonestOpeningRows.lean:18`

Proves subfield closure of list lookup with zero fallback, given entry closure. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem getD_mem (S : Subfield K) (xs : List K) (hx : ∀ x ∈ xs, x ∈ S)
    (i : Nat) : xs.getD i 0 ∈ S
```

`lean/refine/AspisHonestOpeningRows.lean:27`

Proves subfield closure of the symbolic successor carry recurrence. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem carry_mem (S : Subfield K) (a : Fin 10 → K) (ha : ∀ i, a i ∈ S) (n : Nat) :
    succCarry a n ∈ S
```

`lean/refine/AspisHonestOpeningRows.lean:38`

Proves closure of all three actual semantic opening points. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem points_mem (S : Subfield K) (a : Fin 10 → K) (ha : ∀ i, a i ∈ S)
    (j : Fin 3) (i : Fin 10) : SemanticTransport.points a j i ∈ S
```

`lean/refine/AspisHonestOpeningRows.lean:53`

Proves closure of the D18 tensor weights from closed point coordinates. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem tensor_mem (S : Subfield K) (a : Fin 10 → K) (ha : ∀ i, a i ∈ S)
    (j : Fin 1024) : tensorPoint a j ∈ S
```

`lean/refine/AspisHonestOpeningRows.lean:65`

Proves closure of the seven-row selection from closed point/extra/circle data. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem rawRows_mem [Fintype K] [DecidableEq K]
    [Algebra (ZMod AspisCircleGroupOrder.P) K]
    (S : Subfield K) (inactive : Finset (Fin 1024))
    (p : Fin 3 → Fin 10 → K) (extra : Fin 1024 → K)
    (circle : Fin 2 → Fin 1024 → K)
    (hp : ∀ j i, p j i ∈ S) (he : ∀ i, extra i ∈ S) (hc : ∀ k i, circle k i ∈ S)
    (j : Fin 7) (i : Fin 1024) : SemanticOpening.rows inactive p extra circle j i ∈ S
```

`lean/refine/AspisHonestOpeningRows.lean:85`

Proves closure of the doubled-factor recurrence by index induction. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem doubled_mem (S : Subfield K) (x : K) (hx : x ∈ S) (n : Nat) :
    AspisCircleTensorBinding.doubledFactor x n ∈ S
```

`lean/refine/AspisHonestOpeningRows.lean:91`

Proves closure of the natural-line product weights without evaluating the factors. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem natural_mem (S : Subfield K) (x : K) (hx : x ∈ S) (n : Nat) :
    AspisCircleTensorBinding.naturalLineValue x n ∈ S
```

`lean/refine/AspisHonestOpeningRows.lean:98`

Proves low-subfield closure of the circle weights from closed coordinates. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem circle_mem (x y : WideExact) (hx : x ∈ lowField) (hy : y ∈ lowField) (n : Nat) :
    SelectedCircleWeightModel.circleWeight x y n ∈ lowField
```

`lean/refine/AspisHonestOpeningRows.lean:106`

Proves that the QM31 circle embedding has low-valued coordinates. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem embed_coords (p : AspisR0.ChordGeometry.Point QM31Exact) :
    (embedCirclePoint p).val.1 ∈ lowField ∧ (embedCirclePoint p).val.2 ∈ lowField
```

`lean/refine/AspisHonestOpeningRows.lean:110`

Proves low-valued coordinates for both actual total circle samplers, including fallback. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem sampler_coords (t : CircleParam) (k : Fin 2) :
    (if k.val = 0 then circleSampleParameter0 t else circleSampleParameter1 t).val.1 ∈ lowField ∧
    (if k.val = 0 then circleSampleParameter0 t else circleSampleParameter1 t).val.2 ∈ lowField
```

`lean/refine/AspisHonestOpeningRows.lean:127`

Applies the sampler coordinate result to the selected two ordinary challenge data. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem circles_coords (z0 z1 : WideExact) (k : Fin 2) :
    (circles z0 z1 k).val.1 ∈ lowField ∧ (circles z0 z1 k).val.2 ∈ lowField
```

`lean/refine/AspisHonestOpeningRows.lean:133`

Proves closure of every selected functional coefficient from low semantic-alpha data. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem selected_mem (cs : List LowWide) (z0 z1 : WideExact) (j : Fin 7) (i : Fin 1024) :
    SelectedOpeningFunctionals.rows (cs.map Subtype.val) (circles z0 z1) j i ∈ lowField
```

`lean/refine/AspisHonestOpeningRows.lean:156`

Identifies the typed low row constructor with the existing selected functionals and base functional. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem functionals_read (cs : List LowWide) (z0 z1 : WideExact) :
    HonestOpeningClaims.F (rows cs z0 z1) =
      SelectedOpeningFunctionals.functionals (cs.map Subtype.val) (circles z0 z1) ∧
    HonestOpeningClaims.F0 (rows cs z0 z1) =
      SelectedOpeningFunctionals.rawBase (cs.map Subtype.val) (circles z0 z1)
```

Definitions and complete symbolic proof bodies (auditable statement context):

```lean
import AspisHonestOpeningClaims
import R1SelectedOpeningFunctionals
import R0P.CircleSampler

/-! The selected seven functional rows are low-field valued for low semantic
challenges and the actual total circle samplers. No circle noncollision or
successful reader/check hypothesis is used. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestOpeningRows
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
open HonestPolynomialCodec SemanticCoefficientCodec R0P.SemSource
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {K : Type} [Field K]

theorem getD_mem (S : Subfield K) (xs : List K) (hx : ∀ x ∈ xs, x ∈ S)
    (i : Nat) : xs.getD i 0 ∈ S := by
  induction xs generalizing i with
  | nil => simp only [List.getD_nil]; exact S.zero_mem
  | cons x xs ih =>
    cases i with
    | zero => exact hx x (by simp)
    | succ i => exact ih (fun y hy => hx y (by simp [hy])) i

theorem carry_mem (S : Subfield K) (a : Fin 10 → K) (ha : ∀ i, a i ∈ S) (n : Nat) :
    succCarry a n ∈ S := by
  induction n with
  | zero => exact S.one_mem
  | succ n ih =>
    unfold succCarry
    apply S.mul_mem _ ih
    split
    · exact ha _
    · exact S.zero_mem

theorem points_mem (S : Subfield K) (a : Fin 10 → K) (ha : ∀ i, a i ∈ S)
    (j : Fin 3) (i : Fin 10) : SemanticTransport.points a j i ∈ S := by
  fin_cases j
  · exact ha i
  · change a i + succCarry a (9-i.val) -
      (a i * succCarry a (9-i.val) + a i * succCarry a (9-i.val)) ∈ S
    exact S.sub_mem (S.add_mem (ha i) (carry_mem S a ha _))
      (S.add_mem (S.mul_mem (ha i) (carry_mem S a ha _))
        (S.mul_mem (ha i) (carry_mem S a ha _)))
  · change xor12Point a i ∈ S
    unfold xor12Point
    split
    · exact S.sub_mem S.one_mem (ha i)
    · exact ha i

theorem tensor_mem (S : Subfield K) (a : Fin 10 → K) (ha : ∀ i, a i ∈ S)
    (j : Fin 1024) : tensorPoint a j ∈ S := by
  unfold tensorPoint
  apply S.prod_mem
  intro d _
  unfold pairFactor
  apply S.mul_mem
  all_goals
    split
    · exact S.sub_mem S.one_mem (ha _)
    · exact ha _

theorem rawRows_mem [Fintype K] [DecidableEq K]
    [Algebra (ZMod AspisCircleGroupOrder.P) K]
    (S : Subfield K) (inactive : Finset (Fin 1024))
    (p : Fin 3 → Fin 10 → K) (extra : Fin 1024 → K)
    (circle : Fin 2 → Fin 1024 → K)
    (hp : ∀ j i, p j i ∈ S) (he : ∀ i, extra i ∈ S) (hc : ∀ k i, circle k i ∈ S)
    (j : Fin 7) (i : Fin 1024) : SemanticOpening.rows inactive p extra circle j i ∈ S := by
  fin_cases j
  · change AspisR0.Opening.coeffWeight rowEquiv (AspisR0.Opening.indicator inactive) i ∈ S
    rw [coeffWeight_indicator_eq_rowIndicator]
    split
    · exact S.one_mem
    · exact S.zero_mem
  · exact tensor_mem S (p 0) (hp 0) i
  · exact tensor_mem S (p 1) (hp 1) i
  · exact tensor_mem S (p 2) (hp 2) i
  · exact he i
  · exact hc 0 i
  · exact hc 1 i

theorem doubled_mem (S : Subfield K) (x : K) (hx : x ∈ S) (n : Nat) :
    AspisCircleTensorBinding.doubledFactor x n ∈ S := by
  induction n with
  | zero => exact hx
  | succ n ih => exact S.sub_mem (S.mul_mem (natCast_mem S 2) (S.pow_mem ih 2)) S.one_mem

theorem natural_mem (S : Subfield K) (x : K) (hx : x ∈ S) (n : Nat) :
    AspisCircleTensorBinding.naturalLineValue x n ∈ S := by
  unfold AspisCircleTensorBinding.naturalLineValue
  apply S.prod_mem
  intro bit _
  exact doubled_mem S x hx bit

theorem circle_mem (x y : WideExact) (hx : x ∈ lowField) (hy : y ∈ lowField) (n : Nat) :
    SelectedCircleWeightModel.circleWeight x y n ∈ lowField := by
  unfold SelectedCircleWeightModel.circleWeight
  apply lowField.mul_mem (natural_mem lowField x hx _)
  split
  · exact lowField.one_mem
  · exact hy

theorem embed_coords (p : AspisR0.ChordGeometry.Point QM31Exact) :
    (embedCirclePoint p).val.1 ∈ lowField ∧ (embedCirclePoint p).val.2 ∈ lowField :=
  ⟨RingHom.mem_fieldRange.mpr ⟨p.val.1, rfl⟩, RingHom.mem_fieldRange.mpr ⟨p.val.2, rfl⟩⟩

theorem sampler_coords (t : CircleParam) (k : Fin 2) :
    (if k.val = 0 then circleSampleParameter0 t else circleSampleParameter1 t).val.1 ∈ lowField ∧
    (if k.val = 0 then circleSampleParameter0 t else circleSampleParameter1 t).val.2 ∈ lowField := by
  have h (p : AspisR0.ChordGeometry.Point QM31Exact) :
      (circleSampleParameterWith (embedCirclePoint p) t).val.1 ∈ lowField ∧
      (circleSampleParameterWith (embedCirclePoint p) t).val.2 ∈ lowField := by
    by_cases ht : t.im = 0
    · rw [circleSampleParameterWith_rejected _ _ ht]; exact embed_coords p
    · rw [circleSampleParameterWith_accepted _ _ ht]; exact embed_coords _
  fin_cases k
  · exact h _
  · exact h _

def circles (z0 z1 : WideExact) : Fin 2 → AspisR0.ChordGeometry.Point WideExact := fun i =>
  if i.val = 0 then circleSampleParameter0 (SelectedChallengeMap.rhoOf z0)
  else circleSampleParameter1 (SelectedChallengeMap.rhoOf z1)

theorem circles_coords (z0 z1 : WideExact) (k : Fin 2) :
    (circles z0 z1 k).val.1 ∈ lowField ∧ (circles z0 z1 k).val.2 ∈ lowField := by
  fin_cases k
  · exact sampler_coords _ 0
  · exact sampler_coords _ 1

theorem selected_mem (cs : List LowWide) (z0 z1 : WideExact) (j : Fin 7) (i : Fin 1024) :
    SelectedOpeningFunctionals.rows (cs.map Subtype.val) (circles z0 z1) j i ∈ lowField := by
  have ha (k : Fin 10) : SelectedOpeningFunctionals.alpha (cs.map Subtype.val) k ∈ lowField :=
    getD_mem lowField _ (by
      intro x hx
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      exact (low_mem_iff _).mpr a.property) _
  unfold SelectedOpeningFunctionals.rows
  apply rawRows_mem lowField R0P.copyInactiveRows _ _ _
    (points_mem lowField _ ha) ?_ ?_ j i
  · intro r
    unfold libraWeight
    split_ifs
    · exact lowField.pow_mem (ha _) _
    · exact lowField.pow_mem (ha _) _
    · exact lowField.zero_mem
  · intro k r
    exact circle_mem _ _ (circles_coords z0 z1 k).1 (circles_coords z0 z1 k).2 _

def rows (cs : List LowWide) (z0 z1 : WideExact) : HonestOpeningClaims.Rows := fun j i =>
  ⟨SelectedOpeningFunctionals.rows (cs.map Subtype.val) (circles z0 z1) j i,
    (low_mem_iff _).mp (selected_mem cs z0 z1 j i)⟩

theorem functionals_read (cs : List LowWide) (z0 z1 : WideExact) :
    HonestOpeningClaims.F (rows cs z0 z1) =
      SelectedOpeningFunctionals.functionals (cs.map Subtype.val) (circles z0 z1) ∧
    HonestOpeningClaims.F0 (rows cs z0 z1) =
      SelectedOpeningFunctionals.rawBase (cs.map Subtype.val) (circles z0 z1) := ⟨rfl, rfl⟩

#print axioms getD_mem
#print axioms carry_mem
#print axioms points_mem
#print axioms tensor_mem
#print axioms rawRows_mem
#print axioms doubled_mem
#print axioms natural_mem
#print axioms circle_mem
#print axioms embed_coords
#print axioms sampler_coords
#print axioms circles_coords
#print axioms selected_mem
#print axioms functionals_read
end AspisRefine.HonestOpeningRows

```

## AspisHonestRound27Audit

Source SHA256 `cd0c643242dfe582ce6b8426c42c6f44c72ac9b2fa5fe80556763211a2719acc`; clean attempt `P1-PARSE-r27-audit-2`.

Definitions and complete symbolic proof bodies (auditable statement context):

```lean
import AspisHonestOpeningClaims
import AspisHonestOpeningRows
import AspisHonestOpeningFolds
import AspisHonestSecondFold
import AspisHonestOpeningMatches
import AspisHonestOpeningAlpha
import AspisHonestFinalSumcheck
import AspisHonestOpeningFinalChecks
import AspisHonestOpeningConstruction
import AspisHonestMerkleTree

/-! Round 27 statement and axioms audit; no new theorem. -/
set_option pp.universes true
#check @AspisRefine.HonestOpeningClaims.lowDot_read
#print axioms AspisRefine.HonestOpeningClaims.lowDot_read
#check @AspisRefine.HonestOpeningClaims.value_read
#print axioms AspisRefine.HonestOpeningClaims.value_read
#check @AspisRefine.HonestOpeningClaims.point_read
#print axioms AspisRefine.HonestOpeningClaims.point_read
#check @AspisRefine.HonestOpeningClaims.extra_read
#print axioms AspisRefine.HonestOpeningClaims.extra_read
#check @AspisRefine.HonestOpeningClaims.Y_read
#print axioms AspisRefine.HonestOpeningClaims.Y_read
#check @AspisRefine.HonestOpeningClaims.functional_claim
#print axioms AspisRefine.HonestOpeningClaims.functional_claim
#check @AspisRefine.HonestOpeningClaims.claimed_dot
#print axioms AspisRefine.HonestOpeningClaims.claimed_dot
#check @AspisRefine.HonestOpeningRows.getD_mem
#print axioms AspisRefine.HonestOpeningRows.getD_mem
#check @AspisRefine.HonestOpeningRows.carry_mem
#print axioms AspisRefine.HonestOpeningRows.carry_mem
#check @AspisRefine.HonestOpeningRows.points_mem
#print axioms AspisRefine.HonestOpeningRows.points_mem
#check @AspisRefine.HonestOpeningRows.tensor_mem
#print axioms AspisRefine.HonestOpeningRows.tensor_mem
#check @AspisRefine.HonestOpeningRows.rawRows_mem
#print axioms AspisRefine.HonestOpeningRows.rawRows_mem
#check @AspisRefine.HonestOpeningRows.doubled_mem
#print axioms AspisRefine.HonestOpeningRows.doubled_mem
#check @AspisRefine.HonestOpeningRows.natural_mem
#print axioms AspisRefine.HonestOpeningRows.natural_mem
#check @AspisRefine.HonestOpeningRows.circle_mem
#print axioms AspisRefine.HonestOpeningRows.circle_mem
#check @AspisRefine.HonestOpeningRows.embed_coords
#print axioms AspisRefine.HonestOpeningRows.embed_coords
#check @AspisRefine.HonestOpeningRows.sampler_coords
#print axioms AspisRefine.HonestOpeningRows.sampler_coords
#check @AspisRefine.HonestOpeningRows.circles_coords
#print axioms AspisRefine.HonestOpeningRows.circles_coords
#check @AspisRefine.HonestOpeningRows.selected_mem
#print axioms AspisRefine.HonestOpeningRows.selected_mem
#check @AspisRefine.HonestOpeningRows.functionals_read
#print axioms AspisRefine.HonestOpeningRows.functionals_read
#check @AspisRefine.HonestOpeningFolds.coefficients_boundary
#print axioms AspisRefine.HonestOpeningFolds.coefficients_boundary
#check @AspisRefine.HonestOpeningFolds.polynomial_read
#print axioms AspisRefine.HonestOpeningFolds.polynomial_read
#check @AspisRefine.HonestOpeningFolds.first_read
#print axioms AspisRefine.HonestOpeningFolds.first_read
#check @AspisRefine.HonestOpeningFolds.second_read
#print axioms AspisRefine.HonestOpeningFolds.second_read
#check @AspisRefine.HonestOpeningFolds.two_round_identities
#print axioms AspisRefine.HonestOpeningFolds.two_round_identities
#check @AspisRefine.HonestOpeningFolds.coefficient_checks
#print axioms AspisRefine.HonestOpeningFolds.coefficient_checks
#check @AspisRefine.HonestOpeningFolds.first_fold
#print axioms AspisRefine.HonestOpeningFolds.first_fold
#check @AspisRefine.HonestSecondFold.secondEncoderLinear_eq_eval
#print axioms AspisRefine.HonestSecondFold.secondEncoderLinear_eq_eval
#check @AspisRefine.HonestSecondFold.exactFinal_join_radix4
#print axioms AspisRefine.HonestSecondFold.exactFinal_join_radix4
#check @AspisRefine.HonestSecondFold.encoded_channels
#print axioms AspisRefine.HonestSecondFold.encoded_channels
#check @AspisRefine.HonestSecondFold.fold_encoded
#print axioms AspisRefine.HonestSecondFold.fold_encoded
#check @AspisRefine.HonestOpeningMatches.batched_encoded
#print axioms AspisRefine.HonestOpeningMatches.batched_encoded
#check @AspisRefine.HonestOpeningMatches.second_matching
#print axioms AspisRefine.HonestOpeningMatches.second_matching
#check @AspisRefine.HonestOpeningMatches.match_first
#print axioms AspisRefine.HonestOpeningMatches.match_first
#check @AspisRefine.HonestOpeningMatches.match_second
#print axioms AspisRefine.HonestOpeningMatches.match_second
#check @AspisRefine.HonestOpeningMatches.pairing
#print axioms AspisRefine.HonestOpeningMatches.pairing
#check @AspisRefine.HonestOpeningAlpha.alpha_ofFn
#print axioms AspisRefine.HonestOpeningAlpha.alpha_ofFn
#check @AspisRefine.HonestOpeningAlpha.low_alpha
#print axioms AspisRefine.HonestOpeningAlpha.low_alpha
#check @AspisRefine.HonestOpeningAlpha.actual_alpha
#print axioms AspisRefine.HonestOpeningAlpha.actual_alpha
#check @AspisRefine.HonestOpeningAlpha.functionals_actual
#print axioms AspisRefine.HonestOpeningAlpha.functionals_actual
#check @AspisRefine.HonestFinalSumcheck.quadratic_reconstruct
#print axioms AspisRefine.HonestFinalSumcheck.quadratic_reconstruct
#check @AspisRefine.HonestFinalSumcheck.rounds_length
#print axioms AspisRefine.HonestFinalSumcheck.rounds_length
#check @AspisRefine.HonestFinalSumcheck.challenges_read
#print axioms AspisRefine.HonestFinalSumcheck.challenges_read
#check @AspisRefine.HonestFinalSumcheck.honest_final
#print axioms AspisRefine.HonestFinalSumcheck.honest_final
#check @AspisRefine.HonestOpeningFinalChecks.first_batch_of_matching
#print axioms AspisRefine.HonestOpeningFinalChecks.first_batch_of_matching
#check @AspisRefine.HonestOpeningFinalChecks.query_claim_of_matching
#print axioms AspisRefine.HonestOpeningFinalChecks.query_claim_of_matching
#check @AspisRefine.HonestOpeningFinalChecks.initial_sum
#print axioms AspisRefine.HonestOpeningFinalChecks.initial_sum
#check @AspisRefine.HonestOpeningFinalChecks.rounds6_length
#print axioms AspisRefine.HonestOpeningFinalChecks.rounds6_length
#check @AspisRefine.HonestOpeningFinalChecks.true_sums_final
#print axioms AspisRefine.HonestOpeningFinalChecks.true_sums_final
#check @AspisRefine.HonestOpeningFinalChecks.actual_claims_final
#print axioms AspisRefine.HonestOpeningFinalChecks.actual_claims_final
#check @AspisRefine.HonestOpeningFinalChecks.constructed_checks
#print axioms AspisRefine.HonestOpeningFinalChecks.constructed_checks
#check @AspisRefine.HonestOpeningConstruction.tuple_read
#print axioms AspisRefine.HonestOpeningConstruction.tuple_read
#check @AspisRefine.HonestOpeningConstruction.word_read
#print axioms AspisRefine.HonestOpeningConstruction.word_read
#check @AspisRefine.HonestOpeningConstruction.point_functional
#print axioms AspisRefine.HonestOpeningConstruction.point_functional
#check @AspisRefine.HonestOpeningConstruction.extra_functional
#print axioms AspisRefine.HonestOpeningConstruction.extra_functional
#check @AspisRefine.HonestOpeningConstruction.honest_claims
#print axioms AspisRefine.HonestOpeningConstruction.honest_claims
#check @AspisRefine.HonestOpeningConstruction.honest_point_claims
#print axioms AspisRefine.HonestOpeningConstruction.honest_point_claims
#check @AspisRefine.HonestOpeningConstruction.honest_extra_claims
#print axioms AspisRefine.HonestOpeningConstruction.honest_extra_claims
#check @AspisRefine.HonestOpeningConstruction.honest_pairing
#print axioms AspisRefine.HonestOpeningConstruction.honest_pairing
#check @AspisRefine.HonestOpeningConstruction.selected_claims
#print axioms AspisRefine.HonestOpeningConstruction.selected_claims
#check @AspisRefine.HonestOpeningConstruction.honest_fold_joins
#print axioms AspisRefine.HonestOpeningConstruction.honest_fold_joins
#check @AspisRefine.HonestOpeningConstruction.honest_final_checks
#print axioms AspisRefine.HonestOpeningConstruction.honest_final_checks
#check @AspisRefine.HonestOpeningConstruction.honest_opening_rows_read
#print axioms AspisRefine.HonestOpeningConstruction.honest_opening_rows_read
#check @AspisRefine.HonestMerkleTree.fromLeaves_read
#print axioms AspisRefine.HonestMerkleTree.fromLeaves_read
#check @AspisRefine.HonestMerkleTree.fold_append
#print axioms AspisRefine.HonestMerkleTree.fold_append
#check @AspisRefine.HonestMerkleTree.path_root
#print axioms AspisRefine.HonestMerkleTree.path_root
#check @AspisRefine.HonestMerkleTree.slots_length
#print axioms AspisRefine.HonestMerkleTree.slots_length
#check @AspisRefine.HonestMerkleTree.honest_program
#print axioms AspisRefine.HonestMerkleTree.honest_program
#check @AspisRefine.HonestMerkleTree.depth18_program
#print axioms AspisRefine.HonestMerkleTree.depth18_program

```

## AspisHonestSecondFold

Source SHA256 `bc2e3db0e228a26ecbb653ba0e214e3ac26bf0b3db6ec860644543d41f26ee79`; clean attempt `P1-PARSE-r27-second-2`.

`lean/refine/AspisHonestSecondFold.lean:33`

Identifies the small encoder linear map with natural-basis evaluation at the stored log-16 point. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem secondEncoderLinear_eq_eval (a : SmallMessage K) (i : Fin 65536) :
    secondEncoderLinear a i =
      (naturalCoefficientPolynomial a).eval
        (algebraMap (ZMod P) K (storedLine16X i))
```

`lean/refine/AspisHonestSecondFold.lean:41`

Identifies the log-18 encoding of the interleaved four messages with ordered radix-four evaluation. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem exactFinal_join_radix4 (b : Fin 4 → SmallMessage K)
    (k : Fin 262144) :
    exactFinalEncoder (join b) k =
      AspisV5FriConcreteEncoderCommutation.radix4Evaluate
        (x0 (AspisV5FriConcreteEncoderCommutation.parentIndex (n
```

`lean/refine/AspisHonestSecondFold.lean:106`

Proves the actual second-fold channel decode returns each genuine small encoded coefficient lane. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem encoded_channels (q : Fin 256 → K) (s : Fin 4) (i : Fin 65536) :
    channels (exactFinalEncoder q) s i =
      AspisR1.ConcreteProjection.secondEncoder (coefficientLane 64 s q) i
```

`lean/refine/AspisHonestSecondFold.lean:126`

Proves the ordered second fold commutes with the actual small encoder. This is a model/local algebra or codec result; it establishes no full verifier acceptance, source refinement, oracle law, pinned-proof/SHA provenance or security claim. Every local hypothesis is displayed; the final construction theorems discharge their algebraic helper premises.

```lean
theorem fold_encoded (q : Fin 256 → K) (alpha : K) :
    foldWord alpha (exactFinalEncoder q) =
      AspisR1.ConcreteProjection.secondEncoder (AspisR1.RoundPairing.primalFold (n
```

Definitions and complete symbolic proof bodies (auditable statement context):

```lean
import R1SecondFoldRestoration
import R1FoldCoefficientBridge

/-! Forward second-fold encoder identity on the unchanged ordered log-18
geometry. Natural-basis and inverse lemmas are symbolic; no stored node,
permutation, coefficient table or word universe is evaluated. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestSecondFold
open AspisR1.SecondFoldRestoration
open AspisCircleGroupOrder AspisCircleTensorBinding
open AspisV5FriReleasedLineGeometry AspisV7ExactOneFoldDomains
open AspisV5FriConcreteEncoderApplicability AspisV5FriConcreteEncoderCommutation
open AspisWide.FinalEncoder
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  [Algebra (ZMod P) K]
open scoped BigOperators
noncomputable def secondEncoderLinear :
    SmallMessage K →ₗ[K] ParentWord K where
  toFun := AspisR1.ConcreteProjection.secondEncoder
  map_add' a b := by
    funext i
    simp [AspisR1.ConcreteProjection.secondEncoder, AspisR1.naturalEval,
      add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    funext i
    simp only [AspisR1.ConcreteProjection.secondEncoder, AspisR1.naturalEval,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro j _hj
    ring

theorem secondEncoderLinear_eq_eval (a : SmallMessage K) (i : Fin 65536) :
    secondEncoderLinear a i =
      (naturalCoefficientPolynomial a).eval
        (algebraMap (ZMod P) K (storedLine16X i)) := by
  change AspisR1.naturalEval a _ = _
  rw [naturalCoefficientPolynomial_eval_eq_sum (by omega)]
  rfl

theorem exactFinal_join_radix4 (b : Fin 4 → SmallMessage K)
    (k : Fin 262144) :
    exactFinalEncoder (join b) k =
      AspisV5FriConcreteEncoderCommutation.radix4Evaluate
        (x0 (AspisV5FriConcreteEncoderCommutation.parentIndex (n := 65536) k))
        (x1 (AspisV5FriConcreteEncoderCommutation.parentIndex (n := 65536) k))
        (x2 (AspisV5FriConcreteEncoderCommutation.parentIndex (n := 65536) k))
        (fun s => secondEncoderLinear (b s)
          (AspisV5FriConcreteEncoderCommutation.parentIndex (n := 65536) k))
        (AspisV5FriConcreteEncoderCommutation.slotIndex (n := 65536) k) := by
  let encoder := secondEncoderLinear (K := K)
  let parentPoint : Fin 65536 → K :=
    fun i => algebraMap (ZMod P) K (storedLine16X i)
  let childPoint : Fin 262144 → K :=
    fun i => algebraMap (ZMod P) K (storedFirstLineX18 i)
  have hLift := AspisV5FriConcreteEncoderApplicability.radix4LiftEncoder_eq_natural_eval
    (K := K) (n := 64) (m := 65536) (by omega)
    encoder parentPoint x0 x1 x2 childPoint
    (by
      intro message i
      exact secondEncoderLinear_eq_eval (K := K) message i)
    (concreteGeometry (K := K)) (join b) k
  have hExact := AspisR1.ConcreteProjection.exactFinal_eq_naturalEval
    (K := K) (join b) k
  have hpoly : (naturalCoefficientPolynomial (join b)).eval
      (algebraMap (ZMod P) K (storedFirstLineX18 k)) =
        AspisR1.naturalEval (join b)
          (algebraMap (ZMod P) K (storedFirstLineX18 k)) := by
    rw [naturalCoefficientPolynomial_eval_eq_sum (by omega)]
    rfl
  calc
    exactFinalEncoder (join b) k = AspisR1.naturalEval (join b)
        (algebraMap (ZMod P) K (storedFirstLineX18 k)) := hExact
    _ = (naturalCoefficientPolynomial (join b)).eval
        (algebraMap (ZMod P) K (storedFirstLineX18 k)) := hpoly.symm
    _ = AspisV5FriConcreteEncoderCommutation.radix4LiftEncoder
        encoder x0 x1 x2 (join b) k := hLift.symm
    _ = AspisV5FriConcreteEncoderCommutation.radix4Evaluate
        (x0 (AspisV5FriConcreteEncoderCommutation.parentIndex (n := 65536) k))
        (x1 (AspisV5FriConcreteEncoderCommutation.parentIndex (n := 65536) k))
        (x2 (AspisV5FriConcreteEncoderCommutation.parentIndex (n := 65536) k))
        (fun s => secondEncoderLinear (b s)
          (AspisV5FriConcreteEncoderCommutation.parentIndex (n := 65536) k))
        (AspisV5FriConcreteEncoderCommutation.slotIndex (n := 65536) k) := by
      rw [← AspisV5FriConcreteEncoderCommutation.childIndex_parentIndex_slotIndex
        (n := 65536) k]
      rw [AspisV5FriConcreteEncoderCommutation.radix4LiftEncoder_apply_child]
      simp only [AspisV5FriConcreteEncoderCommutation.parentIndex_childIndex,
        AspisV5FriConcreteEncoderCommutation.slotIndex_childIndex]
      have hvec :
          (fun lane : Fin 4 => encoder
            (AspisV5FriConcreteEncoderCommutation.coefficientLane 64 lane (join b))
            (AspisV5FriConcreteEncoderCommutation.parentIndex (n := 65536) k)) =
          (fun lane => secondEncoderLinear (b lane)
            (AspisV5FriConcreteEncoderCommutation.parentIndex (n := 65536) k)) := by
        funext lane
        rw [lane_join]
      exact congrArg (fun v : Fin 4 → K =>
        AspisV5FriConcreteEncoderCommutation.radix4Evaluate
          (x0 (AspisV5FriConcreteEncoderCommutation.parentIndex (n := 65536) k))
          (x1 (AspisV5FriConcreteEncoderCommutation.parentIndex (n := 65536) k))
          (x2 (AspisV5FriConcreteEncoderCommutation.parentIndex (n := 65536) k)) v
          (AspisV5FriConcreteEncoderCommutation.slotIndex (n := 65536) k)) hvec


theorem encoded_channels (q : Fin 256 → K) (s : Fin 4) (i : Fin 65536) :
    channels (exactFinalEncoder q) s i =
      AspisR1.ConcreteProjection.secondEncoder (coefficientLane 64 s q) i := by
  have hj : join (fun s => coefficientLane 64 s q) = q := by
    funext k
    simp only [join, coefficientLane_apply, childIndex_parentIndex_slotIndex]
  have he (t : Fin 4) := exactFinal_join_radix4 (fun s => coefficientLane 64 s q)
    (AspisR1.childIndex i t)
  have hi (t : Fin 4) : parentIndex (n := 65536) (AspisR1.childIndex i t) = i :=
    parentIndex_childIndex i t
  have hs (t : Fin 4) : slotIndex (n := 65536) (AspisR1.childIndex i t) = t :=
    slotIndex_childIndex i t
  simp only [hj, hi, hs] at he
  change transform i (fun t => exactFinalEncoder q (AspisR1.childIndex i t)) s = _
  have hv : (fun t => exactFinalEncoder q (AspisR1.childIndex i t)) =
      radix4Evaluate (x0 i) (x1 i) (x2 i)
        (fun s => secondEncoderLinear (coefficientLane 64 s q) i) := funext he
  rw [hv, channel_encode_decode]
  rfl

theorem fold_encoded (q : Fin 256 → K) (alpha : K) :
    foldWord alpha (exactFinalEncoder q) =
      AspisR1.ConcreteProjection.secondEncoder (AspisR1.RoundPairing.primalFold (n := 64) alpha q) := by
  funext i
  simp only [foldWord, encoded_channels]
  rw [← AspisR1.FoldCoefficientBridge.coefficientFoldLayer_eq_primalFold (n := 64)]
  exact (encoder_coefficientFoldLayer_apply (secondEncoderLinear (K := K)) alpha q i).symm

#print axioms secondEncoderLinear_eq_eval
#print axioms exactFinal_join_radix4
#print axioms encoded_channels
#print axioms fold_encoded
end AspisRefine.HonestSecondFold

```

## Elaborated statements, all implicit hypotheses exposed

The following is the complete clean audit output (`#check @...` and
`#print axioms`), including generalized fields, instances and local helper
preconditions. Universe suffixes change printing only.

```text
@AspisRefine.HonestOpeningClaims.lowDot_read : ∀ {n : ℕ} (a b : Fin n → AspisR1.SemanticCoefficientCodec.LowWide),
  Eq.{1} (↑(AspisRefine.HonestOpeningClaims.lowDot a b))
    ((AspisR1.RawFunctionalWeights.rowMap (RingHom.id.{0} AspisWideTower.WideExact) fun i => ↑(b i)) fun i => ↑(a i))
'AspisRefine.HonestOpeningClaims.lowDot_read' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestOpeningClaims.value_read : ∀ (m : AspisRefine.HonestOpeningClaims.Coeffs)
  (r : AspisRefine.HonestOpeningClaims.Rows) (j : Fin 6) (l : Fin 29),
  Eq.{1} (↑(AspisRefine.HonestOpeningClaims.value m r j l))
    ((AspisRefine.HonestOpeningClaims.F r j) (AspisRefine.HonestOpeningClaims.tuple m l))
'AspisRefine.HonestOpeningClaims.value_read' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestOpeningClaims.point_read : ∀ (m : AspisRefine.HonestOpeningClaims.Coeffs)
  (r : AspisRefine.HonestOpeningClaims.Rows) (j : Fin 3) (l : Fin 29),
  Eq.{1} (AspisR1.CircleRecordCodec.pointClaims (AspisRefine.HonestOpeningClaims.row25 m r) j l)
    (AspisRefine.HonestOpeningClaims.value m r ⟨↑j, ⋯⟩ l)
'AspisRefine.HonestOpeningClaims.point_read' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestOpeningClaims.extra_read : ∀ (m : AspisRefine.HonestOpeningClaims.Coeffs)
  (r : AspisRefine.HonestOpeningClaims.Rows) (l : Fin 29),
  Eq.{1} (AspisR1.CircleRecordCodec.extra (AspisRefine.HonestOpeningClaims.row25 m r) l)
    (AspisRefine.HonestOpeningClaims.value m r 3 l)
'AspisRefine.HonestOpeningClaims.extra_read' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestOpeningClaims.Y_read : ∀ (m : AspisRefine.HonestOpeningClaims.Coeffs)
  (r : AspisRefine.HonestOpeningClaims.Rows) (j : Fin 6) (l : Fin 29),
  Eq.{1}
    (AspisR1.SelectedOpeningClaims.Y (AspisRefine.HonestOpeningClaims.row25 m r)
      (AspisRefine.HonestOpeningClaims.row26 m r) (AspisRefine.HonestOpeningClaims.row27 m r) j l)
    ((AspisRefine.HonestOpeningClaims.F r j) (AspisRefine.HonestOpeningClaims.tuple m l))
'AspisRefine.HonestOpeningClaims.Y_read' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
@AspisRefine.HonestOpeningClaims.functional_claim : ∀ {K : Type} [inst : Field.{0} K] [Fintype.{0} K]
  [DecidableEq.{1} K] (m : Fin 29 → Fin 1024 → K)
  (f : Fin 6 → LinearMap.{0, 0, 0, 0} (RingHom.id.{0} K) (Fin 1024 → K) K)
  (f0 : LinearMap.{0, 0, 0, 0} (RingHom.id.{0} K) (Fin 1024 → K) K) (gamma kappa : K),
  Eq.{1}
    (AspisR1.JointFunctionalBinding.claimedValue.{0} (fun j l => (f j) (m l))
      (f0 (AspisR1.JointFunctionalBinding.batch.{0, 0} gamma m)) gamma kappa)
    (AspisR1.RoundPairing.dot.{0} (AspisR1.JointFunctionalBinding.batch.{0, 0} gamma m)
      (AspisR1.FunctionalWeights.weights f f0 kappa))
'AspisRefine.HonestOpeningClaims.functional_claim' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestOpeningClaims.claimed_dot : ∀ (m : AspisRefine.HonestOpeningClaims.Coeffs)
  (r : AspisRefine.HonestOpeningClaims.Rows) (gamma kappa : AspisWideTower.WideExact),
  Eq.{1}
    (AspisR1.JointFunctionalBinding.claimedValue.{0}
      (AspisR1.SelectedOpeningClaims.Y (AspisRefine.HonestOpeningClaims.row25 m r)
        (AspisRefine.HonestOpeningClaims.row26 m r) (AspisRefine.HonestOpeningClaims.row27 m r))
      (AspisRefine.HonestOpeningClaims.row28 m r gamma) gamma kappa)
    (AspisR1.RoundPairing.dot.{0} (AspisRefine.HonestOpeningClaims.batch m gamma)
      (AspisR1.FunctionalWeights.weights (AspisRefine.HonestOpeningClaims.F r) (AspisRefine.HonestOpeningClaims.F0 r)
        kappa))
'AspisRefine.HonestOpeningClaims.claimed_dot' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
@AspisRefine.HonestOpeningRows.getD_mem : ∀ {K : Type} [inst : Field.{0} K] (S : Subfield.{0} K) (xs : List.{0} K),
  (∀ (x : K), Membership.mem.{0, 0} xs x → Membership.mem.{0, 0} S x) →
    ∀ (i : ℕ), Membership.mem.{0, 0} S (List.getD.{0} xs i 0)
'AspisRefine.HonestOpeningRows.getD_mem' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
@AspisRefine.HonestOpeningRows.carry_mem : ∀ {K : Type} [inst : Field.{0} K] (S : Subfield.{0} K) (a : Fin 10 → K),
  (∀ (i : Fin 10), Membership.mem.{0, 0} S (a i)) → ∀ (n : ℕ), Membership.mem.{0, 0} S (R0P.SemSource.succCarry a n)
'AspisRefine.HonestOpeningRows.carry_mem' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
@AspisRefine.HonestOpeningRows.points_mem : ∀ {K : Type} [inst : Field.{0} K] (S : Subfield.{0} K) (a : Fin 10 → K),
  (∀ (i : Fin 10), Membership.mem.{0, 0} S (a i)) →
    ∀ (j : Fin 3) (i : Fin 10), Membership.mem.{0, 0} S (AspisR1.SemanticTransport.points a j i)
'AspisRefine.HonestOpeningRows.points_mem' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
@AspisRefine.HonestOpeningRows.tensor_mem : ∀ {K : Type} [inst : Field.{0} K] (S : Subfield.{0} K) (a : Fin 10 → K),
  (∀ (i : Fin 10), Membership.mem.{0, 0} S (a i)) → ∀ (j : Fin 1024), Membership.mem.{0, 0} S (AspisR1.tensorPoint a j)
'AspisRefine.HonestOpeningRows.tensor_mem' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
@AspisRefine.HonestOpeningRows.rawRows_mem : ∀ {K : Type} [inst : Field.{0} K] [Fintype.{0} K] [DecidableEq.{1} K]
  [Algebra.{0, 0} (ZMod AspisCircleGroupOrder.P) K] (S : Subfield.{0} K) (inactive : Finset.{0} (Fin 1024))
  (p : Fin 3 → Fin 10 → K) (extra : Fin 1024 → K) (circle : Fin 2 → Fin 1024 → K),
  (∀ (j : Fin 3) (i : Fin 10), Membership.mem.{0, 0} S (p j i)) →
    (∀ (i : Fin 1024), Membership.mem.{0, 0} S (extra i)) →
      (∀ (k : Fin 2) (i : Fin 1024), Membership.mem.{0, 0} S (circle k i)) →
        ∀ (j : Fin 7) (i : Fin 1024), Membership.mem.{0, 0} S (AspisR1.SemanticOpening.rows inactive p extra circle j i)
'AspisRefine.HonestOpeningRows.rawRows_mem' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
@AspisRefine.HonestOpeningRows.doubled_mem : ∀ {K : Type} [inst : Field.{0} K] (S : Subfield.{0} K) (x : K),
  Membership.mem.{0, 0} S x → ∀ (n : ℕ), Membership.mem.{0, 0} S (AspisCircleTensorBinding.doubledFactor.{0} x n)
'AspisRefine.HonestOpeningRows.doubled_mem' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
@AspisRefine.HonestOpeningRows.natural_mem : ∀ {K : Type} [inst : Field.{0} K] (S : Subfield.{0} K) (x : K),
  Membership.mem.{0, 0} S x → ∀ (n : ℕ), Membership.mem.{0, 0} S (AspisCircleTensorBinding.naturalLineValue.{0} x n)
'AspisRefine.HonestOpeningRows.natural_mem' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestOpeningRows.circle_mem : ∀ (x y : AspisWideTower.WideExact),
  Membership.mem.{0, 0} AspisRefine.HonestPolynomialCodec.lowField x →
    Membership.mem.{0, 0} AspisRefine.HonestPolynomialCodec.lowField y →
      ∀ (n : ℕ),
        Membership.mem.{0, 0} AspisRefine.HonestPolynomialCodec.lowField
          (AspisR1.SelectedCircleWeightModel.circleWeight.{0} x y n)
'AspisRefine.HonestOpeningRows.circle_mem' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestOpeningRows.embed_coords : ∀
  (p : AspisR0.ChordGeometry.Point.{0} AspisV8R15.ExactTowerBase.QM31Exact),
  Membership.mem.{0, 0} AspisRefine.HonestPolynomialCodec.lowField (↑(R0P.SemSource.embedCirclePoint p)).1 ∧
    Membership.mem.{0, 0} AspisRefine.HonestPolynomialCodec.lowField (↑(R0P.SemSource.embedCirclePoint p)).2
'AspisRefine.HonestOpeningRows.embed_coords' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestOpeningRows.sampler_coords : ∀ (t : R0P.SemSource.CircleParam) (k : Fin 2),
  Membership.mem.{0, 0} AspisRefine.HonestPolynomialCodec.lowField
      (↑(ite.{1} (Eq.{1} (↑k) 0) (R0P.SemSource.circleSampleParameter0 t) (R0P.SemSource.circleSampleParameter1 t))).1 ∧
    Membership.mem.{0, 0} AspisRefine.HonestPolynomialCodec.lowField
      (↑(ite.{1} (Eq.{1} (↑k) 0) (R0P.SemSource.circleSampleParameter0 t) (R0P.SemSource.circleSampleParameter1 t))).2
'AspisRefine.HonestOpeningRows.sampler_coords' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestOpeningRows.circles_coords : ∀ (z0 z1 : AspisWideTower.WideExact) (k : Fin 2),
  Membership.mem.{0, 0} AspisRefine.HonestPolynomialCodec.lowField
      (↑(AspisRefine.HonestOpeningRows.circles z0 z1 k)).1 ∧
    Membership.mem.{0, 0} AspisRefine.HonestPolynomialCodec.lowField
      (↑(AspisRefine.HonestOpeningRows.circles z0 z1 k)).2
'AspisRefine.HonestOpeningRows.circles_coords' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestOpeningRows.selected_mem : ∀ (cs : List.{0} AspisR1.SemanticCoefficientCodec.LowWide)
  (z0 z1 : AspisWideTower.WideExact) (j : Fin 7) (i : Fin 1024),
  Membership.mem.{0, 0} AspisRefine.HonestPolynomialCodec.lowField
    (AspisR1.SelectedOpeningFunctionals.rows (List.map.{0, 0} Subtype.val.{1} cs)
      (AspisRefine.HonestOpeningRows.circles z0 z1) j i)
'AspisRefine.HonestOpeningRows.selected_mem' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestOpeningRows.functionals_read : ∀ (cs : List.{0} AspisR1.SemanticCoefficientCodec.LowWide)
  (z0 z1 : AspisWideTower.WideExact),
  Eq.{1} (AspisRefine.HonestOpeningClaims.F (AspisRefine.HonestOpeningRows.rows cs z0 z1))
      (AspisR1.SelectedOpeningFunctionals.functionals (List.map.{0, 0} Subtype.val.{1} cs)
        (AspisRefine.HonestOpeningRows.circles z0 z1)) ∧
    Eq.{1} (AspisRefine.HonestOpeningClaims.F0 (AspisRefine.HonestOpeningRows.rows cs z0 z1))
      (AspisR1.SelectedOpeningFunctionals.rawBase (List.map.{0, 0} Subtype.val.{1} cs)
        (AspisRefine.HonestOpeningRows.circles z0 z1))
'AspisRefine.HonestOpeningRows.functionals_read' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestOpeningFolds.coefficients_boundary : ∀ (p : Polynomial.{0} AspisWideTower.WideExact),
  Eq.{1}
    (HAdd.hAdd.{0, 0, 0} (AspisRefine.HonestOpeningFolds.coefficients p 0)
      (AspisRefine.HonestOpeningFolds.coefficients p 4))
    (HAdd.hAdd.{0, 0, 0} ((Polynomial.coeff.{0} p) 0) ((Polynomial.coeff.{0} p) 4))
'AspisRefine.HonestOpeningFolds.coefficients_boundary' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
AspisRefine.HonestOpeningFolds.polynomial_read : ∀ (p : Polynomial.{0} AspisWideTower.WideExact),
  LE.le.{0} (Polynomial.natDegree.{0} p) 6 →
    Eq.{1} (AspisR1.OpeningPolynomialView.polynomial (AspisRefine.HonestOpeningFolds.coefficients p)) p
'AspisRefine.HonestOpeningFolds.polynomial_read' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestOpeningFolds.first_read : ∀ (m : AspisRefine.HonestOpeningClaims.Coeffs)
  (r : AspisRefine.HonestOpeningClaims.Rows) (gamma kappa : AspisWideTower.WideExact),
  Eq.{1} (AspisR1.OpeningPolynomialView.firstPolynomial (AspisRefine.HonestOpeningFolds.first m r gamma kappa))
    (AspisR1.RoundPairing.roundPolynomial.{0} (AspisRefine.HonestOpeningClaims.batch m gamma)
      (AspisRefine.HonestOpeningFolds.weights r kappa))
'AspisRefine.HonestOpeningFolds.first_read' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestOpeningFolds.second_read : ∀ (m : AspisRefine.HonestOpeningClaims.Coeffs)
  (r : AspisRefine.HonestOpeningClaims.Rows) (gamma kappa alpha0 : AspisWideTower.WideExact)
  (root : AspisV8R19.SourceDuplexStep.State),
  Eq.{1}
    (AspisR1.OpeningPolynomialView.secondPolynomial (AspisRefine.HonestOpeningFolds.second m r gamma kappa alpha0 root))
    (AspisR1.RoundPairing.roundPolynomial.{0} (AspisRefine.HonestOpeningFolds.q1 m gamma alpha0)
      (AspisRefine.HonestOpeningFolds.w1 r kappa alpha0))
'AspisRefine.HonestOpeningFolds.second_read' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
@AspisRefine.HonestOpeningFolds.two_round_identities : ∀ {K : Type} [inst : Field.{0} K] (q w : Fin 1024 → K)
  (alpha0 alpha1 : K),
  Eq.{1}
      (Polynomial.eval.{0} alpha1
        (AspisR1.RoundPairing.roundPolynomial.{0} (AspisR1.RoundPairing.primalFold.{0} alpha0 q)
          (AspisR1.RoundPairing.dualFold.{0} alpha0 w)))
      (AspisR1.RoundPairing.dot.{0}
        (AspisR1.RoundPairing.primalFold.{0} alpha1 (AspisR1.RoundPairing.primalFold.{0} alpha0 q))
        (AspisR1.RoundPairing.dualFold.{0} alpha1 (AspisR1.RoundPairing.dualFold.{0} alpha0 w))) ∧
    Eq.{1}
        (HAdd.hAdd.{0, 0, 0}
          ((Polynomial.coeff.{0}
              (AspisR1.RoundPairing.roundPolynomial.{0} (AspisR1.RoundPairing.primalFold.{0} alpha0 q)
                (AspisR1.RoundPairing.dualFold.{0} alpha0 w)))
            0)
          ((Polynomial.coeff.{0}
              (AspisR1.RoundPairing.roundPolynomial.{0} (AspisR1.RoundPairing.primalFold.{0} alpha0 q)
                (AspisR1.RoundPairing.dualFold.{0} alpha0 w)))
            4))
        (HMul.hMul.{0, 0, 0} AspisR1.RoundPairing.quarter.{0}
          (Polynomial.eval.{0} alpha0 (AspisR1.RoundPairing.roundPolynomial.{0} q w))) ∧
      Eq.{1}
        (HAdd.hAdd.{0, 0, 0} ((Polynomial.coeff.{0} (AspisR1.RoundPairing.roundPolynomial.{0} q w)) 0)
          ((Polynomial.coeff.{0} (AspisR1.RoundPairing.roundPolynomial.{0} q w)) 4))
        (HMul.hMul.{0, 0, 0} AspisR1.RoundPairing.quarter.{0} (AspisR1.RoundPairing.dot.{0} q w))
'AspisRefine.HonestOpeningFolds.two_round_identities' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestOpeningFolds.coefficient_checks : ∀ (m : AspisRefine.HonestOpeningClaims.Coeffs)
  (r : AspisRefine.HonestOpeningClaims.Rows) (gamma kappa alpha0 alpha1 : AspisWideTower.WideExact)
  (root : AspisV8R19.SourceDuplexStep.State),
  AspisR1.SelectedOpeningPairing.coefficientChecks
    (AspisRefine.HonestOpeningFolds.payloads m r gamma kappa alpha0 alpha1 root) (AspisRefine.HonestOpeningClaims.F r)
    (AspisRefine.HonestOpeningClaims.F0 r) gamma kappa alpha0 alpha1
'AspisRefine.HonestOpeningFolds.coefficient_checks' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestOpeningFolds.first_fold : ∀ (m : AspisRefine.HonestOpeningClaims.Coeffs)
  (gamma alpha0 : AspisWideTower.WideExact),
  Eq.{1}
    (AspisR1.FirstFold.foldWord alpha0
      (AspisWide.InitialEncoder.exactInitialEncoder (AspisRefine.HonestOpeningClaims.batch m gamma)))
    (AspisRefine.HonestOpeningFolds.V m gamma alpha0)
'AspisRefine.HonestOpeningFolds.first_fold' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
@AspisRefine.HonestSecondFold.secondEncoderLinear_eq_eval : ∀ {K : Type} [inst : Field.{0} K] [Fintype.{0} K]
  [DecidableEq.{1} K] [inst_3 : Algebra.{0, 0} (ZMod AspisCircleGroupOrder.P) K]
  (a : AspisR1.SecondFoldRestoration.SmallMessage K) (i : Fin 65536),
  Eq.{1} (AspisRefine.HonestSecondFold.secondEncoderLinear a i)
    (Polynomial.eval.{0}
      ((algebraMap.{0, 0} (ZMod AspisCircleGroupOrder.P) K) (AspisV5FriReleasedLineGeometry.storedLine16X i))
      (AspisV5FriConcreteEncoderApplicability.naturalCoefficientPolynomial.{0} a))
'AspisRefine.HonestSecondFold.secondEncoderLinear_eq_eval' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
@AspisRefine.HonestSecondFold.exactFinal_join_radix4 : ∀ {K : Type} [inst : Field.{0} K] [inst_1 : Fintype.{0} K]
  [inst_2 : DecidableEq.{1} K] [inst_3 : Algebra.{0, 0} (ZMod AspisCircleGroupOrder.P) K]
  (b : Fin 4 → AspisR1.SecondFoldRestoration.SmallMessage K) (k : Fin 262144),
  Eq.{1} (AspisWide.FinalEncoder.exactFinalEncoder (AspisR1.SecondFoldRestoration.join b) k)
    (AspisV5FriConcreteEncoderCommutation.radix4Evaluate.{0}
      (AspisR1.SecondFoldRestoration.x0 (AspisV5FriConcreteEncoderCommutation.parentIndex k))
      (AspisR1.SecondFoldRestoration.x1 (AspisV5FriConcreteEncoderCommutation.parentIndex k))
      (AspisR1.SecondFoldRestoration.x2 (AspisV5FriConcreteEncoderCommutation.parentIndex k))
      (fun s =>
        AspisRefine.HonestSecondFold.secondEncoderLinear (b s) (AspisV5FriConcreteEncoderCommutation.parentIndex k))
      (AspisV5FriConcreteEncoderCommutation.slotIndex k))
'AspisRefine.HonestSecondFold.exactFinal_join_radix4' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
@AspisRefine.HonestSecondFold.encoded_channels : ∀ {K : Type} [inst : Field.{0} K] [inst_1 : Fintype.{0} K]
  [inst_2 : DecidableEq.{1} K] [inst_3 : Algebra.{0, 0} (ZMod AspisCircleGroupOrder.P) K] (q : Fin 256 → K) (s : Fin 4)
  (i : Fin 65536),
  Eq.{1} (AspisR1.SecondFoldRestoration.channels (AspisWide.FinalEncoder.exactFinalEncoder q) s i)
    (AspisR1.ConcreteProjection.secondEncoder ((AspisV5FriConcreteEncoderCommutation.coefficientLane.{0} 64 s) q) i)
'AspisRefine.HonestSecondFold.encoded_channels' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
@AspisRefine.HonestSecondFold.fold_encoded : ∀ {K : Type} [inst : Field.{0} K] [inst_1 : Fintype.{0} K]
  [inst_2 : DecidableEq.{1} K] [inst_3 : Algebra.{0, 0} (ZMod AspisCircleGroupOrder.P) K] (q : Fin 256 → K) (alpha : K),
  Eq.{1} (AspisR1.SecondFoldRestoration.foldWord alpha (AspisWide.FinalEncoder.exactFinalEncoder q))
    (AspisR1.ConcreteProjection.secondEncoder (AspisR1.RoundPairing.primalFold.{0} alpha q))
'AspisRefine.HonestSecondFold.fold_encoded' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
@AspisRefine.HonestOpeningMatches.batched_encoded : ∀ {K : Type} [inst : Field.{0} K] [Fintype.{0} K]
  [DecidableEq.{1} K] [inst_3 : Algebra.{0, 0} (ZMod AspisCircleGroupOrder.P) K]
  (q : Fin 29 → AspisPool.AlgorithmicCircleDecoderV7.InitialMessage.{0} K) (gamma : K),
  Eq.{1} (AspisR1.TwoFoldExtraction.batchedWord (fun c => AspisWide.InitialEncoder.exactInitialEncoder (q c)) gamma)
    (AspisWide.InitialEncoder.exactInitialEncoder (AspisR1.JointFunctionalBinding.batch.{0, 0} gamma q))
'AspisRefine.HonestOpeningMatches.batched_encoded' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
@AspisRefine.HonestOpeningMatches.second_matching : ∀ {K : Type} [inst : Field.{0} K] [inst_1 : Fintype.{0} K]
  [inst_2 : DecidableEq.{1} K] [inst_3 : Algebra.{0, 0} (ZMod AspisCircleGroupOrder.P) K] (q : Fin 256 → K) (alpha : K)
  (i : Fin 65536),
  Eq.{1}
    (AspisV5FriDegreeThreeCorrelatedAgreement.curveValue.{0, 0}
      (AspisR1.SecondFoldRestoration.channels (AspisWide.FinalEncoder.exactFinalEncoder q)) alpha i)
    (AspisR1.ConcreteProjection.secondEncoder (AspisR1.RoundPairing.primalFold.{0} alpha q) i)
'AspisRefine.HonestOpeningMatches.second_matching' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestOpeningMatches.match_first : ∀ (m : AspisRefine.HonestOpeningClaims.Coeffs)
  (r : AspisRefine.HonestOpeningClaims.Rows) (gamma kappa alpha0 alpha1 : AspisWideTower.WideExact)
  (root : AspisV8R19.SourceDuplexStep.State) (i : Fin 262144),
  AspisR1.MatchingSupport.match0 (AspisRefine.HonestOpeningMatches.matching m r gamma kappa alpha0 alpha1 root) i
'AspisRefine.HonestOpeningMatches.match_first' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestOpeningMatches.match_second : ∀ (m : AspisRefine.HonestOpeningClaims.Coeffs)
  (r : AspisRefine.HonestOpeningClaims.Rows) (gamma kappa alpha0 alpha1 : AspisWideTower.WideExact)
  (root : AspisV8R19.SourceDuplexStep.State) (i : Fin 262144),
  AspisR1.MatchingSupport.match1 (AspisRefine.HonestOpeningMatches.matching m r gamma kappa alpha0 alpha1 root) i
'AspisRefine.HonestOpeningMatches.match_second' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestOpeningMatches.pairing : ∀ (m : AspisRefine.HonestOpeningClaims.Coeffs)
  (r : AspisRefine.HonestOpeningClaims.Rows) (gamma kappa alpha0 alpha1 : AspisWideTower.WideExact)
  (root : AspisV8R19.SourceDuplexStep.State),
  AspisR1.MatchingSupport.AcceptedPairing (AspisRefine.HonestOpeningMatches.matching m r gamma kappa alpha0 alpha1 root)
'AspisRefine.HonestOpeningMatches.pairing' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
@AspisRefine.HonestOpeningAlpha.alpha_ofFn : ∀ {K : Type} [inst : Field.{0} K] [Fintype.{0} K] [DecidableEq.{1} K]
  [Algebra.{0, 0} (ZMod AspisCircleGroupOrder.P) K] (ch : Fin 25 → K) (j : Fin 10),
  Eq.{1} (AspisR1.SelectedOpeningFunctionals.alpha (List.ofFn.{0} ch) j) (ch ⟨HAdd.hAdd.{0, 0, 0} 15 ↑j, ⋯⟩)
'AspisRefine.HonestOpeningAlpha.alpha_ofFn' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestOpeningAlpha.low_alpha : ∀ (a : Fin 10 → AspisR1.SemanticCoefficientCodec.LowWide),
  Eq.{1}
    (AspisR1.SelectedOpeningFunctionals.alpha
      (List.map.{0, 0} Subtype.val.{1} (List.ofFn.{0} (AspisRefine.HonestOpeningAlpha.lowPrefix a))))
    fun j => ↑(a j)
'AspisRefine.HonestOpeningAlpha.low_alpha' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestOpeningAlpha.actual_alpha : ∀ (lam chi : AspisWideTower.WideExact)
  (zc : Fin 10 → AspisWideTower.WideExact) (a : Fin 10 → AspisR1.SemanticCoefficientCodec.LowWide),
  Eq.{1}
    (AspisR1.SelectedOpeningFunctionals.alpha
      (List.ofFn.{0} (AspisRefine.HonestSelectedSerialized.challenges lam chi zc a)))
    fun j => ↑(a j)
'AspisRefine.HonestOpeningAlpha.actual_alpha' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestOpeningAlpha.functionals_actual : ∀ (lam chi : AspisWideTower.WideExact)
  (zc : Fin 10 → AspisWideTower.WideExact) (a : Fin 10 → AspisR1.SemanticCoefficientCodec.LowWide)
  (z0 z1 : AspisWideTower.WideExact),
  Eq.{1}
      (AspisRefine.HonestOpeningClaims.F
        (AspisRefine.HonestOpeningRows.rows (List.ofFn.{0} (AspisRefine.HonestOpeningAlpha.lowPrefix a)) z0 z1))
      (AspisR1.SelectedOpeningFunctionals.functionals
        (List.ofFn.{0} (AspisRefine.HonestSelectedSerialized.challenges lam chi zc a))
        (AspisRefine.HonestOpeningRows.circles z0 z1)) ∧
    Eq.{1}
      (AspisRefine.HonestOpeningClaims.F0
        (AspisRefine.HonestOpeningRows.rows (List.ofFn.{0} (AspisRefine.HonestOpeningAlpha.lowPrefix a)) z0 z1))
      (AspisR1.SelectedOpeningFunctionals.rawBase
        (List.ofFn.{0} (AspisRefine.HonestSelectedSerialized.challenges lam chi zc a))
        (AspisRefine.HonestOpeningRows.circles z0 z1))
'AspisRefine.HonestOpeningAlpha.functionals_actual' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
@AspisRefine.HonestFinalSumcheck.quadratic_reconstruct : ∀ {E : Type} [inst : Field.{0} E] (p : Polynomial.{0} E),
  LE.le.{0} (Polynomial.natDegree.{0} p) 2 →
    Eq.{1}
      (AspisFuture.StageD.proverPoly (HAdd.hAdd.{0, 0, 0} (Polynomial.eval.{0} 0 p) (Polynomial.eval.{0} 1 p))
        ((Polynomial.coeff.{0} p) 0) ((Polynomial.coeff.{0} p) 2))
      p
'AspisRefine.HonestFinalSumcheck.quadratic_reconstruct' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
@AspisRefine.HonestFinalSumcheck.rounds_length : ∀ {K E : Type} [inst : Field.{0} K] [inst_1 : Field.{0} E]
  (iota : RingHom.{0, 0} K E) (rs : List.{0} K) (f u : ℕ → E),
  Eq.{1} (List.length.{0} (AspisRefine.HonestFinalSumcheck.rounds iota rs f u)) (List.length.{0} rs)
'AspisRefine.HonestFinalSumcheck.rounds_length' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
@AspisRefine.HonestFinalSumcheck.challenges_read : ∀ {K E : Type} [inst : Field.{0} K] [inst_1 : Field.{0} E]
  (iota : RingHom.{0, 0} K E) (rs : List.{0} K) (f u : ℕ → E),
  Eq.{1} (List.map.{0, 0} Prod.fst.{0, 0} (AspisRefine.HonestFinalSumcheck.rounds iota rs f u)) rs
'AspisRefine.HonestFinalSumcheck.challenges_read' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
@AspisRefine.HonestFinalSumcheck.honest_final : ∀ {K E : Type} [inst : Field.{0} K] [inst_1 : Field.{0} E]
  (iota : RingHom.{0, 0} K E) (rs : List.{0} K) (f u : ℕ → E),
  Eq.{1}
    (AspisFuture.StageD.finalClaim iota (AspisRefine.HonestFinalSumcheck.rounds iota rs f u)
      (∑ j ∈ Finset.range (HPow.hPow.{0, 0, 0} 2 (List.length.{0} rs)), HMul.hMul.{0, 0, 0} (f j) (u j)))
    (HMul.hMul.{0, 0, 0} (AspisFuture.StageD.foldAll iota rs f 0) (AspisFuture.StageD.foldAll iota rs u 0))
'AspisRefine.HonestFinalSumcheck.honest_final' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
@AspisRefine.HonestOpeningFinalChecks.first_batch_of_matching : ∀ {K E : Type} [inst : Field.{0} K]
  [inst_1 : Field.{0} E] [inst_2 : Fintype.{0} E] [inst_3 : DecidableEq.{1} E]
  [inst_4 : Algebra.{0, 0} (ZMod AspisCircleGroupOrder.P) E] (iota : RingHom.{0, 0} K E) (rho : K)
  (d : AspisR1.MatchingSupport.Data E) (q : Fin 22 → Fin 262144),
  (∀ (i : Fin 22), AspisR1.MatchingSupport.match0 d (q i)) → AspisAcceptance.FirstBatch iota rho d q
'AspisRefine.HonestOpeningFinalChecks.first_batch_of_matching' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
@AspisRefine.HonestOpeningFinalChecks.query_claim_of_matching : ∀ {K E : Type} [inst : Field.{0} K] [Fintype.{0} K]
  [inst_2 : Field.{0} E] [inst_3 : Fintype.{0} E] [inst_4 : DecidableEq.{1} E]
  [inst_5 : Algebra.{0, 0} (ZMod AspisCircleGroupOrder.P) E] [inst_6 : Algebra.{0, 0} (ZMod AspisCircleGroupOrder.P) K]
  (iota : RingHom.{0, 0} K E) (rho : K) (d : AspisR1.MatchingSupport.Data E) (q : Fin 22 → Fin 262144),
  (∀ (i : Fin 22), AspisR1.MatchingSupport.match1 d (q i)) →
    Eq.{1} (AspisAcceptance.Swg iota d q rho)
      (AspisFuture.StageD.rhs2Of iota rho (AspisR1.QueryResidualBridge.values d q))
'AspisRefine.HonestOpeningFinalChecks.query_claim_of_matching' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
@AspisRefine.HonestOpeningFinalChecks.initial_sum : ∀ {K E : Type} [inst : Field.{0} K] [inst_1 : Field.{0} E]
  [inst_2 : Fintype.{0} E] [inst_3 : DecidableEq.{1} E] [inst_4 : Algebra.{0, 0} (ZMod AspisCircleGroupOrder.P) E]
  [inst_5 : Algebra.{0, 0} (ZMod AspisCircleGroupOrder.P) K] (iota : RingHom.{0, 0} K E)
  (d : AspisR1.MatchingSupport.Data E) (q : Fin 22 → Fin 262144) (rho lam : K),
  Eq.{1}
    (∑ j ∈ Finset.range 64,
      HMul.hMul.{0, 0, 0} (AspisAcceptance.natVec d.f j) (AspisAcceptance.uvecg iota d q rho lam j))
    (AspisAcceptance.claim0 iota (AspisAcceptance.SWg d) (AspisAcceptance.Swg iota d q rho) lam)
'AspisRefine.HonestOpeningFinalChecks.initial_sum' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
@AspisRefine.HonestOpeningFinalChecks.rounds6_length : ∀ {K E : Type} [inst : Field.{0} K] [inst_1 : Field.{0} E]
  [inst_2 : Fintype.{0} E] [inst_3 : DecidableEq.{1} E] [inst_4 : Algebra.{0, 0} (ZMod AspisCircleGroupOrder.P) E]
  [inst_5 : Algebra.{0, 0} (ZMod AspisCircleGroupOrder.P) K] (iota : RingHom.{0, 0} K E) (ch : Fin 6 → K)
  (d : AspisR1.MatchingSupport.Data E) (q : Fin 22 → Fin 262144) (rho lam : K),
  Eq.{1} (List.length.{0} (AspisRefine.HonestOpeningFinalChecks.rounds6 iota ch d q rho lam)) 6
'AspisRefine.HonestOpeningFinalChecks.rounds6_length' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
@AspisRefine.HonestOpeningFinalChecks.true_sums_final : ∀ {K E : Type} [inst : Field.{0} K] [Fintype.{0} K]
  [inst_2 : Field.{0} E] [inst_3 : Fintype.{0} E] [inst_4 : DecidableEq.{1} E]
  [inst_5 : Algebra.{0, 0} (ZMod AspisCircleGroupOrder.P) E] [inst_6 : Algebra.{0, 0} (ZMod AspisCircleGroupOrder.P) K]
  (iota : RingHom.{0, 0} K E) (ch : Fin 6 → K) (d : AspisR1.MatchingSupport.Data E) (q : Fin 22 → Fin 262144)
  (rho lam : K),
  AspisAcceptance.FinalCheck iota (AspisRefine.HonestOpeningFinalChecks.rounds6 iota ch d q rho lam)
    (AspisAcceptance.SWg d) (AspisAcceptance.Swg iota d q rho) lam rho d q
'AspisRefine.HonestOpeningFinalChecks.true_sums_final' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
@AspisRefine.HonestOpeningFinalChecks.actual_claims_final : ∀ {K E : Type} [inst : Field.{0} K] [Fintype.{0} K]
  [inst_2 : Field.{0} E] [inst_3 : Fintype.{0} E] [inst_4 : DecidableEq.{1} E]
  [inst_5 : Algebra.{0, 0} (ZMod AspisCircleGroupOrder.P) E] [inst_6 : Algebra.{0, 0} (ZMod AspisCircleGroupOrder.P) K]
  (iota : RingHom.{0, 0} K E) (ch : Fin 6 → K) (d : AspisR1.MatchingSupport.Data E) (q : Fin 22 → Fin 262144)
  (rho lam : K),
  AspisR1.MatchingSupport.AcceptedPairing d →
    (∀ (i : Fin 22), AspisR1.MatchingSupport.match1 d (q i)) →
      AspisAcceptance.FinalCheck iota (AspisRefine.HonestOpeningFinalChecks.rounds6 iota ch d q rho lam)
        (Polynomial.eval.{0} d.alpha1 d.p1)
        (AspisFuture.StageD.rhs2Of iota rho (AspisR1.QueryResidualBridge.values d q)) lam rho d q
'AspisRefine.HonestOpeningFinalChecks.actual_claims_final' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
AspisRefine.HonestOpeningFinalChecks.constructed_checks : ∀ (m : AspisRefine.HonestOpeningClaims.Coeffs)
  (r : AspisRefine.HonestOpeningClaims.Rows) (gamma kappa alpha0 alpha1 : AspisWideTower.WideExact)
  (root : AspisV8R19.SourceDuplexStep.State) (q : Fin 22 → Fin 262144) (rho lam : AspisV8R15.ExactTowerBase.QM31Exact)
  (ch : Fin 6 → AspisV8R15.ExactTowerBase.QM31Exact),
  have d := AspisRefine.HonestOpeningMatches.matching m r gamma kappa alpha0 alpha1 root;
  AspisAcceptance.FirstBatch (algebraMap.{0, 0} AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact) rho d q ∧
    Eq.{1}
        (List.length.{0}
          (AspisRefine.HonestOpeningFinalChecks.rounds6
            (algebraMap.{0, 0} AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact) ch d q rho lam))
        6 ∧
      AspisAcceptance.FinalCheck (algebraMap.{0, 0} AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact)
        (AspisRefine.HonestOpeningFinalChecks.rounds6
          (algebraMap.{0, 0} AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact) ch d q rho lam)
        (Polynomial.eval.{0} d.alpha1 d.p1)
        (AspisFuture.StageD.rhs2Of (algebraMap.{0, 0} AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact) rho
          (AspisR1.QueryResidualBridge.values d q))
        lam rho d q
'AspisRefine.HonestOpeningFinalChecks.constructed_checks' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
AspisRefine.HonestOpeningConstruction.tuple_read : ∀ (d : AspisRefine.HonestSpend.Data),
  Eq.{1} (AspisRefine.HonestOpeningClaims.tuple (AspisRefine.HonestOpeningConstruction.coeffs d)) fun c i =>
    AspisR1.ExactBaseProjection.embed (AspisRefine.HonestCommittedWords.coeffs d AspisR1.rowEquiv c i)
'AspisRefine.HonestOpeningConstruction.tuple_read' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestOpeningConstruction.word_read : ∀ (d : AspisRefine.HonestSpend.Data),
  Eq.{1}
    (fun c =>
      AspisWide.InitialEncoder.exactInitialEncoder
        (AspisRefine.HonestOpeningClaims.tuple (AspisRefine.HonestOpeningConstruction.coeffs d) c))
    (AspisRefine.HonestCommittedWords.word d AspisR1.rowEquiv)
'AspisRefine.HonestOpeningConstruction.word_read' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
@AspisRefine.HonestOpeningConstruction.point_functional : ∀ {K : Type} [inst : Field.{0} K] [Fintype.{0} K]
  [DecidableEq.{1} K] [Algebra.{0, 0} (ZMod AspisCircleGroupOrder.P) K] (m : Fin 29 → Fin 1024 → K) (a : Fin 10 → K)
  (extra : Fin 1024 → K) (circle : Fin 2 → Fin 1024 → K) (j : Fin 3) (l : Fin 29),
  Eq.{1}
    ((AspisR1.RawFunctionalWeights.rawFunctionals (RingHom.id.{0} K)
        (AspisR1.SemanticOpening.rows R0P.copyInactiveRows (AspisR1.SemanticTransport.points a) extra circle) ⟨↑j, ⋯⟩)
      (m l))
    (R0P.SemSource.honestClaims (R0P.SemSource.rowsOf AspisR1.rowEquiv m) a j l)
'AspisRefine.HonestOpeningConstruction.point_functional' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
@AspisRefine.HonestOpeningConstruction.extra_functional : ∀ {K : Type} [inst : Field.{0} K] [Fintype.{0} K]
  [DecidableEq.{1} K] [Algebra.{0, 0} (ZMod AspisCircleGroupOrder.P) K] (m : Fin 29 → Fin 1024 → K) (a : Fin 10 → K)
  (circle : Fin 2 → Fin 1024 → K) (l : Fin 29),
  Eq.{1}
    ((AspisR1.RawFunctionalWeights.rawFunctionals (RingHom.id.{0} K)
        (AspisR1.SemanticOpening.rows R0P.copyInactiveRows (AspisR1.SemanticTransport.points a)
          (R0P.SemSource.libraWeight a) circle)
        3)
      (m l))
    (R0P.Mask.honestExtra AspisR1.rowEquiv (R0P.SemSource.rowsOf AspisR1.rowEquiv m) a l)
'AspisRefine.HonestOpeningConstruction.extra_functional' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
AspisRefine.HonestOpeningConstruction.honest_claims : ∀ (d : AspisRefine.HonestSpend.Data)
  (cs : List.{0} AspisR1.SemanticCoefficientCodec.LowWide) (z0 z1 gamma kappa alpha0 alpha1 : AspisWideTower.WideExact)
  (root : AspisV8R19.SourceDuplexStep.State) (j : Fin 6) (l : Fin 29),
  Eq.{1}
    (AspisR1.SelectedOpeningClaims.Y
      (AspisRefine.HonestOpeningConstruction.data d cs z0 z1 gamma kappa alpha0 alpha1 root).row25
      (AspisRefine.HonestOpeningConstruction.data d cs z0 z1 gamma kappa alpha0 alpha1 root).row26
      (AspisRefine.HonestOpeningConstruction.data d cs z0 z1 gamma kappa alpha0 alpha1 root).row27 j l)
    ((AspisR1.SelectedOpeningFunctionals.functionals (List.map.{0, 0} Subtype.val.{1} cs)
        (AspisRefine.HonestOpeningRows.circles z0 z1) j)
      (AspisRefine.HonestOpeningClaims.tuple (AspisRefine.HonestOpeningConstruction.coeffs d) l))
'AspisRefine.HonestOpeningConstruction.honest_claims' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestOpeningConstruction.honest_point_claims : ∀ (d : AspisRefine.HonestSpend.Data)
  (cs : List.{0} AspisR1.SemanticCoefficientCodec.LowWide) (z0 z1 gamma kappa alpha0 alpha1 : AspisWideTower.WideExact)
  (root : AspisV8R19.SourceDuplexStep.State) (j : Fin 3) (l : Fin 29),
  Eq.{1}
    (AspisR1.SelectedOpeningClaims.Y
      (AspisRefine.HonestOpeningConstruction.data d cs z0 z1 gamma kappa alpha0 alpha1 root).row25
      (AspisRefine.HonestOpeningConstruction.data d cs z0 z1 gamma kappa alpha0 alpha1 root).row26
      (AspisRefine.HonestOpeningConstruction.data d cs z0 z1 gamma kappa alpha0 alpha1 root).row27 ⟨↑j, ⋯⟩ l)
    (R0P.SemSource.honestClaims
      (R0P.SemSource.rowsOf AspisR1.rowEquiv
        (AspisRefine.HonestOpeningClaims.tuple (AspisRefine.HonestOpeningConstruction.coeffs d)))
      (AspisR1.SelectedOpeningFunctionals.alpha (List.map.{0, 0} Subtype.val.{1} cs)) j l)
'AspisRefine.HonestOpeningConstruction.honest_point_claims' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
AspisRefine.HonestOpeningConstruction.honest_extra_claims : ∀ (d : AspisRefine.HonestSpend.Data)
  (cs : List.{0} AspisR1.SemanticCoefficientCodec.LowWide) (z0 z1 gamma kappa alpha0 alpha1 : AspisWideTower.WideExact)
  (root : AspisV8R19.SourceDuplexStep.State) (l : Fin 29),
  Eq.{1}
    (AspisR1.SelectedOpeningClaims.Y
      (AspisRefine.HonestOpeningConstruction.data d cs z0 z1 gamma kappa alpha0 alpha1 root).row25
      (AspisRefine.HonestOpeningConstruction.data d cs z0 z1 gamma kappa alpha0 alpha1 root).row26
      (AspisRefine.HonestOpeningConstruction.data d cs z0 z1 gamma kappa alpha0 alpha1 root).row27 3 l)
    (R0P.Mask.honestExtra AspisR1.rowEquiv
      (R0P.SemSource.rowsOf AspisR1.rowEquiv
        (AspisRefine.HonestOpeningClaims.tuple (AspisRefine.HonestOpeningConstruction.coeffs d)))
      (AspisR1.SelectedOpeningFunctionals.alpha (List.map.{0, 0} Subtype.val.{1} cs)) l)
'AspisRefine.HonestOpeningConstruction.honest_extra_claims' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
AspisRefine.HonestOpeningConstruction.honest_pairing : ∀ (d : AspisRefine.HonestSpend.Data)
  (cs : List.{0} AspisR1.SemanticCoefficientCodec.LowWide) (z0 z1 gamma kappa alpha0 alpha1 : AspisWideTower.WideExact)
  (root : AspisV8R19.SourceDuplexStep.State),
  AspisR1.MatchingSupport.AcceptedPairing
    (AspisRefine.HonestOpeningMatches.matching (AspisRefine.HonestOpeningConstruction.coeffs d)
      (AspisRefine.HonestOpeningRows.rows cs z0 z1) gamma kappa alpha0 alpha1 root)
'AspisRefine.HonestOpeningConstruction.honest_pairing' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
AspisRefine.HonestOpeningConstruction.selected_claims : ∀ (d : AspisRefine.HonestSpend.Data)
  (lam chi : AspisWideTower.WideExact) (zc : Fin 10 → AspisWideTower.WideExact)
  (a : Fin 10 → AspisR1.SemanticCoefficientCodec.LowWide) (z0 z1 gamma kappa alpha0 alpha1 : AspisWideTower.WideExact)
  (root : AspisV8R19.SourceDuplexStep.State) (j : Fin 6) (l : Fin 29),
  Eq.{1}
    (AspisR1.SelectedOpeningClaims.Y
      (AspisRefine.HonestOpeningConstruction.data d (List.ofFn.{0} (AspisRefine.HonestOpeningAlpha.lowPrefix a)) z0 z1
          gamma kappa alpha0 alpha1 root).row25
      (AspisRefine.HonestOpeningConstruction.data d (List.ofFn.{0} (AspisRefine.HonestOpeningAlpha.lowPrefix a)) z0 z1
          gamma kappa alpha0 alpha1 root).row26
      (AspisRefine.HonestOpeningConstruction.data d (List.ofFn.{0} (AspisRefine.HonestOpeningAlpha.lowPrefix a)) z0 z1
          gamma kappa alpha0 alpha1 root).row27
      j l)
    ((AspisR1.SelectedOpeningFunctionals.functionals
        (List.ofFn.{0} (AspisRefine.HonestSelectedSerialized.challenges lam chi zc a))
        (AspisRefine.HonestOpeningRows.circles z0 z1) j)
      (AspisRefine.HonestOpeningClaims.tuple (AspisRefine.HonestOpeningConstruction.coeffs d) l))
'AspisRefine.HonestOpeningConstruction.selected_claims' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
AspisRefine.HonestOpeningConstruction.honest_fold_joins : ∀ (d : AspisRefine.HonestSpend.Data)
  (cs : List.{0} AspisR1.SemanticCoefficientCodec.LowWide) (z0 z1 gamma kappa alpha0 alpha1 : AspisWideTower.WideExact)
  (root : AspisV8R19.SourceDuplexStep.State) (i : Fin 262144),
  AspisR1.MatchingSupport.match0
      (AspisRefine.HonestOpeningMatches.matching (AspisRefine.HonestOpeningConstruction.coeffs d)
        (AspisRefine.HonestOpeningRows.rows cs z0 z1) gamma kappa alpha0 alpha1 root)
      i ∧
    AspisR1.MatchingSupport.match1
      (AspisRefine.HonestOpeningMatches.matching (AspisRefine.HonestOpeningConstruction.coeffs d)
        (AspisRefine.HonestOpeningRows.rows cs z0 z1) gamma kappa alpha0 alpha1 root)
      i
'AspisRefine.HonestOpeningConstruction.honest_fold_joins' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
AspisRefine.HonestOpeningConstruction.honest_final_checks : ∀ (d : AspisRefine.HonestSpend.Data)
  (cs : List.{0} AspisR1.SemanticCoefficientCodec.LowWide) (z0 z1 gamma kappa alpha0 alpha1 : AspisWideTower.WideExact)
  (root : AspisV8R19.SourceDuplexStep.State) (q : Fin 22 → Fin 262144) (rho lam : AspisV8R15.ExactTowerBase.QM31Exact)
  (ch : Fin 6 → AspisV8R15.ExactTowerBase.QM31Exact),
  have dd :=
    AspisRefine.HonestOpeningMatches.matching (AspisRefine.HonestOpeningConstruction.coeffs d)
      (AspisRefine.HonestOpeningRows.rows cs z0 z1) gamma kappa alpha0 alpha1 root;
  AspisAcceptance.FirstBatch (algebraMap.{0, 0} AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact) rho dd q ∧
    Eq.{1}
        (List.length.{0}
          (AspisRefine.HonestOpeningFinalChecks.rounds6
            (algebraMap.{0, 0} AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact) ch dd q rho lam))
        6 ∧
      AspisAcceptance.FinalCheck (algebraMap.{0, 0} AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact)
        (AspisRefine.HonestOpeningFinalChecks.rounds6
          (algebraMap.{0, 0} AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact) ch dd q rho lam)
        (Polynomial.eval.{0} dd.alpha1 dd.p1)
        (AspisFuture.StageD.rhs2Of (algebraMap.{0, 0} AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact) rho
          (AspisR1.QueryResidualBridge.values dd q))
        lam rho dd q
'AspisRefine.HonestOpeningConstruction.honest_final_checks' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
AspisRefine.HonestOpeningConstruction.honest_opening_rows_read : ∀ (d : AspisRefine.HonestSpend.Data)
  (cs : List.{0} AspisR1.SemanticCoefficientCodec.LowWide) (z0 z1 gamma kappa alpha0 alpha1 : AspisWideTower.WideExact)
  (root initialRoot : AspisV8R19.SourceDuplexStep.State) (p : AspisR1.SemanticPrefixCodec.Full)
  (semanticCh : Fin 25 → AspisWideTower.WideExact) (states : Fin 25 → AspisV8R19.SourceDuplexStep.State)
  (ch : Fin 6 → AspisR1.LiteralTranscript.Challenge),
  have opening :=
    AspisRefine.HonestOpeningConstruction.readerData
      (AspisRefine.HonestOpeningConstruction.data d cs z0 z1 gamma kappa alpha0 alpha1 root);
  Eq.{1}
    (AspisR1.LiteralOpeningStages.readSecond
      (AspisRefine.HonestOpeningReader.rows
        (AspisRefine.HonestSemanticReader.messages p initialRoot
          (AspisRefine.HonestCommittedWords.c1 d AspisR1.rowEquiv)
          (AspisRefine.HonestCommittedWords.c2 d AspisR1.rowEquiv) semanticCh states)
        opening (AspisRefine.HonestOpeningFolds.V (AspisRefine.HonestOpeningConstruction.coeffs d) gamma alpha0) ch))
    (some.{0}
      { row25 := opening.row25, row26 := opening.row26, row27 := opening.row27, row28 := opening.row28,
        row29 := opening.row29, row30 := opening.row30 })
'AspisRefine.HonestOpeningConstruction.honest_opening_rows_read' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
AspisRefine.HonestMerkleTree.fromLeaves_read : ∀ (n : ℕ)
  (leaves : (Fin n → Fin 2) → List.{0} AspisR1.BinMerkle32Path.Byte) (r : Fin n → Fin 2),
  Eq.{1} (AspisRefine.HonestMerkleTree.leafAt (AspisRefine.HonestMerkleTree.fromLeaves n leaves) r) (leaves r)
'AspisRefine.HonestMerkleTree.fromLeaves_read' depends on axioms: [propext, Quot.sound.{u}]
AspisRefine.HonestMerkleTree.fold_append : ∀
  (hash : List.{0} AspisR1.BinMerkle32Path.Byte → AspisR1.BinMerkle32Path.Digest) {a b : List.{0} (Fin 2)}
  (p : AspisR1.BinMerkle32Path.Path a) (q : AspisR1.BinMerkle32Path.Path b) (d : AspisR1.BinMerkle32Path.Digest),
  Eq.{1} (AspisR1.BinMerkle32Path.foldPath hash (AspisRefine.HonestMerkleTree.appendPath p q) d)
    (AspisR1.BinMerkle32Path.foldPath hash q (AspisR1.BinMerkle32Path.foldPath hash p d))
'AspisRefine.HonestMerkleTree.fold_append' depends on axioms: [propext, Quot.sound.{u}]
AspisRefine.HonestMerkleTree.path_root : ∀
  (hash : List.{0} AspisR1.BinMerkle32Path.Byte → AspisR1.BinMerkle32Path.Digest) {n : ℕ}
  (t : AspisRefine.HonestMerkleTree.Tree n) (r : Fin n → Fin 2),
  Eq.{1}
    (AspisR1.BinMerkle32Path.foldPath hash (AspisRefine.HonestMerkleTree.path hash t r)
      (hash (AspisRefine.HonestMerkleTree.leafAt t r)))
    (AspisRefine.HonestMerkleTree.root hash t)
'AspisRefine.HonestMerkleTree.path_root' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
@AspisRefine.HonestMerkleTree.slots_length : ∀ {n : ℕ} (r : Fin n → Fin 2),
  Eq.{1} (List.length.{0} (AspisRefine.HonestMerkleTree.slots r)) n
'AspisRefine.HonestMerkleTree.slots_length' depends on axioms: [propext]
AspisRefine.HonestMerkleTree.honest_program : ∀
  (hash : List.{0} AspisR1.BinMerkle32Path.Byte → AspisR1.BinMerkle32Path.Digest) {n : ℕ}
  (t : AspisRefine.HonestMerkleTree.Tree n) (r : Fin n → Fin 2),
  Eq.{1}
    (AspisV8R19.MemoizedProgramLaw.eval hash
        (AspisR1.BinMerkleProgram.leafProgram (AspisRefine.HonestMerkleTree.path hash t r)
          (AspisRefine.HonestMerkleTree.leafAt t r))).2
    (AspisRefine.HonestMerkleTree.root hash t)
'AspisRefine.HonestMerkleTree.honest_program' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisRefine.HonestMerkleTree.depth18_program : ∀
  (hash : List.{0} AspisR1.BinMerkle32Path.Byte → AspisR1.BinMerkle32Path.Digest)
  (leaves : (Fin 18 → Fin 2) → List.{0} AspisR1.BinMerkle32Path.Byte) (r : Fin 18 → Fin 2),
  Eq.{1} (List.length.{0} (AspisRefine.HonestMerkleTree.slots r)) 18 ∧
    Eq.{1}
      (AspisV8R19.MemoizedProgramLaw.eval hash
          (AspisR1.BinMerkleProgram.leafProgram
            (AspisRefine.HonestMerkleTree.path hash (AspisRefine.HonestMerkleTree.fromLeaves 18 leaves) r)
            (leaves r))).2
      (AspisRefine.HonestMerkleTree.root hash (AspisRefine.HonestMerkleTree.fromLeaves 18 leaves))
'AspisRefine.HonestMerkleTree.depth18_program' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]

```
