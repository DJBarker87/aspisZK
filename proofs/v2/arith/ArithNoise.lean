import ArithMaskStream
import B12P15FreeDisjoint
noncomputable section
namespace V2.Coupling.Fifteen.Arith
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3 V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign.Seeded.Online Wire Wire.Joint V2.MultiRho3 V2.Coupling.R3.FieldOrder
open aspis_statement.pool_v1.f5w24_trace aspis_core.state_only_hiding
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 700000

local notation "e₀" => Cost2.v2EquivF_comp

/-! ### 1. Running-counter bridge for the 8,246 free-cell noise stream -/

private theorem sameScan (n : ℕ) (x : Fin n → Fin (2 ^ 31)) :
    ZK.Hybrid.Lazy.PrivateDraws.first (ZK.draw ZK.Hybrid.Lazy.PrivateDraws.baseEquiv) n x =
      PrivateDraws.first (ZK3.draw PrivateDraws.baseEquiv) n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ZK.Hybrid.Lazy.PrivateDraws.first, PrivateDraws.first, ih]
    rfl

theorem lowRead_noise (d : Digest) :
    firstBlockDraw (fun _ => block d) (block d) 0 = Stopping3.first8Digest d := by
  have h : blockLowWords (block d) = fun j : Fin 8 =>
      (⟨((PrivateDraws.limbs32 d) j).val % 2 ^ 31, Nat.mod_lt _ (by decide)⟩ : Fin (2 ^ 31)) := by
    funext j
    apply Fin.ext
    simp only [blockLowWords]
    rw [← limbs32_word, roundtrip]; rfl
  simp only [firstBlockDraw, h]
  exact sameScan _ _

def noiseTape (H : MultiRho3.Hash) (a : Block) (k : ℕ) {L : ℕ} (j : Fin L) : Digest :=
  H (traceNoiseKey a (k + j.val))

theorem noise_counterLaw (H : MultiRho3.Hash) (a : Block) (n L : ℕ) (hl : 2 * n ≤ L) (k : ℕ) :
    (rustRunningSeq (block ∘ H) a n k).map Prod.fst =
      (Stopping3.rustRunningTape n L hl (noiseTape H a k)).map List.ofFn := by
  have atK (u : ℕ) : firstBlockDraw (block ∘ H) a u =
      Stopping3.first8Digest (H (traceNoiseKey a u)) :=
    lowRead_noise (H (traceNoiseKey a u))
  induction n generalizing k L with
  | zero => rfl
  | succ n ih =>
    have shift (b : ℕ) (j : Fin (L - b)) :
        noiseTape H a k (⟨j.val + b, by omega⟩ : Fin L) = noiseTape H a (k + b) j := by
      unfold noiseTape
      rw [show k + (j.val + b) = k + b + j.val by omega]
    rw [rustRunningSeq, rustRunningStep, atK, atK, Stopping3.rustRunningTape]
    simp only [shift, show noiseTape H a k (⟨0, by omega⟩ : Fin L) = H (traceNoiseKey a k) from rfl,
      show noiseTape H a k (⟨1, by omega⟩ : Fin L) = H (traceNoiseKey a (k + 1)) from rfl]
    have prepend (m : M) (b : ℕ) (hb : 2 * n ≤ L - b) :
        (match rustRunningSeq (block ∘ H) a n (k + b) with
        | none => none
        | some (ms, c) => some (m :: ms, c)).map Prod.fst =
        ((Stopping3.rustRunningTape n (L - b) hb (noiseTape H a (k + b))).map
          (Fin.cons (α := fun _ => M) m)).map List.ofFn := by
      have h := ih (L - b) hb (k + b)
      cases hr : rustRunningSeq (block ∘ H) a n (k + b) <;>
        cases ht : Stopping3.rustRunningTape n (L - b) hb (noiseTape H a (k + b)) <;>
        simp only [hr, ht, Option.map_none, Option.map_some, Option.some.injEq] at h ⊢
      all_goals first | contradiction | simp [List.ofFn_succ, h]
    cases Stopping3.first8Digest (H (traceNoiseKey a k)) with
    | some m => exact prepend m 1 (by omega)
    | none =>
      cases Stopping3.first8Digest (H (traceNoiseKey a (k + 1))) with
      | none => rfl
      | some m => exact prepend m 2 (by omega)

/-! ### 2. `apply_hiding_noise_24` matches `coeffWitness + freeMap (Wire.Joint.X _)` -/

abbrev TraceRows := Fin 27 → Fin 1024 → M

def rawRows (tr : Trace24) : TraceRows := fun c r => absM31 (traceCell tr c.val r.val)
def logicalRows (a : TraceRows) : IOP.Witness M := fun c i => a c (Payment.number i)
def inactivePhys (i : Fin 1024) : Bool := Concrete.inactive (Payment.swapDigits i).val

def cleanRows (a : TraceRows) : TraceRows := fun c r =>
  let b := fun i : Fin 1024 => if isFreeCell i.val c.val then 0 else a c i
  if r.val < 1023 then b r else
    -(∑ i : Fin 1023, if inactivePhys i.castSucc then b i.castSucc else 0)

private def mWord (m : M) : U32 :=
  UScalar.ofNatCore m.val (lt_trans m.val_lt (by decide : p < 2 ^ 32))

private def mkCol (f : Fin 1024 → M) : alloc.vec.Vec U32 :=
  alloc.vec.Vec.from (List.ofFn (mWord ∘ f)) (by
    rw [List.length_ofFn]
    cases System.Platform.numBits_eq <;> simp_all [Usize.max, Usize.numBits, UScalarTy.numBits])

def mkTrace (a : TraceRows) : Trace24 :=
  ⟨Array.make 24#usize (List.ofFn fun c : Fin 24 => mkCol (a ⟨c.val, by omega⟩)),
   Array.make 3#usize (List.ofFn fun c : Fin 3 => mkCol (a ⟨24 + c.val, by omega⟩))⟩

private theorem read_mkCol (f : Fin 1024 → M) (r : Fin 1024) :
    (mkCol f).val[r.val]?.getD 0#u32 = mWord (f r) := by
  rw [mkCol, alloc.vec.Vec.from_val, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact r.isLt),
      List.getElem_ofFn]
  rfl

theorem read_mkTrace (a : TraceRows) (c : Fin 27) (r : Fin 1024) :
    traceCell (mkTrace a) c.val r.val = mWord (a c r) := by
  unfold traceCell
  split
  · simp only [mkTrace, Array.make_val, List.getElem_ofFn, read_mkCol]
  next h =>
    rw [dite_eq_left c.isLt]
    have e : (⟨24 + (c.val - 24), by omega⟩ : Fin 27) = c := Fin.ext (by simp; omega)
    simp only [mkTrace, Array.make_val, List.getElem_ofFn, read_mkCol, e]

theorem mkTrace_wf (a : TraceRows) : Trace24WF (mkTrace a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    simp only [mkTrace, Array.make_val, List.getElem_ofFn, mkCol, alloc.vec.Vec.from_val, List.length_ofFn]
  · intro c hc
    simp only [mkTrace, Array.make_val, List.getElem_ofFn, mkCol, alloc.vec.Vec.from_val, List.length_ofFn]
  · intro c r hc hr
    rw [read_mkTrace a ⟨c, hc⟩ ⟨r, hr⟩]
    exact (a ⟨c, hc⟩ ⟨r, hr⟩).val_lt

theorem abs_mkTrace (a : TraceRows) (c : Fin 27) (r : Fin 1024) :
    absM31 (traceCell (mkTrace a) c.val r.val) = a c r := by
  rw [read_mkTrace]
  exact ZMod.natCast_zmod_val (a c r)

def coeffRows (a : TraceRows) : IOP.Witness M := fun c i => a c (Payment.rowOrder.symm i)

theorem coeffRows_eq (a : TraceRows) : coeffRows a = Wire.Attempted.coeffWitness (logicalRows a) := by
  funext c j
  obtain ⟨r, rfl⟩ := Payment.rowOrder.surjective j
  rw [coeffRows, Equiv.symm_apply_apply]
  change _ = logicalRows a c (Payment.perm (Payment.perm (Payment.number.symm r)))
  rw [ZK3.P15.perm_number_symm, ZK3.P15.perm_number_symm, Payment.involution, logicalRows, Equiv.apply_symm_apply]

theorem cleanRows_balance (a : TraceRows) (c : Fin 27) :
    (∑ r : Fin 1024, if inactivePhys r then cleanRows a c r else 0) = 0 := by
  rw [Fin.sum_univ_castSucc]
  have last : inactivePhys (Fin.last 1023) = true := by decide
  simp only [cleanRows, last, Fin.val_last, Fin.val_castSucc, Fin.isLt, lt_self_iff_false,
    ite_true, ite_false, add_neg_cancel]

private theorem replaceFree_noise {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O) (seed : Block)
    (ms : List M) (cnt : ℕ) (seq : rustRunningSeq O seed 8246 0 = some (ms, cnt))
    (tr : Trace24) (wf : Trace24WF tr) :
    ∃ u v, apply_hiding_noise_24 inst tr hash seed = Result.ok u ∧ Trace24WF u ∧
      apply_hiding_noise_24 inst (mkTrace (cleanRows (rawRows tr))) hash seed = Result.ok v ∧
      rawRows u = rawRows v := by
  obtain ⟨u, a, hu, f, _, su⟩ :=
    apply_hiding_noise_24_full_refines inst hash O hO seed tr wf ms cnt seq
  obtain ⟨v, b, _, g, _, sv⟩ :=
    apply_hiding_noise_24_full_refines inst hash O hO seed _ (mkTrace_wf (cleanRows (rawRows tr))) ms cnt seq
  refine ⟨u, v, a, hu, b, ?_⟩
  funext c
  have eq (r : Fin 1023) : rawRows u c r.castSucc = rawRows v c r.castSucc := by
    have l := f c.val r.val c.isLt r.isLt
    have k := g c.val r.val c.isLt r.isLt
    by_cases hit : isFreeCell r.val c.val = true
    · rw [ite_eq_left hit] at l k
      exact l.trans k.symm
    rw [ite_eq_right hit] at l k
    simp only [rawRows, Fin.val_castSucc, l, k]
    rw [abs_mkTrace _ c ⟨r.val, by omega⟩]
    simp only [cleanRows, Fin.val_castSucc, r.isLt, ite_true, hit, Bool.false_eq_true, ite_false, rawRows]
  funext r
  cases r using Fin.lastCases with
  | cast i => exact eq i
  | last =>
    have total (t : Trace24) (h : (∑ j : Fin 1024, if inactivePhys j then rawRows t c j else 0) = 0) :
        rawRows t c (Fin.last 1023) = -(∑ j : Fin 1023, if inactivePhys j.castSucc then rawRows t c j.castSucc else 0) := by
      rw [Fin.sum_univ_castSucc, ite_eq_left (show inactivePhys (Fin.last 1023) = true by decide)] at h
      exact eq_neg_of_add_eq_zero_right h
    rw [total u (su _ c.isLt), total v (sv _ c.isLt)]
    simp only [eq]

theorem apply_hiding_noise_matches_freeMap {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O) (seed : Block)
    (ms : List M) (cnt : ℕ) (seq : rustRunningSeq O seed 8246 0 = some (ms, cnt))
    (tr : Trace24) (wf : Trace24WF tr) :
    let x : V2.ZK.V M 8246 := fun j => ms[(rustToModelOrder.symm j).val]?.getD 0
    ∃ u, apply_hiding_noise_24 inst tr hash seed = Result.ok u ∧ Trace24WF u ∧
      ∀ c r, rawRows u c r = (Wire.Attempted.coeffWitness (logicalRows (cleanRows (rawRows tr))) +
        ZK3.Concrete.freeMap x) c (Payment.rowOrder r) := by
  intro x
  let b := cleanRows (rawRows tr)
  have lookup (c : Fin 27) (r : Fin 1024) :
      absM31 (traceCell (mkTrace b) c.val r.val) = coeffRows b c (Payment.perm (Payment.number.symm r)) := by
    rw [abs_mkTrace]
    exact (congrArg (b c) (Payment.rowOrder.symm_apply_apply r)).symm
  have zero (c r : ℕ) (hc : c < 27) (hr : r < 1023) (hf : isFreeCell r c = true) :
      absM31 (traceCell (mkTrace b) c r) = 0 := by
    rw [abs_mkTrace b ⟨c, hc⟩ ⟨r, by omega⟩]
    simp only [b, cleanRows, hr, hf, ite_true]
  have bal (c : Fin 27) :
      (∑ r : Fin 1024, if inactivePhys r then absM31 (traceCell (mkTrace b) c.val r.val) else 0) = 0 := by
    simp only [abs_mkTrace]
    exact cleanRows_balance _ c
  obtain ⟨u, v, run, hu, alsoRun, same⟩ := replaceFree_noise inst hash O hO seed ms cnt seq tr wf
  obtain ⟨out, res, _, cells⟩ := apply_hiding_noise_24_eq_freeMap inst hash O hO seed
    (mkTrace b) (mkTrace_wf b) (coeffRows b) lookup zero bal ms cnt seq
  have eq : v = out := by simpa only [Result.ok.injEq] using alsoRun.symm.trans res
  refine ⟨u, run, hu, ?_⟩
  rw [same, eq, ← coeffRows_eq]
  intro c r
  have hr : Payment.rowOrder r = Payment.perm (Payment.number.symm r) := rfl
  rw [hr]
  have cr := cells c r
  dsimp only [x, b, rawRows] at cr ⊢
  exact cr

/-! ### 3. Live trace noise under `R3.FieldOrder.layout` -/

private theorem collectOk_noise (n : ℕ) (x : Fin n → PrivateDraws.Pair)
    (ok : ∀ j, (PrivateDraws.baseWord (x j)).isSome) :
    ∃ u, MultiRho3.collect n x = some u ∧ ∀ j, PrivateDraws.baseWord (x j) = some (u j) := by
  induction n with
  | zero => exact ⟨Fin.elim0, rfl, fun j => j.elim0⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (ok 0)
    obtain ⟨y, hy, each⟩ := ih (Fin.tail x) (fun j => ok j.succ)
    refine ⟨Fin.cons (α := fun _ => M) m y, ?_, ?_⟩
    · rw [MultiRho3.collect, hm, Option.bind_some, hy]; rfl
    · intro j
      cases j using Fin.cases with
      | zero => simpa using hm
      | succ j => rw [Fin.cons_succ]; exact each j

def noiseCells (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8) :=
  (Forest.tapes (MultiRho3.aligned (fun j => expansionWord H p (H (List.ofFn p.bytes)) s (i, j)))).2.1

def noiseValues (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8) :=
  fun j => (PrivateDraws.baseWord (noiseCells H p s i j)).getD 0

theorem noise_coordinate (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8) :
    let D := H (List.ofFn p.bytes)
    Wire.Joint.X ((permSeed layout e₀ p D H s).expansion i) =
      fun j => noiseValues H p s i (rustToModelOrder.symm j) := by
  intro D
  funext j
  simp only [Wire.Joint.X, permSeed, R3.FieldOrder.layout, MultiRho3.aligned, R3.FieldOrder.shuffle,
    Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.refl_apply, noiseValues, noiseCells]
  rfl

private theorem noise_stream (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8) :
    let D := H (List.ofFn p.bytes)
    let tag₀ := block (tagWord H p D s (i, 0))
    MultiRho3.collect 8246 (noiseCells H p s i) =
      Stopping3.rustRunningTape 8246 (8246 * 2) (by decide) (noiseTape H tag₀ 0) := by
  intro D tag₀
  let raw : Observer.Expansion := fun j => expansionWord H p D s (i, j)
  refine (alignedLaw raw).trans ?_
  apply congrArg (Stopping3.rustRunningTape 8246 (8246 * 2) _)
  funext k
  obtain ⟨j, rfl⟩ := (finProdFinEquiv (m := 8246) (n := 2)).surjective k
  have eq : (finProdFinEquiv j).val = counter j :=
    show j.2.val + 2 * j.1.val = 2 * j.1.val + j.2.val by omega
  rw [flattenPairs, Equiv.symm_apply_apply, noiseTape, Nat.zero_add, eq, traceNoiseKey, roundtrip]
  rfl

attribute [local irreducible] rustRunningSeq Stopping3.rustRunningTape MultiRho3.collect

theorem noise_sequence_of_ok
    (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (ok : (permSeed layout e₀ p (H (List.ofFn p.bytes)) H s).ok i = true) :
    let D := H (List.ofFn p.bytes)
    let tag₀ := block (tagWord H p D s (i, 0))
    ∃ count, rustRunningSeq (block ∘ H) tag₀ 8246 0 =
      some (List.ofFn (noiseValues H p s i), count) := by
  intro D tag₀
  have husable : usable e₀ (R3.FieldOrder.layout (fun j => expansionWord H p D s (i, j))) := by
    simp only [permSeed] at ok
    split at ok
    next h => exact h.2.2.2
    next => contradiction
  have yes := (sameTest _ _).mp husable
  obtain ⟨u, h, each⟩ := collectOk_noise 8246 (noiseCells H p s i) yes.2.1
  have val : noiseValues H p s i = u := by funext j; rw [noiseValues, each]; rfl
  have same := noise_counterLaw H tag₀ 8246 (8246 * 2) (by decide) 0
  rw [← noise_stream H p s i, h, Option.map_some] at same
  obtain ⟨⟨l, c⟩, hit, h'⟩ := Option.map_eq_some_iff.mp same
  rw [val]
  exact ⟨c, by rw [hit, ← show l = List.ofFn u from h']⟩

theorem liveTrace_of_ok
    (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (ok : (permSeed layout e₀ p (H (List.ofFn p.bytes)) H s).ok i = true)
    (tr : Trace24) (wf : Trace24WF tr) :
    let D := H (List.ofFn p.bytes)
    let tag₀ := block (tagWord H p D s (i, 0))
    ∃ u, apply_hiding_noise_24 (pureDigest32 (block ∘ H)) tr () tag₀ = .ok u ∧ Trace24WF u ∧
      ∀ c r, rawRows u c r =
        (Wire.Attempted.coeffWitness (logicalRows (cleanRows (rawRows tr))) +
          ZK3.Concrete.freeMap (Wire.Joint.X ((permSeed layout e₀ p D H s).expansion i)))
          c (IOP.Payment.rowOrder r) := by
  intro D tag₀
  obtain ⟨cnt, seq⟩ := noise_sequence_of_ok H p s i ok
  obtain ⟨u, run, hu, eq⟩ := apply_hiding_noise_matches_freeMap _ _ _ (pureDigest32_spec _) _ _ _ seq tr wf
  refine ⟨u, run, hu, ?_⟩
  have vec : (fun j => (List.ofFn (noiseValues H p s i))[(rustToModelOrder.symm j).val]?.getD 0) =
      Wire.Joint.X ((permSeed layout e₀ p D H s).expansion i) := by
    rw [noise_coordinate]
    funext j
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact (rustToModelOrder.symm j).isLt),
      List.getElem_ofFn]
    rfl
  rw [← vec]
  exact eq

#print axioms noise_counterLaw
#print axioms apply_hiding_noise_matches_freeMap
#print axioms noise_sequence_of_ok
#print axioms liveTrace_of_ok
end V2.Coupling.Fifteen.Arith
