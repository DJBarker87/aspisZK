import AspisSemanticCopyTransport
import AspisHonestCopyHelper
import R0P.SemAssembly
import R0P.PositivityChain

/-! W1X, part 1: transport of the production families and the copy balance along any ring
homomorphism `f : K →+* L` (used at `ExactBaseProjection.embed : M31Exact →+* WideExact` and at
the QM31-to-WideExact algebra map in AspisHonestWideW1X).

Method (AGENTS.md: shape lemmas, no evaluation). Every residual of the seven non-copy families is
a polynomial with integer-literal coefficients in the public fields, the three opened rows and the
row selectors, so it commutes with `f`. Six of the seven naturality lemmas already exist in
`AspisSemanticFieldTransport` (value, occupancy, asset, schedule, path, digest) and are reused
unchanged. The seventh, the Poseidon scalar family, is proved here layer by layer (pow5, mat4,
external and internal linear layers, full and internal rounds, the leading pair, the two
interpolated pairs, the residual). The round-constant tables are carried by `Matrix.comp_vecCons`
and `map_ofNat` on their literal vector shape; no permutation, table entry or trace row is
evaluated.

The copy balance is transported through the endpoint tuples (literal tag plus pattern cells with
natural-number offsets); a link of weight 0 over `K` has weight 0 over `L`
(`map_copyLinkWeight`). The copy row values commute with `f`, so an injective `f` carries the
off-pole condition forward (`offPole_map`). -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.WideW1X
open R0P AspisRefine.Semantic AspisRefine.HonestCopyHelper

variable {K L : Type} [Field K] [Field L]

/-- The trace with every cell mapped by `f` (all 29 columns). -/
def mapTrace (f : K →+* L) (A : Trace K) : Trace L := fun c r => f (A c r)

theorem mapTrace_comp {M : Type} [Field M] (f : K →+* L) (g : L →+* M) (A : Trace K) :
    mapTrace g (mapTrace f A) = mapTrace (g.comp f) A := rfl

theorem rowOpenings_map (f : K →+* L) (A : Trace K) (b : Fin 1024) :
    rowOpenings (mapTrace f A) b = mapSemanticOpenings f (rowOpenings A b) := rfl

theorem rowSel_map (f : K →+* L) (b : Fin 1024) :
    (rowSel b : Sel L) = fun j => f (rowSel b j) := by
  funext j
  by_cases h : j = b <;> simp [rowSel, h]

/-- Base typing of a mapped trace is immediate. -/
theorem baseTyped_map (f : K →+* L) (A : Trace K) : BaseTyped f.fieldRange (mapTrace f A) :=
  fun _ _ _ => f.mem_fieldRange_self _

/-! ### Generic transport of `Holds` from a naturality lemma -/

theorem holds_map (f : K →+* L) (famK : Family K) (famL : Family L)
    (hnat : ∀ pub o sel, (famK.residuals pub o sel).map f =
      famL.residuals (AspisR1.SpendDataMap.mapPublic f pub) (mapSemanticOpenings f o)
        (fun j => f (sel j)))
    (pub : Public K) (A : Trace K) (h : Holds famK pub A) :
    Holds famL (AspisR1.SpendDataMap.mapPublic f pub) (mapTrace f A) := by
  intro b r hr
  rw [rowOpenings_map, rowSel_map f b, ← hnat] at hr
  obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
  rw [h b r0 hr0, map_zero]

/-! ### Poseidon scalar family: layer-by-layer naturality -/

theorem map_pow5 (f : K →+* L) (x : K) : f (poseidonPow5 x) = poseidonPow5 (f x) := by
  simp only [poseidonPow5, map_mul]

theorem map_mat4 (f : K →+* L) (v : Fin 4 → K) (i : Fin 4) :
    f (poseidonMat4 v i) = poseidonMat4 (fun j => f (v j)) i := by
  fin_cases i <;> simp [poseidonMat4, map_add]

theorem map_externalLinear (f : K →+* L) (s : Fin 16 → K) (i : Fin 16) :
    f (poseidonExternalLinear s i) = poseidonExternalLinear (fun j => f (s j)) i := by
  simp only [poseidonExternalLinear, map_add, map_zero, map_mat4]

theorem map_internalLinear (f : K →+* L) (s : Fin 16 → K) (i : Fin 16) :
    f (poseidonInternalLinear s i) = poseidonInternalLinear (fun j => f (s j)) i := by
  dsimp only [poseidonInternalLinear]
  by_cases h : i.val = 0
  · rw [dif_pos h, dif_pos h]
    simp only [map_sub, map_add_foldl, List.map_ofFn, Function.comp_def, map_zero]
  · rw [dif_neg h, dif_neg h]
    simp only [map_add, map_mul, map_add_foldl, List.map_ofFn, Function.comp_def, map_zero,
      map_natCast]

/-- Composition with a literal vector, one `vecCons` at a time (shape lemma, no index evaluated). -/
theorem comp_cons {α β : Type} {n : Nat} (g : α → β) (a : α) (v : Fin n → α) :
    g ∘ Matrix.vecCons a v = Matrix.vecCons (g a) (g ∘ v) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem comp_empty {α β : Type} (g : α → β) : g ∘ (![] : Fin 0 → α) = ![] :=
  funext (fun i => i.elim0)

/-- The round-constant tables are literal vectors: carried by their `vecCons` shape. -/
theorem map_externalInitial_fun (f : K →+* L) :
    (fun r l => f (poseidonExternalInitial (K := K) r l)) = poseidonExternalInitial := by
  change (fun g : Fin 16 → K => ⇑f ∘ g) ∘ poseidonExternalInitial = _
  simp only [poseidonExternalInitial, comp_cons, comp_empty, map_ofNat]

theorem map_externalFinal_fun (f : K →+* L) :
    (fun r l => f (poseidonExternalFinal (K := K) r l)) = poseidonExternalFinal := by
  change (fun g : Fin 16 → K => ⇑f ∘ g) ∘ poseidonExternalFinal = _
  simp only [poseidonExternalFinal, comp_cons, comp_empty, map_ofNat]

theorem map_internalConstants_fun (f : K →+* L) :
    (fun r => f (poseidonInternalConstants (K := K) r)) = poseidonInternalConstants := by
  change ⇑f ∘ poseidonInternalConstants = _
  simp only [poseidonInternalConstants, comp_cons, comp_empty, map_ofNat]

theorem map_externalInitial (f : K →+* L) (r : Fin 4) (l : Fin 16) :
    f (poseidonExternalInitial (K := K) r l) = poseidonExternalInitial r l :=
  congrFun (congrFun (map_externalInitial_fun f) r) l

theorem map_externalFinal (f : K →+* L) (r : Fin 4) (l : Fin 16) :
    f (poseidonExternalFinal (K := K) r l) = poseidonExternalFinal r l :=
  congrFun (congrFun (map_externalFinal_fun f) r) l

theorem map_internalConstants (f : K →+* L) (r : Fin 14) :
    f (poseidonInternalConstants (K := K) r) = poseidonInternalConstants r :=
  congrFun (map_internalConstants_fun f) r

theorem map_fullRound (f : K →+* L) (s c : Fin 16 → K) (i : Fin 16) :
    f (poseidonFullRound s c i) = poseidonFullRound (fun j => f (s j)) (fun j => f (c j)) i := by
  simp only [poseidonFullRound, map_externalLinear, map_pow5, map_add]

theorem map_internalRound (f : K →+* L) (s : Fin 16 → K) (c : K) (i : Fin 16) :
    f (poseidonInternalRound s c i) = poseidonInternalRound (fun j => f (s j)) (f c) i := by
  simp only [poseidonInternalRound, map_internalLinear, apply_ite f, map_pow5, map_add]

theorem map_leadingPair (f : K →+* L) (s a : Fin 16 → K) (i : Fin 16) :
    f (poseidonLeadingPair s a i) =
      poseidonLeadingPair (fun j => f (s j)) (fun j => f (a j)) i := by
  simp only [poseidonLeadingPair, map_fullRound, map_externalLinear, apply_ite f, map_add,
    map_externalInitial]

theorem map_interpolatedFullPair (f : K →+* L) (s low : Fin 16 → K) (i : Fin 16) :
    f (poseidonInterpolatedFullPair s low i) =
      poseidonInterpolatedFullPair (fun j => f (s j)) (fun j => f (low j)) i := by
  simp only [poseidonInterpolatedFullPair, map_fullRound, map_add, map_mul, map_externalInitial,
    map_externalFinal]

theorem map_interpolatedInternalPair (f : K →+* L) (s low : Fin 16 → K) (i : Fin 16) :
    f (poseidonInterpolatedInternalPair s low i) =
      poseidonInterpolatedInternalPair (fun j => f (s j)) (fun j => f (low j)) i := by
  simp only [poseidonInterpolatedInternalPair, map_internalRound, map_add_foldl, List.map_ofFn,
    Function.comp_def, map_mul, map_internalConstants, map_zero]

theorem map_scalarResidual (f : K →+* L) (o : Openings K) (block : K) (low : Fin 16 → K)
    (lane : Fin 16) :
    f (poseidonScalarResidual o block low lane) =
      poseidonScalarResidual (mapSemanticOpenings f o) (f block) (fun j => f (low j)) lane := by
  simp only [poseidonScalarResidual, mapSemanticOpenings, map_mul, map_add, map_sub, map_zero,
    List.foldl_cons, List.foldl_nil, map_add_foldl, List.map_ofFn, Function.comp_def,
    map_leadingPair, map_interpolatedFullPair, map_interpolatedInternalPair]

theorem map_poseidonScalarFamily (f : K →+* L) (pub : Public K) (o : Openings K) (sel : Sel K) :
    (poseidonScalarFamily.residuals pub o sel).map f =
      poseidonScalarFamily.residuals (AspisR1.SpendDataMap.mapPublic f pub)
        (mapSemanticOpenings f o) (fun j => f (sel j)) := by
  simp only [poseidonScalarFamily, List.map_ofFn, Function.comp_def, map_scalarResidual,
    map_g2SumHigh, map_g2Low]

/-! ### The seven non-copy families -/

/-- The seven production families other than copy (none reads lam, chi or column 26). -/
def SevenHolds (pub : Public K) (A : Trace K) : Prop :=
  Holds valueFamily pub A ∧ Holds occupancyFamily pub A ∧ Holds assetFamily pub A ∧
  Holds scheduleFamily pub A ∧ Holds pathFamily pub A ∧ Holds digestFamily pub A ∧
  Holds poseidonScalarFamily pub A

theorem seven_of_production (pub : Public K) (lam chi : K) (A : Trace K)
    (h : ProductionHolds pub lam chi A) : SevenHolds pub A :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

theorem seven_map (f : K →+* L) (pub : Public K) (A : Trace K) (h : SevenHolds pub A) :
    SevenHolds (AspisR1.SpendDataMap.mapPublic f pub) (mapTrace f A) :=
  ⟨holds_map f _ _ (fun p o s => map_valueFamily f p o s) pub A h.1,
   holds_map f _ _ (fun p o s => map_occupancyFamily f p o s) pub A h.2.1,
   holds_map f _ _ (fun p o s => map_assetFamily f p o s) pub A h.2.2.1,
   holds_map f _ _ (fun p o s => map_scheduleFamily f p o s) pub A h.2.2.2.1,
   holds_map f _ _ (fun p o s => map_pathFamily f p o s) pub A h.2.2.2.2.1,
   holds_map f _ _ (fun p o s => map_digestFamily f p o s) pub A h.2.2.2.2.2.1,
   holds_map f _ _ (fun p o s => map_poseidonScalarFamily f p o s) pub A h.2.2.2.2.2.2⟩

/-- Any field: the seven families and the off-pole condition give all eight production families
on the trace with the Rust helper column (the W1 step `production_balance_lamchiG`, generic). -/
theorem production_withHelper (pub : Public K) (lam chi : K) (pad : Fin 1024 → K) (A : Trace K)
    (h7 : SevenHolds pub A) (hpole : OffPole lam chi A) :
    ProductionHolds pub lam chi (withHelper pub lam chi pad A) :=
  ⟨(holds_withHelper _ _ _ _ _ _).mpr h7.1, (holds_withHelper _ _ _ _ _ _).mpr h7.2.1,
   (holds_withHelper _ _ _ _ _ _).mpr h7.2.2.1, (holds_withHelper _ _ _ _ _ _).mpr h7.2.2.2.1,
   (holds_withHelper _ _ _ _ _ _).mpr h7.2.2.2.2.1,
   (holds_withHelper _ _ _ _ _ _).mpr h7.2.2.2.2.2.1,
   (holds_withHelper _ _ _ _ _ _).mpr h7.2.2.2.2.2.2, copy_holds_helper _ _ _ _ _ hpole⟩

/-- Unconditional version under the muted copy residual: no `OffPole` hypothesis required. -/
theorem production_withHelper_total (pub : Public K) (lam chi : K) (pad : Fin 1024 → K) (A : Trace K)
    (h7 : SevenHolds pub A) :
    ProductionHolds pub lam chi (withHelper pub lam chi pad A) :=
  ⟨(holds_withHelper _ _ _ _ _ _).mpr h7.1, (holds_withHelper _ _ _ _ _ _).mpr h7.2.1,
   (holds_withHelper _ _ _ _ _ _).mpr h7.2.2.1, (holds_withHelper _ _ _ _ _ _).mpr h7.2.2.2.1,
   (holds_withHelper _ _ _ _ _ _).mpr h7.2.2.2.2.1,
   (holds_withHelper _ _ _ _ _ _).mpr h7.2.2.2.2.2.1,
   (holds_withHelper _ _ _ _ _ _).mpr h7.2.2.2.2.2.2, copy_holds_helper_unconditional _ _ _ _ _⟩

/-! ### Copy balance and copy row values -/

theorem endpoint_map (f : K →+* L) (A : Trace K) (tag : Nat) (e : CopyEndpoint) :
    copyEndpointTuple (mapTrace f A) tag e =
      (f (copyEndpointTuple A tag e).1, fun i => f ((copyEndpointTuple A tag e).2 i)) := by
  unfold copyEndpointTuple copyPatternTuple
  refine Prod.ext ?_ ?_
  · simp only [map_natCast]
  · funext i
    simp only [mapTrace]
    split_ifs <;> simp only [map_add, map_natCast, map_zero]

theorem balance_map (f : K →+* L) (pub : Public K) (A : Trace K) (h : CopyLinkBalance pub A) :
    CopyLinkBalance (AspisR1.SpendDataMap.mapPublic f pub) (mapTrace f A) := by
  intro link hl hw
  change copyLinkWeight (K := L) link pub.nextPairIndex pub.variant ≠ 0 at hw
  have hw' : copyLinkWeight (K := K) link pub.nextPairIndex pub.variant ≠ 0 := by
    intro h0
    apply hw
    rw [← map_copyLinkWeight f link, h0, map_zero]
  have he := h link hl hw'
  unfold copyProducerTuple copyConsumerTuple at he ⊢
  rw [endpoint_map, endpoint_map, he]

theorem map_copyTupleValue (f : K →+* L) (lam : K) (t : K × (Fin 16 → K)) :
    f (copyTupleValue lam t) = copyTupleValue (f lam) (f t.1, fun i => f (t.2 i)) := by
  simp only [copyTupleValue, map_add, map_sum, map_mul, map_pow]

theorem map_copyRowValues (f : K →+* L) (A : Trace K) (lam : K) (b : Fin 1024)
    (ep : CopyLink → CopyEndpoint) (s : Fin 2) :
    f (copyRowValues A lam b ep s) = copyRowValues (mapTrace f A) (f lam) b ep s := by
  simp only [copyRowValues, map_list_sum, List.map_map, Function.comp_def, apply_ite f, map_zero,
    map_copyTupleValue, endpoint_map]

/-- The off-pole condition moves forward along a field homomorphism (injective). -/
theorem offPole_map (f : K →+* L) (lam chi : K) (A : Trace K) (h : OffPole lam chi A) :
    OffPole (f lam) (f chi) (mapTrace f A) := by
  intro b hb s
  obtain ⟨h1, h2⟩ := h b hb s
  rw [← map_copyRowValues, ← map_copyRowValues]
  exact ⟨fun e => h1 (f.injective e), fun e => h2 (f.injective e)⟩

#print axioms holds_map
#print axioms map_externalInitial_fun
#print axioms map_externalFinal_fun
#print axioms map_internalConstants_fun
#print axioms map_scalarResidual
#print axioms map_poseidonScalarFamily
#print axioms seven_map
#print axioms production_withHelper
#print axioms balance_map
#print axioms map_copyRowValues
#print axioms offPole_map
end AspisRefine.WideW1X
