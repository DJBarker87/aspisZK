import AspisHonestSemanticEndpointW4
import AspisHonestRunW5
import AspisHonestRustSumcheckW6
import AspisHonestLibraW6
import AspisCompleteV2ArithNonVacuousGeneral

/-! W6, part 3 (1 December 2026): `TranscriptIdentifies` at the run's own challenges, from what
the Rust semantic prover writes; A_semantic and the six algebraic attachments in
`arithmetic_complete`'s exact form, for the relation `HonestW6`.

`RustSem` is the data of one run of host_semantic.rs `build_with_helper_mode` (ca8ecf2f3c4): the
26 M31 columns `C` (16 masked C1 and 10 mask-only), `h1`, `g`, `d`, the H1 padding, the 25 QM31
challenges `chQ` (rows 0..24), and three Rust functions taken as opaque: `maskFn`
(`state_only_selected_mask_value`), `claimsFn` (`point_claims`: the 29 multilinear evaluations at
the three statement points) and `termFn` (`public.terminal_qm31` at the run's challenges). The
oracle (`oracle`), the row mask values (`rowMask`), the `mask_sum` (`maskSum`) and the round
polynomials (`round`, `prove_sumcheck`) are computed from them as the Rust computes them, in QM31
(parts 1 and 2).

- `Writes r pl ch data`: the semantic payloads `pl` and challenges `ch` of rows 0..24 and the
  matching data's `Y` rows 0..3 are the lifts of the Rust values (row-14 `mask_sum`, rows 15..24
  the 28 coefficients of `interpolate`, row 25 `point_claims` at alpha and `extra` per lane).
- `Refines r x`: the four Rust-to-model refinements this proof does NOT discharge: column 26 is
  the model helper column, `maskFn` is `maskValue`, `claimsFn` is `honestClaims` of the model
  trace, `termFn` at those claims is `virtualPoly`.
- `TraceOK r x w`: W4's premises (wallet-honest, prover padding, mask agreement off `MaskCell`,
  off the pole set at the run's lam, chi), for the variant of `x`.

Proved: `identifies_of_payloads` (readback of the opening view; no Rust), `oracle_lift`
(the Rust oracle is `virtualPolyZ (maskClaimsR0 B) piS2 ..` at every point, the extra term by
`LibraW6.extra_eq`), `polys_lift` (item (a)), `claim_lift` (item (b)), `terminal_lift` (item (c)),
`endpoint_of_rust` (A_semantic for one run), and for `HonestW6` (= `HonestW5`'s `Holds` plus
the clauses above plus `data = HonestOpeningMatches.matching ..` and `q0 = batch ..`): all ten
attachments of `arithmetic_complete` and `arithmetic_w6`, with no attachment hypothesis left. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.IdentifyW6
open AspisR1 AspisR1.R3SemanticRemainingJoins LiteralAcceptanceTerminal R0P R0P.Mask R0P.SemSource
open AspisRefine.SemanticEndpointW4 AspisR1.SemanticPayloadView AspisR1.SemanticCoefficientCodec
open AspisV8R15.ExactTowerBase AspisWideTower Polynomial
open AspisRefine.RustSumcheckW6 AspisRefine.LibraW6

abbrev lift : QM31Exact →+* WideExact := AspisRefine.WideW1X.liftQ

/-! ### Readback of the semantic view (no Rust) -/

theorem pairs_snd (rc2 : SemanticPayloadView.State → SemanticPayloadView.InitialWord × SemanticPayloadView.InitialWord)
    (pl : SemanticPrefixCodec.Full) (ch : Fin 25 → WideExact) :
    (pairs rc2 pl ch).map Prod.snd = List.ofFn ch := by
  simp only [pairs, List.map_ofFn]
  rfl

theorem getD_ofFn (ch : Fin 25 → WideExact) (i : Nat) (hi : i < 25) :
    (List.ofFn ch).getD i 0 = ch ⟨i, hi⟩ := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, List.ofFnNthVal, dif_pos hi,
    Option.getD_some]

theorem identifies_of_payloads (x : R0P.Public SemanticPublicWire.M31) (rs : TranscriptRounds)
    (data : MatchingSupport.Data WideExact) (G : (Fin 10 → WideExact) → WideExact) (c : WideExact)
    (P : (Fin 10 → WideExact) → Fin 10 → Polynomial WideExact)
    (wd : CanonicalCutEnrichedTranscript.Words)
    (rc2 : SemanticPayloadView.State → SemanticPayloadView.InitialWord × SemanticPayloadView.InitialWord)
    (pl : SemanticPrefixCodec.Full) (ch : Fin 25 → WideExact)
    (hlen : (pairs rc2 pl ch).length = 25) (z0 z1 : WideExact)
    (hread : LiteralOpeningView.read rs =
      some (HonestSemanticReadW5.viewAt wd (pairs rc2 pl ch) hlen z0 z1))
    (hpoly : (fun j => polynomial (coeffAt pl j)) = P (fun j => ch ⟨15 + j.val, by omega⟩))
    (hclaim : claimAt14 pl = c)
    (hterm : terminal x (HonestSemanticReadW5.viewAt wd (pairs rc2 pl ch) hlen z0 z1) data =
      G (fun j => ch ⟨15 + j.val, by omega⟩)) :
    TranscriptIdentifies x rs data G c P := by
  intro view claim polys hv hc hp
  rw [hread] at hv
  have hview := Option.some.inj hv
  subst hview
  have hal : readAlpha (HonestSemanticReadW5.viewAt wd (pairs rc2 pl ch) hlen z0 z1) =
      fun j => ch ⟨15 + j.val, by omega⟩ := by
    funext j
    show ((pairs rc2 pl ch).map Prod.snd).getD (15 + j.val) 0 = _
    rw [pairs_snd, getD_ofFn]
  have hc' : claimOf (rounds rc2 pl ch) = some claim := hc
  have hp' : semPolysZ (rounds rc2 pl ch) = some polys := hp
  rw [claimOf_rounds] at hc'
  rw [semPolysZ_rounds] at hp'
  rw [hal, ← Option.some.inj hp', ← Option.some.inj hc']
  exact ⟨hpoly, hclaim, hterm⟩

/-! ### The Rust semantic prover's data of one run -/

/-- Inputs and opaque Rust functions of one `build_with_helper_mode` run. -/
structure RustSem where
  C : R0P.Trace HonestSpend.M31
  h1 : Fin 1024 → QM31Exact
  g : Fin 1024 → QM31Exact
  d : Fin 1024 → QM31Exact
  pad : Fin 1024 → WideExact
  chQ : Fin 25 → QM31Exact
  maskFn : (Fin 16 → QM31Exact) → (Fin 10 → QM31Exact) → QM31Exact → (Fin 10 → QM31Exact) → QM31Exact
  claimsFn : (Fin 10 → QM31Exact) → Fin 3 → Fin 29 → QM31Exact
  termFn : (Fin 3 → Fin 29 → QM31Exact) → (Fin 10 → QM31Exact) → QM31Exact

namespace RustSem
variable (r : RustSem)

/-- `semantic_columns(c1, h1, g, d)`: 26 lifted M31 columns, then h1, g, d. -/
def cols : R0P.Trace QM31Exact := fun c b =>
  if c.val = 26 then r.h1 b else if c.val = 27 then r.g b else if c.val = 28 then r.d b
  else AspisRefine.WideW1X.embedQ (r.C c b)

def pre : Fin 14 → QM31Exact := fun i => r.chQ ⟨i.val, by omega⟩
def eta : QM31Exact := r.chQ ⟨14, by omega⟩
def alpha : Fin 10 → QM31Exact := fun j => r.chQ ⟨15 + j.val, by omega⟩

/-- The closure passed to `prove_sumcheck`: `mask + eta * terminal + extra(dc, p8, p9)`. -/
def oracle (v : Fin 10 → QM31Exact) : QM31Exact :=
  r.maskFn (fun c => r.claimsFn v 0 (Fin.castLE (by omega) c))
      (fun c => r.claimsFn v 0 ⟨16 + c.val, by omega⟩) (r.claimsFn v 0 27) v +
    r.eta * r.termFn (r.claimsFn v) v + extraRust (dcOf r.d) (v 8) (v 9)

/-- `row_mask_value(columns, row)`. -/
def rowMask (row : Fin 1024) : QM31Exact :=
  r.maskFn (fun c => r.cols (Fin.castLE (by omega) c) row) (fun c => r.cols ⟨16 + c.val, by omega⟩ row)
    (r.cols 27 row) (R0P.Sumcheck.ofBool (R0P.rowBits row))

/-- The round-`j` polynomial `prove_round` interpolates. -/
def round (j : Fin 10) : Polynomial QM31Exact :=
  interp (fun s => sampleSum r.oracle r.alpha j.val (node s))

/-- The row-14 payload `mask_sum`. -/
def maskSum : QM31Exact := maskSumRust r.rowMask (dcOf r.d)

/-- The model trace of the run (W4's `withHelper .. (committed C g d)`). -/
def trace (x : R0P.Public HonestSpend.M31) : R0P.Trace WideExact :=
  AspisRefine.HonestCopyHelper.withHelper (AspisRefine.WideW1X.pubE x) (lift (r.pre 0))
    (lift (r.pre 1)) r.pad (AspisRefine.MaskedWideW4.committed r.C r.g r.d)

end RustSem

/-- What the prover writes, read through the lifts. -/
def Writes (r : RustSem) (pl : SemanticPrefixCodec.Full) (ch : Fin 25 → WideExact)
    (data : MatchingSupport.Data WideExact) : Prop :=
  (∀ i, ch i = lift (r.chQ i)) ∧
  claimAt14 pl = lift r.maskSum ∧
  (∀ j k, (coeffAt pl j k).val = lift ((r.round j).coeff k.val)) ∧
  (∀ (j : Fin 3) l, data.Y ⟨j.val, by omega⟩ l = lift (r.claimsFn r.alpha j l)) ∧
  (∀ l, data.Y 3 l = lift (extraRust (dcOf (r.cols l)) (r.alpha 8) (r.alpha 9)))

/-- The Rust-to-model refinements not discharged here (W7 class). -/
def Refines (r : RustSem) (x : R0P.Public HonestSpend.M31) : Prop :=
  (∀ b, lift (r.h1 b) = r.trace x 26 b) ∧
  (∀ c1 mo g v, lift (r.maskFn c1 mo g v) = maskValue ConcretePackBasis.basis (fun c => lift (c1 c))
    (fun c => lift (mo c)) (lift g) (fun k => lift (v k))) ∧
  (∀ v j l, lift (r.claimsFn v j l) = honestClaims (r.trace x) (fun k => lift (v k)) j l) ∧
  (∀ v, lift (r.termFn (r.claimsFn v) v) = virtualPoly (AspisRefine.WideW1X.pubE x)
    ConcretePackBasis.basis (r.trace x) (fun i => lift (r.pre i)) (fun k => lift (v k)))

/-- W4's premises for the variant of `x`. -/
def TraceOK (r : RustSem) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend) : Prop :=
  ∃ h : HonestWallet.WalletHonest x w, AspisRefine.HonestHelperW2.ProverPad r.pad ∧
    ((∃ hv : x.variant = .withdrawal,
        AspisRefine.HonestMaskReads.Agree r.C (AspisRefine.HonestCopyHelper.traceOf x w h.1 hv) ∧
        AspisRefine.HonestCopyHelper.OffPole (r.pre 0) (r.pre 1)
          (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ
            (AspisRefine.HonestCopyHelper.traceOf x w h.1 hv))) ∨
     (∃ hv : x.variant = .privateTransfer,
        AspisRefine.HonestMaskReads.Agree r.C (AspisRefine.HonestCopyHelper.traceOfT x w h hv) ∧
        AspisRefine.HonestCopyHelper.OffPole (r.pre 0) (r.pre 1)
          (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ
            (AspisRefine.HonestCopyHelper.traceOfT x w h hv))))

/-- Unconditional W4 trace premises under the muted copy residual (no `OffPole`). -/
def TraceOKTotal (r : RustSem) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend) : Prop :=
  ∃ h : HonestWallet.WalletHonest x w, AspisRefine.HonestHelperW2.ProverPad r.pad ∧
    ((∃ hv : x.variant = .withdrawal,
        AspisRefine.HonestMaskReads.Agree r.C (AspisRefine.HonestCopyHelper.traceOf x w h.1 hv)) ∨
     (∃ hv : x.variant = .privateTransfer,
        AspisRefine.HonestMaskReads.Agree r.C (AspisRefine.HonestCopyHelper.traceOfT x w h hv)))

/-! ### Identification lemmas -/

/-- Rust nodes are distinct in WideExact (characteristic 2^31 - 1). -/
theorem node_inj : Function.Injective (node (K := WideExact)) := by
  intro a b h
  have h' : algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (a.val : ZMod AspisCircleGroupOrder.P) =
      algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (b.val : ZMod AspisCircleGroupOrder.P) := by
    simpa only [map_natCast, node] using h
  have h2 := congrArg ZMod.val ((algebraMap (ZMod AspisCircleGroupOrder.P) WideExact).injective h')
  have hP : 28 < AspisCircleGroupOrder.P := by norm_num [AspisCircleGroupOrder.P]
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h2
  exact Fin.ext h2

section Run
variable (r : RustSem) (x : R0P.Public HonestSpend.M31)

theorem cols_lift (c : Fin 29) (hc : c.val ≠ 26) (b : Fin 1024) :
    lift (r.cols c b) = r.trace x c b := by
  simp only [RustSem.cols, RustSem.trace, AspisRefine.HonestCopyHelper.withHelper,
    AspisRefine.MaskedWideW4.committed, if_neg hc]
  split_ifs <;> rfl

theorem trace_28 : (fun b => lift (r.d b)) = r.trace x 28 := by
  funext b
  rw [← cols_lift r x 28 (by decide) b]
  rfl

theorem ofBool_lift (bits : Fin 10 → Bool) :
    (fun k => lift (R0P.Sumcheck.ofBool bits k)) = R0P.Sumcheck.ofBool bits := by
  funext k
  simp only [R0P.Sumcheck.ofBool]
  split_ifs <;> simp only [map_one, map_zero]

theorem extra_lift (l : Fin 29) (hl : l.val ≠ 26) (a : Fin 10 → QM31Exact) :
    lift (extraRust (dcOf (r.cols l)) (a 8) (a 9)) =
      honestExtra piS2 (r.trace x) (fun k => lift (a k)) l := by
  rw [map_extraRust, map_dcOf]
  have e : (fun b => lift (r.cols l b)) = r.trace x l := funext (cols_lift r x l hl)
  rw [e]
  exact extra_eq piS2 piS2_symm (fun _ => r.trace x l) (fun k => lift (a k))

/-- The Rust oracle, lifted, is the model's masked virtual polynomial at `piS2`. -/
theorem oracle_lift (hr : Refines r x) (v : Fin 10 → QM31Exact) :
    lift (r.oracle v) = virtualPolyZ (maskClaimsR0 ConcretePackBasis.basis) piS2
      (AspisRefine.WideW1X.pubE x) ConcretePackBasis.basis (r.trace x) (fun i => lift (r.pre i))
      (lift r.eta) (fun k => lift (v k)) := by
  obtain ⟨-, hmask, hclaims, hterm⟩ := hr
  have hx : lift (extraRust (dcOf r.d) (v 8) (v 9)) =
      honestExtra piS2 (r.trace x) (fun k => lift (v k)) 28 := by
    rw [map_extraRust, map_dcOf, trace_28 r x]
    exact extra_eq piS2 piS2_symm (r.trace x) (fun k => lift (v k))
  simp only [RustSem.oracle, map_add, map_mul, hmask, hclaims, hterm, hx, virtualPolyZ, maskClaimsR0]
  ring

/-- Item (a): the ten round polynomials on the wire are `HonestSemanticSumcheck.polys` at the
run's alpha, with `pi = piS2`. -/
theorem polys_lift (hr : Refines r x) (pl : SemanticPrefixCodec.Full)
    (hpl : ∀ j k, (coeffAt pl j k).val = lift ((r.round j).coeff k.val)) :
    (fun j => polynomial (coeffAt pl j)) =
      AspisRefine.HonestSemanticSumcheck.polys ConcretePackBasis.basis piS2
        (AspisRefine.WideW1X.pubE x) (r.trace x) (fun i => lift (r.pre i)) (lift r.eta)
        (fun j => lift (r.alpha j)) := by
  funext j
  have hdeg : ((r.round j).map lift).natDegree ≤ 27 :=
    natDegree_map_le.trans (interp_natDegree _)
  have e : polynomial (coeffAt pl j) =
      ∑ k : Fin 28, C (((r.round j).map lift).coeff k.val) * X ^ k.val := by
    unfold polynomial
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hpl, Polynomial.coeff_map]
  rw [e, wire_poly _ hdeg]
  exact map_rust_round lift node_inj _ (AspisRefine.HonestSemanticSumcheck.degree _ _ _ _ _ _)
    r.oracle (oracle_lift r x hr) r.alpha j

/-- Item (b): the row-14 claim is `maskTotal` at `piS2`. -/
theorem claim_lift (hr : Refines r x) :
    lift r.maskSum = maskTotal (maskClaimsR0 ConcretePackBasis.basis) piS2 (r.trace x) := by
  obtain ⟨-, hmask, -, -⟩ := hr
  rw [RustSem.maskSum, map_maskSumRust, map_dcOf, trace_28 r x]
  apply maskSum_eq
  intro row
  have h1 : (fun c : Fin 16 => lift (r.cols (Fin.castLE (by omega) c) row)) =
      fun c => r.trace x (Fin.castLE (by omega) c) row :=
    funext fun c => cols_lift r x _ (by show c.val ≠ 26; omega) row
  have h2 : (fun c : Fin 10 => lift (r.cols ⟨16 + c.val, by omega⟩ row)) =
      fun c => r.trace x ⟨16 + c.val, by omega⟩ row :=
    funext fun c => cols_lift r x _ (by show 16 + c.val ≠ 26; omega) row
  simp only [RustSem.rowMask, hmask]
  rw [h1, h2, cols_lift r x 27 (by decide) row, ofBool_lift]
  rfl

/-- Item (c): the verifier's terminal at the read view is `virtualPolyZ` at the run's alpha. -/
theorem terminal_lift (hr : Refines r x) (data : MatchingSupport.Data WideExact)
    (wd : CanonicalCutEnrichedTranscript.Words)
    (rc2 : SemanticPayloadView.State → SemanticPayloadView.InitialWord × SemanticPayloadView.InitialWord)
    (pl : SemanticPrefixCodec.Full) (ch : Fin 25 → WideExact)
    (hlen : (pairs rc2 pl ch).length = 25) (z0 z1 : WideExact)
    (hch : ∀ i, ch i = lift (r.chQ i))
    (hY : ∀ (j : Fin 3) l, data.Y ⟨j.val, by omega⟩ l = lift (r.claimsFn r.alpha j l))
    (hY3 : ∀ l, data.Y 3 l = lift (extraRust (dcOf (r.cols l)) (r.alpha 8) (r.alpha 9))) :
    terminal x (HonestSemanticReadW5.viewAt wd (pairs rc2 pl ch) hlen z0 z1) data =
      virtualPolyZ (maskClaimsR0 ConcretePackBasis.basis) piS2 (AspisRefine.WideW1X.pubE x)
        ConcretePackBasis.basis (r.trace x) (fun i => lift (r.pre i)) (lift r.eta)
        (fun j => ch ⟨15 + j.val, by omega⟩) := by
  obtain ⟨-, -, hclaims, -⟩ := hr
  have hsnd : (HonestSemanticReadW5.viewAt wd (pairs rc2 pl ch) hlen z0 z1).semantic.map Prod.snd =
      List.ofFn ch := pairs_snd rc2 pl ch
  have hg : ∀ i (hi : i < 25), (List.ofFn ch).getD i 0 = lift (r.chQ ⟨i, hi⟩) :=
    fun i hi => by rw [getD_ofFn _ i hi, hch]
  have hal : (fun j : Fin 10 => ch ⟨15 + j.val, by omega⟩) = fun j => lift (r.alpha j) :=
    funext fun j => hch _
  have hal' : (fun j : Fin 10 => (List.ofFn ch).getD (15 + j.val) 0) = fun j => lift (r.alpha j) :=
    funext fun j => hg _ (by omega)
  have hpre : (fun j : Fin 14 => (List.ofFn ch).getD j.val 0) = fun i => lift (r.pre i) :=
    funext fun j => hg _ (by omega)
  have hy : (fun (j : Fin 3) (l : Fin 29) => data.Y ⟨j.val, by omega⟩ l) =
      honestClaims (r.trace x) (fun k => lift (r.alpha k)) := by
    funext j l
    rw [hY, hclaims]
  have h0 : (List.ofFn ch).getD 0 0 = lift (r.pre 0) := hg 0 (by omega)
  have h1 : (List.ofFn ch).getD 1 0 = lift (r.pre 1) := hg 1 (by omega)
  have h2 : (List.ofFn ch).getD 2 0 = lift (r.pre 2) := hg 2 (by omega)
  have h13 : (List.ofFn ch).getD 13 0 = lift (r.pre 13) := hg 13 (by omega)
  have h14 : (List.ofFn ch).getD 14 0 = lift r.eta := hg 14 (by omega)
  unfold terminal
  rw [hsnd, hal', hpre, hy, h0, h1, h2, h13, h14, hal]
  unfold terminalZ virtualPolyZ virtualPoly maskClaimsR0
  rw [hY3 28, extra_lift r x 28 (by decide) r.alpha]

/-- A_semantic for one run, from what the Rust writes, the four refinements and W4's premises. -/
theorem endpoint_of_rust (w : SpendRelation.Wspend) (rs : TranscriptRounds)
    (data : MatchingSupport.Data WideExact) (wd : CanonicalCutEnrichedTranscript.Words)
    (rc2 : SemanticPayloadView.State → SemanticPayloadView.InitialWord × SemanticPayloadView.InitialWord)
    (pl : SemanticPrefixCodec.Full) (ch : Fin 25 → WideExact)
    (hlen : (pairs rc2 pl ch).length = 25) (z0 z1 : WideExact)
    (hread : LiteralOpeningView.read rs =
      some (HonestSemanticReadW5.viewAt wd (pairs rc2 pl ch) hlen z0 z1))
    (hw : Writes r pl ch data) (hr : Refines r x) (ht : TraceOK r x w) :
    EquationEndpoint x rs data := by
  obtain ⟨hch, hclaim, hpl, hY, hY3⟩ := hw
  have hal : (fun j : Fin 10 => ch ⟨15 + j.val, by omega⟩) = fun j => lift (r.alpha j) :=
    funext fun j => hch _
  have hid : TranscriptIdentifies x rs data
      (virtualPolyZ (maskClaimsR0 ConcretePackBasis.basis) piS2 (AspisRefine.WideW1X.pubE x)
        ConcretePackBasis.basis (r.trace x) (fun i => lift (r.pre i)) (lift r.eta))
      (maskTotal (maskClaimsR0 ConcretePackBasis.basis) piS2 (r.trace x))
      (AspisRefine.HonestSemanticSumcheck.polys ConcretePackBasis.basis piS2
        (AspisRefine.WideW1X.pubE x) (r.trace x) (fun i => lift (r.pre i)) (lift r.eta)) := by
    refine identifies_of_payloads x rs data _ _ _ wd rc2 pl ch hlen z0 z1 hread ?_ ?_ ?_
    · rw [hal]
      exact polys_lift r x hr pl hpl
    · rw [hclaim]
      exact claim_lift r x hr
    · exact terminal_lift r x hr data wd rc2 pl ch hlen z0 z1 hch hY hY3
  obtain ⟨h, hp, hvar⟩ := ht
  rcases hvar with ⟨hv, hM, hpole⟩ | ⟨hv, hM, hpole⟩
  · exact A_semantic_withdrawal x w h hv piS2 r.pre (lift r.eta) r.pad hp r.C r.g r.d hM hpole
      rs data hid
  · exact A_semantic_transfer x w h hv piS2 r.pre (lift r.eta) r.pad hp r.C r.g r.d hM hpole
      rs data hid

/-- Unconditional `A_semantic` for one run under the muted copy residual (no `OffPole`). -/
theorem endpoint_of_rust_total (w : SpendRelation.Wspend) (rs : TranscriptRounds)
    (data : MatchingSupport.Data WideExact) (wd : CanonicalCutEnrichedTranscript.Words)
    (rc2 : SemanticPayloadView.State → SemanticPayloadView.InitialWord × SemanticPayloadView.InitialWord)
    (pl : SemanticPrefixCodec.Full) (ch : Fin 25 → WideExact)
    (hlen : (pairs rc2 pl ch).length = 25) (z0 z1 : WideExact)
    (hread : LiteralOpeningView.read rs =
      some (HonestSemanticReadW5.viewAt wd (pairs rc2 pl ch) hlen z0 z1))
    (hw : Writes r pl ch data) (hr : Refines r x) (ht : TraceOKTotal r x w) :
    EquationEndpoint x rs data := by
  obtain ⟨hch, hclaim, hpl, hY, hY3⟩ := hw
  have hal : (fun j : Fin 10 => ch ⟨15 + j.val, by omega⟩) = fun j => lift (r.alpha j) :=
    funext fun j => hch _
  have hid : TranscriptIdentifies x rs data
      (virtualPolyZ (maskClaimsR0 ConcretePackBasis.basis) piS2 (AspisRefine.WideW1X.pubE x)
        ConcretePackBasis.basis (r.trace x) (fun i => lift (r.pre i)) (lift r.eta))
      (maskTotal (maskClaimsR0 ConcretePackBasis.basis) piS2 (r.trace x))
      (AspisRefine.HonestSemanticSumcheck.polys ConcretePackBasis.basis piS2
        (AspisRefine.WideW1X.pubE x) (r.trace x) (fun i => lift (r.pre i)) (lift r.eta)) := by
    refine identifies_of_payloads x rs data _ _ _ wd rc2 pl ch hlen z0 z1 hread ?_ ?_ ?_
    · rw [hal]
      exact polys_lift r x hr pl hpl
    · rw [hclaim]
      exact claim_lift r x hr
    · exact terminal_lift r x hr data wd rc2 pl ch hlen z0 z1 hch hY hY3
  obtain ⟨h, hp, hvar⟩ := ht
  rcases hvar with ⟨hv, hM⟩ | ⟨hv, hM⟩
  · exact A_semantic_withdrawal_total x w h hv piS2 r.pre (lift r.eta) r.pad hp r.C r.g r.d hM
      rs data hid
  · exact A_semantic_transfer_total x w h hv piS2 r.pre (lift r.eta) r.pad hp r.C r.g r.d hM
      rs data hid

end Run

/-! ### The relation `HonestW6` and the ten attachments -/
section Assembly
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft AspisR1.OraclePortStoredDecisionDraftC4
open AspisRefine.HonestTranscriptW5 AspisRefine.HonestFinalRowsW5 AspisRefine.HonestSemanticReadW5
open AspisRefine.HonestRunW5

/-- `HonestW5`'s run, plus: the semantic rows and `Y` are what the Rust semantic prover writes
(`Writes`), the four Rust refinements (`Refines`), W4's trace premises (`TraceOK`), and the
matching data is the opening construction at the run's coefficient table, with
`q0 = batch m gamma`. -/
def HonestW6 : CompleteV2.Arith.HonestRun :=
  fun x w H p q tr data q0 => ∃ c : Choices, Holds c x H p q tr data ∧
    (∃ r : RustSem, Writes r (semAt (c.S H data q) H c.pub (c.st data q) c.semRule)
        (fun i => chalVal (chalAt (c.S H data q) H c.pub (c.st data q) i.val)) data ∧
      Refines r x ∧ TraceOK r x w) ∧
    ∃ (m : AspisRefine.HonestOpeningClaims.Coeffs) (rr : AspisRefine.HonestOpeningClaims.Rows)
      (g k a0 a1 : WideExact) (root : AspisV8R19.SourceDuplexStep.State),
      data = AspisRefine.HonestOpeningMatches.matching m rr g k a0 a1 root ∧
      q0 = AspisRefine.HonestOpeningClaims.batch m g

theorem to_w5 : ∀ x w H p q tr data q0, HonestW6 x w H p q tr data q0 →
    HonestW5 x w H p q tr data q0 := by
  rintro x w H p q tr data q0 ⟨c, h, -, -⟩
  exact ⟨c, h⟩

theorem A_semantic_w6 : ∀ x w H p q tr data q0, HonestW6 x w H p q tr data q0 →
    SpendRelation.Rspend x w → EquationEndpoint x ((typedRows p q tr).take 33) data := by
  rintro x w H p q tr data q0 ⟨c, h, ⟨r, hw, hr, ht⟩, -⟩ -
  obtain ⟨z0, z1, hlen, hread, -, -⟩ := opening_read c.D c.E (c.S H data q) H c.pub (c.st data q)
    c.semRule c.root c.c1 c.c2 h.sem_rows p q 40 (by omega) _ _ h.open_rows.r25 h.open_rows.r26
  rw [h.transcript]
  exact endpoint_of_rust r x w _ data _ _ _ _ hlen z0 z1 hread hw hr ht

theorem six_w6 : ∀ x w H p q tr data q0, HonestW6 x w H p q tr data q0 →
    CompleteV2.Arith.Q0Facts data q0 ∧ (∀ i, MatchingSupport.match0 data (q i)) ∧
      (∀ i, MatchingSupport.match1 data (q i)) := by
  rintro x w H p q tr data q0 ⟨-, -, -, m, rr, g, k, a0, a1, root, hD, hq⟩
  obtain ⟨-, hq0, hm0, hm1, -⟩ :=
    CompleteV2.Arith.matching_any_challenges m rr g k a0 a1 root data hD q 0 0 (fun _ => 0)
  subst hq
  exact ⟨hq0, hm0, hm1⟩

/-- `arithmetic_complete` at `HonestW6`: every attachment discharged. -/
theorem arithmetic_w6 :
    ∀ (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend) (H : Bytes → AspisV8R19.SourceDuplexStep.State)
      (p : Parsed) (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
      (data : MatchingSupport.Data AspisAcceptance.EW) (q0 : Fin 1024 → AspisAcceptance.EW),
      SpendRelation.Rspend x w → HonestW6 x w H p q tr data q0 →
      queries (AspisOneTx.take33 tr) = some q →
      AspisR33.arithmeticSR33 p q tr = true :=
  CompleteV2.Arith.arithmetic_complete HonestW6
    (fun x w H p q tr data q0 h => pub_w5 x w H p q tr data q0 (to_w5 x w H p q tr data q0 h))
    (fun x w H p q tr data q0 h => A_fields_w5 x w H p q tr data q0 (to_w5 x w H p q tr data q0 h))
    (fun x w H p q tr data q0 h => A_read_w5 x w H p q tr data q0 (to_w5 x w H p q tr data q0 h))
    A_semantic_w6
    (fun x w H p q tr data q0 h _ => (six_w6 x w H p q tr data q0 h).1.1)
    (fun x w H p q tr data q0 h _ => (six_w6 x w H p q tr data q0 h).1.2.1)
    (fun x w H p q tr data q0 h _ => (six_w6 x w H p q tr data q0 h).1.2.2.1)
    (fun x w H p q tr data q0 h _ => (six_w6 x w H p q tr data q0 h).1.2.2.2)
    (fun x w H p q tr data q0 h _ => (six_w6 x w H p q tr data q0 h).2.1)
    (fun x w H p q tr data q0 h _ => (six_w6 x w H p q tr data q0 h).2.2)
    (fun x w H p q tr data q0 h => A_final_w5 x w H p q tr data q0 (to_w5 x w H p q tr data q0 h))

end Assembly

#print axioms pairs_snd
#print axioms identifies_of_payloads
#print axioms node_inj
#print axioms cols_lift
#print axioms extra_lift
#print axioms oracle_lift
#print axioms polys_lift
#print axioms claim_lift
#print axioms terminal_lift
#print axioms endpoint_of_rust
#print axioms to_w5
#print axioms A_semantic_w6
#print axioms six_w6
#print axioms arithmetic_w6
end AspisRefine.IdentifyW6
