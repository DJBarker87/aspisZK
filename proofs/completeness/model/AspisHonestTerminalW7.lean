import AspisHonestPointClaimsW7
import AspisSemanticTerminalWide
import AspisSemBEvaluate
import AspisSemBPublicDigest

/-! W7, part 2 (1 December 2026): Refines (iv), `terminal_qm31` against `virtualPoly`.

The oracle closure of host_semantic.rs `build_with_helper_mode` (ca8ecf2f3c4) calls
`public.terminal_qm31(&claims, point, &challenges)` of aspis-statement
pool_v1/pair_forest_semantic_terminal.rs. That function is in the AspisX1 emission of the verifier
pin e029f5d5622, and crates/aspis-statement and crates/aspis-core are byte-identical between that
pin and ca8ecf2f3c4 (`git diff --stat` empty). Its refinement is the verifier lane's
`AspisRefine.Semantic.terminal_qm31_wide_refines` (17 November, P2-SEM), whose two source facts
are the proved `SemBFact_public_digest_packed` and `SemBFact_evaluate_with_selectors`.

`TermRun r x` is what one prover run supplies about this call:
- the emitted public `pubR` of the run, its semantic adapter `sp`, and that `sp` maps to `pubE x`;
- canonicity of the public fields the digest producer reads and of the five challenge records;
- the run's `Challenges` record is the run's rows 0..13 (`r.pre`);
- `run`: at every canonical claim table and point the emitted `terminal_qm31` returns `Ok out`, and
  `r.termFn` is `absQM31 out` there. This is the definition of `termFn` as the Rust function on
  canonical representatives, together with the non-abort of that call. The non-abort is a
  property of the Rust run (part of ROW12-SCOPE's W6, abort-freeness), not proved here.

Proved: `refines_iv` (Refines (iv)) from `TermRun`, Refines (iii) and the two library contracts
`arrayMap` and `rangeClone` of the verifier lane (trust rows, unchanged). -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.TerminalW7
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase AspisWideTower
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisRefine.IdentifyW6

abbrev QA := aspis_core.field.QM31
abbrev Chal := aspis_core.state_only_prefix.r0.Challenges

/-! ### Canonical representatives -/

theorem absCM31_surj (z : CM31Exact) : ∃ x : aspis_core.field.CM31, CanonCM31 x ∧ absCM31 x = z := by
  rcases z with ⟨a, b⟩
  obtain ⟨x, hx, ex⟩ := absM31_surjective a
  obtain ⟨y, hy, ey⟩ := absM31_surjective b
  refine ⟨⟨x, y⟩, ⟨hx, hy⟩, ?_⟩
  change (⟨absM31 x, absM31 y⟩ : CM31Exact) = _
  rw [ex, ey]

theorem absQM31_surj (z : QM31Exact) : ∃ x : QA, CanonQM31 x ∧ absQM31 x = z := by
  rcases z with ⟨a, b⟩
  obtain ⟨x, hx, ex⟩ := absCM31_surj a
  obtain ⟨y, hy, ey⟩ := absCM31_surj b
  refine ⟨⟨x, y⟩, ⟨hx, hy⟩, ?_⟩
  change (⟨absCM31 x, absCM31 y⟩ : QM31Exact) = _
  rw [ex, ey]

/-- The canonical representative of a model QM31. -/
def rep (z : QM31Exact) : QA := Classical.choose (absQM31_surj z)

theorem rep_canon (z : QM31Exact) : CanonQM31 (rep z) := (Classical.choose_spec (absQM31_surj z)).1
theorem abs_rep (z : QM31Exact) : absQM31 (rep z) = z := (Classical.choose_spec (absQM31_surj z)).2

/-- An emitted array from its entries. -/
def arrOf {α : Type} {N : Usize} (f : Fin N.val → α) : Array α N :=
  Array.from (List.ofFn f) (by simp)

theorem arrayAt_arrOf {α : Type} {N : Usize} (f : Fin N.val → α) (j : Fin N.val) :
    Semantic.arrayAt (arrOf f) j = f j := by
  simp [Semantic.arrayAt, arrOf]

/-! ### What one run supplies about `terminal_qm31` -/

/-- Canonicity of the public fields read by `public_digest_packed` and `composition_parts`. -/
def PubCanon (p : SemanticPublic) : Prop :=
  (∀ j, CanonM31 (Semantic.arrayAt p.anchor j)) ∧ (∀ j, CanonM31 (Semantic.arrayAt p.nullifier j)) ∧
  (∀ v, p.recipient = some v → ∀ j, CanonM31 (Semantic.arrayAt v j)) ∧
  (∀ j, CanonM31 (Semantic.arrayAt p.change j)) ∧
  (∀ k j, CanonM31 (Semantic.arrayAt (Semantic.arrayAt p.transition.live_snapshot.frontier k) j)) ∧
  (∀ j, CanonM31 (Semantic.arrayAt p.transition.candidate_afterstate.next_root j)) ∧
  (∀ k j, CanonM31 (Semantic.arrayAt (Semantic.arrayAt p.transition.candidate_afterstate.next_frontier k) j)) ∧
  CanonM31 p.asset_id ∧ CanonM31 (core.option.Option.unwrap_or p.withdrawal_amount 0#u32)

structure TermRun (r : RustSem) (x : R0P.Public HonestSpend.M31) where
  pubR : r0.Public
  sp : SemanticPublic
  c : Chal
  hsem : r0.Public.semantic pubR = .ok sp
  hpub : AspisR1.SpendDataMap.mapPublic Semantic.maskEmbed (Semantic.semanticPublic sp) =
    AspisRefine.WideW1X.pubE x
  hcanon : PubCanon sp
  clam : CanonQM31 c.lambda
  cchi : CanonQM31 c.chi
  ctheta : CanonQM31 c.theta
  cmu : CanonQM31 c.mu
  czc : ∀ j, CanonQM31 (Semantic.arrayAt c.zc j)
  elam : absQM31 c.lambda = r.pre 0
  echi : absQM31 c.chi = r.pre 1
  etheta : absQM31 c.theta = r.pre 2
  emu : absQM31 c.mu = r.pre 13
  ezc : ∀ j : Fin 10, absQM31 (Semantic.arrayAt c.zc j) = r.pre ⟨3 + j.val, by omega⟩
  run : ∀ (claims : Array (Array QA 29#usize) 3#usize) (point : Array QA 10#usize),
    (∀ i j, CanonQM31 (Semantic.arrayAt (Semantic.arrayAt claims i) j)) →
    (∀ j, CanonQM31 (Semantic.arrayAt point j)) →
    ∃ out, r0.Public.terminal_qm31 pubR claims point c = .ok (.Ok out) ∧
      absQM31 out = r.termFn (fun i j => absQM31 (Semantic.arrayAt (Semantic.arrayAt claims i) j))
        (fun k => absQM31 (Semantic.arrayAt point k))

/-! ### Refines (iv) -/

theorem refines_iv
    (r : RustSem) (x : R0P.Public HonestSpend.M31) (t : TermRun r x)
    (hclaims : ∀ v j l, IdentifyW6.lift (r.claimsFn v j l) =
      R0P.SemSource.honestClaims (r.trace x) (fun k => IdentifyW6.lift (v k)) j l)
    (v : Fin 10 → QM31Exact) :
    IdentifyW6.lift (r.termFn (r.claimsFn v) v) = R0P.SemSource.virtualPoly (AspisRefine.WideW1X.pubE x)
      AspisR1.ConcretePackBasis.basis (r.trace x) (fun i => IdentifyW6.lift (r.pre i)) (fun k => IdentifyW6.lift (v k)) := by
  let claimsA : Array (Array QA 29#usize) 3#usize :=
    arrOf (fun i => arrOf (fun j => rep (r.claimsFn v i j)))
  let pointA : Array QA 10#usize := arrOf (fun k => rep (v k))
  have hcl : ∀ i j, Semantic.arrayAt (Semantic.arrayAt claimsA i) j = rep (r.claimsFn v i j) := by
    intro i j
    simp only [claimsA, arrayAt_arrOf]
  have hpt : ∀ k, Semantic.arrayAt pointA k = rep (v k) := by
    intro k
    simp only [pointA, arrayAt_arrOf]
  have cc : ∀ i j, CanonQM31 (Semantic.arrayAt (Semantic.arrayAt claimsA i) j) := by
    intro i j; rw [hcl]; exact rep_canon _
  have cp : ∀ j, CanonQM31 (Semantic.arrayAt pointA j) := by
    intro j; rw [hpt]; exact rep_canon _
  obtain ⟨out, hout, habs⟩ := t.run claimsA pointA cc cp
  have pc := t.hcanon
  have hdig := fun (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
      (s : Semantic.Selectors) (hz : ∀ j, CanonQM31 (Semantic.arrayAt o.z j)) (_ : ∀ j, CanonQM31 (Semantic.arrayAt o.succ_z j))
      (_ : ∀ j, CanonQM31 (Semantic.arrayAt o.xor12_z j))
      (hh : ∀ j, CanonQM31 (Semantic.arrayAt s.high j)) (hl : ∀ j, CanonQM31 (Semantic.arrayAt s.low j)) =>
    Semantic.SemBFact_public_digest_packed t.sp o s hh hl hz pc.1 pc.2.1 pc.2.2.1 pc.2.2.2.1
      pc.2.2.2.2.1 pc.2.2.2.2.2.1 pc.2.2.2.2.2.2.1
  obtain ⟨-, heq⟩ := Semantic.terminal_qm31_wide_refines t.sp claimsA pointA t.c
    cc cp t.ctheta pc.2.2.2.2.2.2.2.1 pc.2.2.2.2.2.2.2.2 hdig
    (Semantic.SemBFact_evaluate_with_selectors t.sp t.c.lambda t.c.chi t.clam t.cchi)
    t.pubR t.hsem t.czc t.cmu out hout
  have ecl : ∀ i j, Semantic.maskEmbed (absQM31 (Semantic.arrayAt (Semantic.arrayAt claimsA i) j)) =
      R0P.SemSource.honestClaims (r.trace x) (fun k => IdentifyW6.lift (v k)) i j := by
    intro i j
    rw [hcl, abs_rep]
    exact hclaims v i j
  have ept : ∀ k, Semantic.maskEmbed (absQM31 (Semantic.arrayAt pointA k)) = IdentifyW6.lift (v k) := by
    intro k
    rw [hpt, abs_rep]
  have ezc : ∀ j : Fin 10, Semantic.maskEmbed (absQM31 (Semantic.arrayAt t.c.zc j)) =
      IdentifyW6.lift (r.pre ⟨3 + j.val, by omega⟩) := by
    intro j
    rw [t.ezc j]
  have elam : Semantic.maskEmbed (absQM31 t.c.lambda) = IdentifyW6.lift (r.pre 0) := by rw [t.elam]
  have echi : Semantic.maskEmbed (absQM31 t.c.chi) = IdentifyW6.lift (r.pre 1) := by rw [t.echi]
  have eth : Semantic.maskEmbed (absQM31 t.c.theta) = IdentifyW6.lift (r.pre 2) := by rw [t.etheta]
  have emu : Semantic.maskEmbed (absQM31 t.c.mu) = IdentifyW6.lift (r.pre 13) := by rw [t.emu]
  have hy : (fun i j => absQM31 (Semantic.arrayAt (Semantic.arrayAt claimsA i) j)) = r.claimsFn v := by
    funext i j
    rw [hcl, abs_rep]
  have hv : (fun k => absQM31 (Semantic.arrayAt pointA k)) = v := by
    funext k
    rw [hpt, abs_rep]
  have habs' : absQM31 out = r.termFn (r.claimsFn v) v := habs.trans (congrArg₂ r.termFn hy hv)
  rw [habs'] at heq
  simp only [t.hpub, ecl, ept, ezc, elam, echi, eth, emu] at heq
  rw [R0P.SemSource.virtualPoly]
  exact heq

/-- Refines (iii) and (iv) for a run whose `claimsFn` is `point_claims` as written, from
Refines (i) and `TermRun`. -/
theorem refines_iii_iv
    (r : RustSem) (x : R0P.Public HonestSpend.M31)
    (hc : r.claimsFn = PointClaimsW7.claimsRust r) (h26 : ∀ b, IdentifyW6.lift (r.h1 b) = r.trace x 26 b)
    (t : TermRun r x) :
    (∀ v j l, IdentifyW6.lift (r.claimsFn v j l) =
      R0P.SemSource.honestClaims (r.trace x) (fun k => IdentifyW6.lift (v k)) j l) ∧
    (∀ v, IdentifyW6.lift (r.termFn (r.claimsFn v) v) = R0P.SemSource.virtualPoly (AspisRefine.WideW1X.pubE x)
      AspisR1.ConcretePackBasis.basis (r.trace x) (fun i => IdentifyW6.lift (r.pre i)) (fun k => IdentifyW6.lift (v k))) :=
  ⟨PointClaimsW7.refines_iii r x hc h26,
    refines_iv r x t (PointClaimsW7.refines_iii r x hc h26)⟩

/-- W6's `Refines r x` with (iii) and (iv) discharged: what remains is Refines (i) (column 26),
Refines (ii) (`maskFn` is `maskValue`), that `claimsFn` is `point_claims` as written, and `TermRun`. -/
theorem refines_of
    (r : RustSem) (x : R0P.Public HonestSpend.M31)
    (h26 : ∀ b, IdentifyW6.lift (r.h1 b) = r.trace x 26 b)
    (hmask : ∀ c1 mo g v, IdentifyW6.lift (r.maskFn c1 mo g v) = R0P.Mask.maskValue
      AspisR1.ConcretePackBasis.basis (fun c => IdentifyW6.lift (c1 c)) (fun c => IdentifyW6.lift (mo c))
      (IdentifyW6.lift g) (fun k => IdentifyW6.lift (v k)))
    (hc : r.claimsFn = PointClaimsW7.claimsRust r) (t : TermRun r x) : Refines r x :=
  ⟨h26, hmask, (refines_iii_iv r x hc h26 t).1,
    (refines_iii_iv r x hc h26 t).2⟩

#print axioms absQM31_surj
#print axioms arrayAt_arrOf
#print axioms refines_iv
#print axioms refines_iii_iv
#print axioms refines_of
end AspisRefine.TerminalW7
