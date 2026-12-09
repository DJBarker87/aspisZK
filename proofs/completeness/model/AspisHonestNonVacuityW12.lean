import AspisHonestPublicW12
import AspisHonestPayloadW10
import AspisHonestOpeningRustW12

/-! W12 Goal 3: non-vacuity of `ComposeW11.complete_w11_wallet` and explicit report
of every uninhabitable premise.

1. FINDING F-W12-1 (`transition_rejects_ge_capacity`):
   `WalletW11.WalletHonest x w` only enforces `x.nextPairIndex < 2 ^ 64` (inherited
   from `Wallet64W7`), whereas Rust's `validate_transition` rejects every source
   `SemanticPublic` with `next_pair_index >= 2 ^ 20` (`POOL_V1_PAIR_CAPACITY`).
   Hence `TerminalW7.TermRun r x` is uninhabitable on `WalletW11.WalletHonest`
   whenever `2 ^ 20 ≤ x.nextPairIndex < 2 ^ 64`.

2. Positive non-vacuity (`honest_run_of_wallet_w12`):
   For an arbitrary `WalletW11.WalletHonest x w` and an arbitrary oracle `H`,
   given ONLY the external/uninhabitable interfaces:
   - the three Aeneas stdlib contracts (`ContractMap`, `ContractClone`, `ContractOpt`),
   - a source public `(pubR, sp)` with `r0.Public.semantic pubR = .ok sp`, projected
     public equality `hpub`, `PubCanon sp`, `SourceTransitionProvenance sp` (requiring
     `x.nextPairIndex < 2 ^ 20`), and `CanonicalFee`,
   - the byte/multiproof shell `(D, E, root, root2, c1, c2, vRule, c1v, c2v, v, sl, n0, n1, n2)`,
   off the two counted events (row-31 refusal and copy-helper pole at row 0/1),
   we exhibit `(p, q, tr, data, c, h, r, T, reg, sched, sorted, padQ, t)` inhabiting
   EVERY premise of `ComposeW11.complete_w11_wallet` except `hmatch : MatchW9.MatchW9 data q q0`.
   The remaining gap (`Holds` vs `MatchW9` on the same `p`, and causal `c2` after row 0/1)
   is reported plainly in RECORD-W12.md. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.NonVacuityW12
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase AspisWideTower
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisRefine.Semantic AspisR1
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open MixedLeafEncoding FoldedLeafCodec
open HonestTranscriptW5 HonestFieldsW5 HonestFinalRowsW5 HonestSemanticReadW5 HonestRunW5 HonestFrontW5
open AspisRefine.IdentifyW6 AspisRefine.ComposeW8
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft AspisR1.OraclePortStoredDecisionDraftC4
attribute [local instance] Classical.propDecidable

/-! ### 1. Finding F-W12-1: `validate_transition` rejects `next_pair_index ≥ 2^20` -/

/-- FINDING F-W12-1: Rust's `validate_transition` rejects every source public with
`next_pair_index ≥ 2^20` (`POOL_V1_PAIR_CAPACITY`), even though `WalletW11.WalletHonest`
allows any `x.nextPairIndex < 2^64`. -/
theorem transition_rejects_ge_capacity (p : SemanticPublic)
    (hge : 2 ^ 20 ≤ p.transition.live_snapshot.next_pair_index.val) :
    validate_transition p ≠ .ok (.Ok ()) := by
  intro h
  unfold validate_transition at h
  obtain ⟨b1, _, h⟩ := Relation.bind_ok_inv _ _ _ h
  cases b1 with
  | true => simp at h
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨b2, _, h⟩ := Relation.bind_ok_inv _ _ _ h
    cases b2 with
    | true => simp at h
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      by_cases hseq : p.transition.live_snapshot.sequence ≠ p.transition.live_snapshot.next_pair_index
      · simp only [bne_iff_ne, if_pos hseq] at h
        have he := Result.ok_injective h; cases he
      · simp only [bne_iff_ne, if_neg hseq] at h
        have hcap : aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY = .ok 1048576#u64 := by
          unfold aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY
          simp only [aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH]
          rfl
        rw [hcap, bind_ok] at h
        have hge' : p.transition.live_snapshot.next_pair_index ≥ 1048576#u64 := by
          change p.transition.live_snapshot.next_pair_index.val ≥ 1048576
          omega
        simp only [if_pos hge'] at h
        have he := Result.ok_injective h; cases he

/-! ### 2. Honest trace, registry, padding, maskFn, and TermRun constructors -/

/-- The unmasked model trace for any `WalletW11.WalletHonest x w`. -/
def honestTrace (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (hw : WalletW11.WalletHonest x w) : R0P.Trace HonestSpend.M31 :=
  match hv : x.variant with
  | .withdrawal => HonestCopyHelper.traceOf x w hw.1.1.1 hv
  | .privateTransfer => HonestCopyHelper.traceOfT x w hw.1.1 hv

private theorem honestTrace_withdrawal (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (hw : WalletW11.WalletHonest x w) (hv : x.variant = .withdrawal) :
    honestTrace x w hw = HonestCopyHelper.traceOf x w hw.1.1.1 hv := by
  unfold honestTrace
  split
  · rfl
  · rename_i h; rw [hv] at h; cases h

private theorem honestTrace_privateTransfer (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (hw : WalletW11.WalletHonest x w) (hv : x.variant = .privateTransfer) :
    honestTrace x w hw = HonestCopyHelper.traceOfT x w hw.1.1 hv := by
  unfold honestTrace
  split
  · rename_i h; rw [hv] at h; cases h
  · rfl

/-- The copy-registry built from `R0P.copyLinks` on `T`. -/
def honestReg (x : R0P.Public SemanticPublicWire.M31) (T : R0P.Trace HonestSpend.M31) :
    List (HelperColumnW8.RLink QM31Exact) :=
  let TQ := AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T
  R0P.copyLinks.map fun l =>
    { tag := (l.tag : QM31Exact)
      row := fun side => (HelperColumnW8.ep l side).row
      limbs := fun side => (R0P.copyEndpointTuple TQ l.tag (HelperColumnW8.ep l side)).2
      wt := R0P.copyLinkWeight l x.nextPairIndex x.variant }

private theorem lift_embedQ (v : HonestSpend.M31) :
    IdentifyW6.lift (AspisRefine.WideW1X.embedQ v) = AspisRefine.WideW1X.embed v := rfl

private theorem lift_copyEndpointTuple (T : R0P.Trace HonestSpend.M31) (tag : Nat)
    (e : R0P.CopyEndpoint) (i : Fin 16) :
    IdentifyW6.lift ((R0P.copyEndpointTuple
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) tag e).2 i) =
    (R0P.copyEndpointTuple (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) tag e).2 i := by
  unfold R0P.copyEndpointTuple R0P.copyPatternTuple
  dsimp only
  split_ifs with h
  · exact lift_embedQ _
  · exact map_zero IdentifyW6.lift

private theorem lift_copyLinkWeight (l : R0P.CopyLink) (idx : Nat) (v : R0P.Variant) :
    IdentifyW6.lift (R0P.copyLinkWeight l idx v : QM31Exact) =
      (R0P.copyLinkWeight l idx v : WideExact) := by
  unfold R0P.copyLinkWeight
  split <;> simp [apply_ite IdentifyW6.lift, map_one, map_zero]

theorem honestReg_reads (x : R0P.Public SemanticPublicWire.M31) (T : R0P.Trace HonestSpend.M31) :
    HelperColumnW8.RegReads IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) (honestReg x T) := by
  unfold HelperColumnW8.RegReads honestReg
  rw [List.map_map]
  apply List.map_congr_left
  intro l _
  simp only [Function.comp]
  refine Prod.ext rfl (Prod.ext (map_natCast IdentifyW6.lift l.tag) (Prod.ext ?_ ?_))
  · funext side i
    exact lift_copyEndpointTuple T l.tag (HelperColumnW8.ep l side) i
  · exact lift_copyLinkWeight l x.nextPairIndex x.variant

/-- Honest `maskFn` extracted directly from `state_only_selected_mask_value_refines`. -/
def honestMaskFn : (Fin 16 → QM31Exact) → (Fin 10 → QM31Exact) → QM31Exact →
    (Fin 10 → QM31Exact) → QM31Exact :=
  fun c1 mo g pt =>
    let aA : Array aspis_core.field.QM31 16#usize :=
      TerminalW7.arrOf (fun j => TerminalW7.rep (c1 ⟨j.val, by have := j.isLt; scalar_tac⟩))
    let mA : Array aspis_core.field.QM31 10#usize :=
      TerminalW7.arrOf (fun j => TerminalW7.rep (mo ⟨j.val, by have := j.isLt; scalar_tac⟩))
    let pA : Array aspis_core.field.QM31 10#usize :=
      TerminalW7.arrOf (fun j => TerminalW7.rep (pt ⟨j.val, by have := j.isLt; scalar_tac⟩))
    absQM31 (Classical.choose (Semantic.state_only_selected_mask_value_refines aA mA
      (TerminalW7.rep g) pA
      (fun j => by simp only [aA, TerminalW7.arrayAt_arrOf]; exact TerminalW7.rep_canon _)
      (fun j => by simp only [mA, TerminalW7.arrayAt_arrOf]; exact TerminalW7.rep_canon _)
      (TerminalW7.rep_canon g)
      (fun j => by simp only [pA, TerminalW7.arrayAt_arrOf]; exact TerminalW7.rep_canon _)))

theorem honestMaskFn_def (r : RustSem) (h : r.maskFn = honestMaskFn) :
    MaskRefinesW8.MaskDef r := by
  intro a m g pt out ca cm cg cp hout
  rw [h]
  unfold honestMaskFn
  let aA : Array aspis_core.field.QM31 16#usize :=
    TerminalW7.arrOf (fun j => TerminalW7.rep (absQM31 (Semantic.arrayAt a ⟨j.val, by have := j.isLt; scalar_tac⟩)))
  let mA : Array aspis_core.field.QM31 10#usize :=
    TerminalW7.arrOf (fun j => TerminalW7.rep (absQM31 (Semantic.arrayAt m ⟨j.val, by have := j.isLt; scalar_tac⟩)))
  let pA : Array aspis_core.field.QM31 10#usize :=
    TerminalW7.arrOf (fun j => TerminalW7.rep (absQM31 (Semantic.arrayAt pt ⟨j.val, by have := j.isLt; scalar_tac⟩)))
  have caA : ∀ j, CanonQM31 (Semantic.arrayAt aA j) := fun j => by
    simp only [aA, TerminalW7.arrayAt_arrOf]; exact TerminalW7.rep_canon _
  have cmA : ∀ j, CanonQM31 (Semantic.arrayAt mA j) := fun j => by
    simp only [mA, TerminalW7.arrayAt_arrOf]; exact TerminalW7.rep_canon _
  have cpA : ∀ j, CanonQM31 (Semantic.arrayAt pA j) := fun j => by
    simp only [pA, TerminalW7.arrayAt_arrOf]; exact TerminalW7.rep_canon _
  have hspec := Classical.choose_spec (Semantic.state_only_selected_mask_value_refines aA mA
    (TerminalW7.rep (absQM31 g)) pA caA cmA (TerminalW7.rep_canon _) cpA)
  obtain ⟨out2, hout2, -, heq2⟩ := Semantic.state_only_selected_mask_value_refines a m g pt ca cm cg cp
  have ho : out2 = out := Result.ok_injective (hout2.symm.trans hout)
  subst ho
  apply Semantic.maskEmbed.injective
  refine hspec.2.2.trans (Eq.trans ?_ heq2.symm)
  congr 1
  · funext c; exact congrArg Semantic.maskEmbed (by simp only [aA, TerminalW7.arrayAt_arrOf, TerminalW7.abs_rep])
  · funext c; exact congrArg Semantic.maskEmbed (by simp only [mA, TerminalW7.arrayAt_arrOf, TerminalW7.abs_rep])
  · exact congrArg Semantic.maskEmbed (TerminalW7.abs_rep _)
  · funext j; exact congrArg Semantic.maskEmbed (by simp only [pA, TerminalW7.arrayAt_arrOf, TerminalW7.abs_rep]; rfl)

/-- Construct the `aspis_core.state_only_prefix.r0.Challenges` from `pre : Fin 14 → QM31Exact`. -/
def honestChal (pre : Fin 14 → QM31Exact) : aspis_core.state_only_prefix.r0.Challenges :=
  { lambda := TerminalW7.rep (pre 0)
    chi := TerminalW7.rep (pre 1)
    theta := TerminalW7.rep (pre 2)
    zc := TerminalW7.arrOf (fun j => TerminalW7.rep (pre ⟨3 + j.val, by have := j.isLt; scalar_tac⟩))
    mu := TerminalW7.rep (pre 13)
    eta := TerminalW7.rep 0 }

/-- Honest `termFn` extracted from `TerminalW10.terminal_qm31_total` via `PublicW12.publicChecks_of_wallet_w12`. -/
def honestTermFn
    (pubR : r0.Public) (sp : SemanticPublic) (hsem : r0.Public.semantic pubR = .ok sp)
    (pc : TerminalW7.PubCanon sp) (checks : TerminalW10.PublicChecks sp)
    (pre : Fin 14 → QM31Exact) :
    (Fin 3 → Fin 29 → QM31Exact) → (Fin 10 → QM31Exact) → QM31Exact :=
  fun claims pt =>
    let claimsA : Array (Array aspis_core.field.QM31 29#usize) 3#usize :=
      TerminalW7.arrOf (fun i => TerminalW7.arrOf (fun j =>
        TerminalW7.rep (claims ⟨i.val, by have := i.isLt; scalar_tac⟩ ⟨j.val, by have := j.isLt; scalar_tac⟩)))
    let pointA : Array aspis_core.field.QM31 10#usize :=
      TerminalW7.arrOf (fun k => TerminalW7.rep (pt ⟨k.val, by have := k.isLt; scalar_tac⟩))
    let c := honestChal pre
    absQM31 (Classical.choose (TerminalW10.terminal_qm31_total
      pubR sp hsem pc checks claimsA pointA c
      (fun i j => by simp only [claimsA, TerminalW7.arrayAt_arrOf]; exact TerminalW7.rep_canon _)
      (fun k => by simp only [pointA, TerminalW7.arrayAt_arrOf]; exact TerminalW7.rep_canon _)
      (TerminalW7.rep_canon _) (TerminalW7.rep_canon _) (TerminalW7.rep_canon _)
      (fun j => by simp only [c, honestChal, TerminalW7.arrayAt_arrOf]; exact TerminalW7.rep_canon _)
      (TerminalW7.rep_canon _)))

/-- Constructs `TerminalW7.TermRun r x` from `PublicW12.publicChecks_of_wallet_w12` and
`TerminalW10.terminal_qm31_total`. -/
def honestTermRun
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (hw : WalletW11.WalletHonest x w)
    (pubR : r0.Public) (sp : SemanticPublic) (hsem : r0.Public.semantic pubR = .ok sp)
    (hpub : SpendDataMap.mapPublic Semantic.maskEmbed (Semantic.semanticPublic sp) =
      AspisRefine.WideW1X.pubE x)
    (pc : TerminalW7.PubCanon sp)
    (hprov : TransitionW11.SourceTransitionProvenance sp)
    (hfeeCanon : Semantic.CanonicalFee sp.fee_amount sp.fee_payout_token_account)
    (r : RustSem)
    (hterm : r.termFn = honestTermFn pubR sp hsem pc
      (PublicW12.publicChecks_of_wallet_w12 sp x w hw hpub pc hprov hfeeCanon) r.pre) :
    TerminalW7.TermRun r x := by
  let checks := PublicW12.publicChecks_of_wallet_w12 sp x w hw hpub pc hprov hfeeCanon
  refine {
    pubR := pubR
    sp := sp
    c := honestChal r.pre
    hsem := hsem
    hpub := hpub
    hcanon := pc
    clam := TerminalW7.rep_canon _
    cchi := TerminalW7.rep_canon _
    ctheta := TerminalW7.rep_canon _
    cmu := TerminalW7.rep_canon _
    czc := fun j => by simp only [honestChal, TerminalW7.arrayAt_arrOf]; exact TerminalW7.rep_canon _
    elam := TerminalW7.abs_rep _
    echi := TerminalW7.abs_rep _
    etheta := TerminalW7.abs_rep _
    emu := TerminalW7.abs_rep _
    ezc := fun j => by simp only [honestChal, TerminalW7.arrayAt_arrOf, TerminalW7.abs_rep]
    run := ?_
  }
  intro claims point cc cp
  obtain ⟨out, hout, -⟩ := TerminalW10.terminal_qm31_total
    pubR sp hsem pc checks claims point (honestChal r.pre) cc cp
    (TerminalW7.rep_canon _) (TerminalW7.rep_canon _) (TerminalW7.rep_canon _)
    (fun j => by simp only [honestChal, TerminalW7.arrayAt_arrOf]; exact TerminalW7.rep_canon _)
    (TerminalW7.rep_canon _)
  refine ⟨out, hout, ?_⟩
  rw [hterm]
  unfold honestTermFn
  let claimsA : Array (Array aspis_core.field.QM31 29#usize) 3#usize :=
    TerminalW7.arrOf (fun i => TerminalW7.arrOf (fun j =>
      TerminalW7.rep (absQM31 (Semantic.arrayAt (Semantic.arrayAt claims ⟨i.val, by have := i.isLt; scalar_tac⟩)
        ⟨j.val, by have := j.isLt; scalar_tac⟩))))
  let pointA : Array aspis_core.field.QM31 10#usize :=
    TerminalW7.arrOf (fun k => TerminalW7.rep (absQM31 (Semantic.arrayAt point ⟨k.val, by have := k.isLt; scalar_tac⟩)))
  have hspec := Classical.choose_spec (TerminalW10.terminal_qm31_total
    pubR sp hsem pc checks claimsA pointA (honestChal r.pre)
    (fun i j => by simp only [claimsA, TerminalW7.arrayAt_arrOf]; exact TerminalW7.rep_canon _)
    (fun k => by simp only [pointA, TerminalW7.arrayAt_arrOf]; exact TerminalW7.rep_canon _)
    (TerminalW7.rep_canon _) (TerminalW7.rep_canon _) (TerminalW7.rep_canon _)
    (fun j => by simp only [honestChal, TerminalW7.arrayAt_arrOf]; exact TerminalW7.rep_canon _)
    (TerminalW7.rep_canon _))
  have hrep_canon : ∀ q : aspis_core.field.QM31, CanonQM31 q → TerminalW7.rep (absQM31 q) = q := by
    intro q cq
    have heq := TerminalW7.abs_rep (absQM31 q)
    rcases q with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    rcases cq with ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    have hcr := TerminalW7.rep_canon (absQM31 ⟨⟨a, b⟩, ⟨c, d⟩⟩)
    rcases hr : TerminalW7.rep (absQM31 ⟨⟨a, b⟩, ⟨c, d⟩⟩) with ⟨⟨a', b'⟩, ⟨c', d'⟩⟩
    rw [hr] at heq hcr
    rcases hcr with ⟨⟨ha', hb'⟩, ⟨hc', hd'⟩⟩
    have hm : ∀ u v : aspis_core.field.M31, CanonM31 u → CanonM31 v → absM31 u = absM31 v → u = v := by
      intro u v hu hv huv
      have hmod := congrArg ZMod.val huv
      rw [absM31, absM31, ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at hmod
      exact UScalar.val_eq_imp u v hmod
    have e1 : a' = a := hm a' a ha' ha (congrArg (fun z : QM31Exact => z.1.1) heq)
    have e2 : b' = b := hm b' b hb' hb (congrArg (fun z : QM31Exact => z.1.2) heq)
    have e3 : c' = c := hm c' c hc' hc (congrArg (fun z : QM31Exact => z.2.1) heq)
    have e4 : d' = d := hm d' d hd' hd (congrArg (fun z : QM31Exact => z.2.2) heq)
    subst e1 e2 e3 e4; rfl
  let _ : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩
  let _ : Inhabited (Array aspis_core.field.QM31 29#usize) := ⟨Semantic.arrayAt claims ⟨0, by scalar_tac⟩⟩
  have arr_ext : ∀ {α : Type} [Inhabited α] {n : Usize} (u v : Array α n),
      (∀ i : Fin n.val, Semantic.arrayAt u i = Semantic.arrayAt v i) → u = v := by
    intro α _ n u v h
    apply Aeneas.Std.Array.ext
    apply List.ext_getElem
    · rw [u.property, v.property]
    · intro i hi1 hi2
      have hi : i < n.val := by rw [← u.property]; exact hi1
      have hj := h ⟨i, hi⟩
      simpa [Semantic.arrayAt, getElem!_pos u.val i hi1, getElem!_pos v.val i hi2] using hj
  have hp_eq : pointA = point := by
    apply arr_ext
    intro i
    have h1 : Semantic.arrayAt pointA i = TerminalW7.rep (absQM31 (Semantic.arrayAt point i)) := by
      simp only [pointA, TerminalW7.arrayAt_arrOf]
    rw [h1, hrep_canon _ (cp i)]
  have hc_eq : claimsA = claims := by
    apply arr_ext
    intro i
    apply arr_ext
    intro j
    have h1 : Semantic.arrayAt (Semantic.arrayAt claimsA i) j =
        TerminalW7.rep (absQM31 (Semantic.arrayAt (Semantic.arrayAt claims i) j)) := by
      simp only [claimsA, TerminalW7.arrayAt_arrOf]
    rw [h1, hrep_canon _ (cc i j)]
  have hres : pubR.terminal_qm31 claimsA pointA (honestChal r.pre) = .ok (.Ok out) := by
    rw [hc_eq, hp_eq]; exact hout
  exact congrArg absQM31 (core.result.Result.Ok.inj (Result.ok_injective (hres.symm.trans hspec.1)))

attribute [local irreducible] honestMaskFn honestTermFn honestReg

/-! ### 3. Causal row-0/row-1 congruence and honest-run inhabitation of `complete_w11_wallet` -/

private theorem prefixOf_congr (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (s1 s2 : Step) (n : Nat)
    (h : ∀ i < n, ∀ P, s1 i P = s2 i P) :
    prefixOf stored H pub s1 n = prefixOf stored H pub s2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hpre := ih (fun i hi P => h i (by omega) P)
    have hrm : ∀ P, rowMsg stored s1 n P = rowMsg stored s2 n P := by
      intro P
      unfold rowMsg
      split_ifs
      · rfl
      · exact h n (by omega) P
    unfold prefixOf
    rw [hpre]
    dsimp only
    rw [hrm]

private theorem chalAt_congr (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (s1 s2 : Step) (n : Nat)
    (h : ∀ i ≤ n, ∀ P, s1 i P = s2 i P) :
    chalAt stored H pub s1 n = chalAt stored H pub s2 n := by
  have hpre := prefixOf_congr stored H pub s1 s2 n (fun i hi P => h i (by omega) P)
  have hrm : ∀ P, rowMsg stored s1 n P = rowMsg stored s2 n P := by
    intro P
    unfold rowMsg
    split_ifs
    · rfl
    · exact h n le_rfl P
  unfold chalAt msgAt
  rw [hpre, hrm]

private theorem baseRule_sem_lt14 (r1 r2 : RustSem) (root root2 : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (o1 o2 : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (i : Nat) (hi : i < 14) (P : LiteralTranscript.Prefix) :
    baseRule (PayloadW10.semRule r1 root2) root c1 c2 o1 vRule i P =
      baseRule (PayloadW10.semRule r2 root2) root c1 c2 o2 vRule i P := by
  have hi25 : i < 25 := by omega
  unfold baseRule
  rw [dif_pos hi25, dif_pos hi25]
  unfold HonestSemanticReader.rowMessage HonestSemanticReader.message
  by_cases h0 : i = 0
  · simp [h0]
  · simp only [h0, ite_false]
    unfold PayloadW10.semRule PayloadW10.payloads
    have h14 : i ≠ 14 := by omega
    have h15 : ¬ (15 ≤ i) := by omega
    by_cases h2 : i = 2
    · simp [h2]
    · simp [h2, h14, h15]

/-- Inhabits ALL premises of `ComposeW11.complete_w11_wallet` EXCEPT `MatchW9.MatchW9 data q q0`,
for an arbitrary `WalletW11.WalletHonest x w` and an arbitrary oracle `H`, off the two counted
events (row-31 refusal and copy-helper pole at row 0/1), given the external stdlib contracts,
source public `(pubR, sp)` with provenance + canonical fee, and byte/multiproof shell. -/
theorem honest_run_of_wallet_w12
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (hw : WalletW11.WalletHonest x w) (H : Bytes → State)
    (pubR : r0.Public) (sp : SemanticPublic) (hsem : r0.Public.semantic pubR = .ok sp)
    (hpub : SpendDataMap.mapPublic Semantic.maskEmbed (Semantic.semanticPublic sp) =
      AspisRefine.WideW1X.pubE x)
    (pc : TerminalW7.PubCanon sp)
    (hprov : TransitionW11.SourceTransitionProvenance sp)
    (hfeeCanon : Semantic.CanonicalFee sp.fee_amount sp.fee_payout_token_account)
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (root root2 : State) (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (oTail : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (c1v : Nat → C1) (c2v : Nat → C2) (v : Nat → Folded) (sl : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256) :
    let T := honestTrace x w hw
    let reg := honestReg x T
    let sched := reg.map HelperColumnW8.RLink.row
    let sorted := ActiveW10.schedRows sched
    let padQ := HonestHelperW2.samplePad (K := QM31Exact) (fun _ => 0)
    let checks := PublicW12.publicChecks_of_wallet_w12 sp x w hw hpub pc hprov hfeeCanon
    let dummy0 : RustSem :=
      { C := T, h1 := fun _ => 0, g := fun _ => 0, d := fun _ => 0,
        pad := fun b => IdentifyW6.lift (padQ b), chQ := fun _ => 0,
        maskFn := honestMaskFn, claimsFn := fun _ _ _ => 0, termFn := fun _ _ => 0 }
    ∃ pub : LiteralTranscript.Public,
      pub.tag = 2 ∧ SemanticPublicWire.parsePublic pub.pubBytes = some x ∧
      let pre0 : Fin 14 → QM31Exact := fun i =>
        PayloadW10.unlift (chalVal (chalAt [] H pub
          (baseRule (PayloadW10.semRule dummy0 root2) root c1 c2 oTail vRule) i.val))
      HonestCopyHelper.OffPole (pre0 0) (pre0 1)
          (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) →
      ∃ h1 : Fin 1024 → QM31Exact,
        (HelperColumnW8.helperRust (pre0 0) (pre0 1) reg).bind
          (HelperColumnW8.applyPad (fun b => ActiveW10.activeRows sorted b = true) padQ) = some h1 ∧
        let base : RustSem :=
          { C := T, h1 := h1, g := fun _ => 0, d := fun _ => 0,
            pad := fun b => IdentifyW6.lift (padQ b),
            chQ := fun _ => 0,
            maskFn := honestMaskFn,
            claimsFn := PointClaimsW7.claimsRust
              { C := T, h1 := h1, g := fun _ => 0, d := fun _ => 0,
                pad := fun b => IdentifyW6.lift (padQ b), chQ := fun _ => 0,
                maskFn := honestMaskFn, claimsFn := fun _ _ _ => 0, termFn := fun _ _ => 0 },
            termFn := honestTermFn pubR sp hsem pc checks pre0 }
        let openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads :=
          fun P => { oTail P with row25 := PayloadW10.row25 base P }
        ¬ CompleteV2Row8.Row31Refused
            (chalAt [] H pub (baseRule (PayloadW10.semRule base root2) root c1 c2 openRule vRule) 31).1 →
        ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
          (data : MatchingSupport.Data AspisAcceptance.EW) (c : Choices)
          (h : Holds c x H p q tr data) (r : RustSem) (t : TerminalW7.TermRun r x),
          r.chQ = chQOf (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 h.sem_rows ∧
          SemanticPayloadView.claimAt14 (semAt (c.S H data q) H c.pub (c.st data q) c.semRule) =
            IdentifyW6.lift r.maskSum ∧
          (∀ j k, (SemanticPayloadView.coeffAt (semAt (c.S H data q) H c.pub (c.st data q) c.semRule) j k).val =
            IdentifyW6.lift ((r.round j).coeff k.val)) ∧
          c.o.row25 = beforeZ0 (r.claimsFn r.alpha)
            (fun l => LibraW6.extraRust (LibraW6.dcOf (r.cols l)) (r.alpha 8) (r.alpha 9)) ∧
          (HelperColumnW8.helperRust (r.pre 0) (r.pre 1) reg).bind
            (HelperColumnW8.applyPad (fun b => ActiveW10.activeRows sorted b = true) padQ) = some r.h1 ∧
          (r.pad = fun b => IdentifyW6.lift (padQ b)) ∧
          HonestHelperW2.ProverPad padQ ∧
          HelperColumnW8.RegReads IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
            (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) reg ∧
          HonestMaskReads.Agree r.C T ∧
          HonestCopyHelper.OffPole (r.pre 0) (r.pre 1)
            (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) ∧
          MaskRefinesW8.MaskDef r ∧
          r.claimsFn = PointClaimsW7.claimsRust r ∧
          TraceOK r x w := by
  dsimp only
  let T := honestTrace x w hw
  let reg := honestReg x T
  let sched := reg.map HelperColumnW8.RLink.row
  let sorted := ActiveW10.schedRows sched
  let padQ := HonestHelperW2.samplePad (K := QM31Exact) (fun _ => 0)
  let checks := PublicW12.publicChecks_of_wallet_w12 sp x w hw hpub pc hprov hfeeCanon
  let dummy0 : RustSem :=
    { C := T, h1 := fun _ => 0, g := fun _ => 0, d := fun _ => 0,
      pad := fun b => IdentifyW6.lift (padQ b), chQ := fun _ => 0,
      maskFn := honestMaskFn, claimsFn := fun _ _ _ => 0, termFn := fun _ _ => 0 }
  obtain ⟨pub, htag, hpubW⟩ := HonestNonVacuousW5.exists_public x hw.1.1.1.1 hw.1.2
  refine ⟨pub, htag, hpubW, ?_⟩
  intro hpole0
  let pre0 : Fin 14 → QM31Exact := fun i =>
    PayloadW10.unlift (chalVal (chalAt [] H pub
      (baseRule (PayloadW10.semRule dummy0 root2) root c1 c2 oTail vRule) i.val))
  have hreg : HelperColumnW8.RegReads IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) reg := honestReg_reads x T
  have hact : ∀ b, (ActiveW10.activeRows sorted b = true) ↔ R0P.CopyActiveRow b :=
    ActiveW10.hact_rust IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) reg hreg sched rfl sorted (fun _ => Iff.rfl)
  have hp : HonestHelperW2.ProverPad padQ := HonestHelperW2.samplePad_prover _
  have hpoleW : HonestCopyHelper.OffPole (IdentifyW6.lift (pre0 0)) (IdentifyW6.lift (pre0 1))
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) :=
    AspisRefine.WideW1X.offPole_wide (pre0 0) (pre0 1) T hpole0
  obtain ⟨h1, hh1, -⟩ := HelperColumnW8.col26_generic IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
    (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T)
    (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T)
    (pre0 0) (pre0 1) reg (fun b => ActiveW10.activeRows sorted b = true) padQ hreg hpoleW hp hact
    (fun _ _ _ => rfl)
  refine ⟨h1, hh1, ?_⟩
  intro hnotref
  let dummy1 : RustSem :=
    { C := T, h1 := h1, g := fun _ => 0, d := fun _ => 0,
      pad := fun b => IdentifyW6.lift (padQ b), chQ := fun _ => 0,
      maskFn := honestMaskFn, claimsFn := fun _ _ _ => 0, termFn := fun _ _ => 0 }
  let base : RustSem :=
    { C := T, h1 := h1, g := fun _ => 0, d := fun _ => 0,
      pad := fun b => IdentifyW6.lift (padQ b),
      chQ := fun _ => 0,
      maskFn := honestMaskFn,
      claimsFn := PointClaimsW7.claimsRust dummy1,
      termFn := honestTermFn pubR sp hsem pc checks pre0 }
  let openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads :=
    fun P => { oTail P with row25 := PayloadW10.row25 base P }
  let preB := HonestFrontW5.preH (PayloadW10.semRule base root2) root c1 c2 openRule vRule H pub c1v c2v v sl n0 n1 n2
  let semB := HonestFrontW5.semH (PayloadW10.semRule base root2) root c1 c2 openRule vRule H pub
  let oB := HonestFrontW5.oH (PayloadW10.semRule base root2) root c1 c2 openRule vRule H pub
  let stB := baseRule (PayloadW10.semRule base root2) root c1 c2 openRule vRule
  let hb := HonestFrontW5.base_front (PayloadW10.semRule base root2) root c1 c2 openRule vRule
    H pub c1v c2v v sl n0 n1 n2 x htag hpubW hnotref
  obtain ⟨q, hq⟩ := HonestFieldsW5.queries_ok D E (HonestExistsW5.S0 preB) H pub
    stB 40 (by omega) _ hb.open_rows.r31 hb.not_refused
  let rhoV := chalVal (chalAt (HonestExistsW5.S0 preB) H pub stB 32)
  let data := HonestOpeningReadW5.dataOf (HonestExistsW5.S0 preB) H pub stB oB (PayloadW10.semRule base root2)
    ⟨HonestExistsW5.S0 preB, semB⟩ q
  let h := HonestExistsW5.holds_mk D E preB semB pub stB (PayloadW10.semRule base root2) root c1 c2
    oB vRule HonestFrontW5.rhoMsg H x hb q rhoV data hq rfl rfl
  let c : Choices :=
    ⟨D, E, preB, semB, pub, stB, PayloadW10.semRule base root2, root, c1, c2, oB,
      vRule, HonestFrontW5.rhoMsg, rhoV⟩
  let runQ := PayloadW10.runQ (c.S H data q) H c.pub (c.st data q) base root root2 c1 c2 h.sem_rows
  let r := PayloadW10.withQ base runQ
  have hpre : r.pre = pre0 := by
    funext i
    have hch := ch_clause (c.S H data q) H c.pub (c.st data q) (PayloadW10.semRule base root2)
      root c1 c2 h.sem_rows ⟨i.val, by omega⟩
    have hlow : ∀ j < 34, ∀ P, c.st data q j P = stB j P := HonestExistsW5.finalStep_low _ _ stB
    have hchal1 := HonestExistsW5.chal_base (c.S H data q) [] H pub (c.st data q)
      stB hlow i.val (by omega)
    have hchal2 := chalAt_congr [] H pub stB
      (baseRule (PayloadW10.semRule dummy0 root2) root c1 c2 oTail vRule) i.val
      (fun j hj P => baseRule_sem_lt14 base dummy0 root root2 c1 c2 openRule oTail vRule j (by omega) P)
    have heq := congrArg chalVal (hchal1.trans hchal2)
    have hu := congrArg PayloadW10.unlift (hch.symm.trans heq)
    rw [PayloadW10.unlift_lift] at hu
    exact hu
  have ht : TerminalW7.TermRun r x :=
    honestTermRun x w hw pubR sp hsem hpub pc hprov hfeeCanon r
      (by change honestTermFn pubR sp hsem pc checks pre0 =
            honestTermFn pubR sp hsem pc checks r.pre
          rw [hpre])
  have h25 : c.o.row25 = beforeZ0 (r.claimsFn r.alpha)
      (fun l => LibraW6.extraRust (LibraW6.dcOf (r.cols l)) (r.alpha 8) (r.alpha 9)) := by
    have hlow : ∀ j < 34, ∀ P, c.st data q j P = stB j P := HonestExistsW5.finalStep_low _ _ stB
    have hpf := HonestExistsW5.prefix_base (c.S H data q) [] H pub (c.st data q)
      stB hlow 25 (by omega)
    change PayloadW10.row25 base (prefixOf [] H pub stB 25) = _
    rw [← hpf]
    exact PayloadW10.h25 (c.S H data q) H c.pub (c.st data q) base root root2 c1 c2 h.sem_rows
  have htrace : TraceOK r x w := by
    refine ⟨hw.1.1, HelperColumnW8.proverPad_map IdentifyW6.lift padQ hp, ?_⟩
    by_cases hv : x.variant = .withdrawal
    · left
      have hT : T = HonestCopyHelper.traceOf x w hw.1.1.1 hv := honestTrace_withdrawal x w hw hv
      refine ⟨hv, ?_, ?_⟩
      · intro c' b' _; exact congrFun (congrFun hT c') b'
      · rw [hpre, ← hT]; exact hpole0
    · right
      have hv' : x.variant = .privateTransfer := by
        cases hxv : x.variant
        · rfl
        · exact absurd hxv hv
      have hT : T = HonestCopyHelper.traceOfT x w hw.1.1 hv' := honestTrace_privateTransfer x w hw hv'
      refine ⟨hv', ?_, ?_⟩
      · intro c' b' _; exact congrFun (congrFun hT c') b'
      · rw [hpre, ← hT]; exact hpole0
  refine ⟨⟨c.S H data q, c.sem⟩, q, erased D E (c.S H data q) H c.pub (c.st data q) 40, data,
    c, h, r, ht, rfl,
    PayloadW10.h14 (c.S H data q) H c.pub (c.st data q) base root root2 c1 c2 h.sem_rows,
    PayloadW10.hcoef (c.S H data q) H c.pub (c.st data q) base root root2 c1 c2 h.sem_rows,
    h25, ?_, rfl, hp, hreg, fun _ _ _ => rfl, ?_, honestMaskFn_def r rfl, rfl, htrace⟩
  · rw [hpre]; exact hh1
  · rw [hpre]; exact hpole0

#print axioms transition_rejects_ge_capacity
#print axioms honestReg_reads
#print axioms honestMaskFn_def
#print axioms honestTermRun
#print axioms honest_run_of_wallet_w12
end AspisRefine.NonVacuityW12
