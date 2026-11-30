# Self-check bound: plan (no compile has run for this plan)

Base: tip 14991e298af. New files only, under evidence/satisfier-20261127/lean/.
Nothing below is proved yet; every line is a source reading with file references.

## 1. The restricted condition

"Clear" is the existing predicate `ComposeArithmetic23P.helperClear23 pre index variant lambda chi`
(lean/ComposeArithmetic23P.lean:569): at every copy-active row, chi differs from each
producer/consumer value with nonzero weight. Its negation is exactly the pole event
`ComposeStop45P.poleTC45` (lean/ComposeStop45P.lean:335), which is the event whose mass
`pole_mass45` bounds by 4096*fibre45/2^256. It is also exactly the branch in the native helper:
`helper23 = if helperClear23 .. (rep lambda) (rep chi) then .ok .. else .error .activePole`.
It is the right predicate because the native attempt calls the helper at (lambda, chi) before any
arithmetic check, and a pole stops the attempt with `.refused .helperPole`, not at a checked tag.

Restricted condition (the statement SatMaterialDecision.ClearMaterialCube already proposes, made
generic in the witness fields):

  material_cube_clear : forall mat : Material4,
    let z := arithmeticColumns23 pivot g base layout words tower (canonicalRep22 base words tower)
               pre index variant (restrictMaterial21 mat)
    helperClear23 pre index variant (rep z.2.lambda) (rep z.2.chi) ->
    row14 g.w (extraCoefficients g.order g.first) z.1 = cube 10 (oracle23 g rep terminal z)

(z.2 = restrictSemantic21 mat.semantic, so z.2.lambda = mat.semantic.lambda.) material_degree_added
is NOT restricted by this task and stays for every material; it is a different hypothesis.

## 2. Where the chain uses material_cube at a pole

Chain: checked_cut_mass_zero (ComposeCheckZeroInstance) <- attempt_no_checked23 <-
attempt_no_checked_of_arithmetic (ComposeCheckZeroAttempt) <- body_sum_checks_absent (ComposeCheckZeroBody)
with premises `boundaries_added` and `terminal_added` quantified over EVERY Material4; they come from
spend_boundary_pass / spend_terminal_pass (ComposeCheckZeroConsume) <- validSpend_added.boundaries /
terminal_equality <- witness_boundaries / witness_terminal_equality (ComposeCheckZeroWitnessSpend)
<- native_boundary_exact / native_terminal_exact (ComposeCheckZeroRoundsNative) with
initial_added := material_cube_added mat.

The single place the premises are consumed is the `some mat` branch of body_sum_checks_absent, where
mat = restrictMaterial4 of the material returned by prefixMaterial4 (evidence/pv-pmodel-20261118/causal/
CausalHonest4.lean:18). That material is built only from `.success s` of semanticCode, and
semanticFrom3 (CausalSemanticCode3.lean:38) returns `.success <z0.value, z1.value, ..>` only in the
branch `helper z0.value z1.value = .ok raw`. So s.lambda = z0.value, s.chi = z1.value and
helper s.lambda s.chi = .ok _, which for helper23 means helperClear23 at (rep lambda, rep chi).

Expected shape, corrected: the checked cut does not merely have mass at most the pole mass. Under the
restricted condition every reached material is clear, so the pole attempts end at `.refused .helperPole`
(PoleCut45), never at a checked tag, and the checked-cut mass is exactly 0 for every coin choice and
attempt. The pole mass is not lost: it is the separate term 4096*fibre45/2^256 per attempt inside
stop_bound45 / stop_bound_exec46 (total_numeric46: 8 attempts in [2^-109, 2^-109+2^-137]), which the
existing privacy_native_wallet69_charged bound already contains. Nothing is charged twice or dropped.

Step 2 therefore proves, in new files, with epsPole any rational >= 0 (the named instances being
0 and the per-attempt pole constant 4096*fibre45/2^256):
  mass uniform (CheckedCut45 ..) = 0, hence <= epsPole.
New lemmas (copies of existing proofs with the premise weakened, existing files untouched):
  (a) prefixMaterial4_clear: prefixMaterial4 .. = some mat -> helper at mat's lambda, chi is `.ok`
      (unfold prefixMaterial4, semanticCode_eval, semanticFrom3; no reduction of data);
  (b) body_sum_checks_absent_clear: body_sum_checks_absent with boundaries_added/terminal_added assumed
      only for materials m with helper (m.semantic.lambda) (m.semantic.chi) a successful call;
  (c) attempt_no_checked_of_arithmetic_clear, attempt_no_checked23_clear, checked_cut_mass_zero_clear;
  (d) a structure witnessValidClear_added = witnessValid_added with material_cube replaced by
      material_cube_clear; derivation of the clear boundary/terminal equalities from
      native_boundary_exact / native_terminal_exact applied only at clear materials.

## 3. Do the spaces and events line up?

Yes. CheckedCut45 (ComposeStop45P:390) is stated on Slice38 s store with the same sigma and attempt
index j as in checked_cut_mass_zero and in OneSpendFinal.hChk; the new theorem has the identical
conclusion shape (`mass (uniform : Slice38 S store -> Q) (CheckedCut45 S store sigma j) = 0`),
so OneSpendFinal's wrapper (oneSpend_cut_transport, oneSpend_uniform_enum) applies unchanged. The pole
mass lives on a different event (poleTC45 on JT45) and enters stop_bound45 as its own summand; no
coupling to hChk is required. No mismatch to state.

## 4. Step 3 (real payment) and step 4/5

material_cube_clear at the payment of this worktree is ClearMaterialCube (SatMaterialDecision.lean).
Its proof is the substantive open item (row14 = cube at every clear material, through the actual
source masks and copy balancing); no compile has tried it. If steps 2 and 3 succeed, step 4 mirrors
OneSpendFinal with hChk supplied by the new theorem, and arithmetic is the OneSpendBound
inequality: with epsPole = 0 it is exactly privacy_one_spend_100; with epsPole = 4096*fibre45/2^256
the added 8*epsPole is at most 2^-109 + 2^-137, below the 2^-100 slack in (Q1+Q2+1)/2^100.

Preflight discipline: AGENTS.md (smallest file first, no large concrete reduction, no native_decide);
host scope MemoryHigh=5G MemoryMax=6G MemorySwapMax=0 through turn.sh, 64 GiB free disk, one compile
at a time, 80-compile budget. Composition record, target not established.
