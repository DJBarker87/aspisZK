# Round 42 scope and hypothesis audit

The sole deliverable is individual vanishing of the first residual batch for
this pinned recorded input. The first residual is the unchanged model's
`FirstFold.foldWord d.alpha0 (TwoFoldExtraction.batchedWord d.W d.gamma) (q j) - d.V (q j)`.
The source-input witness is returned by the unchanged `input` reader on the
actual first 33 rounds of the pinned 40-round experiment. Both top experiment
theorems quantify over arbitrary decoder D, extractor E, and oracle H, and
retain only `hrecord : RecordedAgreement H`. There is no acceptance, residual,
terminal, or batching premise on those theorems.

`RecordedAgreement H` is the unchanged `PinnedProgramAgreement.Agrees recordedPairs H`
(AspisPinnedManifest.lean:7). It is explicitly authorized by the round brief;
it is exactly `∀ p ∈ recordedPairs, H p.1 = p.2`
(AspisPinnedProgramAgreement.lean:10), agreement at the recorded requests. D and
E are parameters, not success hypotheses. No PlatformWord64 or external
library contract is used by the result.

Intermediate hypotheses are local symbolic interfaces, not retained experiment
premises. `first_channels` consumes one fibre evaluation equality and discharges
decoding using `FirstFold.fibre_inverse`; generated evaluation certificates
supply that equality. `first_curve_horner` consumes the resulting channel
equality. `first_typed_fibre` consumes packed-leaf selection and strict C1/C2
decoding facts, independently proved from the recorded wire. `opening_read_word`
consumes the ordinary opening reader's success and C1/C2 observations, supplied
by the existing matching reader and `Messages.readRows_words`.
`pinned_payload_first_residuals` has a word-representation equality, discharged
at the actual common view by `opening_read_word`. The coordinate transport
lemmas consume small binary group-power certificates, not a concrete kernel
power evaluation. Scalar coordinate and remainder lemmas consume eight bounded
integer congruences, each proved independently in every concrete cell.
The generic field and list/Horner lemmas quantify over ordinary field data.
Their exact full statements, including every hypothesis and typeclass, are
listed in P3-JOIN-R42-STATEMENTS.md and checked by AspisPinnedRound42Audit.lean.

All claims are mathematical model/recorded-input certificates and local
source/codec helper facts. They do not prove the emitted verifier accepts, a
universal honest-run completeness statement, or a source-to-model security
composition. The final product, FinalPartR33, and the ModelAccepts assembly are
out of scope and remain open. F1B is **MEASURED, not proved**; its unchanged
measurement receipt is reused from Round 35, not rerun.

The 26 base lanes, C2 lanes 26/27, and C1 tail lane 28 are decoded from the
actual selected mixed leaves. The generator obtains gamma from the accepted
PinnedGamma source and alpha0 from recorded pair 90, matching Opening0Point.
It certifies 29-term Horner chains at four slots, reconstructs each four-channel
fibre by symbolic inverse cancellation, then certifies the four-term alpha0
Horner evaluation and compares it with the selected final word. The 110 zero
tails are permanent named symbolic theorem applications of `horner_zero_cell`,
listed in the two EXCEPTIONS manifests. No large recurrence, inverse, first
fold, or circle power is kernel-normalized.

Scalar congruences in the final generators reduce only one fixed eight-limb
multiply-add at a time: bounded integer arithmetic with at most a fixed
tower-operation polynomial (no exponentiation or iteration). Some earlier
accepted slots use norm_num; later slots use reflexivity only for these small
closed integer remainder equalities. The tower equality itself is obtained
from the named generic first_muladd_remainders theorem. This does not normalize
a concrete Horner chain: each tail uses a separately named predecessor, and
later modules mark horner/word locally irreducible during composition.

`first_residual_selected` is an unconditional symbolic definition projection.
It is proved before substituting PinnedOpeningPayloads and the recorded words,
so the final reader join does not unfold the large selected-data construction.
The later pin-record update is a client-side prover change, owner-approved;
the pin record explicitly retains the on-chain emission. This round remains
about the brief's fixed recorded proof/input, not a completeness theorem for
the updated client prover.
