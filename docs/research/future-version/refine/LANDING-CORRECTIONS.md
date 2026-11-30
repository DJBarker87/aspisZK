Status: target not yet established. Corrections to landing messages on this branch. A landing message is history and is not rewritten; the corrected wording is recorded here and is the one to use.

## Landing d6c7451ac87 (RR-LEAN rounds up to 328, aspis/rr-lean-20261116 at cf650d696b0), corrected 25 November 2026

The landing message says that RR_end_NK and RR_end_NK_work (lean/refine/AspisRR325End.lean) bound extraction failure "in the presence of n observed honest calls". That is true and too generous. Finding of the soundness lead, 25 November 2026, checked by the landing lead against the three source lines:

- In the lane's many-call model an honest call carries no statement: `CampNK.call : (Reply → CampNK n k) → CampNK (n+1) k` (lean/refine/AspisRR226Model.lean:31).
- The model interprets every such call through `Round196.sampleN` (lean/refine/AspisRR196_191Fixture.lean:93), which samples with `Round155.fixedPublic` for every call.
- `Round155.fixedPublic` (lean/refine/AspisRR155Witness.lean:14) is one constant public statement.

So the n honest calls of RR_end_NK are n honest proofs of one and the same fixed public statement, with fresh salts per call. The attacker neither chooses nor influences what the honest prover proves.

Corrected label: "RR_end_NK: extraction failure with n honest proofs of one FIXED public statement (model fixture, fresh salts per call); honest statements are not arbitrary and not attacker-influenced. Partial, fixture scope, not a redirect-resistance result. Target not yet established."

What the model does not contain: honest proofs of different statements; repeated honest proofs of one note against different lane snapshots; any attacker influence on the honest public inputs. The security contract counts each observed honest spend as one unit of attacker work (owner-decisions item 34); the proved model does not yet contain attacker-influenced honest proofs. The obligation (honest statements arbitrary per call and attacker-influenced, including repeated calls on one note with different public inputs) is with the soundness lead for both the redirect-resistance and the salt lanes. The campaign theorem campaign_D4_final has no honest calls and is not affected.

### Qualifiers to the entry above (soundness lead's scoping report, 25 November 2026; the first one checked by the landing lead against the source)

- The fixed honest statement is not a spend. `Round155.fixedPublic` is the EMPTY public byte string with tag 2 (`⟨[], _, 2⟩`, lean/refine/AspisRR155Witness.lean:14). It identifies no note, owner, anchor, lane or variant. The honest-call fixture is a constructed tree and transcript chain; it is not a theorem that an honest client produced an accepting proof of a spend.
- The endpoint theorem uses the node-parameterised model (`Round320.genNK`, lean/refine/AspisRR320Model.lean), which installs the same sampler.

Wording to use: "RR_end_NK: extraction failure with n honest calls of the model's prover recipe at one fixed EMPTY public input (a transcript fixture, not a spend), fresh random seeds per call. Partial, fixture scope, not a redirect-resistance result. Target not yet established."

For the same reason the salt lane's results are to be described as: partial; a model with honest data fixed in advance and no binding of the published statement to it; end theorem open.

## 26 November 2026: the Pool emission of record was not in the repository

Found by the unified build (every selected module compiled once from repository sources). The x21-fund manifest named, for AspisX2.Funs and AspisX2.Types, the earlier Pool emission (the only copies in the repository) and flagged the two rows `sha-mismatch`; the X21 objects had been built from the emission of record of the Pool change, which existed only on the build host. Consequence: no fund-lane result that reaches the two changed Pool function bodies could be rebuilt from this repository, and the fund-lane walk of 25 to 26 November (refine/fund-switch-20261125/RECORD.md) reused those objects by reference, as its record says under "not verified". Correction: the two files are committed at evidence/pool-emission-r3a-20261117/ with their provenance, and x21-fund-root-switch-resolution.json names them. No theorem statement or proof changed. What this does not settle: a rebuild of the fund lanes from the corrected sources, which the unified build is to give.

## 28 November 2026: the privacy bound without the self-check term is not supported for real payments

Found by the privacy lead's satisfier job (theorem `NativePole.material_cube_incompatible_with_trailing`, three standard axioms; branch codex/pv-satisfier-20261127, not yet in the selection). At the real payment of `r0_fixture::prepare(false)`, the witness condition `material_cube_added`, one of the conditions under which `compose_finalW_self_check_zero_witness` makes the self-check term zero, is incompatible with the adopted standard-library row `StdU16TrailingZerosAdopted16Nov` at a degenerate material (lambda zero). `privacy_one_spend_final` remains correct as stated, but its hypotheses do not hold for a real payment, so the bound without the self-check term published on 26 to 27 November is withdrawn for real payments. The bound that applies is that of `privacy_native_wallet69_charged`, which carries the term 8·ε; a proved bound on ε is open. Soundness is unaffected. The README and the privacy page were corrected on 28 November.

## 30 November 2026: privacy across many payments is not yet proved

Found by the privacy lead (analysis on codex/pv-manyspend2-20261130, nothing compiled). The composition lemma published as "the general step from one payment to many is proved" is a true theorem, but it is stated on an interface whose simulated world leaves the hash oracle untouched, while the one-payment theorem's ideal world reprograms the oracle at addresses derived from the simulated publication. Its one-payment condition therefore cannot hold for the Aspis prover as defined, and the lemma does not apply. The sentence is withdrawn: privacy across many payments is not yet proved. The README and the privacy page were corrected on 30 November; the shared interface needs a simulated world that can program the oracle.
