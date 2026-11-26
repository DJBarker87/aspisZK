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
