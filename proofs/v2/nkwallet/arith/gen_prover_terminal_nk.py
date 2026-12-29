#!/usr/bin/env python3
"""Generate V2-PIN-8 prover terminal, block, and copy-schedule refinement modules
(`ProverBlocksNK.lean` and `ProverCopyNK.lean`) from the proved `nkrefine` verifier
sources, transporting `AspisV2` / `AspisV2Pin8` to `AspisV2Prover` / `AspisV2ProverPin8`
on top of the PIN-7 `Semantic9` / `Copy9` / `Quad9` prover-namespace libraries."""
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
NKREF = ROOT / "nkrefine"
OUT = Path(__file__).resolve().parent


def gen_prover_blocks() -> None:
    lines = (NKREF / "VerifierBlocksNK.lean").read_text().splitlines()
    # Keep Section 1 constants (lines 41..90), Section 2a inactive groups table (120..150),
    # and Section 3 split-key schedule & semantic_packed_24 (760..2567).
    sec1 = "\n".join(lines[40:89])
    sec2a = "\n".join(lines[119:150])
    sec3 = "\n".join(lines[759:2567])

    body = (
        sec1
        + "\n\n"
        + sec2a
        + """

def s2MaskNatNK (g : ℕ) : ℕ :=
  (AspisV2ProverPin8.f5w24_weights.S2_INACTIVE_MASKS.val[g]?.getD 0#u16).val

theorem s2_inactive_masks_nk_exact :
    ∀ (g : Fin 12) (u v : Fin 4),
      (s2MaskNatNK g.val).testBit (4 * v.val + u.val) = inactGroupHasNK g.val u v := by
  unfold s2MaskNatNK AspisV2ProverPin8.f5w24_weights.S2_INACTIVE_MASKS inactGroupHasNK
  decide
"""
        + "\n"
        + sec3
    )

    body = body.replace("AspisV2Pin8.aspis_r1_cost_probe.", "AspisV2ProverPin8.")
    body = body.replace("AspisV2.aspis_r1_cost_probe.", "AspisV2Prover.")
    body = body.replace("AspisV2Pin8.", "AspisV2ProverPin8.")
    body = body.replace("AspisV2.", "AspisV2Prover.")
    body = body.replace("V2.Refine.bytes", "V2.ProverRefine2.bytes")

    out = f"""import nkwallet.arith.ProverLeafNK
import nkmodel.Degree
import Semantic9

/-!
# V2-PIN-8 Prover Constants, Inactive Weights, and Split-Key Schedule Refinement (`ProverBlocksNK`)

Ports the prover-relevant sections of `nkrefine/VerifierBlocksNK.lean` to
`AspisV2ProverPin8` (`4c82b27d`) over `Semantic9`:
1. `pin8DomainTagBytes`, `pin8_domain_tag_bytes`, `pin8_auth_domain_*`, `pin8_owner_tweak_*`.
2. `s2_inactive_groups_nk_exact` (`809` inactive rows) and `s2_inactive_masks_nk_exact`.
3. `add_schedule_lanes_24_nk_refines` and `semantic_packed_24_nk_refines` (split-key
   Blocks 0, 3, 25, and 26 matching `Payment.paymentNK`).
-/

noncomputable section
namespace V2.NKWallet.Arith.ProverBlocks

open Aeneas Aeneas.Std
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.IOP.Payment.NKCopy
open V2.ProverRefine2 V2.ProverRefine3 V2.Prover8.Term V2.NKWallet.Arith.ProverLeaf
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

{body}

#print axioms pin8_domain_tag_bytes
#print axioms s2_inactive_groups_nk_exact
#print axioms s2_inactive_masks_nk_exact
#print axioms semantic_packed_24_nk_refines

end V2.NKWallet.Arith.ProverBlocks
"""
    (OUT / "ProverBlocksNK.lean").write_text(out)
    print("Wrote ProverBlocksNK.lean:", len(out.splitlines()), "lines")


def gen_prover_copy() -> None:
    src = (NKREF / "VerifierCopyNK.lean").read_text()
    out = src
    out = out.replace(
        "import nkrefine.VerifierBlocksNK\nimport nkrefine.SelectorsActiveNK\nimport CopyPairRefine\nimport TerminalRefine",
        "import nkwallet.arith.ProverBlocksNK\nimport nkwallet.arith.SelectorsActiveProverNK\nimport Copy9\nimport Quad9",
    )
    out = out.replace("namespace V2.NKRefine.VerifierCopy", "namespace V2.NKWallet.Arith.ProverCopy")
    out = out.replace("end V2.NKRefine.VerifierCopy", "end V2.NKWallet.Arith.ProverCopy")
    out = out.replace(
        "open AspisV2.aspis_r1_cost_probe AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic\n"
        "open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify AspisV2.aspis_r1_cost_probe.f5w24_format",
        "open AspisV2Prover AspisV2Prover.aspis_core.field.quintic AspisV2Prover.aspis_core.field.decic\n"
        "open AspisV2Prover.f5w24_verify AspisV2Prover.f5w24_format",
    )
    out = out.replace(
        "open V2.Refine V2.Refine.OnlineProof V2.NKRefine.VerifierLeaf V2.NKRefine.VerifierBlocks V2.NKRefine.SelectorsActive",
        "open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.Prover8.Term\n"
        "open V2.NKWallet.Arith.ProverLeaf V2.NKWallet.Arith.ProverBlocks V2.NKWallet.Arith.SelectorsActive",
    )
    out = out.replace("AspisV2Pin8.aspis_r1_cost_probe.", "AspisV2ProverPin8.")
    out = out.replace("AspisV2.aspis_r1_cost_probe.", "AspisV2Prover.")
    out = out.replace("AspisV2Pin8.", "AspisV2ProverPin8.")
    out = out.replace("AspisV2.", "AspisV2Prover.")
    out = out.replace("(`a99cc563`)", "(`4c82b27d`)")
    out = out.replace("Samples10", "Array Quintic 10#usize")
    out = out.replace("Samples17", "Array Quintic 17#usize")
    (OUT / "ProverCopyNK.lean").write_text(out)
    print("Wrote ProverCopyNK.lean:", len(out.splitlines()), "lines")


if __name__ == "__main__":
    gen_prover_blocks()
    gen_prover_copy()
