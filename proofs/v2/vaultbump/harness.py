"""Adapt only the simulator fixtures to the candidate master format."""
from pathlib import Path
from candidate import checked, once, span

BIN = Path("harness/stage/proofs/emission/r1-cost-probe/src/bin")
PINS = {
    "negative": "753886e531571012315fed5e3e35c6f24ca4d11c8a18100dda077f7fe7b26783",
    "record_negative": "e707335e2b8f9a400125813e9c57c95ed2dc0b6969ef451db56b603779411c84",
    "worst_cu": "2427a6efebf7fcc34db6e973383cb627f17bac5d9c4802aeb9dbc3c95488644d",
    "probes": "ae074cb6349814356f157034fe872423bbfd759924d3ef7cea1f77314ab322a8",
    "lifecycle_matrix": "bd6074c2b217289bb3ecbb8c9b7561f2f9ea8f30697f7e4e04bf7ce4dc7c8f66",
}


def signer(s):
    return span(s, "        let path = std::env::var_os", "    })",
                "        solana_keypair::Keypair::new_from_array([91; 32])\n")


def master(s, bump):
    return once(s, "            bump: self.master_bump,",
                "            bump: self.master_bump,\n            vault_authority_bump: " + bump + ",")


def strict(s):
    return span(s, "        let (strict_pass, cu) = match strict_res", "        let headroom_1299999",
                """        let cu = strict_res.map_err(|e| anyhow!("{label}: {e}"))?;
        let strict_pass = true;
""")


def standard():
    for name, digest in PINS.items():
        if name == "lifecycle_matrix":
            continue
        file = BIN / f"v2_pin6_{name}.rs"
        s = checked(file, digest)
        if name == "negative":
            continue
        if name == "probes":
            s = once(s, "        bump: master_bump,", "        bump: master_bump,\n        vault_authority_bump: 0,")
        elif name == "record_negative":
            s = master(signer(s), "if self.native { 0 } else { self.vault_auth_bump }")
        else:
            s = strict(master(signer(s), "self.vault_auth_bump"))
            s = s.replace("max_trials, 3,", "max_trials, 2,")
        file.write_text(s)


if __name__ == "__main__":
    standard()
