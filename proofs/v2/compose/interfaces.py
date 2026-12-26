"""Generate the PIN-5 composition overlays."""
from pathlib import Path
import sys

v2 = Path(__file__).resolve().parents[1]


def batch(src):
    # Use the D1 extractor proof verbatim apart from dropping both unused
    # sentinel premises. Keep its private replay lemmas in a fresh namespace.
    s = (src / "model/Bridge/Batch.lean").read_text()
    s = "import model.Bridge.Batch\n" + s[s.index("noncomputable section\nnamespace V2.Campaign.Pin3"):]
    s = s.replace("namespace V2.Campaign.Pin3", "namespace V2.Campaign.Pin3.B3")
    s = s.replace("end V2.Campaign.Pin3", "end V2.Campaign.Pin3.B3")
    sentinel_block = " Q z ∧\n  V2Model.NonEmptySentinel"
    if sentinel_block in s:
        s = s[:s.index(sentinel_block)] + " Q z\n\n" + s[s.index("local notation"):]
    s = s[:s.index("local notation \"X\"")] + s[s.index("def recovered"):]
    s = s.replace("  have ha := fun i => (wholeBatch i).1\n", "")
    return s.replace("[acceptedAt, forall_and]", "[accepts, acceptedAt, forall_and]").replace("#print axioms missing_le\n", "")


def live(src):
    # Import just the seeded running law and its seed/trace hypotheses.
    # The old owner game and campaign charge are not used by the new reduction.
    premises = (src / "Priv3/Premises.lean").read_text()
    core = (src / "Priv3/Core.lean").read_text()
    return (premises[:premises.index("def overhead ")]
            + premises[premises.index("structure RunningModellingPremises "):premises.index("structure WorkAccounting ")]
            + core[core.index("abbrev CampaignOut "):core.index("def jointCampaign ")]
            + "end V2Model.Live\n")


def machine():
    # The two omitted port conversions depend on EXTRACT9. Neither is used
    # by the interpreter nor by the single-target game.
    s = (v2 / "extract10/Machine.lean").read_text()
    s = s.replace("import extract9.Preimage", "import fgred.Ledger\nimport OwnerGame")
    s = s.replace(" V2Model.Redirect3", "")
    s = s[:s.index("def ports ")] + s[s.index("abbrev Reg "):]
    return s.replace("#print axioms expose_eq\n", "")


def dispatch_facts(src):
    # Reuse the two private four-byte comparison proofs from the forward route.
    text = (src / "f10/Dispatch.lean").read_text()
    helpers = text[text.index("private theorem slice_eq_u8_iff_val_eq"):
                   text.index("/-- Classifying a 4-byte prefix")]
    return ("import f10.Dispatch\nnamespace V2.Compose.Linked.Withdrawal\n"
            "open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool\n"
            + helpers.replace("private theorem", "theorem")
            + "end V2.Compose.Linked.Withdrawal\n")


def adapter(src):
    # Retain every conjunct of Verified. Expose the three actual arguments of
    # the verifier as a dependent output of the same successful call.
    a = (src / "f10/Adapter.lean").read_text()
    a = a[a.index("def Verified\n"):a.index("theorem pin5_process_w24_sound")].rstrip()
    a = a.replace("def Verified\n", "def VerifiedAt (c : Call)\n")
    names = "a0 a1 a2 a3 a4 a5 a6 req poolId pk clk mh v0 v3 b0 b3 lane buf stmt seq ps pay t n live after proof".split()
    facts = ["h" + str(i) for i in range(1, a.count("∧") + 1)]
    terms = ",".join(["size"] + names + facts)
    a += """ ∧
      c = ⟨stmt,⟨Array.to_slice payArr,live_tree_bytes,afterstate_bytes⟩,proofSlice⟩

theorem call_of_verified {id acc data vec} (h : Verified id acc data vec) :
    ∃ c, VerifiedAt c id acc data vec ∧ c.actual := by
  obtain ⟨ARGS⟩ := h
  exact ⟨⟨stmt,⟨Array.to_slice pay,live,after⟩,proof⟩,⟨ARGS,rfl⟩,CHECK⟩
""".replace("ARGS",terms).replace("CHECK",facts[-2])
    return (v2 / "compose/Adapter.lean.in").read_text().replace("-- INSERT_VERIFIED",a)


if __name__ == "__main__":
    src = Path(sys.argv[1])
    games = (v2 / "extract10/Games.lean").read_text()
    for name, data in [("DispatchFacts", dispatch_facts(src)), ("Live", live(src)), ("Machine", machine()), ("Games", games.replace("import extract10.Machine", "import compose.Machine")),
                       ("Batch", batch(src)), ("Adapter", adapter(src))]:
        (src / "compose" / (name + ".lean")).write_text(data)
