#!/usr/bin/env python3
"""Generate couple12/SimOracle12.lean from the pinned B12P16* simulator-coupling sources.

The unbalanced coupling proof (`Close_interact_coupled`, `prob_txDigestHit_le`,
`coupledInteract_eq_simTape_exec`) uses the simulator core law `simCoreLaw` only as an opaque
`PMF SimCore` that it binds over.  This script copies those declarations verbatim from the staged
`pin5_above10` tree and applies one fixed renaming:

    simCoreLaw -> simCoreLaw12      (retry on StrictRank.check12 instead of StrictRank.check)
    Wire.interact -> Wire.interact12, simulate -> simulate12, coupledInteract -> coupledInteract12,
    simStepLaw/simTapeLaw/simWorldLaw -> ...12, Close_interact_coupled -> Close_interact12_coupled

Usage: gen_simoracle12.py SRC_DIR OUT_FILE   (SRC_DIR = staged pin5_above10/src)
"""
import re, sys
from pathlib import Path

src = Path(sys.argv[1]); out = Path(sys.argv[2])

def lines(name, a, b):
    return "".join((src / name).read_text().splitlines(keepends=True)[a - 1:b])

def check(name, a, first):
    got = (src / name).read_text().splitlines()[a - 1]
    assert got.startswith(first), (name, a, got)

check("B12P16SimOracle.lean", 1087, "def coupledInteract")
check("B12P16SimOracle.lean", 1745 + 0, "theorem prob_txDigestHit_le")
check("B12P16SimTape.lean", 33, "def simStepLaw")
check("B12P16SimTape.lean", 255, "theorem coupledInteract_eq_simTape_exec_aux")
check("B12P16SimTape.lean", 402, "theorem coupledInteract_eq_simTape_exec")

body = []
body.append(lines("B12P16SimOracle.lean", 1087, 1754))     # coupledInteract .. prob_txDigestHit_le (+ part 4)
body.append("\n")
body.append(lines("B12P16SimTape.lean", 33, 38))            # simStepLaw, simTapeLaw
body.append("\n")
body.append(lines("B12P16SimTape.lean", 255, 408))          # coupledInteract_eq_simTape_exec(_aux)
body.append("\n")
body.append(lines("B12P16SimSound.lean", 601, 603))         # simWorldLaw
text = "".join(body)

# the Part-4 helper block (TxDigestHit, NewTxHit, NewTxHit_nil_iff) is already defined upstream:
# drop it, it sits inside the copied range
start = text.index("/-! ### Part 4")
end_ = text.index("theorem prob_txDigestHit_aux")
text = text[:start] + text[end_:]

subs = [
    (r"\bcoupledInteract(?!12)", "coupledInteract12"),
    (r"\bsimCoreLaw\b", "simCoreLaw12"),
    (r"\bsimStepLaw\b", "simStepLaw12"),
    (r"\bsimTapeLaw\b", "simTapeLaw12"),
    (r"\bsimWorldLaw\b", "simWorldLaw12"),
    (r"\bWire\.interact\b(?!12)", "Wire.interact12"),
    (r"\bClose_interact_coupled\b", "Close_interact12_coupled"),
    (r"\bsimulate_eq_bind_simCore\b", "simulate12_eq_bind_simCore12"),
    (r"\bprob_txDigestHit_(aux|le)\b", r"prob_txDigestHit12_\1"),
]
for pat, rep in subs:
    text = re.sub(pat, rep, text)
text = text.replace("#print axioms prob_txDigestHit_le", "#print axioms prob_txDigestHit12_le")

header = '''import B12P16SimTape
import B12P16SimSound
import B12Simulation

/-!
# COUPLE12: the simulator coupling over the balanced simulator `Wire.interact12`

`Close_interact12_coupled` is `V2.SimSound3.Close_interact_coupled` with the simulator core law
`simCoreLaw` (retry on `StrictRank.check`) replaced by `simCoreLaw12` (retry on
`StrictRank.check12`, the guard of `Online.generate12`), so that the left interpreter is
`Wire.interact12` (which calls `Online.simulate12`).  The declarations below are generated
verbatim from the pinned sources by `gen_simoracle12.py` with one fixed renaming; the proof bodies
use the core law only as an opaque `PMF SimCore` that is bound over.
-/

noncomputable section
namespace V2.SimSound3
open PMF V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest
open V2.ZK3.Hybrid.Lazy.Forest.Derivation
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign.Deferred
open V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local notation "node" => V2.ZK3.Honest.Trial.Domain.node
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
local instance : NeZero N := ⟨by decide⟩
local instance : NeZero (2 * N - 1) := ⟨by decide⟩

attribute [local irreducible] Wire.nodes stops replies Wire.contents
  V2.ZK3.Campaign.Seeded.Online.root txParentsOf decode

/-! ### Core law of the balanced simulator -/

def simCoreLaw12 (e : Fin orderF ≃ F) : PMF SimCore :=
  ZK3.retry (uniformOfFintype Trial.Pool) (V2.ZK3.StrictRank.check12 e node)
    (simulated (publicData (Trial.model e node))
      (fun rs z b v => PMF.pure (.inl (rs, z, b, v)))
      (fun _ isScan => PMF.pure (.inr isScan))) 8 []

theorem generate12_eq_map_simCore12 (e : Fin orderF ≃ F) (render : Renderer) (u : Schedule.Rest) :
    generate12 e render u = (simCoreLaw12 e).map (evalSimCore render u) := by
  unfold generate12 simCoreLaw12
  rw [retry_map_pure]
  rfl

theorem simulate12_eq_bind_simCore12 (e : Fin orderF ≃ F) (render : Renderer) :
    V2.ZK3.Campaign.Seeded.Online.simulate12 e render = (simCoreLaw12 e).bind fun core =>
      (uniformOfFintype Schedule.Rest).map fun u => evalSimCore render u core := by
  unfold V2.ZK3.Campaign.Seeded.Online.simulate12
  rw [show generate12 e render = fun u => (simCoreLaw12 e).map (evalSimCore render u) from
    funext (generate12_eq_map_simCore12 e render)]
  change (uniformOfFintype Schedule.Rest).bind
    (fun u => (simCoreLaw12 e).bind fun core => PMF.pure (evalSimCore render u core)) =
    (simCoreLaw12 e).bind
    (fun core => (uniformOfFintype Schedule.Rest).bind fun u => PMF.pure (evalSimCore render u core))
  exact PMF.bind_comm _ _ _

/-! ### Copied declarations (renamed) -/

'''
footer = '''
#print axioms simulate12_eq_bind_simCore12
#print axioms Close_interact12_coupled
#print axioms prob_txDigestHit12_le
#print axioms coupledInteract12_eq_simTape_exec

end V2.SimSound3
'''
text = re.sub(r"#print axioms [^\n]*\n", "", text)
out.write_text(header + text + footer)
