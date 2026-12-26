"""Specialise the P16 embedding proof to ordered acceptance on scaled leaves.

Generate Transfer.lean in the build directory. Reuse the middle of the
original proof verbatim, including treatment of cached and repeated calls.
"""
from hashlib import sha256
from pathlib import Path

src = (Path(__file__).resolve().parents[1] / 'lean436/Priv/P16/SimSound.lean').read_bytes()
assert sha256(src).hexdigest() == '457f99e39d3c36427b9c233c0af4561794927cb04108a038f7aa04f5cac31728'
lines = src.decode().splitlines()


def part(a, b):
    return '\n'.join(lines[a-1:b]) + '\n'


header = """import Book
import Priv.P16.SimSound

noncomputable section
namespace V2.Campaign
open V2.SimSound V2.Sound.GeomDec
open V2.Refine.Fwd8 (EligibleKey orderedScaledOnlineAccepted traceScanTuple orderedQueryClaim OrderedAccept)
""" + part(6, 27)
body = part(603, 611) + '\n' + part(627, 2084)
body = body.replace('acceptsOnTrace', 'acceptedAt').replace('layout : Layout', 'layout : ScaledLayout')
body = body.replace('(Q : ℕ) (z : Exchange.Trace) : Prop :=',
                    '(x claims : Bytes) (ord : Fin 21 → Line₁) (Q : ℕ) (z : Exchange.Trace) : Prop :=')
body = body.replace('(leaves : Leaves Bytes) (x claims : Bytes)', '(leaves : Leaves Bytes)')
body = body.replace('Run.Online.accepted e D packing layout z log success leaves p env x claims stops',
                    'orderedScaledOnlineAccepted D e packing layout z log success leaves p env x claims stops ord')
body = body.replace('(hnoCol : ¬ HasPureCollision res.tr_pure_final)',
                    '(hsep : separated res.tr_pure_final)').replace('hnoTx hnoCol','hnoTx hsep')
body = body.replace('    (hacc : acceptedAt', '    {x claims : Bytes} {ord : Fin 21 → Line₁}\n    (hacc : acceptedAt')
body = body.replace("layout p' env' r res.", "layout p' env' x claims ord r res.")
body = body.replace("layout p' env' (r +", "layout p' env' x claims ord (r +")
# A first eligible producer suffices. A squeeze with the same output is harmless.
body = body.replace("      have hx_eq : x' = x := by\n        by_contra hne\n"
                    "        exact hnoCol ⟨(x', d), hmid_sub _ (entry_mem he'_full), (x, d), hmid_sub _ (entry_mem hmj), hne, rfl⟩",
                    """      by_contra elig
      have hx_eq : x' = x :=
        hsep (hmid_sub _ (entry_mem he'_full)) (hmid_sub _ (entry_mem hmj)) elig hnsq""")
body = body.replace('leaves, x, claims, stops, hparse,','leaves, stops, hparse, hscan,')
body = body.replace('Sequential.claim D layout','scaledClaim D layout').replace('messages D layout','scaledMessages D layout')
body = body.replace("  refine ⟨hval, l', log', success', leaves, x, claims, stops,\n    hparse',", """  have scanEq : traceScanTuple e t_p (Run.script log' .queries 0).pos = some ord := by
    obtain ⟨j, hj⟩ := hall_in_m (Run.script log .queries 0).pos (hscript_mem .queries 0)
    rw [hscript_eq, hfP_of _ j hj]
    have hp : Run.probe e t_p (toP j) .queries (0 : Fin 1) =
        Run.probe e t_a (Run.script log .queries 0).pos .queries (0 : Fin 1) :=
      funext fun a => hprobe_eq _ j .queries (0 : Fin 1) a hj
    unfold traceScanTuple
    rw [hp]
    exact hscan
  refine ⟨hval, l', log', success', leaves, stops,
    hparse', scanEq,""")
body = body.replace('queryClaim D Record.excluded (scaledClaim D layout t_p a_new).messages a_new.w',
                    'orderedQueryClaim D Record.excluded (scaledClaim D layout t_p a_new).messages a_new.w ord')
body = body.replace('change Accept D','change OrderedAccept D').replace(
    '(fill layout (scaledClaim D layout t_p a_new).messages leaves) a_new.w',
    '(scaledFill layout (scaledClaim D layout t_p a_new).messages leaves) a_new.w ord')
body = body.replace("exact hmin_a ⟨i'.val", "exact elig <| hmin_a ⟨i'.val")
body = body.replace("if_pos", "ite_eq_left").replace("if_neg", "ite_eq_right")
# Preserve the actual stopping counters as part of the input to extraction.
body = body.replace('(ord : Fin 21 → Line₁) (Q', '(ord : Fin 21 → Line₁) (stops : Stops) (Q')
body = body.replace('(leaves : Leaves Bytes) (stops : Stops),', '(leaves : Leaves Bytes),')
body = body.replace('{ord : Fin 21 → Line₁}', '{ord : Fin 21 → Line₁} {stops : Stops}')
body = body.replace('x claims ord r res.', 'x claims ord stops r res.')
body = body.replace('x claims ord (r +', 'x claims ord stops (r +')
body = body.replace('leaves, stops, hparse,', 'leaves, hparse,').replace("success', leaves, stops,", "success', leaves,")
Path('Transfer.lean').write_text(header + body + '\n#print axioms acceptedAt_transfer\nend V2.Campaign\n')

# The same trace embedding applies to the PIN-3 verifier. The ordered
# acceptance predicate and the final semantic comparison both use its AIR.
import sys
if '--pin3' in sys.argv:
    source = Path('Transfer.lean').read_text()
    source = source.replace('import Book', 'import model.Bridge.Book')
    source = source.replace('V2.Campaign', 'V2.Campaign.Pin3')
    source = source.replace('EligibleKey orderedScaledOnlineAccepted', 'EligibleKey')
    source = source.replace('orderedScaledOnlineAccepted', 'V2.Refine.Fwd8.Pin3.orderedScaledOnlineAccepted')
    source = source.replace('Payment.completeAir', 'Payment.Pin3.completeAir')
    Path('Transfer3.lean').write_text(source)
