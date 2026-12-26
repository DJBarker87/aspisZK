"""Lift symbolic proofs from the generated PIN-5 dependency sources."""
from hashlib import sha256
from pathlib import Path
import sys

deps, dst = map(Path, sys.argv[1:])
here = Path(__file__).resolve().parent
manifest = (here.parent / "prover12/runs.tsv").read_text().splitlines()[1:]
frozen = {r.split()[0]: r.split()[-1] for r in manifest}
if dst.is_symlink() or dst.resolve() == deps.resolve():
    raise ValueError("Use a separate stage for the generated modules")


def read(name):
    source = (deps / (name + ".lean")).read_bytes()
    if sha256(source).hexdigest() != frozen[name]:
        raise ValueError(f"{name} differs from the PROVER12 source receipt")
    return source.decode()


def emit(name, body):
    target = dst / (name + ".lean")
    if target.is_symlink():
        raise ValueError(f"Refusing to overwrite a link for {name}")
    target.write_text(body)


for file in here.glob("*.lean"):
    emit(file.stem, file.read_text())


def terminal():
    source = read("Front9")
    header = source[:source.index("open V2.Prover7 V2.Prover7.Withdrawal")]
    body = source[source.index("  let a := extend"):source.index("    simp only [show stmt.payment")]
    body = body.replace("  have hvar : VariantMatches Variant24.Withdrawal statement := rfl\n", "")
    return header.replace("import Match9", "import Selectors9\nimport PublicBytesRefine") + """
open V2.Prover7

def variantFor (p : PaymentPublic24) : Variant24 :=
  match p with
  | .PrivateTransfer _ => .PrivateTransfer
  | .Withdrawal _ => .Withdrawal

theorem variantFor_eq {stmt : PairForestTerminalStatement24} {statement : Payment.Statement}
    (h : StatementMatch stmt statement) :
    VariantMatches (variantFor stmt.payment) statement := by
  have m := h.payment_variant
  cases hp : stmt.payment <;> rw [hp] at m <;> exact m.1

def TransitionOK (stmt : PairForestTerminalStatement24) : Prop :=
  ∃ pool domain, stmt.payment.pool = .ok pool ∧ stmt.payment.deployment_domain = .ok domain ∧
    validate_transition_24 pool domain stmt.transition = .ok (.Ok ())

theorem payment_front (stmt : PairForestTerminalStatement24) (statement : Payment.Statement)
    (hStmt : StatementMatch stmt statement) (valid : PaymentPublic24Valid stmt.payment)
    (tr : TransitionOK stmt) : Front stmt statement := by
  intro claims alpha wide data x w hc halpha hw
  have hv_pay := payment_public24_validate_ok _ valid
  obtain ⟨pool,domain,eap,ead,hv_tr⟩ := tr
  have hvar := variantFor_eq hStmt
""" + body.replace("Variant24.Withdrawal statement", "(variantFor stmt.payment) statement") + """
    cases hp : stmt.payment <;> simp only [hp, variantFor] at ecopy <;>
      simp only [bind_ok,ecopy]

theorem payment_terminal (stmt : PairForestTerminalStatement24) (statement : Payment.Statement)
    (h : StatementMatch stmt statement) (valid : PaymentPublic24Valid stmt.payment)
    (tr : TransitionOK stmt) : TerminalF5W24Spec stmt (terminal statement) :=
  terminal_of_front (payment_front _ _ h valid tr)

#print axioms variantFor_eq
#print axioms payment_front
#print axioms payment_terminal
end
end V2.Prover8.Term
"""

emit("UniversalTerminal", terminal())

def span(name, begin, end):
    text = read(name)
    return text[text.index(begin):text.index(end, text.index(begin))]

def mask():
    # The layout, enumeration and balancing lemmas have no Tape parameter.
    # Keep only the loops whose original type mentions the fixture oracle.
    header = """import Rows11
import Geometry9

namespace V2.Coupling.Mask
open Aeneas Aeneas.Std AspisV2Prover
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.Prover9.Fill
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy alloc.vec
open aspis_statement.pool_v1.pair_forest_hiding aspis_statement.trace_v4
open aspis_core.field aspis_statement.state_only_poseidon
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

abbrev Expander := SeedExpander Unit
def Runs (alg : aspis_core.digest.Digest32 Unit) : ℕ → Expander → Expander → Prop
  | 0, s, t => s = t
  | n+1, s, t => ∃ w u, SeedExpander.m31 alg s = .ok (.Ok w,u) ∧ Runs alg n u t

section
variable {alg : aspis_core.digest.Digest32 Unit}
"""
    loops = (span("Expansion9","theorem four","def good")
             + span("Fill9","theorem splitReads","#print axioms fill_qm31")
             + span("Balance9","theorem m31_add","#print axioms balance_qm31")
             + span("Geometry9","theorem search","#print axioms search")
             + span("Padding9","theorem pad_row","theorem padding")
             + span("Padding9","theorem padding","#print")
             + span("Build9","theorem ten","def reserve"))
    loops = loops.replace("splitReads","splitRuns").replace(" Reads "," Runs alg ").replace("budget Runs alg","budget Runs").replace(": Reads ", ": Runs alg ").replace("[Reads", "[Runs").replace(",Reads", ",Runs").replace("budget Reads", "Runs")
    loops = loops.replace("four ", "fourSteps ")
    final = """
end
attribute [local irreducible] Runs
variable (alg : aspis_core.digest.Digest32 Unit) (digest0 nonce binding entropy seed : Block)

def reserved (used : Bool) : PreReservedNonce := ⟨digest0,nonce,used⟩

def Samples (a : aspis_core.digest.Digest32 Unit) (seed : Block) :=
  ∃ s t, SeedExpander.new a () seed = .ok s ∧ Runs a 21345 s t

variable (hseed : derive_state_only_mask_seed_from_entropy_ref alg () binding
    (attemptContext digest0 nonce) entropy = .ok (.Ok seed))
    (samples : Samples alg seed)
include hseed samples
""" + span("Build9","theorem for_layout","def Geometry") + span("Build9","theorem material","#print")
    final = (final.replace("reserve false","reserved digest0 nonce false")
             .replace("reserve true","reserved digest0 nonce true")
             .replace("expansion legacy_interior","samples")
             .replace("⟨s,hs,hst⟩","⟨s,t,hs,hst⟩")
             .replace("  have hseed := mask_seed\n","")
             .replace("theorem material (geometry : Geometry)", "theorem material (lib : V2.Prover11.Pinned11)")
             .replace("  obtain ⟨c,a,d,hc,ha,hf,hd,count⟩ := geometry","  obtain ⟨c,a,d,hc,ha,hf,hd,count⟩ := geometry_of_counts (V2.Prover11.counts lib)")
             .replace("exact for_layout (Vec", "exact for_layout alg digest0 nonce binding entropy seed hseed samples (Vec"))
    final = final.replace("splitReads","splitRuns")
    return header + loops + final + """
#print axioms material
end
end V2.Coupling.Mask
"""

emit("UniversalMask",mask())

def replay():
    header = """import Join
import Replay8
namespace V2.Coupling.Replay
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.Prover8.Witness
open aspis_core.field.quintic aspis_core.field.decic f5w24_one_tx alloc.vec
open aspis_statement.pool_v1.f5w24_types
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

variable (buf : Vec U8) (len : buf.val.length = 65372)
"""
    regions = span("Replay9","def region","variable [t : Tape]")
    regions = (regions.replace("paddedVec","buf").replace("[pad_length]", "[len]")
               .replace("region a b hab hb","region buf len a b hab hb")
               .replace(":= region ",":= region buf len "))
    inputs = """
variable (O : Bytes → Block) (pub : PairForestTerminalStatement24)
local notation "alg" => (pureDigest32 O)
"""
    arithmetic = span("Replay9","structure Arithmetic","theorem replay")
    arithmetic = (arithmetic.replace("(r : ReplayIn)", "(hintVec : Vec U8) (r : ReplayIn)")
                  .replace("stmt","pub").replace("paddedVec","buf")
                  .replace("openings9", "(openings9 buf len)")
                  .replace("round0 ", "(round0 buf len) ").replace("round1 ", "(round1 buf len) "))
    lemma = """
theorem replay (lib : V2.Prover11.Pinned11) (r : ReplayIn)
    (pad : buf.val = (Vec.deref r.buf).val ++ List.replicate 900 0#u8)
    (lines : Fin 21 → Line₁)
    (ord : ∀ j, (Exchange.line (lines j)).val =
      (r.queries.val[j.val]'(by rw [r.queries.property]; exact j.isLt)).val)
    (hintVec : Vec U8) (inv : bytes hintVec.val =
      (List.ofFn fun j => (List.ofFn fun k : Fin 5 =>
        le32 ((Exchange.Strict.Run.divisor (lines j) k)⁻¹).val).flatten).flatten)
    {rel query} (check : Arithmetic buf len O pub hintVec r rel query) :
    VerifierReplaySpec alg pub () (Vec.deref r.buf) r.alpha r.z r.kappa r.rho
      r.pair r.queries r.state rel query := by
  obtain ⟨out,run,_,data⟩ := compute_geometry_hints_f5_refines lib.isErr_eq r.queries lines ord
  have same : out = hintVec := by
    apply Vec.ext
    apply List.map_injective_iff.mpr (show Function.Injective byte from ?_) (data.trans inv.symm)
    intro a b h
    apply UScalar.val_eq_imp
    rw [← byte_val a,← byte_val b,h]
  subst out
"""
    end = span("Replay9","  obtain ⟨v,g,hp","#print axioms read_region")
    end = (end.replace("intro buf eq","intro v2 eq").replace("rw [buffer pre buf eq]","rw [show v2 = buf from Vec.ext v2 buf (eq.trans pad.symm)]")
           .replace("intro hints run","intro hints ans").replace("rw [generated_hints lib.isErr_eq ord] at run","rw [run] at ans")
           .replace("Result.ok_injective run","Result.ok_injective ans")
           .replace("openings9,round0,round1","openings9 buf len,round0 buf len,round1 buf len")
           .replace("(read_region ", "(read_region buf len "))
    return header + regions + inputs + arithmetic + lemma + end + """
#print axioms replay
end
end V2.Coupling.Replay
"""

emit("UniversalReplay",replay())

def evidence():
    base = read("Base11").replace("import Withdrawal9","import Helpers11\nimport Prefix9\nimport UniversalState")
    base = (base.replace("namespace V2.Prover11","namespace V2.Coupling.Universal")
            .replace("open V2.Prover7.Withdrawal (recovered statement)", "open V2.Prover9 (permuted)")
            .replace("def Early", "variable (recovered : Rows)\n\ndef Early")
            .replace("theorem identify", "theorem identify {cnt : ℕ}")
            .replace("Early a.base","Early recovered a.base").replace("(ms,8246)", "(ms,cnt)")
            .replace("ms 8246 seq", "ms cnt seq"))
    base = base[:base.index("#print axioms identify")]
    summ = span("Prefix11","def Balanced","attribute [local")
    return base + """
open V2.Prover11
variable (statement : Payment.Statement)
""" + summ + """
#print axioms identify
end
end V2.Coupling.Universal
"""

emit("UniversalBase",evidence())

def sums():
    copy = span("Copy11","open V2.Helper3","#print")
    copy = (copy.replace("attribute [local irreducible] recovered statement", "attribute [local irreducible]")
            .replace("abbrev input := witness (clean recovered)",'local notation "input" => (witness (clean recovered))')
            .replace("abbrev unmasked := Payment.base (realTrace input 0 0)",'local notation "unmasked" => (Payment.base (realTrace input 0 0))')
            .replace("variable {a : SumIn}", "variable {recovered statement} {a : SumIn}").replace("AtSum a ms","AtSum recovered statement a ms").replace("      Lanes :=", "      Lanes recovered statement :="))
    totals = span("Sums11","theorem complete_sum","#print")
    totals = (totals.replace("theorem complete_sum", "theorem complete_sum (linked : Links recovered statement)")
              .replace("theorem helper_sums","theorem helper_sums (linked : Links recovered statement)")
              .replace("AtSum a ms","AtSum recovered statement a ms").replace(":= complete_sum _",":= complete_sum linked _"))
    return """import UniversalBase
namespace V2.Coupling.Universal
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP
open V2.Prover7 V2.ProverRefine4 V2.Prover11
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
variable (recovered : Rows) (statement : Payment.Statement)
""" + copy + "\nopen Payment\n" + totals + """
theorem conditions (x : Online.Input) (w : Online.Witness x)
    (eq : w.2.1.1 = logical recovered) (h : AtSum recovered x.statement a ms) :
    SumConditions (terminal x.statement) a := by
  have base : unmasked = Payment.ordered w.1 w.2.1.1 := by
    have b := base_realTrace_zero_eq_ordered w.1 w.2.1.1 0
    rw [eq,correspondence] at b
    rw [eq]
    exact b
  have lane : Lanes recovered x.statement := by
    unfold Lanes
    rw [base]
    exact w.2.1.2.1
  have link : Links recovered x.statement := by
    unfold Links
    rw [base]
    exact Payment.Pin3.differences w.2.1.2
  exact Prover7.conditions _ _ h.2.2.2.1 ((rows_iff h).mpr lane) (helper_sums link h)

#print axioms active
#print axioms rows_iff
#print axioms helper_sums
#print axioms conditions
end
end V2.Coupling.Universal
"""

emit("UniversalSums",sums())

def project():
    source = read("Sum9")
    start, end = source.index("  iterate 14"), source.index("#print axioms preserved")
    from textwrap import indent
    source = source[:start] + """  cases hp : stmt.payment <;> rw [hp] at run
  all_goals
""" + indent(source[start:end], "  ") + source[end:]
    return ("import UniversalBase\n" + source[source.index("namespace V2.Prover9"):]
            .replace("V2.Prover7.Withdrawal ", "")
            .replace("preserved", "preservedFor")
            .replace("theorem preservedFor ", "theorem preservedFor (stmt : PairForestTerminalStatement24) "))

emit("UniversalProject",project())

def prefix():
    src = (Path(__file__).parent / "UniversalState.lean").read_text()
    header = src[:src.index("def helpersAt")].replace("import UniversalSeed","import UniversalHelpers\nimport UniversalSums")
    header += """
open aspis_core.field.quintic V2.Prover11
""" + span("Prefix11","private theorem canonF_fin5","def Balanced") + """
def sumCall := continueAt (helpersAt H s i pub a t)
  (OpenHash.V2.ProverRefine4.sumInput (host H) (fast H) inst () pub t.lo t.hi)

"""
    header = header.replace("maxHeartbeats 150000", "maxHeartbeats 900000")
    body = src[src.index("attribute [local"):src.index("    ∀ v, helpersAt")]
    body = body.replace("theorem state", "theorem through").replace("  TraceStateRefines", "  TraceStateRefines PadSum Cancels Helpers")
    body += """    ∃ z, sumCall H s i pub a t = .ok (.Ok z) ∧
      AtSum a x.data.toStatement z (List.ofFn (values H P₀ s i e)) := by
"""
    body += src[src.index("  obtain ⟨v,hv,b⟩"):src.index("  have aux :=")].replace(
        "  obtain ⟨v,hv,b⟩ := f.encoding", """  obtain ⟨v,hv,len⟩ := encode_public_bytes_ok pub f.valid
  have pay := payment f a
  have b := pay.encoded v hv""").replace("b.trans (Wire.statementBytes x).symm","b")
    body += """  have tr := state H s i e x pub a t lib f ok m built
  unfold helpersAt at tr
  have pads := OpenHash.V2.Prover9.generalPad (host H) (fast H) inst () O
    (pureDigest32_spec _) lib.less_eq lib.contains_eq lib.fresh_eq lib.wrapper_eq lib.box_eq
    pub v hv a t.lo t.hi (block (MultiRho3.attemptSeed H s i))
  have aux := OpenHash.V2.ProverRefine3.prove_f5w24_attempt_refines_to_commit_helpers
    (host H) (fast H) inst () O (pureDigest32_spec _)
    lib.less_eq lib.contains_eq lib.fresh_eq lib.wrapper_eq lib.box_eq
    pub v hv (Prover7.trace a) (Prover7.traceWF a) t.lo t.hi (block (MultiRho3.attemptSeed H s i))
"""
    body += src[src.index("  obtain ⟨hd,hn"):src.index("  have out :=")].replace("at aux","at aux pads")
    args = src[src.index("aux nz.1"):src.index("  unfold helpersAt representative")]
    body += "  have padLaw := " + args.replace("aux nz","pads nz")
    body += span("Prefix11", "  obtain ⟨noised,", "    prove_f5w24_attempt_refines") + "    " + args
    tail = span("Prefix11", "  have hbase_c", "  have pads :=")
    tail += span("Prefix11","  have padOK", "  have success")
    tail = (tail.replace("Checked.commit_c1_f5_refines","OpenHash.V2.Prover9.Checked.commit_c1_f5_refines (host H) (fast H)")
            .replace("    toSum ", "    OpenHash.V2.Prover9.generalSum (host H) (fast H) ")
            .replace("alg () Tape.O (joint lib)", "inst () O ⟨pureDigest32_spec _,fun _ => rfl⟩")
            .replace("(lo lib)", "t.lo").replace("(hi lib)","t.hi").replace("tbl.2.2.1","t.invLo")
            .replace("(tree aspis_core.r0.merkle.C1_TAG)", "_").replace("(tree aspis_core.r0.merkle.C2_TAG) (tree 114#u8)", "_ _")
            .replace("hd_c5 _", "hd_c5 (block (H (V2.ZK.Hybrid.Lazy.Forest.leafDomain ++ octets (value (salt H P₀ s i 125#u8)) ++ contextBytes H P₀ s i ++ [byte aspis_core.r0.merkle.C1_TAG])))")
            .replace("t.invLo _ _ _", """t.invLo (word H P₀ s i 7) (word H P₀ s i 8) (word H P₀ s i 9)""")
            .replace("  have reached :=", """  have trees := treeSalts H P₀ s i fp
  have reached :=""").replace("pads _ reached","padLaw _ reached")
            .replace("⟨a,call", "⟨z,call").replace("stmt statement (witness (clean recovered))", "pub x.data.toStatement (representative a)")
            .replace("ms[(rustToModelOrder.symm j).val]?.getD 0) variant.1 variant.2","values H P₀ s i e (rustToModelOrder.symm j)) pay.variant pay.index")
            .replace("encoded.choose_spec.2","len").replace("encoded.choose","v"))
    tail += """  have success : sumCall H s i pub a t = .ok (.Ok z) := by
    rw [sumCall,helpersAt,reached,continueAt_ok]
    rw [trees.1,trees.2.1,trees.2.2] at call
    exact call
  refine ⟨z,success,cc,cw,?_,?_⟩
  · simpa only [representative,List.getElem?_ofFn,Fin.isLt,dite_eq_left,Fin.eta,Option.getD_some] using h
  rw [sumCall,helpersAt,reached,continueAt_ok] at success
  obtain ⟨ed,ec,eb⟩ := OpenHash.V2.Prover9.preservedFor (host H) (fast H) pub _ _ _ _ _ _ success
"""
    tail += (span("Prefix11","  constructor\n  · rw [ed,ec]", "theorem corrected_sum")
             .replace("Payment.swapDigits", "IOP.Payment.swapDigits").replace("a.cols","z.cols").replace("Early z.cols.base ms", "Early a z.cols.base (List.ofFn (values H P₀ s i e))")
             .replace("absTrace recovered", "Prover7.absTrace a").replace("identify seq", "identify a seq"))
    return header + body + tail + """
#print axioms through
end V2.Coupling.Universal
"""
emit("UniversalPrefix",prefix())

def publication():
    src = (Path(__file__).parent / "UniversalFrames.lean").read_text()
    conditions = src[src.index("    (c1 : Wire.dataAt"):src.index(" :\n    openingAt H")]
    conditions = ("    c1 : Wire.dataAt" + conditions.split("    (c1 : Wire.dataAt")[1])
    conditions = conditions.replace(")\n    (c2 :", " ∧\n    ").replace(")\n    (f :", " ∧\n    ")[:-1]
    siblings = src[src.index("let u := fun j => location"):src.index(") :\n    Coupling.path")]
    return "import UniversalFrames\n" + src[src.index("noncomputable section"):src.index("def Absorbed")] + """
open Exchange.Strict.Run in
structure Pieces : Prop where
  order : b.indices = Wire.indices l i
  initial : ∃ data : ℕ → Bytes, ProverRefine2.bytes b.sem.val =
    octets (root l i 0) ++ (List.range 28).flatMap data ∧
    ∀ j < 28, Absorbed i l (1+3*j) 34 (data j)
  foldsAt : Absorbed i l 133 38 b.ood ∧ Absorbed i l 193 38 b.inactive ∧
    Absorbed i l 196 38 b.c0 ∧ Absorbed i l 200 38 (octets (value b.root) ++ b.c1) ∧
    Absorbed i l 204 38 b.final
  ends : ∃ data : ℕ → Bytes, b.cert = (List.range 6).flatMap data ∧
    ∀ j < 6, Absorbed i l (227+3*j) 38 (data j)
  payload : ∀ j : Fin 21,
""" + conditions.replace("c1 : ","") + """
  nodes : ∀ tree : Fin 3,
    """ + siblings + """

theorem compare (h : Pieces H p s i b l) : Frames H p s i b l := by
  obtain ⟨d,hd,ad⟩ := h.initial
  obtain ⟨v,hv,av⟩ := h.ends
  obtain ⟨a,c,r,t,f⟩ := h.foldsAt
  refine ⟨semantic i b l d hd ad,folding i b l a c r t f,?_,?_,
    certificate i b l v hv av,inverses i b l h.order⟩
  · intro j
    obtain ⟨x,y,z⟩ := h.payload j
    exact leaves H p s i b l j x y z
  · exact fun tree => siblingsAt H p s i b l h.order tree (h.nodes tree)

#print axioms compare
end V2.Coupling.Publication
"""
emit("UniversalPieces",publication())

def next_word():
    header = """import UniversalMask
import Range8

noncomputable section
namespace V2.Coupling.Mask
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open aspis_prover.state_only_hiding
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable (O : Bytes → Block)
local notation "alg" => (pureDigest32 O)
"""
    return header + (span("Material9", "def stepBlock", "theorem m31 (")
        .replace("Tape.O", "O").replace("stepBlock s", "stepBlock O s")) + """
#print axioms next
end V2.Coupling.Mask
"""

emit("UniversalWord", next_word())
