#!/usr/bin/env python3
"""Generate the upper join10 coupling and client-hook modules for V2-PIN-8:
  Stop12NK, Log14NK, Return14NK, Reserve14NK, Worker14NK, Adaptive14NK,
  Parallel14NK, Marked14NK, Client14NK, Client15NK, Prefix15NK, Reverse15NK,
  Seeded15NK, Hooks15NK, Ranks15NK, Decision15NK, ClientHooksNK, ClientExecutionNK.

All modules use `AspisV2ProverPin8` / `OpenHashPin8.AspisV2ProverPin8.*`,
`AspisV2ClientPin8` / `ClientHashNK.AspisV2ClientPin8.*`, and LANE `mask`'s
certified `fourNK` / `ColumnsNK.passes` rank guard (`GuardSZ.check12NK`,
`AttemptedNK.check12NK3`).
"""
from pathlib import Path
import re
import sys

ROOT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("docs/v2-128")
OUT = Path(sys.argv[2]) if len(sys.argv) > 2 else ROOT / "nkwallet/join"


def write(name: str, text: str) -> None:
    p = OUT / f"{name}.lean"
    p.write_text(text)
    print(f"Wrote {name}.lean ({len(text.splitlines())}L)")


def emit_stop12_log14() -> None:
    stop12 = """import nkwallet.join.StoppingNK
import nkwallet.mask.GuardSZNK
import nkwallet.mask.B12P14AttemptedNK

noncomputable section
namespace V2.Coupling.NK.R3.Stop12
open Aeneas Aeneas.Std AspisV2Prover
open Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid.Lazy ZK3.Campaign.Seeded.Online
open V2.NKWallet.Mask.GuardSZ V2.NKWallet.Mask.AttemptedNK
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 550000

private theorem stopAt {n : ℕ} (x : Fin n → U8 × Retry5.NK.Trial)
    (i : Fin n) (past : List U8) (y : Retry5.NK.Output)
    (pre : ∀ j < i, (x j).2 = .ok (.Err .Rejected))
    (last : Retry5.NK.classify (x i) = .inr (some y)) :
    stop Retry5.NK.classify Retry5.NK.finish n x past = PMF.pure y := by
  induction n generalizing past with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rw [stop, last]; rfl
    | succ i =>
      have h : Retry5.NK.classify (x 0) = .inl (x 0).1 := by
        simp only [Retry5.NK.classify, pre 0 (Fin.succ_pos i), Result.match.ok]
      rw [stop, h]
      exact ih (Fin.tail x) i _ (fun j lt => pre j.succ (Fin.succ_lt_succ_iff.mpr lt)) last

private theorem stopAll {n : ℕ} (x : Fin n → U8 × Retry5.NK.Trial) (past : List U8)
    (pre : ∀ j, (x j).2 = .ok (.Err .Rejected)) :
    stop Retry5.NK.classify Retry5.NK.finish n x past = PMF.pure (.ok (.Err .AttemptsExhausted)) := by
  induction n generalizing past with
  | zero => rw [stop]; rfl
  | succ n ih =>
    have h : Retry5.NK.classify (x 0) = .inl (x 0).1 := by
      simp only [Retry5.NK.classify, pre 0, Result.match.ok]
    rw [stop, h]
    exact ih (Fin.tail x) _ (fun j => pre j.succ)

variable (e : Fin orderF ≃ Sound.F) (w : Coins) (l : Log) (t : Fin 8 → Retry5.NK.Trial)

open Honest
def verdict12 (i : Fin 8) :=
  check12NK e V2.ZK5.Honest.Trial.Domain.node (challenges (replies l i))

def live12 (i : Fin 8) :=
  (w.ok i = true) ∧ ∀ j < i, w.ok j = true ∧ (verdict12 e l j).isLeft

def finish12 : Outcome :=
  if ok : ∃ i, live12 e w l i ∧ verdict12 e l i = .inr (some (challenges (replies l i))) then
    conclude l ok.choose
  else if ∃ i, live12 e w l i ∧ verdict12 e l i = .inr none then .failedScan
  else if ∀ i, w.ok i = true then .exhausted else .failedSeed

/-- Only attempts reached with good private draws have obligations. -/
structure AtLive12 : Prop where
  reject : ∀ i, live12 e w l i → (verdict12 e l i).isLeft → t i = .ok (.Err .Rejected)
  scan : ∀ i, live12 e w l i → verdict12 e l i = .inr none → t i = .ok (.Err .Transcript)
  emit : ∀ i, live12 e w l i → verdict12 e l i = .inr (some (challenges (replies l i))) →
    ∀ q, chooseSet (challenges (replies l i)).1.2 = some q →
    ∃ v ranks, t i = .ok (.Ok (v, ranks)) ∧ ProverRefine2.bytes v.val = Wire.encode (release l i q) i

attribute [local irreducible] Wire.encode

theorem stopped (a : AtLive12 e w l t) (out : Retry5.NK.Output)
    (eq : PMF.pure out = stop Retry5.NK.classify Retry5.NK.finish 8 (fun i => (idx i, t i)) []) :
    Matches (Wire.serialise (finish12 e w l)) out := by
  have pre (i : Fin 8) (good : live12 e w l i) (j : Fin 8) (lt : j < i) :
      t j = .ok (.Err .Rejected) :=
    a.reject j ⟨(good.2 j lt).1, fun k hk => good.2 k (hk.trans lt)⟩ (good.2 j lt).2
  have ext (y : Retry5.NK.Output) (hy : PMF.pure out = PMF.pure y) : out = y :=
    (PMF.mem_support_pure_iff _ _).mp (by rw [← hy]; simp)
  rw [finish12]
  split
  next win =>
    let i := win.choose
    obtain ⟨hl, hv⟩ := win.choose_spec
    have ok : chooseSet (challenges (replies l win.choose)).1.2 ≠ none :=
      ((publishes12NK e V2.ZK5.Honest.Trial.Domain.node _ _).mp hv).1.2.1
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp ok
    obtain ⟨v, r, ht, hb⟩ := a.emit i hl hv q hq
    rw [conclude, hq, Wire.serialise]
    refine ⟨v, r, ext _ (eq.trans (stopAt _ i [] _ (pre i hl) ?_)), hb⟩
    simp only [Retry5.NK.classify, ht, Result.match.ok]
    rfl
  next noWin =>
    split
    next scan =>
      obtain ⟨i, hl, hv⟩ := scan
      apply ext (.ok (.Err .Transcript))
      refine eq.trans (stopAt _ i [] _ (pre i hl) ?_)
      simp only [Retry5.NK.classify, a.scan i hl hv, Result.match.ok]
    next noScan =>
      split
      next ok =>
        have all (i : Fin 8) : (verdict12 e l i).isLeft := by
          induction i using WellFounded.induction (wellFounded_lt (α := Fin 8)) with
          | h i ih =>
            have hl : live12 e w l i := ⟨ok i, fun j hj => ⟨ok j, ih j hj⟩⟩
            cases hv : verdict12 e l i with
            | inl => rfl
            | inr r =>
              cases r with
              | none => exact False.elim (noScan ⟨i, hl, hv⟩)
              | some z =>
                have hz := ((publishes12NK e V2.ZK5.Honest.Trial.Domain.node _ _).mp hv).2.2.2
                exact False.elim (noWin ⟨i, hl, hz.symm ▸ hv⟩)
        exact ext _ (eq.trans (stopAll _ [] fun i =>
          a.reject i ⟨ok i, fun j _ => ⟨ok j, all j⟩⟩ (all i)))
      · trivial

#print axioms stopped
end V2.Coupling.NK.R3.Stop12
"""
    write("Stop12NK", stop12)

    log14 = """import nkwallet.join.Stop12NK
noncomputable section
namespace V2.Coupling.NK.R3.Stop12
open Sound Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid ZK3.Hybrid.Lazy ZK3.Honest
open ZK3.Campaign.Seeded.Online Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
variable (e : Fin orderF ≃ F) (c : Request) (w : Coins) (l : Log)
def log12 (H : MultiRho3.Hash) :=
  MultiRho3.logOf e H c w
#print axioms log12
end V2.Coupling.NK.R3.Stop12
"""
    write("Log14NK", log14)


def common_rewrite(s: str) -> str:
    # Imports
    imp_map = {
        "Observer13": "nkwallet.join.Observer13NK",
        "WalletDriver": "nkwallet.join.WalletDriverNK",
        "Stop12": "nkwallet.join.Stop12NK",
        "Log14": "nkwallet.join.Log14NK",
        "Return14": "nkwallet.join.Return14NK",
        "Reserve14": "nkwallet.join.Reserve14NK",
        "Worker14": "nkwallet.join.Worker14NK",
        "Adaptive14": "nkwallet.join.Adaptive14NK",
        "Charge": "nkwallet.join.ChargeNK",
        "LedgerLaw": "nkwallet.join.LedgerLawNK",
        "Parallel14": "nkwallet.join.Parallel14NK",
        "Marked14": "nkwallet.join.Marked14NK",
        "Client14": "nkwallet.join.Client14NK",
        "Client15": "nkwallet.join.Client15NK",
        "Slot15": "nkwallet.join.Slot15NK",
        "Prefix15": "nkwallet.join.Prefix15NK",
        "Bytes15": "nkwallet.join.Bytes15NK",
        "Reverse15": "nkwallet.join.Reverse15NK",
        "Seeded15": "nkwallet.join.Seeded15NK",
        "Hooks15": "nkwallet.join.Hooks15NK",
        "GateSplit15": "nkwallet.join.GateSplit15NK",
        "Ranks15": "nkwallet.join.Ranks15NK",
    }
    out_lines = []
    for line in s.splitlines():
        m = re.match(r"^import\s+(\S+)\s*$", line)
        if m and m.group(1) in imp_map:
            out_lines.append(f"import {imp_map[m.group(1)]}")
        else:
            out_lines.append(line)
    s = "\n".join(out_lines) + "\n"

    # Namespace rewrites
    s = s.replace("namespace V2.Coupling.Fourteen", "namespace V2.Coupling.NK.Fourteen")
    s = s.replace("end V2.Coupling.Fourteen", "end V2.Coupling.NK.Fourteen")
    s = s.replace("namespace V2.Coupling.Fifteen", "namespace V2.Coupling.NK.Fifteen")
    s = s.replace("end V2.Coupling.Fifteen", "end V2.Coupling.NK.Fifteen")
    s = s.replace("Retry5.", "Retry5.NK.")
    s = s.replace("V2.Prover8.Term.", "V2.Prover8.Term.NK.")
    s = s.replace("ProverRefine4.", "ProverRefine4.NK.")
    s = s.replace("OpenHash.AspisV2Prover.", "OpenHashPin8.AspisV2ProverPin8.")
    s = s.replace("V2.Coupling.abstractHash", "V2.Coupling.NK.abstractHash")
    s = s.replace("``AspisV2Prover.", "``AspisV2ProverPin8.")
    s = s.replace("SharedLoPoints.new", "AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new")
    s = s.replace("AspisV2ProverPin8.f5w24_prover.AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new",
                  "AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new")
    s = s.replace("prove_f5w24_attempt ", "AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt ")
    s = s.replace("prove_f5w24_with_master_seed ", "AspisV2ProverPin8.f5w24_prover.prove_f5w24_with_master_seed ")
    s = s.replace("f5w24_rank.hiding_rank_f5", "AspisV2ProverPin8.f5w24_rank.hiding_rank_f5")
    s = s.replace("f5w24_rank.trace_guard_w24", "AspisV2ProverPin8.f5w24_rank.trace_guard_w24")
    s = s.replace("f5w24_format.SLOT_NODES", "AspisV2ProverPin8.f5w24_format.SLOT_NODES")
    s = s.replace("append_paths.append_slot", "AspisV2ProverPin8.f5w24_prover.append_paths.append_slot")
    s = s.replace("AspisV2ProverPin8.f5w24_prover.AspisV2ProverPin8.f5w24_prover.", "AspisV2ProverPin8.f5w24_prover.")
    s = s.replace("pureDigest32 (block ∘ H)", "V2.ProverRefine2.NK.pureDigest32 (V2.Coupling.NK.block ∘ H)")
    s = s.replace("HostOracle (block ∘ H)", "V2.ProverRefine2.NK.HostOracle (V2.Coupling.NK.block ∘ H)")
    s = s.replace("FastOracle (block ∘ H)", "V2.ProverRefine2.NK.FastOracle (V2.Coupling.NK.block ∘ H)")
    # Pin8 ProverRefine2 / ProverRefine4 open fixes
    s = s.replace("ProverRefine2 ProverRefine4 Thirteen Fourteen",
                  "ProverRefine2 ProverRefine4.NK Thirteen Fourteen")
    s = s.replace("open ProverRefine2 Thirteen R3.Stop12",
                  "open ProverRefine2 Thirteen R3.Stop12")
    return s


def emit_coupling14_15() -> None:
    # Return14NK .. Client14NK
    for name in ["Return14", "Reserve14", "Worker14", "Adaptive14", "Parallel14", "Marked14", "Client14"]:
        s = common_rewrite((ROOT / "coupling14" / f"{name}.lean").read_text())
        if name == "Marked14":
            s = s.replace(
                "    (sim : PMF (K × V)) (bound : Close (flagged keys C S B) (sim.map some) (620901/10^45)) :\n"
                "    Close (threaded lo hi other keys U req rust client pool) sim\n"
                "      (620901/10^45 + (1 / 2^211 + mismatch keys e π lo hi U req rust client)) :=",
                "    (sim : PMF (K × V)) (d : ℝ) (bound : Close (flagged keys C S B) (sim.map some) d) :\n"
                "    Close (threaded lo hi other keys U req rust client pool) sim\n"
                "      (d + (1 / 2^211 + mismatch keys e π lo hi U req rust client)) :=",
                1,
            )
        if name == "Client14":
            # Use NK check12NK3 (matches B12P14InjectNK.interact12NK / B12P14AttemptedNK.simulatorNK)
            s = s.replace(
                "import nkwallet.join.Marked14NK",
                "import nkwallet.join.Marked14NK\nimport nkwallet.mask.B12P14AttemptedNK",
                1,
            )
            s = s.replace(
                "ZK3.retry (uniformOfFintype Trial.Pool) (StrictRank.check12 e Trial.Domain.node)",
                "ZK3.retry (uniformOfFintype Trial.Pool) (V2.NKWallet.Mask.AttemptedNK.check12NK3 e V2.ZK5.Honest.Trial.Domain.node)",
                1,
            )
            # Generalize walletBound to any distance bound `d : ℝ` (so D_NK n r works directly)
            s = s.replace(
                "    (bound : Close (balanced e π keys U C req T) (simulation e keys payments T) (620901/10^45)) :\n"
                "    Close (threaded lo hi other keys U req rust client pool)\n"
                "      (simulation e keys payments client)\n"
                "      (620901/10^45 + (1 / 2^211 + mismatch keys e π lo hi U req rust client)) :=\n"
                "  composed keys e π lo hi other large small U req rust client pool inc size _\n"
                "    (transfer e π keys U req payments client _ bound)",
                "    (d : ℝ)\n"
                "    (bound : Close (balanced e π keys U C req T) (simulation e keys payments T) d) :\n"
                "    Close (threaded lo hi other keys U req rust client pool)\n"
                "      (simulation e keys payments client)\n"
                "      (d + (1 / 2^211 + mismatch keys e π lo hi U req rust client)) :=\n"
                "  composed keys e π lo hi other large small U req rust client pool inc size _ d\n"
                "    (transfer e π keys U req payments client d bound)",
                1,
            )
        write(f"{name}NK", s)

    # Client15NK, Prefix15NK, Reverse15NK
    for name in ["Client15", "Prefix15", "Reverse15"]:
        s = common_rewrite((ROOT / "coupling15" / f"{name}.lean").read_text())
        if name == "Prefix15":
            # slots15 / nodes / prove_f5w24_attempt15 / prove_f5w24_attempt_nodes live in AspisV2ProverPin8
            s = s.replace("unfold slots15", "unfold AspisV2ProverPin8.slots15")
            s = s.replace("slots15 ", "AspisV2ProverPin8.slots15 ")
            s = s.replace("assemble15", "AspisV2ProverPin8.assemble15")
            s = s.replace("AspisV2ProverPin8.AspisV2ProverPin8.", "AspisV2ProverPin8.")
        if name == "Reverse15":
            s = s.replace("slots15 ", "AspisV2ProverPin8.slots15 ")
            s = s.replace("unfold slots15", "unfold AspisV2ProverPin8.slots15")
            s = s.replace("AspisV2ProverPin8.AspisV2ProverPin8.slots15", "AspisV2ProverPin8.slots15")
        write(f"{name}NK", s)

    # Seeded15NK: drop `import Compare15`, define `requests` right here (1 line) so Seeded15NK
    # does not wait on Model12NK!
    s = common_rewrite((ROOT / "coupling15/Seeded15.lean").read_text())
    s = s.replace(
        "import Compare15",
        "import nkwallet.join.Client14NK",
        1,
    )
    s = s.replace("slots15 ", "AspisV2ProverPin8.slots15 ")
    s = s.replace("slots15,", "AspisV2ProverPin8.slots15,")
    s = s.replace("slots15 before", "AspisV2ProverPin8.slots15 before")
    s = s.replace("materials15 ", "AspisV2ProverPin8.materials15 ")
    s = s.replace("materials15,", "AspisV2ProverPin8.materials15,")
    s = s.replace("materials15 AspisV2ProverPin8.slots15", "AspisV2ProverPin8.materials15 AspisV2ProverPin8.slots15")
    s = s.replace("AspisV2ProverPin8.AspisV2ProverPin8.", "AspisV2ProverPin8.")
    s = s.replace(
        "namespace V2.Coupling.NK.Fifteen\n",
        "namespace V2.Coupling.NK.Fifteen\n",
        1,
    )
    s = s.replace(
        "    Matches (Wire.serialise (MultiRho3.visit e H req W 7 le_rfl))\n"
        "      (AspisV2ProverPin8.f5w24_prover.prove_f5w24_with_master_seed p tr .S2 (block s)) := by\n"
        "  have h := (attempt H p tr s lo hi e π req).mp agree\n"
        "  rw [MultiRho3.visitEq,← specialise H p tr s hh hf]",
        "    Matches (Wire.serialise (finish12 e W L))\n"
        "      (AspisV2ProverPin8.f5w24_prover.prove_f5w24_with_master_seed p tr .S2 (block s)) := by\n"
        "  have h := (attempt H p tr s lo hi e π req).mp agree\n"
        "  rw [← specialise H p tr s hh hf]",
        1,
    )
    # Add `def requests` right before `#print axioms emission`
    s = s.replace(
        "#print axioms emission",
        "def requests {I : Type} (family : I → ZK3.Campaign.Seeded.Online.Wire.PublicPayment)\n"
        "    (w : ∀ j, ZK3.Campaign.Seeded.Online.Witness (ZK3.Campaign.Seeded.Online.Wire.statement (family j))) (j : I) :=\n"
        "  ZK3.Campaign.Seeded.Online.request (w j)\n\n"
        "#print axioms emission",
        1,
    )
    write("Seeded15NK", s)

    # Hooks15NK
    s = common_rewrite((ROOT / "coupling15/Hooks15.lean").read_text())
    write("Hooks15NK", s)

    # Ranks15NK
    s = common_rewrite((ROOT / "coupling15/Ranks15.lean").read_text())
    s = s.replace("Gate15", "AspisV2ProverPin8.Gate15")
    s = s.replace("resume15", "AspisV2ProverPin8.resume15")
    s = s.replace("AspisV2ProverPin8.AspisV2ProverPin8.", "AspisV2ProverPin8.")
    write("Ranks15NK", s)

    # Decision15NK (uses GuardSZ.check12NK, fourNK, GuardSZ.rank12NK)
    s = common_rewrite((ROOT / "coupling15/Decision15.lean").read_text())
    s = s.replace(
        "open ZK3 ZK3.Honest ZK3.Hybrid.Lazy ZK3.Campaign.Seeded.Online R3.Stop12",
        "open ZK3 ZK3.Honest ZK3.Hybrid.Lazy ZK3.Campaign.Seeded.Online R3.Stop12\n"
        "open V2Model.NK.Rank V2Model.NK.Privacy V2.NKWallet.Mask.GuardSZ",
        1,
    )
    s = s.replace("Gate15", "AspisV2ProverPin8.Gate15")
    s = s.replace("materials15 ", "AspisV2ProverPin8.materials15 ")
    s = s.replace("AspisV2ProverPin8.AspisV2ProverPin8.", "AspisV2ProverPin8.")
    s = s.replace(
        "local notation \"d\" => Trial.model e Trial.Domain.node",
        "local notation \"d\" => V2.ZK5.Honest.Trial.model e V2.ZK5.Honest.Trial.Domain.node\n"
        "local notation \"pt\" => (fun z => V2.ZK5.Honest.Trial.pointsOf e V2.ZK5.Honest.Trial.Domain.node (V2.ZK5.Honest.Trial.remaining z))",
        1,
    )
    s = s.replace(
        "StrictRank.basis e z ∧ StrictRank.four (d z).joint",
        "V2.ZK5.StrictRank.basis e z ∧ fourNK (blocksNK (pt z))",
    )
    s = s.replace(
        "StrictRank.rank12 e Trial.Domain.node z",
        "rank12NK e V2.ZK5.Honest.Trial.Domain.node z",
    )
    s = s.replace(
        "StrictRank.basis e (Z i) ∧ StrictRank.four (d (Z i)).joint",
        "V2.ZK5.StrictRank.basis e (Z i) ∧ fourNK (blocksNK (pt (Z i)))",
    )
    s = s.replace(
        "StrictRank.rank12 e Trial.Domain.node (Z i)",
        "rank12NK e V2.ZK5.Honest.Trial.Domain.node (Z i)",
    )
    s = s.replace("unfold verdict12 StrictRank.check12", "unfold verdict12 check12NK")
    write("Decision15NK", s)


def emit_client_hooks_exec() -> None:
    hooks = """import nkwallet.join.SessionsNK
import nkwallet.join.Hooks15NK
import nkwallet.join.CopyClassesNK
import Durable
import Rows

noncomputable section
namespace V2.ClientProof.Runtime.NK
open Aeneas Aeneas.Std Coupling.NK Coupling.NK.Fourteen.Worker Coupling.NK.Fifteen
open Sound Sound.IOP Sound.RO Sound.RO.Exchange ZK3 ZK3.Campaign.Seeded
open ZK3.Honest ZK3.Campaign.Seeded.Online Wire.Joint MultiRho3
open V2Model.NK
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

def toNKPhase : Coupling.Fourteen.Worker.Phase → Phase
  | .c1 => .c1 | .c2 => .c2 | .folded => .folded

def fromNKPhase : Phase → Coupling.Fourteen.Worker.Phase
  | .c1 => .c1 | .c2 => .c2 | .folded => .folded

def toNKSweep {p : Coupling.Fourteen.Worker.Phase} (j : Coupling.Fourteen.Worker.Sweep p) :
    Sweep (toNKPhase p) :=
  match p, j with
  | .c1, j => ⟨j.sequential, j.part, j.same⟩
  | .c2, j => ⟨j.sequential, j.part, j.same⟩
  | .folded, j => ⟨j.sequential, j.part, j.same⟩

def fromNKSweep {p : Phase} (j : Sweep p) :
    Coupling.Fourteen.Worker.Sweep (fromNKPhase p) :=
  match p, j with
  | .c1, j => ⟨j.sequential, j.part, j.same⟩
  | .c2, j => ⟨j.sequential, j.part, j.same⟩
  | .folded, j => ⟨j.sequential, j.part, j.same⟩

def toNKSession : Coupling.Fourteen.Worker.Session → Session
  | .stop a => .stop a
  | .submit p j cont => .submit (toNKPhase p) (toNKSweep j) (fun buf => toNKSession (cont buf))

theorem serial_toNKSession (s : Coupling.Fourteen.Worker.Session) :
    serial (toNKSession s) = Coupling.Fourteen.Worker.serial s := by
  induction s with
  | stop a => rfl
  | submit p j cont ih =>
    cases p <;> exact ih j.sequential

def fromNKPlan (plan : Plan) : Coupling.Fourteen.Worker.Plan := fun p j =>
  match p, j with
  | .c1, j => let o := plan .c1 (toNKSweep j); ⟨o.previous, o.done, o.complete⟩
  | .c2, j => let o := plan .c2 (toNKSweep j); ⟨o.previous, o.done, o.complete⟩
  | .folded, j => let o := plan .folded (toNKSweep j); ⟨o.previous, o.done, o.complete⟩

def toNKInput (x : Coupling.InputPair) : Coupling.NK.InputPair := ⟨x.pub, x.trace⟩

variable {I : Type} (H : MultiRho3.Hash) (io : Store.DurableStorage)
  (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected)
  (args : I → ClientProof.NK.ArgsNK) (st : I → CPublic) (tr : I → CTrace)
  (alloc : I → Digest → Client.Disk → Fin 8 → Dispatch.Allocation)
  (plans : I → Digest → Client.Disk → PMF (Fin 8 → Plan))

def inputNK (j : I) : Coupling.NK.InputPair := ⟨statement (st j), trace (tr j)⟩

def scheduleAtNK (parallel : Bool) : Client.Jobs I := fun j s d i =>
  toNKSession (Dispatch.NK.stagesNK H (alloc j s d i) (st j) (tr j) (V2.Coupling.block (attemptSeed H s i)) parallel)

def hooksNK : Client.Hooks I where
  buildInput j := Std.bind (ClientProof.NK.callNK (args j)) fun ret => .ok ((decode ret).map toNKInput)
  store := Store.browser H io (some mode)
  plans := plans
  attempt j s d i plan := .ok (Fourteen.Worker.run plan (scheduleAtNK H st tr alloc true j s d i))

def ColumnsNK (t : CTrace) := ∀ c, (clientColumn t c).val.length = 1024 ∧
  ∀ x ∈ (clientColumn t c).val, x.val < 2147483647

theorem cellsNK (t : CTrace) (h : ColumnsNK t) (c : Fin 27) (r : Fin 1024) :
    ∃ x, (clientColumn t c).val[r.val]? = some x ∧
      x.val < 2147483647 ∧ (x.val : M) = actual t c r := by
  have lt : r.val < (clientColumn t c).val.length := by rw [(h c).1]; exact r.isLt
  refine ⟨_, List.getElem?_eq_getElem lt, (h c).2 _ (List.getElem_mem lt), ?_⟩
  simp only [actual, words, List.getElem?_map, List.getElem?_eq_getElem lt, Option.map_some, Option.getD_some]

def physicalNK (t : I → CTrace) (j : I) : Coupling.R3.Witness.Rows :=
  fun c r => actual (t j) c r

local notation "A" => hooksNK H io mode args st tr alloc plans

theorem builtNK (pay : I → Wire.PublicPayment)
    (success : ∀ j, ClientProof.NK.callNK (args j) = .ok (.Ok (tr j, st j)))
    (enc : ∀ j, ∃ b, (st j).encode_public_bytes = .ok (.Ok b) ∧
      ProverRefine2.bytes b.val = List.ofFn (Wire.statement (pay j)).bytes.bytes)
    (cols : ∀ j, ColumnsNK (tr j)) :
    Client.built A pay (physicalNK tr) (inputNK st tr) := by
  intro j
  obtain ⟨b, hb, eb⟩ := enc j
  refine ⟨⟨some (inputNK st tr j), ?_, rfl⟩, ⟨b, ?_, eb⟩, ?_⟩
  · change Std.bind (ClientProof.NK.callNK (args j)) (fun ret => Result.ok ((decode ret).map toNKInput)) = _
    rw [success, bind_ok]; rfl
  · rw [inputNK, encode]; exact hb
  intro c
  refine ⟨(cols j c).1, ?_⟩
  intro r
  simp only [inputNK, column_eq, physicalNK]
  exact cellsNK _ (cols j) c r

theorem storedNK : Client.stored H A (Store.Valid H) := by
  have h := Store.implemented H io (some mode)
  exact ⟨h.1, fun file ok k => by
    obtain ⟨b, out, hr, hv⟩ := h.2 file ok k
    exact ⟨b, out, hr, hv⟩⟩

variable (lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints)

theorem linkedNK
    (ready : ∀ j s d i, Dispatch.NK.preparedNK H (alloc j s d i) (st j) (tr j) (V2.Coupling.block (attemptSeed H s i)))
    (serialEq : ∀ j s d i,
      Coupling.Fourteen.Worker.serial
        (Dispatch.NK.stagesNK H (alloc j s d i) (st j) (tr j) (V2.Coupling.block (attemptSeed H s i)) false) =
      Coupling.NK.trial H (statement (st j)) (trace (tr j)) s lo hi i) :
    Client.linked H A (inputNK st tr) lo hi (scheduleAtNK H st tr alloc false) := by
  intro j s d i
  refine ⟨?_, ?_⟩
  · intro plan
    refine ⟨_, rfl, ?_⟩
    change Fourteen.Worker.run plan (scheduleAtNK H st tr alloc true j s d i) =
      Fourteen.Worker.run plan (scheduleAtNK H st tr alloc false j s d i)
    rw [session plan, session plan, scheduleAtNK, scheduleAtNK,
      serial_toNKSession, serial_toNKSession,
      ← Coupling.Fourteen.Worker.session (fromNKPlan plan)]
    exact Dispatch.NK.sequentialNK _ _ _ _ _ (fromNKPlan plan) (ready j s d i)
  · simp only [scheduleAtNK, serial_toNKSession]
    exact serialEq j s d i

#print axioms builtNK
#print axioms linkedNK
#print axioms storedNK
end V2.ClientProof.Runtime.NK
"""
    write("ClientHooksNK", hooks)

    exec_lean = """import nkwallet.join.ClientDriverNK
import nkwallet.join.ClientHooksNK

noncomputable section
namespace V2.ClientProof.Runtime.NK
open Aeneas Aeneas.Std Coupling.NK Coupling.NK.Fourteen.Worker Coupling.NK.Fifteen
open Sound.RO Sound.RO.Exchange ZK3 ZK3.Campaign.Seeded.Online MultiRho3
open AspisV2Client.f5w24_prover
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

variable {I : Type} (H : MultiRho3.Hash) (io : Store.DurableStorage)
  (mode : wallet_driver.Selected)
  (args : I → ClientProof.NK.ArgsNK) (st : I → CPublic) (tr : I → CTrace)
  (alloc : I → Digest → Client.Disk → Fin 8 → Dispatch.Allocation)
  (plans : I → Digest → Client.Disk → PMF (Fin 8 → Plan))

structure CallbacksNK (I : Type) where
  large : SharedLoPoints
  small : SharedLoPoints
  hash : Host
  submit : I → Digest → Client.Disk → Fin 8 → Plan → Driver.Submit

variable (cb : CallbacksNK I)

def executionNK : Client.Hooks I :=
  { hooksNK H io mode args st tr alloc plans with
    attempt := fun j s d i plan =>
      .ok (Coupling.Fourteen.Worker.serial (Coordinator.finish (Driver.NK.attemptNK H (cb.submit j s d i plan)
        (st j) (tr j) (V2.Coupling.block (attemptSeed H s i)) cb.large cb.small cb.hash
        (fun _ => .ok (.Ok (some mode)))))) }

def publicationNK := ∀ j s d i plan,
  Driver.Published H (alloc j s d i) mode (cb.submit j s d i plan) (fromNKPlan plan)

theorem executionEqNK (published : publicationNK H mode alloc cb)
    (ready : ∀ j s d i, Dispatch.NK.preparedNK H (alloc j s d i) (st j) (tr j) (V2.Coupling.block (attemptSeed H s i))) :
    executionNK H io mode args st tr alloc plans cb = hooksNK H io mode args st tr alloc plans := by
  dsimp only [executionNK, hooksNK]
  congr 1
  funext j s d i plan
  have delivered := Driver.delivered _ _ _ _ _ (published j s d i plan)
  simp only [scheduleAtNK]
  rw [session plan, serial_toNKSession,
    Driver.NK.acceptedNK _ _ _ _ _ _ _ _ _ _ delivered (ready j s d i) _ rfl,
    ← Dispatch.NK.sequentialNK _ _ _ _ _ (fromNKPlan plan) (ready j s d i),
    Coupling.Fourteen.Worker.session]

end V2.ClientProof.Runtime.NK
#print axioms V2.ClientProof.Runtime.NK.executionEqNK
"""
    write("ClientExecutionNK", exec_lean)


def main() -> None:
    emit_stop12_log14()
    emit_coupling14_15()
    emit_client_hooks_exec()


if __name__ == "__main__":
    main()
