#!/usr/bin/env python3
"""Build the unified balanced-B12 V2-PIN-5 dependent cone for clientproof9.

Eliminates the `B12P11*` / `Priv3.Priv.P11.*` duplicate-declaration collision
without duplicating proofs by:
1. Building `pin5_below9`: PIN5_BASE modules below the B12 fork (`Priv3.Priv.P11.PublicReads`)
   that depend on `ext8` (faithful `Result.is_err`, `U8.reverse_bits`, `U32.reverse_bits`).
2. Building `bal9`: all 102 balanced B12 modules (`Guard12`, `B12*`, `Normal12`, `Model12`).
3. Building `pin5_above9`: the 9 PIN5_BASE modules above the B12 fork
   (`Priv3.Priv.P16.*`, `Priv3.{Transfer,Simulation,Disclosure,Reductions}`),
   rewriting their cloned `Priv3.*` imports to `B12*`.
4. Building `vref9`: all VREF verifier-refinement modules.
5. Building `main_cone9`: all MAIN-only modules (`prover-refine5`, `prover7`, `f10.*`, `compose.*`),
   rewriting their cloned `Priv3.*` imports to `B12*`, porting `compose/Live.lean` to balanced
   `Wire.interact12`, adding the explicit `1 / 2^211` seed-collision loss to `compose/Experiment.lean`
   and `compose/Compose.lean`, and adding the 2-field `OraclePair` generalization to
   `MerkleTreeRefine.lean` (keeping `SingleOracle` and all existing signatures intact).
6. Building `join9`: all `COUPLING15/join/src` modules (renaming `Running` -> `RunningC15`).

Every package compiles into its own fresh object directory under
`systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`.
Read-only upstream caches are never modified.
"""
from __future__ import annotations

import hashlib
import os
import re
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path


def env_path(name: str) -> Path:
    val = os.environ.get(name)
    if not val:
        raise SystemExit(f"Missing required environment variable: {name}")
    return Path(val).resolve()


def patch_experiment_lean(text: str) -> str:
    """Add explicit 1 / 2^211 attempt-seed collision loss and privacy_of_sim to compose/Experiment.lean.

    AUDITFIX F12: the repository text of `compose/Experiment.lean` is now the patched text, so the
    function is the identity on it (the test is on the new statement, not a flag)."""
    if "theorem privacy_of_sim" in text and "def privacyLimitWithSeed" in text:
        return text
    old_limit = "def privacyLimit := V2.ZK3.Pin3.privacyBoundOfFree 8246 Npriv Qpriv Npriv Npriv"
    new_limit = """def privacyLimit := V2.ZK3.Pin3.privacyBoundOfFree 8246 Npriv Qpriv Npriv Npriv
def seedCollisionLoss : ℝ := 1 / 2^211
def privacyLimitWithSeed : ℝ := 620901 / 10^45 + seedCollisionLoss

theorem privacyLimitWithSeed_bounds :
    620900 / 10^45 < privacyLimitWithSeed ∧
    privacyLimitWithSeed < 620902 / 10^45 ∧
    privacyLimitWithSeed < dy 130 ∧
    privacyLimitWithSeed < dy 128 := by
  unfold privacyLimitWithSeed seedCollisionLoss dy
  norm_num"""
    assert old_limit in text, "privacyLimit not found in compose/Experiment.lean"
    text = text.replace(old_limit, new_limit, 1)

    old_coupling = """structure Coupling where
  honest : ∀ x, Live.HonestData (E.plan x).family
  model : Live.RunningModellingPremises E.schedule E.build honest
    (V2.ZK.uniformOfFintype (Keys h))
  marginal : (E.law.map fun s => (s.2.1,E.out s)) =
    Live.runningCampaign (V2.ZK.uniformOfFintype (Keys h)) E.schedule E.build honest model.seedLaw
  asks : ∀ s, (E.out s).1.Sublist (E.trace s)

theorem privacy (C : E.Coupling) :
    Close E.observed E.simulated privacyLimit ∧
    620900 / 10^45 < privacyLimit ∧ privacyLimit < 620901 / 10^45 ∧ privacyLimit < dy 130 := by
  refine ⟨?_,V2.ZK3.Pin3.campaign⟩
  have compare : Close (E.law.map fun s => (s.2.1,E.out s))
      (Live.simCampaign (V2.ZK.uniformOfFintype (Keys h)) E.schedule E.build) privacyLimit := by
    rw [C.marginal]
    unfold Live.runningCampaign Live.simCampaign
    refine V2.ZK3.Hybrid.Lazy.PrivateDraws.constant _ _ _ fun x => ?_
    exact V2.SimSound3.Close.map
      (V2.MultiRho3.runningPrivacy v2EquivF_comp (E.plan x).family (C.honest x)
        (record (E.plan x).client [] []) (C.model.seedLaw x) (C.model.seedEntropy x)
        Qpriv Npriv Npriv (by omega) (C.model.rustMasked x)) (fun out => (x,out))
  have hmap := V2.SimSound3.Close.map compare E.reveal
  rw [PMF.map_comp] at hmap
  exact hmap

#print axioms privacy"""

    new_coupling = """structure Coupling where
  honest : ∀ x, Live.HonestData (E.plan x).family
  model : Live.RunningModellingPremises E.schedule E.build honest
    (V2.ZK.uniformOfFintype (Keys h))
  marginal : Close (E.law.map fun s => (s.2.1,E.out s))
    (Live.runningCampaign (V2.ZK.uniformOfFintype (Keys h)) E.schedule E.build honest model.seedLaw)
    seedCollisionLoss
  asks : ∀ s, (E.out s).1.Sublist (E.trace s)

theorem privacy_of_sim
    (compare : Close (E.law.map fun s => (s.2.1,E.out s))
      (Live.simCampaign (V2.ZK.uniformOfFintype (Keys h)) E.schedule E.build)
      privacyLimitWithSeed) :
    Close E.observed E.simulated privacyLimitWithSeed ∧
    620900 / 10^45 < privacyLimitWithSeed ∧
    privacyLimitWithSeed < 620902 / 10^45 ∧
    privacyLimitWithSeed < dy 130 := by
  refine ⟨?_, privacyLimitWithSeed_bounds.1, privacyLimitWithSeed_bounds.2.1,
    privacyLimitWithSeed_bounds.2.2.1⟩
  have hmap := V2.SimSound3.Close.map compare E.reveal
  rw [PMF.map_comp] at hmap
  exact hmap

theorem privacy (C : E.Coupling) :
    Close E.observed E.simulated privacyLimitWithSeed ∧
    620900 / 10^45 < privacyLimitWithSeed ∧
    privacyLimitWithSeed < 620902 / 10^45 ∧
    privacyLimitWithSeed < dy 130 := by
  apply E.privacy_of_sim
  have hrun : Close (Live.runningCampaign (V2.ZK.uniformOfFintype (Keys h)) E.schedule E.build C.honest C.model.seedLaw)
      (Live.simCampaign (V2.ZK.uniformOfFintype (Keys h)) E.schedule E.build) privacyLimit := by
    unfold Live.runningCampaign Live.simCampaign
    refine V2.ZK3.Hybrid.Lazy.PrivateDraws.constant _ _ _ fun x => ?_
    exact V2.SimSound3.Close.map
      (V2.MultiRho3.runningPrivacy v2EquivF_comp (E.plan x).family (C.honest x)
        (record (E.plan x).client [] []) (C.model.seedLaw x) (C.model.seedEntropy x)
        Qpriv Npriv Npriv (by omega) (C.model.rustMasked x)) (fun out => (x,out))
  have htrans := C.marginal.trans hrun
  intro test
  have h1 := htrans test
  have h2 : privacyLimit < 620901 / 10^45 := V2.ZK3.Pin3.campaign.2.1
  unfold privacyLimitWithSeed
  linarith

#print axioms privacyLimitWithSeed_bounds
#print axioms privacy_of_sim
#print axioms privacy"""
    assert old_coupling in text, "Coupling/privacy block not found in compose/Experiment.lean"
    return text.replace(old_coupling, new_coupling, 1)


def patch_compose_lean(text: str) -> str:
    """Update compose/Compose.lean Security.privacy to privacyLimitWithSeed and add compose_of_sim.

    AUDITFIX F12: the repository text of `compose/Compose.lean` is now the patched text (with the
    F8 serial-reduction statements), so the function is the identity on it."""
    if "theorem compose_of_serial_sim" in text and "privacyLimitWithSeed" in text:
        return text
    old_priv = """  privacy : (∀ s, (E.out s).1.Sublist (E.trace s)) ∧
    Close E.observed E.simulated privacyLimit ∧
    620900 / 10^45 < privacyLimit ∧ privacyLimit < 620901 / 10^45 ∧ privacyLimit < dy 130"""
    new_priv = """  privacy : (∀ s, (E.out s).1.Sublist (E.trace s)) ∧
    Close E.observed E.simulated privacyLimitWithSeed ∧
    620900 / 10^45 < privacyLimitWithSeed ∧
    privacyLimitWithSeed < 620902 / 10^45 ∧
    privacyLimitWithSeed < dy 130"""
    assert old_priv in text, "Security.privacy not found in compose/Compose.lean"
    text = text.replace(old_priv, new_priv, 1)

    old_end = """theorem v2_composed_security_pin5 (E : Experiment R I V h m Q k)
    (rt : E.Runtime) (C : E.Coupling) (A : E.Reduction t)
    (crypto : E.CryptoAssumptionsD1 t) : E.Security t :=
  compose_of_refinements E verifier_checked prover_checked rt C A crypto

#print axioms v2_composed_security_pin5"""
    new_end = """theorem compose_of_serial_sim (E : Experiment R I V h m Q k)
    (vf : VerifierRefinesModel5) (hp : ProverRefinesModel5)
    (rt : E.Runtime) (A : E.SerialReduction t) (crypto : E.GamesFor A)
    (hasks : ∀ s, (E.out s).1.Sublist (E.trace s))
    (hsim : Close (E.law.map fun s => (s.2.1,E.out s))
      (Live.simCampaign (V2.ZK.uniformOfFintype (V2.Redirect2.Keys h)) E.schedule E.build)
      privacyLimitWithSeed) : E.Security t := by
  have funds := fun s => funds_pin5_w24_joint rt.sdk (rt.history s)
  refine ⟨⟨E.sound vf rt,?_⟩,?_,?_,?_,E.redirect_serial_le vf rt A crypto,⟨hasks,E.privacy_of_sim hsim⟩⟩
  · intro s q i auth stmt proof issued bytes
    have layout := Fixture.issued_layout hp.withdrawal issued
    refine ⟨layout,V2.Prover7.Withdrawal.size layout,?_⟩
    intro good
    obtain ⟨w,ext⟩ := E.extract_of_authorised vf rt auth good
    rw [bytes,← stmt]
    refine ⟨w,ext,?_⟩
    obtain ⟨_,_,_,_,_,air,_⟩ := ext
    exact air
  · intro s
    have f := (funds s).1
    exact ⟨f.unique,f.retained,fun q mem => ⟨f.fresh q mem,f.occupied q mem⟩⟩
  · intro s
    exact ⟨(funds s).1.balance,fun _ _ => note_balance rt.sdk (rt.history s)⟩
  · intro s
    refine ⟨E.authorised_of_spend rt s,?_,fun q mem => ((funds s).2 q mem).2⟩
    intro drop
    obtain ⟨q,mem,pos,_⟩ := payout_requires_proof_w24 rt.sdk (rt.history s) drop
    obtain ⟨i,auth⟩ := E.authorised_of_spend rt s q mem
    exact ⟨q,i,pos,auth,E.extract_of_authorised vf rt auth⟩

theorem v2_composed_security_of_sim (E : Experiment R I V h m Q k)
    (rt : E.Runtime) (A : E.Reduction t) (crypto : E.CryptoAssumptionsD1 t)
    (hasks : ∀ s, (E.out s).1.Sublist (E.trace s))
    (hsim : Close (E.law.map fun s => (s.2.1,E.out s))
      (Live.simCampaign (V2.ZK.uniformOfFintype (V2.Redirect2.Keys h)) E.schedule E.build)
      privacyLimitWithSeed) : E.Security t :=
  compose_of_serial_sim E verifier_checked prover_checked rt (E.ofOpening A)
    ⟨crypto.pre,crypto.prf,crypto.nullifier A.code A.salt A.cost⟩ hasks hsim

theorem v2_composed_security_pin5 (E : Experiment R I V h m Q k)
    (rt : E.Runtime) (C : E.Coupling) (A : E.Reduction t)
    (crypto : E.CryptoAssumptionsD1 t) : E.Security t :=
  compose_of_refinements E verifier_checked prover_checked rt C A crypto

#print axioms compose_of_serial_sim
#print axioms v2_composed_security_of_sim
#print axioms v2_composed_security_pin5"""
    assert old_end in text, "v2_composed_security_pin5 not found in compose/Compose.lean"
    return text.replace(old_end, new_end, 1)


def patch_oracle_pair(mod: str, text: str) -> str:
    """Generalize MerkleTreeRefine..AttemptComposeRefine from SingleOracle to 2-field OraclePair
    while preserving SingleOracle (with isSha256) and Prover5End's exact signatures."""
    if mod == "MerkleTreeRefine":
        old = """structure SingleOracle {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) : Prop where
  digest : DigestSpec inst hash O
  fast : FastOracle O
  isSha256 : O = sha256Real"""
        new = """def OraclePair {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) : Prop :=
  DigestSpec inst hash O ∧ FastOracle O

theorem OraclePair.digest {H : Type} {inst : aspis_core.digest.Digest32 H} {hash : H}
    {O : Bytes → Block} (h : OraclePair inst hash O) : DigestSpec inst hash O := h.1

theorem OraclePair.fast {H : Type} {inst : aspis_core.digest.Digest32 H} {hash : H}
    {O : Bytes → Block} (h : OraclePair inst hash O) : FastOracle O := h.2

/-- Combined SHA-256 oracle hypothesis: `OraclePair` specialized to FIPS 180-4 `sha256Real`. -/
structure SingleOracle {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) : Prop where
  digest : DigestSpec inst hash O
  fast : FastOracle O
  isSha256 : O = sha256Real

theorem SingleOracle.toOraclePair {H : Type} {inst : aspis_core.digest.Digest32 H} {hash : H}
    {O : Bytes → Block} (h : SingleOracle inst hash O) : OraclePair inst hash O :=
  ⟨h.digest, h.fast⟩"""
        assert old in text, "SingleOracle not found in MerkleTreeRefine"
        text = text.replace(old, new, 1)
        text = text.replace("(hO : SingleOracle inst hash O)", "(hO : OraclePair inst hash O)")
        return text
    if mod in ("MultiproofRefine", "CommitC1C2Refine", "CommitHelpersRefine",
               "CommitFoldedAndOpenRefine", "WireAssemblyRefine", "AttemptComposeRefine"):
        return text.replace("(hO : SingleOracle inst hash O)", "(hO : OraclePair inst hash O)")
    if mod == "Prover5End":
        return text.replace(
            "exact prove_f5w24_attempt_refines_wire inst hash O hO",
            "exact prove_f5w24_attempt_refines_wire inst hash O hO.toOraclePair",
        )
    return text


def main() -> None:
    dry_run = "--dry-run" in sys.argv[1:]
    stage_only = "--stage-only" in sys.argv[1:]
    work = Path.cwd().resolve()
    pin5 = env_path("PIN5_BASE")
    main_dir = env_path("MAIN")
    vref_dir = Path(os.environ.get("VREF", str(main_dir.parent / "vref"))).resolve()
    c15 = env_path("COUPLING15")
    if stage_only:
        base_lp_str = ""
        lean_bin = ""
        max_workers = 1
    else:
        aeneas = env_path("AENEAS_LEAN")
        bch = env_path("BCHLINK_LIB")
        lean_bin = str(env_path("LEAN_BIN_DIR"))
        max_workers = int(os.environ.get("CONE_WORKERS", "3"))
        assert 1 <= max_workers <= 3, max_workers

        base_lp = [str(bch), str(aeneas / ".lake/build/lib/lean")]
        for pkg in sorted((aeneas / ".lake/packages").iterdir()):
            d = pkg / ".lake/build/lib/lean"
            if d.is_dir():
                base_lp.append(str(d))
        base_lp_str = ":".join(base_lp)

    def load_imports(root: Path) -> dict[str, set[str]]:
        out: dict[str, set[str]] = {}
        for p in root.rglob("*.lean"):
            mod = ".".join(p.relative_to(root).with_suffix("").parts)
            text = p.read_text(errors="ignore")
            out[mod] = set(re.findall(r"^(?:public\s+)?import\s+([A-Za-z0-9_.]+)", text, re.M))
        return out

    ip = load_imports(pin5 / "src")
    iv = load_imports(vref_dir / "src")
    im = load_imports(main_dir / "src")
    ib = load_imports(c15 / "bal/src")
    ij = load_imports(c15 / "join/src")

    b12_files = {m for m in ib if m.startswith("B12")}

    def orig_to_b12(m: str) -> str | None:
        if m.startswith("Priv3.Priv."):
            tag = m[len("Priv3.Priv."):]
        elif m.startswith("Priv3."):
            tag = m[len("Priv3."):]
        else:
            return None
        cand = "B12" + tag.replace(".", "")
        return cand if cand in b12_files else None

    cloned = {m for m in (set(ip) | set(im)) if orig_to_b12(m) is not None}

    def remap_imports(imps: set[str]) -> set[str]:
        return {orig_to_b12(m) or m for m in imps}

    def ancestors(graph: dict[str, set[str]], start: list[str]) -> set[str]:
        vis = set(start)
        stack = list(start)
        while stack:
            u = stack.pop()
            for v in graph.get(u, ()):
                if v in graph and v not in vis:
                    vis.add(v)
                    stack.append(v)
        return vis

    def cone_within(graph: dict[str, set[str]], seeds: set[str], allowed: set[str]) -> set[str]:
        dirty = set(seeds) & allowed
        changed = True
        while changed:
            changed = False
            for m in allowed:
                if m not in dirty and (graph.get(m, set()) & dirty):
                    dirty.add(m)
                    changed = True
        return dirty

    skip = {
        "AspisV2.TypesExternal", "AspisV2.Types", "AspisV2.FunsExternal", "AspisV2.Funs",
        "AspisV2Prover.TypesExternal", "AspisV2Prover.Types", "AspisV2Prover.FunsExternal", "AspisV2Prover.Funs",
    }
    seeds = {"AspisV2.FunsExternal", "AspisV2Prover.FunsExternal"}

    # Remapped dependency graph (replacing cloned Priv3.* imports with B12*)
    ip_r = {m: remap_imports(imps) for m, imps in ip.items() if m not in cloned}
    iv_r = {m: remap_imports(imps) for m, imps in iv.items()}
    im_r = {m: remap_imports(imps) for m, imps in im.items() if m not in cloned}
    g_all = {**ip_r, **iv_r, **im_r, **ib, **ij}

    targets_all = [
        "Bound15", "Correspondence15", "Outer15",
        "compose.Compose", "compose.NonVacuity", "compose.AuditProbe",
        "compose.Experiment", "compose.Isolation",
        "AttemptComposeRefine", "Prover5End", "f10.Canonical",
    ]
    anc_all = ancestors(g_all, targets_all)

    # Split PIN5_BASE into below-B12 and above-B12 (anything depending on bal9, excluding VREF overrides)
    above_b12 = cone_within(g_all, set(ib), anc_all) - set(ib)
    pin5_above_mods = sorted(m for m in (above_b12 - skip) if m in ip_r and m not in iv_r)

    # Below-B12 PIN5_BASE modules dirty from ext8 (namespace-closed, excluding cloned, pin5_above, and VREF overrides)
    g_below = {m: imps for m, imps in ip_r.items() if m not in above_b12 and m not in iv_r}
    anc_below = ancestors({**g_below, **ib}, [m for m in anc_all if m in g_below or m in ib])
    dirty_below = cone_within(g_below, seeds, anc_below & set(g_below))
    dirty_ns_below = {m.split(".")[0] for m in dirty_below if "." in m}
    reb_below = cone_within(
        g_below,
        dirty_below | {m for m in (anc_below & set(g_below)) if "." in m and m.split(".")[0] in dirty_ns_below},
        anc_below & set(g_below),
    )
    # Also ensure every dependency of vref/main/bal in ip_r that is dirty from ext8 is in pin5_below
    dirty_all_ext = cone_within(g_all, seeds, anc_all)
    dirty_ns_all = {m.split(".")[0] for m in dirty_all_ext if "." in m}
    reb_ext_all = cone_within(
        g_all,
        dirty_all_ext | {m for m in anc_all if "." in m and m.split(".")[0] in dirty_ns_all},
        anc_all,
    )
    pin5_below_mods = sorted(
        m for m in ((reb_below | (reb_ext_all & set(g_below))) - skip)
        if m in g_below and m not in ib and m not in ij
    )

    bal_mods = sorted(m for m in ib if m in anc_all)
    vref_mods = sorted(m for m in set(iv_r) - skip)

    # MAIN-only modules: everything in im_r (not in ip_r or iv_r) that is dirty from ext8, vref, or bal9
    dirty_main = cone_within(g_all, seeds | set(vref_mods) | set(bal_mods) | set(pin5_above_mods), anc_all)
    dirty_ns_main = {m.split(".")[0] for m in dirty_main if "." in m}
    reb_main = cone_within(
        g_all,
        dirty_main | {m for m in anc_all if "." in m and m.split(".")[0] in dirty_ns_main},
        anc_all,
    )
    main_mods = sorted(m for m in (reb_main - skip) if m in im_r and m not in ip_r and m not in iv_r)
    join_mods = sorted(m for m in ij if m in anc_all)

    print(
        f"Unified B12 cone sizes: pin5_below={len(pin5_below_mods)} bal={len(bal_mods)} "
        f"pin5_above={len(pin5_above_mods)} vref={len(vref_mods)} "
        f"main={len(main_mods)} join={len(join_mods)}",
        flush=True,
    )
    if dry_run:
        print("pin5_above:", pin5_above_mods)
        return

    # Flat B12-ported module names for the 9 PIN5_BASE modules above the B12 fork
    # (avoids creating a `lib/Priv3/` directory in `pin5_above9` that would shadow `PIN5_BASE/lib/Priv3/`)
    above_rename: dict[str, str] = {
        "Priv3.Priv.P16.Binding": "B12P16Binding",
        "Priv3.Priv.P16.SimCore": "B12P16SimCore",
        "Priv3.Priv.P16.SimOracle": "B12P16SimOracle",
        "Priv3.Priv.P16.SimSound": "B12P16SimSound",
        "Priv3.Priv.P16.SimTape": "B12P16SimTape",
        "Priv3.Transfer": "B12Transfer",
        "Priv3.Simulation": "B12Simulation",
        "Priv3.Disclosure": "B12Disclosure",
        "Priv3.Reductions": "B12Reductions",
    }

    def rewrite_cloned_imports(text: str) -> str:
        def repl(match: re.Match[str]) -> str:
            prefix = match.group(1)
            mod = match.group(2)
            mapped = orig_to_b12(mod) or above_rename.get(mod)
            return f"{prefix}{mapped if mapped else mod}"
        return re.sub(r"^((?:public\s+)?import\s+)([A-Za-z0-9_.]+)", repl, text, flags=re.M)

    def build_pkg(
        pkg_name: str,
        mods: list[str],
        src_root_in: Path,
        lp_str: str,
        rewrite_b12: bool = False,
        patch_main: bool = False,
        rename_running: bool = False,
        rename_above: bool = False,
    ) -> None:
        pkg = work / pkg_name
        (pkg / "src").mkdir(parents=True, exist_ok=True)
        (pkg / "lib").mkdir(parents=True, exist_ok=True)
        (pkg / "logs").mkdir(parents=True, exist_ok=True)
        (pkg / "lakefile.toml").write_text(f'name = "{pkg_name}"\n')
        b3_src = src_root_in.parent / "b3replay"
        b3_dst = pkg / "b3replay"
        if b3_src.is_dir() and not b3_dst.exists():
            shutil.copytree(b3_src, b3_dst)

        def out_mod(m: str) -> str:
            if rename_running and m == "Running":
                return "RunningC15"
            if rename_above and m in above_rename:
                return above_rename[m]
            return m

        out_mods = [out_mod(m) for m in mods]
        out_set = set(out_mods)
        for m in mods:
            om = out_mod(m)
            rel_in = m.replace(".", "/") + ".lean"
            rel_out = om.replace(".", "/") + ".lean"
            dst = pkg / "src" / rel_out
            dst.parent.mkdir(parents=True, exist_ok=True)
            text = (src_root_in / rel_in).read_text()
            if rewrite_b12:
                text = rewrite_cloned_imports(text)
            if patch_main:
                if m == "compose.Live":
                    assert "(Wire.interact " in text, "Wire.interact not found in compose.Live"
                    text = text.replace("(Wire.interact ", "(Wire.interact12 ", 1)
                elif m == "compose.Experiment":
                    text = patch_experiment_lean(text)
                elif m == "compose.Compose":
                    text = patch_compose_lean(text)
                else:
                    text = patch_oracle_pair(m, text)
            if rename_running and re.search(r"^import Running\b", text, re.M):
                text = re.sub(r"^import Running\b", "import RunningC15", text, flags=re.M)
            if not dst.exists() or dst.read_text() != text:
                dst.write_text(text)
            (pkg / "lib" / rel_out).parent.mkdir(parents=True, exist_ok=True)
            (pkg / "logs" / rel_out).parent.mkdir(parents=True, exist_ok=True)

        if stage_only:
            print(f"[{pkg_name}] staged {len(out_mods)} files", flush=True)
            return

        def pkg_deps(m: str) -> set[str]:
            res: set[str] = set()
            vis: set[str] = set()
            stack = list(g_all.get(m, ()))
            while stack:
                u = stack.pop()
                if u in vis:
                    continue
                vis.add(u)
                ou = out_mod(u)
                if ou in out_set:
                    res.add(ou)
                else:
                    for v in g_all.get(u, ()):
                        if v not in vis:
                            stack.append(v)
            return res

        deps = {out_mod(m): pkg_deps(m) for m in mods}
        done: set[str] = set()
        for om in out_mods:
            rel = om.replace(".", "/")
            if (pkg / "lib" / (rel + ".olean")).exists() and (pkg / "logs" / (rel + ".time")).exists():
                done.add(om)
        pending = set(out_mods) - done
        print(f"[{pkg_name}] total={len(out_mods)} already_done={len(done)} to_build={len(pending)}", flush=True)

        env = dict(os.environ)
        env["PATH"] = lean_bin + ":" + env["PATH"]
        env["LEAN_PATH"] = f"{pkg}/lib:{lp_str}"

        def compile_one(m: str) -> tuple[str, int, str]:
            rel = m.replace(".", "/")
            f = f"src/{rel}.lean"
            sha = hashlib.sha256((pkg / f).read_bytes()).hexdigest()
            cmd = [
                "systemd-run", "--user", "--scope", "-q",
                "-p", "MemoryHigh=6G", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0",
                "/usr/bin/time", "-o", f"logs/{rel}.time", "-f", f"{m}\t%x\t%e\t%M\t%W\t{sha}",
                "lake", "env", "lean", "-j1", "-M7000", "-DElab.async=false",
                "--root=src", "-o", f"lib/{rel}.olean", f,
            ]
            with open(pkg / f"logs/{rel}.log", "wb") as lf:
                r = subprocess.run(cmd, cwd=pkg, env=env, stdout=lf, stderr=subprocess.STDOUT)
            if r.returncode != 0:
                tail = (pkg / f"logs/{rel}.log").read_text(errors="ignore")[:2000]
                return m, r.returncode, tail
            return m, 0, (pkg / f"logs/{rel}.time").read_text().strip()

        t0 = time.time()
        in_flight: dict = {}
        failed: list[str] = []
        with ThreadPoolExecutor(max_workers=max_workers) as ex:
            while pending or in_flight:
                ready = [m for m in sorted(pending) if deps[m] <= done]
                while ready and len(in_flight) < max_workers:
                    m = ready.pop(0)
                    pending.remove(m)
                    in_flight[ex.submit(compile_one, m)] = m
                if not in_flight:
                    if pending:
                        raise RuntimeError(f"[{pkg_name}] Deadlock! pending={list(pending)[:10]}")
                    break
                done_futs, _ = wait(in_flight.keys(), return_when=FIRST_COMPLETED)
                for fut in done_futs:
                    m = in_flight.pop(fut)
                    mod, rc, info = fut.result()
                    if rc != 0:
                        print(f"[{pkg_name}] FAIL {mod} rc={rc}:\n{info}", flush=True)
                        failed.append(mod)
                    else:
                        done.add(mod)
                        if len(done) % 25 == 0 or len(done) == len(out_mods):
                            print(f"[{pkg_name}] {len(done)}/{len(out_mods)} ({time.time()-t0:.1f}s)", flush=True)
                if failed:
                    raise SystemExit(f"[{pkg_name}] Aborting due to failures: {failed}")
        print(f"[{pkg_name}] DONE {len(done)}/{len(out_mods)} in {time.time()-t0:.1f}s", flush=True)

    lp1 = f"{work}/ext8/lib:{pin5}/lib:{base_lp_str}"
    build_pkg("pin5_below9", pin5_below_mods, pin5 / "src", lp1)

    lp2 = f"{work}/pin5_below9/lib:{lp1}"
    build_pkg("bal9", bal_mods, c15 / "bal/src", lp2)

    lp3 = f"{work}/bal9/lib:{lp2}"
    build_pkg("pin5_above9", pin5_above_mods, pin5 / "src", lp3, rewrite_b12=True, rename_above=True)

    lp4 = f"{work}/pin5_above9/lib:{lp3}"
    build_pkg("vref9", vref_mods, vref_dir / "src", lp4, rewrite_b12=True)

    lp5 = f"{work}/vref9/lib:{work}/pin5_above9/lib:{work}/bal9/lib:{work}/pin5_below9/lib:{work}/ext8/lib:{pin5}/lib:{main_dir}/lib:{base_lp_str}"
    build_pkg("main_cone9", main_mods, main_dir / "src", lp5, rewrite_b12=True, patch_main=True)

    lp6 = f"{work}/main_cone9/lib:{lp5}"
    build_pkg("join9", join_mods, c15 / "join/src", lp6, rename_running=True)


if __name__ == "__main__":
    main()
