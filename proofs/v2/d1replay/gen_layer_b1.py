"""Layer B1 generators: Record (Steps/Recorded/parseProof), RouteAll (206 probes), Coins, Geom."""

from __future__ import annotations

import replay_data as rd
import gen_layer_a as la

STAGE_OF_ROW: dict[int, tuple[str, int]] = {}
for _r in rd.ROW_LIST:
    if _r <= 3:
        STAGE_OF_ROW[_r] = ("copy", 1 + _r)
    elif _r == 4:
        STAGE_OF_ROW[_r] = ("theta", 0)
    elif 5 <= _r <= 14:
        STAGE_OF_ROW[_r] = ("equality", _r - 5)
    elif _r == 15:
        STAGE_OF_ROW[_r] = ("mu", 0)
    elif _r == 16:
        STAGE_OF_ROW[_r] = ("eta", 0)
    elif 17 <= _r <= 26:
        STAGE_OF_ROW[_r] = ("masked", _r - 17)
    elif _r == 27:
        STAGE_OF_ROW[_r] = ("ood", 0)
    elif _r == 30:
        STAGE_OF_ROW[_r] = ("affineBatch", 0)
    elif _r == 31:
        STAGE_OF_ROW[_r] = ("kappa", 0)
    elif _r == 32:
        STAGE_OF_ROW[_r] = ("fold₀", 0)
    elif _r == 33:
        STAGE_OF_ROW[_r] = ("fold₁", 0)
    elif _r == 34:
        STAGE_OF_ROW[_r] = ("queries", 0)
    elif _r == 35:
        STAGE_OF_ROW[_r] = ("residual", 0)
    elif _r == 49:
        STAGE_OF_ROW[_r] = ("finalBatch", 0)
    else:
        STAGE_OF_ROW[_r] = ("finalRounds", _r - 50)

TEST_CTOR_IDX = {
    "copy": 0, "theta": 1, "equality": 2, "mu": 3, "eta": 4, "masked": 5,
    "ood": 6, "affineBatch": 7, "kappa": 8, "fold₀": 9, "fold₁": 10,
    "queries": 11, "residual": 12, "finalBatch": 13, "finalRounds": 14,
}

TEST_ARITY = {k: (10 if k == "masked" else 6 if k == "finalRounds" else 1) for k in TEST_CTOR_IDX}

# All 29 active (stage, k) slots in tick order
ACTIVE_SLOTS: list[tuple[str, int]] = []
for _t in [
    "copy", "theta", "equality", "mu", "eta", "masked", "ood",
    "affineBatch", "kappa", "fold₀", "fold₁", "queries", "residual",
    "finalBatch", "finalRounds",
]:
    for _k in range(TEST_ARITY[_t]):
        ACTIVE_SLOTS.append((_t, _k))


def f5_lit(a: tuple[int, ...]) -> str:
    return f"(⟨{a[0]}, {a[1]}, {a[2]}, {a[3]}, {a[4]}⟩ : F5)"


def g10_lit(g: tuple[tuple[int, ...], tuple[int, ...]]) -> str:
    return f"(⟨{f5_lit(g[0])}, {f5_lit(g[1])}⟩ : G10)"


def gen_record_module(pfx: str, base: int, pay_name: str, env_name: str, claims_name: str, d: dict) -> str:
    """Emit `TRecord.lean` or `WRecord.lean`: `Steps`, `Recorded`, `script` positions/roots, `parseProof`."""
    stmt = "V2Model.D1Route.Linked.transferStatement" if pfx == "t" else "V2Model.D1Route.Linked.withdrawalStatement"
    pub_eq = "transfer_publicBytes_eq" if pfx == "t" else "withdrawal_publicBytes_eq"
    tqs = d["trans_qs"]
    # Build lookup from digest bytes -> local idx
    dig_to_gi = {q["digest"]: base + q["idx"] for q in tqs}

    # 86 producers in chronological order
    prods = [q for q in tqs if q["kind"] != "squeeze"]
    assert len(prods) == 86
    prod_gis = [base + q["idx"] for q in prods]

    lines: list[str] = [
        f"""import d1replay.RecordCore
import d1replay.Trace

/-!
# {pfx.upper()} producer schedule (`Steps`, `Recorded`, `script`, and `parseProof`)
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Concrete V2.Cost V2.Cost2
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

private theorem {pfx}ProdAt (i : Fin 380)
    (h : (transFn i).1[32]? ≠ some 1 ∨ 35 < (transFn i).1.length) :
    producerAt v2EquivF_comp tr (⟨i.val, by omega⟩ : Fin 2535) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hji
    have hjv : j.val < i.val := hji
    have hjlt : j.val < 380 := by have := i.isLt; omega
    rw [tr_input_trans ⟨j.val, hjlt⟩, tr_input_trans i]
    intro heq
    have := congrArg Fin.val (transKeyInj heq)
    dsimp at this; omega
  · rw [tr_input_trans i, tr_beforeRead_trans i]
    refine lookup_eq_none_of_forall_ne _ _ ?_
    intro p hp
    rw [mkRevTrace, List.mem_ofFn] at hp
    obtain ⟨j, rfl⟩ := hp
    intro heq
    have := congrArg Fin.val (transKeyInj heq)
    dsimp at this; omega
  · exact assignment_eq_none_of_route_none _ _ _
      (route_eq_none_of_drop32 _ _ _ _ _ (tr_entry_trans i) h)

private theorem {pfx}FindSlot_ne (i j : Test) (k n : ℕ) (a : Fin 2535) (d r : RO.Digest)
    (l : List (Fin 2535))
    (hk : Strict.key tr a = .ask j n (input tr a) d r)
    (hne : i ≠ j ∨ k ≠ n) :
    findSlot tr i k (a :: l) = findSlot tr i k l := by
  conv_lhs => unfold findSlot
  rw [hk]
  dsimp only
  rw [ite_eq_right]
  rintro ⟨rfl, rfl, _⟩
  exact hne.elim (fun h => h rfl) (fun h => h rfl)

private theorem {pfx}FindSlot_eq (i : Test) (k : ℕ) (a : Fin 2535) (d r : RO.Digest)
    (l : List (Fin 2535))
    (hk : Strict.key tr a = .ask i k (input tr a) d r) :
    findSlot tr i k (a :: l) = some ⟨a, d, r, l⟩ := by
  conv_lhs => unfold findSlot
  rw [hk]
  dsimp only
  rw [ite_eq_left ⟨rfl, rfl, rfl⟩]
"""
    ]

    # Define Log prefixes `Log_0 = []`, `Log_{m+1} = ⟨gi_m, _⟩ :: Log_m`
    lines.append(f"def {pfx}Log_0 : List (Fin 2535) := []")
    for m, gi in enumerate(prod_gis):
        lines.append(f"def {pfx}Log_{m + 1} : List (Fin 2535) := ⟨{gi}, by decide⟩ :: {pfx}Log_{m}")
    lines.append(f"abbrev {pfx}Log : List (Fin 2535) := {pfx}Log_86\n")

    # Prove `key` and `producerAt` for each of the 86 producers
    prod_meta: list[tuple[int, str, int, str, str]] = []  # (gi, stage, slot, prev_expr, root_expr)
    for m, q in enumerate(prods):
        gi = base + q["idx"]
        kind = q["kind"]
        if kind == "init":
            stage, slot = "copy", 0
            prev_e, root_e = "0", f"{pfx}Root1"
            key_proof = f"  rw [Strict.key, tr_input_trans ⟨{gi}, by decide⟩]\n  exact parse_init {stmt}.data {pfx}Root1 {stmt}.size"
            prod_proof = (
                f"  refine {pfx}ProdAt ⟨{gi}, by decide⟩ (Or.inr ?_)\n"
                f"  change (header ++ {stmt}.data ++ octets {pfx}Root1).length > 35\n"
                f"  rw [List.length_append, List.length_append, {stmt}.size, octets_len]; decide"
            )
        elif kind == "reseed":
            stage, slot = "copy", 5
            adv_gi = dig_to_gi[q["key"][34:]]
            prev_e, root_e = f"(transDig ⟨{adv_gi}, by decide⟩)", "0"
            key_proof = f"  rw [Strict.key, tr_input_trans ⟨{gi}, by decide⟩]\n  exact parse_reseed (transDig ⟨{adv_gi}, by decide⟩)"
            prod_proof = (
                f"  refine {pfx}ProdAt ⟨{gi}, by decide⟩ (Or.inr ?_)\n"
                f"  change (reseed ++ octets (transDig ⟨{adv_gi}, by decide⟩)).length > 35\n"
                f"  rw [List.length_append, octets_len]; decide"
            )
        elif kind == "advance":
            stage, slot = "copy", 6
            prev_gi = dig_to_gi[q["key"][:32]]
            suf = list(q["key"][32:])
            suf_lean = "[" + ", ".join(str(b) for b in suf) + "]"
            prev_e, root_e = f"(transDig ⟨{prev_gi}, by decide⟩)", "0"
            key_proof = (
                f"  rw [Strict.key, tr_input_trans ⟨{gi}, by decide⟩]\n"
                f"  exact parse_short (transDig ⟨{prev_gi}, by decide⟩) {suf_lean} (by decide) (by decide) (Or.inr rfl)"
            )
            prod_proof = (
                f"  refine {pfx}ProdAt ⟨{gi}, by decide⟩ (Or.inl ?_)\n"
                f"  change (octets (transDig ⟨{prev_gi}, by decide⟩) ++ {suf_lean})[32]? ≠ some 1\n"
                f"  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide"
            )
        else:
            assert kind == "absorb"
            r = q["meta"]["row"]
            stage, slot = STAGE_OF_ROW[r]
            prev_gi = dig_to_gi[q["key"][:32]]
            prev_e = f"(transDig ⟨{prev_gi}, by decide⟩)"
            tag, n = rd.row_shape(r)
            tag_lean = "[" + ", ".join(str(b) for b in tag) + "]"
            if r == 4:
                root_e = f"{pfx}Root2"
                key_proof = (
                    f"  rw [Strict.key, tr_input_trans ⟨{gi}, by decide⟩]\n"
                    f"  have hb4 : {pfx}Body_4 = octets {pfx}Root2 := (octets_eq_packed {pfx}Root2).symm\n"
                    f"  change Exchange.parse (octets (transDig ⟨{prev_gi}, by decide⟩) ++ ([(0 : UInt8), (160 + 4).toUInt8] ++ ([(1 : UInt8)] ++ le32 32) ++ {pfx}Body_4)) = _\n"
                    f"  rw [hb4]; exact parse_framed_4 (transDig ⟨{prev_gi}, by decide⟩) {pfx}Root2"
                )
            elif r == 33:
                root_e = f"{pfx}RootV"
                body33 = d["frames"][33][6:]
                c33 = la.canon_body_chunks(33, body33)
                tail33 = la.packed_cat_expr(c33[1:])
                key_proof = (
                    f"  rw [Strict.key, tr_input_trans ⟨{gi}, by decide⟩]\n"
                    f"  have hb33 : {pfx}Body_33 = octets {pfx}RootV ++ {tail33} := by\n"
                    f"    unfold {pfx}Body_33; rw [octets_eq_packed]; rfl\n"
                    f"  change Exchange.parse (octets (transDig ⟨{prev_gi}, by decide⟩) ++ ([(0 : UInt8), (160 + 33).toUInt8] ++ ([] ++ le32 272) ++ {pfx}Body_33)) = _\n"
                    f"  rw [hb33]; exact parse_framed_33 (transDig ⟨{prev_gi}, by decide⟩) {pfx}RootV {tail33} (by simp [D1Inst.T.Sized.size])"
                )
            else:
                root_e = "0"
                # Body length proof
                if r == 49:
                    blen_p = f"(D1Inst.T.packed 80 _).size"
                elif n == 0:
                    blen_p = "rfl"
                else:
                    blen_p = f"(by unfold {pfx}Body_{r}; simp [D1Inst.T.Sized.size])"
                tag_typed = "[" + ", ".join(f"({b} : UInt8)" for b in tag) + "]"
                key_proof = (
                    f"  rw [Strict.key, tr_input_trans ⟨{gi}, by decide⟩]\n"
                    f"  have hlen : (octets (transDig ⟨{prev_gi}, by decide⟩) ++ ([(0 : UInt8), (160 + {r}).toUInt8] ++ ({tag_typed} ++ le32 {n}) ++ {pfx}Body_{r})).length = {32 + len(d['frames'][r])} := by\n"
                    f"    change (octets (transDig ⟨{prev_gi}, by decide⟩) ++ {pfx}Frame_{r}).length = _\n"
                    f"    rw [List.length_append, octets_len, {pfx}Frame_len_{r}]\n"
                    f"  exact parse_framed_other (transDig ⟨{prev_gi}, by decide⟩) {r} {tag_lean} {pfx}Body_{r} {n}\n"
                    f"    (by decide) {blen_p} (by decide) (by decide) (by decide)\n"
                    f"    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))\n"
                    f"    (not_branch_of_len_ne (by rw [hlen]; decide))\n"
                    f"    (by rw [hlen]; decide)\n"
                    f"    (Or.inl (by rw [hlen]; decide))"
                )
            prod_proof = (
                f"  refine {pfx}ProdAt ⟨{gi}, by decide⟩ (Or.inr ?_)\n"
                f"  change (octets (transDig ⟨{prev_gi}, by decide⟩) ++ {pfx}Frame_{r}).length > 35\n"
                f"  rw [List.length_append, octets_len, {pfx}Frame_len_{r}]; decide"
            )

        prod_meta.append((gi, stage, slot, prev_e, root_e))
        lines.append(
            f"theorem {pfx}Key_{m} : Strict.key tr (⟨{gi}, by decide⟩ : Fin 2535) = "
            f".ask .{stage} {slot} (input tr (⟨{gi}, by decide⟩ : Fin 2535)) {prev_e} {root_e} := by\n"
            f"{key_proof}"
        )
        lines.append(
            f"private theorem {pfx}Prod_{m} : producerAt v2EquivF_comp tr (⟨{gi}, by decide⟩ : Fin 2535) := by\n"
            f"{prod_proof}"
        )

    # Chain `Steps` from 0 to 86
    lines.append(f"\nprivate theorem {pfx}Steps_0 : Run.Steps v2EquivF_comp tr 0 {pfx}Log_0 := .nil")
    cur_c = 0
    for m, (gi, stage, slot, prev_e, root_e) in enumerate(prod_meta):
        active = slot < TEST_ARITY[stage]
        next_c = 10 * TEST_CTOR_IDX[stage] + slot + 1 if active else cur_c
        assert next_c >= cur_c and (not active or next_c > cur_c)
        if m == 0:
            link_p = f"by rw [{pfx}Key_0]; rfl"
        else:
            prev_gi = prod_meta[m - 1][0]
            link_p = f"by rw [{pfx}Key_{m}]; change some {prev_e} = some (output tr ⟨{prev_gi}, by decide⟩); rw [tr_output_trans ⟨{prev_gi}, by decide⟩]; rfl"
        if active:
            stamp_p = (
                f"fun i k hk hlab => by rw [{pfx}Key_{m}] at hlab; "
                f"simp only [Sequential.label, decide_eq_true_eq] at hlab; "
                f"obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩"
            )
        else:
            stamp_p = (
                f"fun i k hk hlab => by rw [{pfx}Key_{m}] at hlab; "
                f"simp only [Sequential.label, decide_eq_true_eq] at hlab; "
                f"obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide)"
            )
        lines.append(
            f"private theorem {pfx}Steps_{m + 1} : Run.Steps v2EquivF_comp tr {next_c} {pfx}Log_{m + 1} :=\n"
            f"  .push ⟨{gi}, by decide⟩ {pfx}Steps_{m} {pfx}Prod_{m} ({link_p}) (by decide) ({stamp_p})"
        )
        cur_c = next_c

    # Prove `findSlot` for all 42 absorption/init slots (indices in `prod_meta` where kind in init/absorb)
    slot_to_m: dict[tuple[str, int], int] = {}
    for m, q in enumerate(prods):
        if q["kind"] in ("init", "absorb"):
            _, stage, slot, _, _ = prod_meta[m]
            slot_to_m[(stage, slot)] = m
    assert len(slot_to_m) == 42

    lines.append("")
    for (stage, slot), target_m in slot_to_m.items():
        gi, _, _, prev_e, root_e = prod_meta[target_m]
        lines.append(
            f"theorem {pfx}FindSlot_{stage}_{slot} :\n"
            f"    findSlot tr .{stage} {slot} {pfx}Log = some ⟨⟨{gi}, by decide⟩, {prev_e}, {root_e}, {pfx}Log_{target_m}⟩ := by\n"
            f"  change findSlot tr .{stage} {slot} {pfx}Log_86 = _"
        )
        # Skip indices 85 down to target_m + 1, then match target_m
        for k in range(85, target_m, -1):
            _, ks, ksl, _, _ = prod_meta[k]
            hne = "Or.inl (by decide)" if ks != stage else "Or.inr (by decide)"
            lines.append(f"  rw [{pfx}Log_{k + 1}, {pfx}FindSlot_ne .{stage} .{ks} {slot} {ksl} _ _ _ _ {pfx}Key_{k} ({hne})]")
        lines.append(f"  rw [{pfx}Log_{target_m + 1}, {pfx}FindSlot_eq .{stage} {slot} _ _ _ _ {pfx}Key_{target_m}]")

    # Prove `Recorded`
    lines.append(
        f"""
theorem {pfx}Recorded : Run.Recorded tr v2EquivF_comp {pfx}Log where
  clock := ⟨{cur_c}, {pfx}Steps_86⟩
  capacity := by decide
  complete := by
    intro i k hk
    cases i"""
    )
    for tname in [
        "copy", "theta", "equality", "mu", "eta", "masked", "ood",
        "affineBatch", "kappa", "fold₀", "fold₁", "queries", "residual",
        "finalBatch", "finalRounds",
    ]:
        ar = TEST_ARITY[tname]
        lines.append(f"    case {tname} =>")
        lines.append(f"      have hk' : k < {ar} := hk")
        lines.append(f"      interval_cases k")
        for kk in range(ar):
            lines.append(f"      · rw [{pfx}FindSlot_{tname}_{kk}]; rfl")

    # Script slot accessors for all 42 slots
    lines.append(
        f"""
private theorem {pfx}Script_of_findSlot (i : Test) (k : ℕ) (r : SlotRecord 2535)
    (h : findSlot tr i k {pfx}Log = some r) :
    Run.script {pfx}Recorded i k = r := by
  unfold Run.script
  generalize findSlot tr i k {pfx}Log = o at h ⊢
  subst h; rfl
"""
    )
    for (stage, slot), target_m in slot_to_m.items():
        gi, _, _, prev_e, root_e = prod_meta[target_m]
        lines.append(
            f"theorem {pfx}Script_{stage}_{slot} :\n"
            f"    Run.script {pfx}Recorded .{stage} {slot} = ⟨⟨{gi}, by decide⟩, {prev_e}, {root_e}, {pfx}Log_{target_m}⟩ :=\n"
            f"  {pfx}Script_of_findSlot .{stage} {slot} _ {pfx}FindSlot_{stage}_{slot}"
        )

    # Prove `parseProof` step by step across all 41 rows
    lines.append(
        f"""
private theorem {pfx}Step_ord (r : ℕ) (f : Bytes) (st abs sq adv : RO.Digest)
    (pos : Fin 2535) (hpos : (Run.script {pfx}Recorded (stageOf r).1 (stageOf r).2).pos = pos)
    (hf : frameBytes {pfx}Proof {claims_name} r = some f)
    (hin : input tr pos = octets st ++ f)
    (hlook : tr.lookup (octets st ++ f) = some abs)
    (hsq : tr.lookup (octets abs ++ [1]) = some sq)
    (hadv : tr.lookup (octets abs ++ [2]) = some adv)
    (hr34 : r ≠ 34) (hr27 : r ≠ 27) (hr30 : r ≠ 30) (hr32 : r ≠ 32) (hr33 : r ≠ 33) :
    Sequential.step tr (Run.script {pfx}Recorded) {pfx}Proof {claims_name} ⟨fun _ => 0, 2⟩ st r = some adv := by
  unfold Sequential.step
  rw [hf]
  dsimp only [Option.bind_eq_bind, Option.bind_some]
  rw [hpos, hin]
  simp only [guard, ↓reduceIte, pure, Option.bind_some, hlook]
  unfold squeezeRow
  rw [ite_eq_right hr34, ite_eq_right hr27]
  have hp : presentHash tr abs [1] = true := by unfold presentHash; rw [hsq]; rfl
  simp only [hr30, hr32, hr33, or_self, ↓reduceIte, hp, guard, pure, Option.bind_eq_bind, Option.bind_some]
  exact hadv

private theorem {pfx}Step_27_aux (f : Bytes) (st abs adv res : RO.Digest)
    (pos : Fin 2535) (hpos : (Run.script {pfx}Recorded .ood 0).pos = pos)
    (hf : frameBytes {pfx}Proof {claims_name} 27 = some f)
    (hin : input tr pos = octets st ++ f)
    (hlook : tr.lookup (octets st ++ f) = some abs)
    (hsq : ∀ i : Fin 3, ∀ n ≤ (0 : ℕ), presentHash tr abs [1, i.val.toUInt8, n.toUInt8] = true)
    (hadv : tr.lookup (octets abs ++ [2, 0, 0, 0]) = some adv)
    (hres : tr.lookup (reseed ++ octets adv) = some res) :
    Sequential.step tr (Run.script {pfx}Recorded) {pfx}Proof {claims_name} ⟨fun _ => 0, 2⟩ st 27 = some res := by
  unfold Sequential.step
  rw [hf]
  dsimp only [Option.bind_eq_bind, Option.bind_some]
  have hst : stageOf 27 = (.ood, 0) := rfl
  rw [hst, hpos, hin]
  simp only [guard, ↓reduceIte, pure, Option.bind_some, hlook]
  unfold squeezeRow
  rw [ite_eq_right (by decide : (27 : ℕ) ≠ 34), ite_eq_left rfl]
  have hadv' : advance tr abs (2 :: List.ofFn fun i : Fin 3 => ((⟨fun _ => 0, 2⟩ : Stops).outside i).val.toUInt8) = some adv := hadv
  simp only [guard, pure, Option.bind_eq_bind, Option.bind_some, hadv', hres]
  rw [ite_eq_left (by simpa using hsq)]; rfl

private theorem {pfx}Step_30_aux (f : Bytes) (st abs adv : RO.Digest)
    (pos : Fin 2535) (hpos : (Run.script {pfx}Recorded .affineBatch 0).pos = pos)
    (hf : frameBytes {pfx}Proof {claims_name} 30 = some f)
    (hin : input tr pos = octets st ++ f)
    (hlook : tr.lookup (octets st ++ f) = some abs)
    (hsq : ∀ i : Fin 29, ∀ j : Fin 2, presentHash tr abs [1, (i.val + 1).toUInt8, j.val.toUInt8] = true)
    (hadv : tr.lookup (octets abs ++ [2]) = some adv) :
    Sequential.step tr (Run.script {pfx}Recorded) {pfx}Proof {claims_name} ⟨fun _ => 0, 2⟩ st 30 = some adv := by
  unfold Sequential.step
  rw [hf]
  dsimp only [Option.bind_eq_bind, Option.bind_some]
  have hst : stageOf 30 = (.affineBatch, 0) := rfl
  rw [hst, hpos, hin]
  simp only [guard, ↓reduceIte, pure, Option.bind_some, hlook]
  unfold squeezeRow
  rw [ite_eq_right (by decide : (30 : ℕ) ≠ 34), ite_eq_right (by decide : (30 : ℕ) ≠ 27)]
  simp only [guard, ↓reduceIte, hsq, pure, Option.bind_eq_bind, Option.bind_some]
  exact hadv

private theorem {pfx}Step_3233_aux (r : ℕ) (hr3233 : r = 32 ∨ r = 33) (f : Bytes) (st abs adv : RO.Digest)
    (pos : Fin 2535) (hpos : (Run.script {pfx}Recorded (stageOf r).1 (stageOf r).2).pos = pos)
    (hf : frameBytes {pfx}Proof {claims_name} r = some f)
    (hin : input tr pos = octets st ++ f)
    (hlook : tr.lookup (octets st ++ f) = some abs)
    (hsq : ∀ j : Fin 2, presentHash tr abs [1, j.val.toUInt8] = true)
    (hadv : tr.lookup (octets abs ++ [2]) = some adv) :
    Sequential.step tr (Run.script {pfx}Recorded) {pfx}Proof {claims_name} ⟨fun _ => 0, 2⟩ st r = some adv := by
  unfold Sequential.step
  rw [hf]
  dsimp only [Option.bind_eq_bind, Option.bind_some]
  rw [hpos, hin]
  simp only [guard, ↓reduceIte, pure, Option.bind_some, hlook]
  unfold squeezeRow
  have hr34 : r ≠ 34 := by omega
  have hr27 : r ≠ 27 := by omega
  have hr30 : r ≠ 30 := by omega
  rw [ite_eq_right hr34, ite_eq_right hr27]
  simp only [hr30, hr3233, guard, ↓reduceIte, hsq, pure, Option.bind_eq_bind, Option.bind_some]
  exact hadv

private theorem {pfx}FoldlM_cons {{α β : Type}} (f : α → β → Option α) (a a' c : α) (b : β) (bs : List β)
    (h1 : f a b = some a') (h2 : bs.foldlM f a' = some c) :
    (b :: bs).foldlM f a = some c := by
  rw [List.foldlM_cons, h1]; exact h2
"""
    )

    # Emit each of the 41 row step proofs and chain them in `parseProof`
    cur_state_gi = base + 0
    for r in rd.ROW_LIST:
        stage, slot = STAGE_OF_ROW[r]
        abs_gi = base + d["row_abs_idx"][r]
        sq_gis = [base + x for x in d["row_squeeze_idx"][r]]
        adv_gis = [base + x for x in d["row_adv_idx"][r]]
        if r == 27:
            res_gi = base + d["row_reseed_idx"]
            next_state_gi = res_gi
            lines.append(
                f"""private theorem {pfx}Step_27 :
    Sequential.step tr (Run.script {pfx}Recorded) {pfx}Proof {claims_name} ⟨fun _ => 0, 2⟩
      (transDig ⟨{cur_state_gi}, by decide⟩) 27 = some (transDig ⟨{res_gi}, by decide⟩) :=
  {pfx}Step_27_aux {pfx}Frame_27 (transDig ⟨{cur_state_gi}, by decide⟩) (transDig ⟨{abs_gi}, by decide⟩)
    (transDig ⟨{adv_gis[0]}, by decide⟩) (transDig ⟨{res_gi}, by decide⟩)
    ⟨{abs_gi}, by decide⟩ (by rw [{pfx}Script_ood_0]) {pfx}FrameBytes_27
    (tr_input_trans ⟨{abs_gi}, by decide⟩) (tr_lookup_trans ⟨{abs_gi}, by decide⟩)
    (by
      intro i n hn
      have hn0 : n = 0 := by omega
      subst hn0
      fin_cases i
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨{sq_gis[0]}, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨{sq_gis[1]}, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨{sq_gis[2]}, by decide⟩))
    (tr_lookup_trans ⟨{adv_gis[0]}, by decide⟩) (tr_lookup_trans ⟨{res_gi}, by decide⟩)
"""
            )
        elif r == 30:
            next_state_gi = adv_gis[0]
            sq_lines = "\n".join(
                f"      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨{sq_gis[2 * ii + jj]}, by decide⟩)"
                for ii in range(29) for jj in range(2)
            )
            lines.append(
                f"""private theorem {pfx}Step_30 :
    Sequential.step tr (Run.script {pfx}Recorded) {pfx}Proof {claims_name} ⟨fun _ => 0, 2⟩
      (transDig ⟨{cur_state_gi}, by decide⟩) 30 = some (transDig ⟨{next_state_gi}, by decide⟩) :=
  {pfx}Step_30_aux {pfx}Frame_30 (transDig ⟨{cur_state_gi}, by decide⟩) (transDig ⟨{abs_gi}, by decide⟩)
    (transDig ⟨{next_state_gi}, by decide⟩)
    ⟨{abs_gi}, by decide⟩ (by rw [{pfx}Script_affineBatch_0]) {pfx}FrameBytes_30
    (tr_input_trans ⟨{abs_gi}, by decide⟩) (tr_lookup_trans ⟨{abs_gi}, by decide⟩)
    (by
      intro ⟨iv, hiv⟩ ⟨jv, hjv⟩; dsimp only; interval_cases iv <;> interval_cases jv
{sq_lines})
    (tr_lookup_trans ⟨{next_state_gi}, by decide⟩)
"""
            )
        elif r in (32, 33):
            next_state_gi = adv_gis[0]
            lines.append(
                f"""private theorem {pfx}Step_{r} :
    Sequential.step tr (Run.script {pfx}Recorded) {pfx}Proof {claims_name} ⟨fun _ => 0, 2⟩
      (transDig ⟨{cur_state_gi}, by decide⟩) {r} = some (transDig ⟨{next_state_gi}, by decide⟩) :=
  {pfx}Step_3233_aux {r} (by decide) {pfx}Frame_{r} (transDig ⟨{cur_state_gi}, by decide⟩) (transDig ⟨{abs_gi}, by decide⟩)
    (transDig ⟨{next_state_gi}, by decide⟩)
    ⟨{abs_gi}, by decide⟩ (by have hst : stageOf {r} = (.{stage}, 0) := rfl; rw [hst, {pfx}Script_{stage}_0]) {pfx}FrameBytes_{r}
    (tr_input_trans ⟨{abs_gi}, by decide⟩) (tr_lookup_trans ⟨{abs_gi}, by decide⟩)
    (by
      intro j; fin_cases j
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨{sq_gis[0]}, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨{sq_gis[1]}, by decide⟩))
    (tr_lookup_trans ⟨{next_state_gi}, by decide⟩)
"""
            )
        elif r == 34:
            next_state_gi = adv_gis[2]
            lines.append(
                f"""private theorem {pfx}Step_34 :
    Sequential.step tr (Run.script {pfx}Recorded) {pfx}Proof {claims_name} ⟨fun _ => 0, 2⟩
      (transDig ⟨{cur_state_gi}, by decide⟩) 34 = some (transDig ⟨{next_state_gi}, by decide⟩) := by
  unfold Sequential.step
  rw [{pfx}FrameBytes_34]
  dsimp only [Option.bind_eq_bind, Option.bind_some]
  have hst : stageOf 34 = (.queries, 0) := rfl
  rw [hst, {pfx}Script_queries_0]
  dsimp only
  have hin : input tr (⟨{abs_gi}, by decide⟩ : Fin 2535) = octets (transDig ⟨{cur_state_gi}, by decide⟩) ++ {pfx}Frame_34 :=
    tr_input_trans ⟨{abs_gi}, by decide⟩
  have hlk : tr.lookup (octets (transDig ⟨{cur_state_gi}, by decide⟩) ++ {pfx}Frame_34) = some (transDig ⟨{abs_gi}, by decide⟩) :=
    tr_lookup_trans ⟨{abs_gi}, by decide⟩
  rw [hin]
  simp only [guard, ↓reduceIte, pure, Option.bind_some, hlk]
  unfold squeezeRow
  rw [ite_eq_left rfl]
  dsimp only
  have hp0 : presentHash tr (transDig ⟨{abs_gi}, by decide⟩) [1] = true := by
    unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨{sq_gis[0]}, by decide⟩)
  have ha0 : advance tr (transDig ⟨{abs_gi}, by decide⟩) [2] = some (transDig ⟨{adv_gis[0]}, by decide⟩) :=
    tr_lookup_trans ⟨{adv_gis[0]}, by decide⟩
  have hp1 : presentHash tr (transDig ⟨{adv_gis[0]}, by decide⟩) [1] = true := by
    unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨{sq_gis[1]}, by decide⟩)
  have ha1 : advance tr (transDig ⟨{adv_gis[0]}, by decide⟩) [2] = some (transDig ⟨{adv_gis[1]}, by decide⟩) :=
    tr_lookup_trans ⟨{adv_gis[1]}, by decide⟩
  have hp2 : presentHash tr (transDig ⟨{adv_gis[1]}, by decide⟩) [1] = true := by
    unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨{sq_gis[2]}, by decide⟩)
  have ha2 : advance tr (transDig ⟨{adv_gis[1]}, by decide⟩) [2] = some (transDig ⟨{adv_gis[2]}, by decide⟩) :=
    tr_lookup_trans ⟨{adv_gis[2]}, by decide⟩
  simp only [scanBlocks, hp0, ha0, hp1, ha1, hp2, ha2, guard, ↓reduceIte, pure, Option.bind_eq_bind, Option.bind_some]
"""
            )
        else:
            next_state_gi = adv_gis[0]
            lines.append(
                f"""private theorem {pfx}Step_{r} :
    Sequential.step tr (Run.script {pfx}Recorded) {pfx}Proof {claims_name} ⟨fun _ => 0, 2⟩
      (transDig ⟨{cur_state_gi}, by decide⟩) {r} = some (transDig ⟨{next_state_gi}, by decide⟩) :=
  {pfx}Step_ord {r} {pfx}Frame_{r}
    (transDig ⟨{cur_state_gi}, by decide⟩) (transDig ⟨{abs_gi}, by decide⟩)
    (transDig ⟨{sq_gis[0]}, by decide⟩) (transDig ⟨{next_state_gi}, by decide⟩)
    ⟨{abs_gi}, by decide⟩ (by have hst : stageOf {r} = (.{stage}, {slot}) := rfl; rw [hst, {pfx}Script_{stage}_{slot}])
    {pfx}FrameBytes_{r} (tr_input_trans ⟨{abs_gi}, by decide⟩)
    (tr_lookup_trans ⟨{abs_gi}, by decide⟩)
    (tr_lookup_trans ⟨{sq_gis[0]}, by decide⟩)
    (tr_lookup_trans ⟨{next_state_gi}, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)
"""
            )
        cur_state_gi = next_state_gi

    final_gi = cur_state_gi
    row_list_lit = "[" + ", ".join(str(r) for r in rd.ROW_LIST) + "]"
    lines.append(
        f"""private theorem {pfx}ParseProof_of_steps (x claims pubBytes : Bytes) (r1 init fin : RO.Digest)
    (pos : Fin 2535) (b : Strict.Script 2535) (stops : Stops)
    (hlen : pubBytes.length = 2037) (hfmt : Sequential.format x)
    (hr1 : slice x 16 32 = octets r1)
    (hpos : (b .copy 0).pos = pos)
    (hin : input tr pos = header ++ pubBytes ++ octets r1)
    (hinit : tr.lookup (header ++ pubBytes ++ octets r1) = some init)
    (hfold : Sequential.rows.foldlM (Sequential.step tr b x claims stops) init = some fin) :
    parseProof tr b x claims stops pubBytes = some fin := by
  unfold parseProof
  have hcond : pubBytes.length = 2037 ∧ Sequential.format x := ⟨hlen, hfmt⟩
  simp only [hcond, guard, ↓reduceIte, pure, Option.bind_eq_bind, Option.bind_some,
    hr1, hpos, hin, hinit]
  exact hfold

theorem {pfx}ParseProof :
    parseProof tr (Run.script {pfx}Recorded) {pfx}Proof {claims_name} ⟨fun _ => 0, 2⟩
      (Run.publicBytes {pay_name} {env_name}) = some (transDig ⟨{final_gi}, by decide⟩) := by
  rw [{pub_eq}]
  refine {pfx}ParseProof_of_steps {pfx}Proof {claims_name} {stmt}.data {pfx}Root1
    (transDig ⟨{base}, by decide⟩) (transDig ⟨{final_gi}, by decide⟩)
    ⟨{base}, by decide⟩ (Run.script {pfx}Recorded) ⟨fun _ => 0, 2⟩
    {stmt}.size {pfx}Format {pfx}Root1_slice
    (by rw [{pfx}Script_copy_0]) (tr_input_trans ⟨{base}, by decide⟩)
    (tr_lookup_trans ⟨{base}, by decide⟩) ?_
  have hrows : Sequential.rows = {row_list_lit} := by decide
  rw [hrows]
"""
        + "\n".join(
            f"  refine {pfx}FoldlM_cons _ _ _ _ _ _ {pfx}Step_{r} ?_"
            for r in rd.ROW_LIST
        )
        + f"""
  rfl

#print axioms {pfx}Recorded
#print axioms {pfx}ParseProof
end V2Model.D1Replay
"""
    )
    return "\n".join(lines)


def gen_route_all_module(t: dict, w: dict) -> str:
    """Emit `RouteAll.lean`: `route` for all 380 transcript queries and `probe` for all 206 squeezes."""
    all_q: list[tuple[str, int, dict]] = [("t", 0, q) for q in t["trans_qs"]] + [("w", 190, q) for q in w["trans_qs"]]
    dig_to_gi: dict[bytes, int] = {q["digest"]: gi for gi, (_, _, q) in enumerate(all_q)}

    # For each squeeze query, compute (pos_gi, stage, k_val, j_val, r_row, scan_blk)
    squeeze_info: dict[int, tuple[int, str, int, int, int, int]] = {}
    for pfx, base, d in [("t", 0, t), ("w", 190, w)]:
        for r in rd.ROW_LIST:
            sq_gis = [base + x for x in d["row_squeeze_idx"][r]]
            if r <= 3:
                pos_gi = base + 0
                squeeze_info[sq_gis[0]] = (pos_gi, "copy", r, 0, r, 0)
            elif r == 4:
                pos_gi = base + d["row_abs_idx"][4]
                squeeze_info[sq_gis[0]] = (pos_gi, "theta", 0, 0, r, 0)
            elif 5 <= r <= 14:
                pos_gi = base + d["row_abs_idx"][5]
                squeeze_info[sq_gis[0]] = (pos_gi, "equality", r - 5, 0, r, 0)
            elif r == 15:
                pos_gi = base + d["row_abs_idx"][15]
                squeeze_info[sq_gis[0]] = (pos_gi, "mu", 0, 0, r, 0)
            elif r == 16:
                pos_gi = base + d["row_abs_idx"][16]
                squeeze_info[sq_gis[0]] = (pos_gi, "eta", 0, 0, r, 0)
            elif 17 <= r <= 26:
                pos_gi = base + d["row_abs_idx"][r]
                squeeze_info[sq_gis[0]] = (pos_gi, "masked", r - 17, 0, r, 0)
            elif r == 27:
                pos_gi = base + d["row_abs_idx"][27]
                for ii in range(3):
                    squeeze_info[sq_gis[ii]] = (pos_gi, "ood", ii, 0, r, 0)
            elif r == 30:
                pos_gi = base + d["row_abs_idx"][30]
                for ii in range(29):
                    for jj in range(2):
                        squeeze_info[sq_gis[2 * ii + jj]] = (pos_gi, "affineBatch", 2 * ii + jj, 0, r, 0)
            elif r == 31:
                pos_gi = base + d["row_abs_idx"][31]
                squeeze_info[sq_gis[0]] = (pos_gi, "kappa", 0, 0, r, 0)
            elif r == 32:
                pos_gi = base + d["row_abs_idx"][32]
                for jj in range(2):
                    squeeze_info[sq_gis[jj]] = (pos_gi, "fold₀", jj, 0, r, 0)
            elif r == 33:
                pos_gi = base + d["row_abs_idx"][33]
                for jj in range(2):
                    squeeze_info[sq_gis[jj]] = (pos_gi, "fold₁", jj, 0, r, 0)
            elif r == 34:
                pos_gi = base + d["row_abs_idx"][34]
                for blk in range(3):
                    squeeze_info[sq_gis[blk]] = (pos_gi, "queries", 0, blk, r, blk)
            elif r == 35:
                pos_gi = base + d["row_abs_idx"][35]
                squeeze_info[sq_gis[0]] = (pos_gi, "residual", 0, 0, r, 0)
            elif r == 49:
                pos_gi = base + d["row_abs_idx"][49]
                squeeze_info[sq_gis[0]] = (pos_gi, "finalBatch", 0, 0, r, 0)
            else:
                pos_gi = base + d["row_abs_idx"][r]
                squeeze_info[sq_gis[0]] = (pos_gi, "finalRounds", r - 50, 0, r, 0)
    assert len(squeeze_info) == 208

    # Unique tag per Fin 380 for fast O(N) injectivity check
    tags = []
    for gi in range(380):
        if gi in squeeze_info:
            pos_gi, st, kv, jv, _, _ = squeeze_info[gi]
            tags.append(pos_gi * 100000 + TEST_CTOR_IDX[st] * 1000 + kv * 10 + jv + 1)
        else:
            tags.append(0)
    nonzero = [x for x in tags if x != 0]
    assert len(nonzero) == 208 and len(set(nonzero)) == 208
    # Lift 0 -> gi, nonzero -> 1000 + tag so all 380 are strictly distinct
    lifted_tags = [gi if tags[gi] == 0 else 1000 + tags[gi] for gi in range(380)]
    tag_order = sorted(range(380), key=lambda i: lifted_tags[i])
    tag_rank = [0] * 380
    for pos, idx in enumerate(tag_order):
        tag_rank[idx] = pos

    lines: list[str] = [
        """import d1replay.RecordCore
import d1replay.Trace

/-!
# Exact `route`, `assignment`, and `probe` values for all 206 squeezes across both replays
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Concrete V2.Cost V2.Cost2
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

private def resTag (r : Option (Reservoir v2EquivF_comp 2535)) : ℕ :=
  match r with
  | none => 0
  | some (p, ⟨t, k, j⟩) => p.val * 100000 + t.ctorIdx * 1000 + k.val * 10 + j.val + 1

private theorem tr_prod_before (k m : Fin 380) (hmk : m.val < k.val)
    (hns : ¬ (33 ≤ (transFn m).1.length ∧ (transFn m).1.length ≤ 35 ∧ (transFn m).1[32]? = some 1)) :
    producer (beforeRead tr (⟨k.val, by omega⟩ : Fin 2535)) (transDig m) = some (m.val, (transFn m).1) := by
  rw [tr_beforeRead_trans k]
  exact producer_ofFn transFn (le_of_lt k.isLt) m hmk
    (fun j _ hne heq => hne (transDigInj heq)) hns

private theorem slot_of_pos (r : ℕ) (suf : Bytes) (blk : ℕ)
    (st : Test) (k : Fin (RO.v2 v2EquivF_comp st).count) (j : Fin (width st))
    (hst : (stageOf r).1 = st)
    (hpos : Exchange.position r suf blk = some (k.val, j.val)) :
    Exchange.slot v2EquivF_comp r suf blk = some ⟨st, k, j⟩ := by
  unfold Exchange.slot
  rw [hpos]; dsimp only [bind, Option.bind]
  subst hst
  rw [dite_eq_left ⟨k.isLt, j.isLt⟩]

private theorem tr_route_of_loc (i : Fin 380) (x : Bytes) (y : RO.Digest)
    (he : entry tr (⟨i.val, by omega⟩ : Fin 2535) = some (x, y))
    (j r n : ℕ) (hj : j < i.val) (k : Exchange.Slot v2EquivF_comp)
    (hloc : Exchange.locate (beforeRead tr (⟨i.val, by omega⟩ : Fin 2535)) (digest x 0) 0 8 = some (j, r, n))
    (hslot : Exchange.slot v2EquivF_comp r (x.drop 32) n = some k) :
    route v2EquivF_comp tr (⟨i.val, by omega⟩ : Fin 2535) = some (⟨j, by omega⟩, k) := by
  unfold route
  rw [he]
  dsimp only [bind, Option.bind]
  rw [hloc]
  dsimp only [Option.bind]
  rw [hslot]
  dsimp only [Option.bind]
  rw [dite_eq_left hj]

private theorem tr_notSq_len (i : Fin 380) (h : 35 < (transFn i).1.length) :
    ¬ (33 ≤ (transFn i).1.length ∧ (transFn i).1.length ≤ 35 ∧ (transFn i).1[32]? = some 1) := by
  omega

private theorem tr_notSq_b32 (i : Fin 380) (h : (transFn i).1[32]? ≠ some 1) :
    ¬ (33 ≤ (transFn i).1.length ∧ (transFn i).1.length ≤ 35 ∧ (transFn i).1[32]? = some 1) :=
  fun hc => h hc.2.2

private def tagFn (i : Fin 380) : ℕ :=
"""
        + la.emit_2level_match("i.val", [str(x) for x in tags], 32)
        + "\n"
    ]

    # Helper: emit `framed` + `notSq` facts for each producer used by `locate`/`back`
    # Actually we can emit a tiny helper proof for `resTag (route ... i) = tagArr[i]` for all 380 `i`!
    # Wait: even cleaner — prove `route_trans_{gi}` for every squeeze `gi`, AND `route_none_c0..3` for non-squeezes!
    # Let's emit per-producer `notSq` and `framed` lemmas for the 120 or so producers referenced by squeezes.
    def notsq_term(gi: int) -> str:
        pfx, base, q = all_q[gi]
        kind = q["kind"]
        if kind == "init":
            stmt = "V2Model.D1Route.Linked.transferStatement" if pfx == "t" else "V2Model.D1Route.Linked.withdrawalStatement"
            return (
                f"(tr_notSq_len ⟨{gi}, by decide⟩ (by change (header ++ {stmt}.data ++ octets {pfx}Root1).length > 35; "
                f"rw [List.length_append, List.length_append, {stmt}.size, octets_len]; decide))"
            )
        elif kind == "advance":
            prev_gi = dig_to_gi[q["key"][:32]]
            suf = list(q["key"][32:])
            suf_lean = "[" + ", ".join(str(b) for b in suf) + "]"
            return (
                f"(tr_notSq_b32 ⟨{gi}, by decide⟩ (by change (octets (transDig ⟨{prev_gi}, by decide⟩) ++ {suf_lean})[32]? ≠ some 1; "
                f"rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))"
            )
        else:
            assert kind == "absorb"
            r = q["meta"]["row"]
            prev_gi = dig_to_gi[q["key"][:32]]
            return (
                f"(tr_notSq_len ⟨{gi}, by decide⟩ (by change (octets (transDig ⟨{prev_gi}, by decide⟩) ++ {pfx}Frame_{r}).length > 35; "
                f"rw [List.length_append, octets_len, {pfx}Frame_len_{r}]; decide))"
            )

    def framed_term(gi: int) -> str:
        pfx, base, q = all_q[gi]
        assert q["kind"] == "absorb"
        r = q["meta"]["row"]
        prev_gi = dig_to_gi[q["key"][:32]]
        tag, n = rd.row_shape(r)
        tag_lean = "[" + ", ".join(str(b) for b in tag) + "]"
        if r == 49:
            blen = "(D1Inst.T.packed 80 _).size"
        elif n == 0:
            blen = "rfl"
        else:
            blen = f"(by unfold {pfx}Body_{r}; simp [D1Inst.T.Sized.size])"
        return f"(framed_of_frame (transDig ⟨{prev_gi}, by decide⟩) {r} {tag_lean} {pfx}Body_{r} {n} (by decide) {blen})"

    def row_term(gi: int) -> str:
        pfx, base, q = all_q[gi]
        r = q["meta"]["row"]
        prev_gi = dig_to_gi[q["key"][:32]]
        return (
            f"(by change Exchange.row (octets (transDig ⟨{prev_gi}, by decide⟩) ++ {pfx}Frame_{r}) = {r}; "
            f"unfold {pfx}Frame_{r}; rw [List.append_assoc]; exact row_of_frame _ {r} (by decide) _)"
        )

    def drop32_ne_two_term(gi: int) -> str:
        pfx, base, q = all_q[gi]
        r = q["meta"]["row"]
        prev_gi = dig_to_gi[q["key"][:32]]
        return (
            f"(by change (octets (transDig ⟨{prev_gi}, by decide⟩) ++ {pfx}Frame_{r}).drop 32 ≠ [2]; "
            f"unfold {pfx}Frame_{r}; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ {r} _)"
        )

    # Emit route lemma for every squeeze `gi`
    for gi in sorted(squeeze_info.keys()):
        pfx, base, q = all_q[gi]
        d = t if pfx == "t" else w
        pos_gi, st, kv, jv, r, blk = squeeze_info[gi]
        prev_gi = dig_to_gi[q["key"][:32]]
        suf = list(q["key"][32:])
        suf_lean = "[" + ", ".join(str(b) for b in suf) + "]"

        lines.append(
            f"theorem route_sq_{gi} :\n"
            f"    route v2EquivF_comp tr (⟨{gi}, by decide⟩ : Fin 2535) =\n"
            f"      some ((⟨{pos_gi}, by decide⟩ : Fin 2535), ⟨.{st}, ⟨{kv}, by decide⟩, ⟨{jv}, by decide⟩⟩) := by"
        )
        lines.append(
            f"  refine tr_route_of_loc ⟨{gi}, by decide⟩ _ _ (tr_entry_trans ⟨{gi}, by decide⟩) {pos_gi} {r} {blk} (by decide) _ ?_ ?_"
        )
        # 1) locate proof
        lines.append(
            f"  · change Exchange.locate (beforeRead tr (⟨{gi}, by decide⟩ : Fin 2535)) "
            f"(digest (octets (transDig ⟨{prev_gi}, by decide⟩) ++ {suf_lean}) 0) 0 8 = some ({pos_gi}, {r}, {blk})"
        )
        lines.append("    rw [digest_octets_append]")
        if r == 34:
            # Walk `blk` advance steps backwards to abs_34
            cur_p = prev_gi
            for step_idx in range(blk):
                adv_q = all_q[cur_p][2]
                nxt_p = dig_to_gi[adv_q["key"][:32]]
                lines.append(
                    f"    refine (locate_step_adv _ (transDig ⟨{cur_p}, by decide⟩) (transDig ⟨{nxt_p}, by decide⟩) {cur_p} {step_idx} {7 - step_idx}\n"
                    f"      (tr_prod_before ⟨{gi}, by decide⟩ ⟨{cur_p}, by decide⟩ (by decide) {notsq_term(cur_p)})).trans ?_"
                )
                cur_p = nxt_p
            assert cur_p == pos_gi
            lines.append(
                f"    exact locate_stop_direct _ (transDig ⟨{cur_p}, by decide⟩) {cur_p} 34 {blk} {7 - blk} _\n"
                f"      (tr_prod_before ⟨{gi}, by decide⟩ ⟨{cur_p}, by decide⟩ (by decide) {notsq_term(cur_p)})\n"
                f"      {drop32_ne_two_term(cur_p)} {row_term(cur_p)} {framed_term(cur_p)} (Or.inr rfl) (by decide) (by decide)"
            )
        elif r <= 3:
            # Walk `back` from r down to 0 then init
            lines.append(
                f"    refine locate_stop_copy _ (transDig ⟨{prev_gi}, by decide⟩) {prev_gi} {pos_gi} {r} 7 _\n"
                f"      (tr_prod_before ⟨{gi}, by decide⟩ ⟨{prev_gi}, by decide⟩ (by decide) {notsq_term(prev_gi)})\n"
                f"      {drop32_ne_two_term(prev_gi)} {row_term(prev_gi)} {framed_term(prev_gi)} (by decide) ?_"
            )
            cur_abs = prev_gi
            for step_r in range(r, 0, -1):
                # cur_abs is absorb of row step_r; its prev is adv of row (step_r - 1); adv's prev is abs of row (step_r - 1)
                adv_p = dig_to_gi[all_q[cur_abs][2]["key"][:32]]
                prev_abs = dig_to_gi[all_q[adv_p][2]["key"][:32]]
                lines.append(
                    f"    refine (back_succ _ 0 {step_r - 1} {cur_abs} {adv_p} {prev_abs} "
                    f"(transDig ⟨{adv_p}, by decide⟩) (transDig ⟨{prev_abs}, by decide⟩) _ _\n"
                    f"      {framed_term(cur_abs)} (digest_octets_append _ _)\n"
                    f"      (tr_prod_before ⟨{gi}, by decide⟩ ⟨{adv_p}, by decide⟩ (by decide) {notsq_term(adv_p)})\n"
                    f"      (tr_prod_before ⟨{gi}, by decide⟩ ⟨{prev_abs}, by decide⟩ (by decide) {notsq_term(prev_abs)})).trans ?_"
                )
                cur_abs = prev_abs
            # Now cur_abs is row 0; its prev is init (`pos_gi`)
            stmt = "V2Model.D1Route.Linked.transferStatement" if pfx == "t" else "V2Model.D1Route.Linked.withdrawalStatement"
            lines.append(
                f"    exact back_zero_copy _ {cur_abs} {pos_gi} (transDig ⟨{pos_gi}, by decide⟩) _ _ {pfx}Root1\n"
                f"      {framed_term(cur_abs)} (digest_octets_append _ _)\n"
                f"      (tr_prod_before ⟨{gi}, by decide⟩ ⟨{pos_gi}, by decide⟩ (by decide) {notsq_term(pos_gi)})\n"
                f"      (parse_init {stmt}.data {pfx}Root1 {stmt}.size)"
            )
        elif 6 <= r <= 14:
            lines.append(
                f"    refine locate_stop_eq _ (transDig ⟨{prev_gi}, by decide⟩) {prev_gi} {pos_gi} {r} 7 _\n"
                f"      (tr_prod_before ⟨{gi}, by decide⟩ ⟨{prev_gi}, by decide⟩ (by decide) {notsq_term(prev_gi)})\n"
                f"      {drop32_ne_two_term(prev_gi)} {row_term(prev_gi)} {framed_term(prev_gi)} (by decide) (by decide) ?_"
            )
            cur_abs = prev_gi
            for step_r in range(r, 5, -1):
                adv_p = dig_to_gi[all_q[cur_abs][2]["key"][:32]]
                prev_abs = dig_to_gi[all_q[adv_p][2]["key"][:32]]
                lines.append(
                    f"    refine (back_succ _ 5 {step_r - 6} {cur_abs} {adv_p} {prev_abs} "
                    f"(transDig ⟨{adv_p}, by decide⟩) (transDig ⟨{prev_abs}, by decide⟩) _ _\n"
                    f"      {framed_term(cur_abs)} (digest_octets_append _ _)\n"
                    f"      (tr_prod_before ⟨{gi}, by decide⟩ ⟨{adv_p}, by decide⟩ (by decide) {notsq_term(adv_p)})\n"
                    f"      (tr_prod_before ⟨{gi}, by decide⟩ ⟨{prev_abs}, by decide⟩ (by decide) {notsq_term(prev_abs)})).trans ?_"
                )
                cur_abs = prev_abs
            assert cur_abs == pos_gi
            lines.append(f"    exact back_zero_eq _ {cur_abs} _ {framed_term(cur_abs)}")
        else:
            assert prev_gi == pos_gi
            lines.append(
                f"    exact locate_stop_direct _ (transDig ⟨{prev_gi}, by decide⟩) {prev_gi} {r} 0 7 _\n"
                f"      (tr_prod_before ⟨{gi}, by decide⟩ ⟨{prev_gi}, by decide⟩ (by decide) {notsq_term(prev_gi)})\n"
                f"      {drop32_ne_two_term(prev_gi)} {row_term(prev_gi)} {framed_term(prev_gi)} (Or.inl rfl) (by decide) (by decide)"
            )
        # 2) slot proof
        lines.append(
            f"  · change Exchange.slot v2EquivF_comp {r} ((octets (transDig ⟨{prev_gi}, by decide⟩) ++ {suf_lean}).drop 32) {blk} = _\n"
            f"    rw [drop32_octets_append]\n"
            f"    exact slot_of_pos {r} {suf_lean} {blk} .{st} ⟨{kv}, by decide⟩ ⟨{jv}, by decide⟩ (by decide) (by decide)"
        )

    # Prove `resTag (route v2EquivF_comp tr ⟨i.val, _⟩) = tagFn i` in 12 buckets of 32
    for c in range(12):
        lo, hi = c * 32, min(380, (c + 1) * 32)
        lines.append(
            f"private theorem route_tag_c{c} (i : Fin 380) (hlo : {lo} ≤ i.val) (hhi : i.val < {hi}) :\n"
            f"    resTag (route v2EquivF_comp tr (⟨i.val, by omega⟩ : Fin 2535)) = tagFn i := by\n"
            f"  rcases i with ⟨v, hv⟩; dsimp only at hlo hhi ⊢; interval_cases v"
        )
        for gi in range(lo, hi):
            if gi in squeeze_info:
                lines.append(f"  · rw [route_sq_{gi}]; rfl")
            else:
                pfx, base, q = all_q[gi]
                kind = q["kind"]
                if kind == "init":
                    stmt = "V2Model.D1Route.Linked.transferStatement" if pfx == "t" else "V2Model.D1Route.Linked.withdrawalStatement"
                    hp = (
                        f"Or.inr (by change (header ++ {stmt}.data ++ octets {pfx}Root1).length > 35; "
                        f"rw [List.length_append, List.length_append, {stmt}.size, octets_len]; decide)"
                    )
                elif kind == "reseed":
                    adv_gi = dig_to_gi[q["key"][34:]]
                    hp = (
                        f"Or.inr (by change (reseed ++ octets (transDig ⟨{adv_gi}, by decide⟩)).length > 35; "
                        f"rw [List.length_append, octets_len]; decide)"
                    )
                elif kind == "advance":
                    prev_gi = dig_to_gi[q["key"][:32]]
                    suf = list(q["key"][32:])
                    suf_lean = "[" + ", ".join(str(b) for b in suf) + "]"
                    hp = (
                        f"Or.inl (by change (octets (transDig ⟨{prev_gi}, by decide⟩) ++ {suf_lean})[32]? ≠ some 1; "
                        f"rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)"
                    )
                else:
                    r = q["meta"]["row"]
                    prev_gi = dig_to_gi[q["key"][:32]]
                    hp = (
                        f"Or.inr (by change (octets (transDig ⟨{prev_gi}, by decide⟩) ++ {pfx}Frame_{r}).length > 35; "
                        f"rw [List.length_append, octets_len, {pfx}Frame_len_{r}]; decide)"
                    )
                lines.append(
                    f"  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨{gi}, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨{gi}, by decide⟩) ({hp})]; rfl"
                )
        lines.append("")

    lines.append(
        """private theorem route_tag_eq (i : Fin 380) :
    resTag (route v2EquivF_comp tr (⟨i.val, by omega⟩ : Fin 2535)) = tagFn i := by
  have hb : i.val / 32 < 12 := by have := i.isLt; omega
  generalize hq : i.val / 32 = q at hb
  interval_cases q"""
        + "\n"
        + "\n".join(
            f"  · exact route_tag_c{b} i (by omega) (by have := i.isLt; omega)"
            for b in range(12)
        )
        + "\nprivate def tagOrdFn (i : Fin 380) : Fin 380 :=\n"
        + la.emit_2level_match("i.val", [f"⟨{x}, by decide⟩" for x in tag_order], 32)
        + "\nprivate def tagRankFn (i : Fin 380) : Fin 380 :=\n"
        + la.emit_2level_match("i.val", [f"⟨{x}, by decide⟩" for x in tag_rank], 32)
        + """

private theorem tagFn_unique :
    ∀ i : Fin 380, ∀ j : Fin 380, j.val < i.val →
      tagFn i ≠ 0 → tagFn j ≠ tagFn i := by
  have hinj : Function.Injective (fun k : Fin 380 => if tagFn k = 0 then k.val else 1000 + tagFn k) :=
    injective_of_sorted_nat _ tagOrdFn tagRankFn (by decide) (by decide)
  intro i j hlt hnz heq
  have hnz_j : tagFn j ≠ 0 := by rw [heq]; exact hnz
  have h1 : (if tagFn j = 0 then j.val else 1000 + tagFn j) =
      (if tagFn i = 0 then i.val else 1000 + tagFn i) := by
    rw [if_neg hnz_j, if_neg hnz, heq]
  have := congrArg Fin.val (hinj h1)
  omega

private theorem probe_of_sq (i : Fin 380) (pos : Fin 2535) (st : Test)
    (k : Fin (RO.v2 v2EquivF_comp st).count) (j : Fin (width st))
    (hr : route v2EquivF_comp tr (⟨i.val, by omega⟩ : Fin 2535) = some (pos, ⟨st, k, j⟩)) :
    probe v2EquivF_comp tr pos st k j = some (transDig i) := by
  refine probe_of_issue_unique v2EquivF_comp tr pos st k j (transFn i).1 ⟨i.val, by omega⟩ (transDig i) ?_
  refine ⟨tr_entry_trans i, ?_, ?_⟩
  · rw [tr_beforeRead_trans i]
    refine lookup_eq_none_of_forall_ne _ _ ?_
    intro p hp
    rw [mkRevTrace, List.mem_ofFn] at hp
    obtain ⟨m, rfl⟩ := hp
    intro heq
    have := congrArg Fin.val (transKeyInj heq)
    dsimp at this; omega
  · refine assignment_of_route v2EquivF_comp tr (⟨i.val, by omega⟩ : Fin 2535) (pos, ⟨st, k, j⟩) hr ?_
    intro m hmi heq
    have hmv : m.val < i.val := hmi
    have hmlt : m.val < 380 := by have := i.isLt; omega
    have htag_i : tagFn i = resTag (some (pos, ⟨st, k, j⟩)) := by
      rw [← route_tag_eq i, hr]
    have htag_m : tagFn ⟨m.val, hmlt⟩ = resTag (some (pos, ⟨st, k, j⟩)) := by
      have hm := route_tag_eq ⟨m.val, hmlt⟩
      dsimp only at hm
      rw [← hm, heq]
    have hnz : tagFn i ≠ 0 := by
      rw [htag_i]; dsimp only [resTag]; omega
    exact tagFn_unique i ⟨m.val, hmlt⟩ hmv hnz (htag_m.trans htag_i.symm)
"""
    )

    for gi in sorted(squeeze_info.keys()):
        pos_gi, st, kv, jv, _, _ = squeeze_info[gi]
        lines.append(
            f"theorem tr_probe_{gi} :\n"
            f"    probe v2EquivF_comp tr (⟨{pos_gi}, by decide⟩ : Fin 2535) .{st} ⟨{kv}, by decide⟩ ⟨{jv}, by decide⟩ =\n"
            f"      some (transDig ⟨{gi}, by decide⟩) :=\n"
            f"  probe_of_sq ⟨{gi}, by decide⟩ ⟨{pos_gi}, by decide⟩ .{st} ⟨{kv}, by decide⟩ ⟨{jv}, by decide⟩ route_sq_{gi}"
        )

    lines.append("\n#print axioms tr_probe_2")
    lines.append("#print axioms tr_probe_378")
    lines.append("end V2Model.D1Replay\n")
    return "\n".join(lines)


def gen_coins_module(pfx: str, base: int, ord_name: str, rec_mod: str, d: dict) -> str:
    """Emit `TCoins.lean` or `WCoins.lean`: `readCoins`, `Attempt`, `traceScanTuple`, `distinct`."""
    c = d["coins"]
    lines: list[str] = [
        f"""import d1replay.{rec_mod}
import d1replay.RouteAll

/-!
# {pfx.upper()} coin extraction (`readCoins`, `Attempt`, `traceScanTuple`, and `OrderedAccept.distinct`)
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.RO.Exchange.Strict.Run.Online
open V2.Sound.Concrete V2.Sound.Geom V2.Sound.GeomDec V2.Cost V2.Cost2 V2.Refine.Fwd8
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
"""
    ]

    # Concrete coin definitions
    for i in range(4):
        lines.append(f"def {pfx}Copy_{i} : F5 := {f5_lit(c['copy'][i])}")
    lines.append(f"def {pfx}Theta : F5 := {f5_lit(c['theta'])}")
    lines.append(
        f"def {pfx}Eq (i : Fin 10) : F5 := match i.val with\n"
        + "\n".join(f"  | {i} => {f5_lit(c['equality'][i])}" for i in range(9))
        + f"\n  | _ => {f5_lit(c['equality'][9])}"
    )
    lines.append(f"def {pfx}Mu : F5 := {f5_lit(c['mu'])}")
    lines.append(f"def {pfx}Eta : F5 := {f5_lit(c['eta'])}")
    lines.append(
        f"def {pfx}Masked (i : Fin 10) : F5 := match i.val with\n"
        + "\n".join(f"  | {i} => {f5_lit(c['masked'][i])}" for i in range(9))
        + f"\n  | _ => {f5_lit(c['masked'][9])}"
    )
    for i in range(3):
        lines.append(f"def {pfx}Ood_{i} : F5 := {f5_lit(c['ood'][i])}")
    lines.append(
        f"def {pfx}Affine (i : Fin 29) : G10 := match i.val with\n"
        + "\n".join(f"  | {i} => {g10_lit(c['affineBatch'][i])}" for i in range(28))
        + f"\n  | _ => {g10_lit(c['affineBatch'][28])}"
    )
    lines.append(f"def {pfx}Kappa : F5 := {f5_lit(c['kappa'])}")
    lines.append(f"def {pfx}Fold0 : G10 := {g10_lit(c['fold0'])}")
    lines.append(f"def {pfx}Fold1 : G10 := {g10_lit(c['fold1'])}")
    lines.append(f"def {pfx}Residual : F5 := {f5_lit(c['residual'])}")
    lines.append(f"def {pfx}FinalBatch : F5 := {f5_lit(c['finalBatch'])}")
    lines.append(
        f"def {pfx}FinalR (i : Fin 6) : F5 := match i.val with\n"
        + "\n".join(f"  | {i} => {f5_lit(c['finalRounds'][i])}" for i in range(5))
        + f"\n  | _ => {f5_lit(c['finalRounds'][5])}"
    )

    lines.append(
        f"""
private theorem {pfx}Red (i : Fin 380) (a : F5)
    (h : f5OfBaseP ((transDig i).val % p ^ 5) = a) :
    RO.reduce v2EquivF_comp (transDig i) = a.toF := by
  rw [reduce_v2EquivF_comp, h]

private theorem {pfx}Option_get_eq {{α : Type}} {{o : Option α}} {{h : o.isSome}} {{a : α}}
    (heq : o = some a) : o.get h = a := by
  subst heq; rfl
"""
    )

    def sq_gi(r: int, k: int = 0) -> int:
        return base + d["row_squeeze_idx"][r][k]

    # 1. copy
    lines.append(
        f"""private theorem {pfx}Read_copy :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr {pfx}Recorded .copy =
      some ((({pfx}Copy_0.toF, {pfx}Copy_1.toF), ({pfx}Copy_2.toF, {pfx}Copy_3.toF))) := by
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr {pfx}Recorded .copy
    (by decide) (by decide)
    (fun k : Fin 4 => match k.val with | 0 => {pfx}Copy_0.toF | 1 => {pfx}Copy_1.toF | 2 => {pfx}Copy_2.toF | _ => {pfx}Copy_3.toF) ?_
  intro k; rw [{pfx}Script_copy_0]; dsimp only
  fin_cases k
  · exact ⟨transDig ⟨{sq_gi(0)}, by decide⟩, tr_probe_{sq_gi(0)}, {pfx}Red _ _ (by decide)⟩
  · exact ⟨transDig ⟨{sq_gi(1)}, by decide⟩, tr_probe_{sq_gi(1)}, {pfx}Red _ _ (by decide)⟩
  · exact ⟨transDig ⟨{sq_gi(2)}, by decide⟩, tr_probe_{sq_gi(2)}, {pfx}Red _ _ (by decide)⟩
  · exact ⟨transDig ⟨{sq_gi(3)}, by decide⟩, tr_probe_{sq_gi(3)}, {pfx}Red _ _ (by decide)⟩
"""
    )

    # Single-F5 stages: theta (4), mu (15), eta (16), kappa (31), residual (35), finalBatch (49)
    for st, r, cname in [
        ("theta", 4, f"{pfx}Theta"),
        ("mu", 15, f"{pfx}Mu"),
        ("eta", 16, f"{pfx}Eta"),
        ("kappa", 31, f"{pfx}Kappa"),
        ("residual", 35, f"{pfx}Residual"),
        ("finalBatch", 49, f"{pfx}FinalBatch"),
    ]:
        gi = sq_gi(r)
        lines.append(
            f"""private theorem {pfx}Read_{st} :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr {pfx}Recorded .{st} = some {cname}.toF := by
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr {pfx}Recorded .{st}
    (by decide) (by decide) (fun _ : Fin 1 => {cname}.toF) ?_
  intro k; fin_cases k; rw [{pfx}Script_{st}_0]; dsimp only
  exact ⟨transDig ⟨{gi}, by decide⟩, tr_probe_{gi}, {pfx}Red _ _ (by decide)⟩
"""
        )

    # equality (rows 5..14)
    lines.append(
        f"""private theorem {pfx}Read_equality :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr {pfx}Recorded .equality =
      some (fun i : Fin 10 => ({pfx}Eq i).toF) := by
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr {pfx}Recorded .equality
    (by decide) (by decide) (fun i : Fin 10 => ({pfx}Eq i).toF) ?_
  intro ⟨kv, hkv⟩; have hkv' : kv < 10 := hkv; rw [{pfx}Script_equality_0]; dsimp only; interval_cases kv"""
    )
    for k in range(10):
        gi = sq_gi(5 + k)
        lines.append(
            f"  · exact ⟨transDig ⟨{gi}, by decide⟩, tr_probe_{gi}, {pfx}Red ⟨{gi}, by decide⟩ ({pfx}Eq ⟨{k}, by decide⟩) (by decide)⟩"
        )

    # masked (rows 17..26) via collect_eq_some
    lines.append(
        f"""
private theorem {pfx}Read_masked :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr {pfx}Recorded .masked =
      some (fun i : Fin 10 => ({pfx}Masked i).toF) := by
  unfold Online.readCoins; dsimp only
  let ds : Fin 10 → RO.Digest := fun i => match i.val with
"""
        + "\n".join(f"    | {k} => transDig ⟨{sq_gi(17 + k)}, by decide⟩" for k in range(9))
        + f"\n    | _ => transDig ⟨{sq_gi(26)}, by decide⟩"
        + f"""
  have hcol := collect_eq_some v2EquivF_comp
    (fun j : Fin 10 => probe v2EquivF_comp tr (Run.script {pfx}Recorded .masked j.val).pos .masked j (0 : Fin 1)) ds ?_
  · rw [hcol]; congr 1; funext ⟨iv, hiv⟩; dsimp only [ds]; interval_cases iv"""
    )
    for k in range(10):
        gi = sq_gi(17 + k)
        lines.append(f"    · exact {pfx}Red ⟨{gi}, by decide⟩ ({pfx}Masked ⟨{k}, by decide⟩) (by decide)")
    lines.append("  · intro ⟨iv, hiv⟩; dsimp only [ds]; interval_cases iv")
    for k in range(10):
        gi = sq_gi(17 + k)
        lines.append(f"    · rw [{pfx}Script_masked_{k}]; exact tr_probe_{gi}")

    # finalRounds (rows 50..55) via collect_eq_some
    lines.append(
        f"""
private theorem {pfx}Read_finalRounds :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr {pfx}Recorded .finalRounds =
      some (fun i : Fin 6 => ({pfx}FinalR i).toF) := by
  unfold Online.readCoins; dsimp only
  let ds : Fin 6 → RO.Digest := fun i => match i.val with
"""
        + "\n".join(f"    | {k} => transDig ⟨{sq_gi(50 + k)}, by decide⟩" for k in range(5))
        + f"\n    | _ => transDig ⟨{sq_gi(55)}, by decide⟩"
        + f"""
  have hcol := collect_eq_some v2EquivF_comp
    (fun j : Fin 6 => probe v2EquivF_comp tr (Run.script {pfx}Recorded .finalRounds j.val).pos .finalRounds j (0 : Fin 1)) ds ?_
  · rw [hcol]; congr 1; funext ⟨iv, hiv⟩; dsimp only [ds]; interval_cases iv"""
    )
    for k in range(6):
        gi = sq_gi(50 + k)
        lines.append(f"    · exact {pfx}Red ⟨{gi}, by decide⟩ ({pfx}FinalR ⟨{k}, by decide⟩) (by decide)")
    lines.append("  · intro ⟨iv, hiv⟩; dsimp only [ds]; interval_cases iv")
    for k in range(6):
        gi = sq_gi(50 + k)
        lines.append(f"    · rw [{pfx}Script_finalRounds_{k}]; exact tr_probe_{gi}")

    # ood (row 27) via outside_zero_eq
    lines.append(
        f"""
private noncomputable def {pfx}OodOut (i : Fin 3) : Outside Record.excluded :=
  match i.val with
  | 0 => ⟨{pfx}Ood_0.toF, not_mem_excluded_of_c1_ne_zero {pfx}Ood_0 (by decide)⟩
  | 1 => ⟨{pfx}Ood_1.toF, not_mem_excluded_of_c1_ne_zero {pfx}Ood_1 (by decide)⟩
  | _ => ⟨{pfx}Ood_2.toF, not_mem_excluded_of_c1_ne_zero {pfx}Ood_2 (by decide)⟩

private theorem {pfx}Read_ood :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr {pfx}Recorded .ood =
      some ({pfx}OodOut 0, {pfx}OodOut 1, {pfx}OodOut 2) := by
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr {pfx}Recorded .ood
    (by decide) (by decide) {pfx}OodOut ?_
  intro k; rw [{pfx}Script_ood_0]; dsimp only
  fin_cases k
  · exact outside_zero_eq tr_probe_{sq_gi(27, 0)} ({pfx}Red _ _ (by decide)) (by decide)
  · exact outside_zero_eq tr_probe_{sq_gi(27, 1)} ({pfx}Red _ _ (by decide)) (by decide)
  · exact outside_zero_eq tr_probe_{sq_gi(27, 2)} ({pfx}Red _ _ (by decide)) (by decide)
"""
    )

    # affineBatch (row 30)
    lines.append(
        f"""private theorem {pfx}Read_affineBatch :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr {pfx}Recorded .affineBatch =
      some (fun j : Fin 29 => ({pfx}Affine j).toG) := by
  let v : Fin 58 → F := fun k =>
    let g := {pfx}Affine ⟨k.val / 2, by have := k.isLt; omega⟩
    if k.val % 2 = 0 then g.lo.toF else g.hi.toF
  have hpack : v2Packing_comp .affineBatch v = fun j : Fin 29 => ({pfx}Affine j).toG := by
    funext j
    change g10EquivPair (fun b : Fin 2 => v ⟨2 * j.val + b.val, by omega⟩) = ({pfx}Affine j).toG
    have hfun : (fun b : Fin 2 => v ⟨2 * j.val + b.val, by omega⟩) =
        fun b : Fin 2 => if b.val = 0 then ({pfx}Affine j).lo.toF else ({pfx}Affine j).hi.toF := by
      funext b; fin_cases b
      · simp [v]
      · simp [v, show (2 * j.val + 1) / 2 = j.val by omega, show (2 * j.val + 1) % 2 = 1 by omega]
    rw [hfun, g10EquivPair_apply]
  have hv_lo (k : ℕ) (hk : k < 58) (j : Fin 29) (heq : k = 2 * j.val) :
      v ⟨k, hk⟩ = ({pfx}Affine j).lo.toF := by
    subst heq; simp [v]
  have hv_hi (k : ℕ) (hk : k < 58) (j : Fin 29) (heq : k = 2 * j.val + 1) :
      v ⟨k, hk⟩ = ({pfx}Affine j).hi.toF := by
    subst heq; simp [v, show (2 * j.val + 1) / 2 = j.val by omega, show (2 * j.val + 1) % 2 = 1 by omega]
  rw [← hpack]
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr {pfx}Recorded .affineBatch
    (by decide) (by decide) v ?_
  intro ⟨kv, hkv⟩; have hkv' : kv < 58 := hkv; rw [{pfx}Script_affineBatch_0]; interval_cases kv"""
    )
    for k in range(58):
        gi = sq_gi(30, k)
        half = "lo" if k % 2 == 0 else "hi"
        hlem = "hv_lo" if k % 2 == 0 else "hv_hi"
        lines.append(
            f"  · rw [{hlem} {k} hkv' ⟨{k // 2}, by decide⟩ rfl]; exact ⟨transDig ⟨{gi}, by decide⟩, tr_probe_{gi}, {pfx}Red ⟨{gi}, by decide⟩ ({pfx}Affine ⟨{k // 2}, by decide⟩).{half} (by decide)⟩"
        )

    # fold0 (row 32) & fold1 (row 33)
    for st, r, cname in [("fold₀", 32, f"{pfx}Fold0"), ("fold₁", 33, f"{pfx}Fold1")]:
        lines.append(
            f"""
private theorem {pfx}Read_{st} :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr {pfx}Recorded .{st} =
      some {cname}.toG := by
  let v : Fin 2 → F := fun b => if b.val = 0 then {cname}.lo.toF else {cname}.hi.toF
  have hpack : v2Packing_comp .{st} v = {cname}.toG := g10EquivPair_apply {cname}.lo {cname}.hi
  rw [← hpack]
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr {pfx}Recorded .{st}
    (by decide) (by decide) v ?_
  intro b; rw [{pfx}Script_{st}_0]; dsimp only [v]
  fin_cases b
  · exact ⟨transDig ⟨{sq_gi(r, 0)}, by decide⟩, tr_probe_{sq_gi(r, 0)}, {pfx}Red _ _ (by decide)⟩
  · exact ⟨transDig ⟨{sq_gi(r, 1)}, by decide⟩, tr_probe_{sq_gi(r, 1)}, {pfx}Red _ _ (by decide)⟩
"""
        )

    # queries (row 34) via scan_3blocks
    q0, q1, q2 = sq_gi(34, 0), sq_gi(34, 1), sq_gi(34, 2)
    lines.append(
        f"""
private def {pfx}ScanList : List Line₁ :=
  scanLines3 (transDig ⟨{q0}, by decide⟩) (transDig ⟨{q1}, by decide⟩) (transDig ⟨{q2}, by decide⟩)

private theorem {pfx}ScanList_len : {pfx}ScanList.length = 21 := by decide
private theorem {pfx}ScanList_nodup : {pfx}ScanList.Nodup := by decide
private theorem {pfx}ScanList_ofFn : {pfx}ScanList = List.ofFn {ord_name} := by decide

private theorem {pfx}ScanList_eq_ord (i : Fin 21) :
    {pfx}ScanList[i.val]'(by rw [{pfx}ScanList_len]; exact i.isLt) = {ord_name} i := by
  simp only [{pfx}ScanList_ofFn, List.getElem_ofFn]

private theorem {pfx}ScanCore :
    partialScanOrdered 64 (Partial.unpack (probe v2EquivF_comp tr (Run.script {pfx}Recorded .queries 0).pos .queries (0 : Fin 1))) [] =
      some {pfx}ScanList ∧
    Partial.scan 64 (Partial.unpack (probe v2EquivF_comp tr (Run.script {pfx}Recorded .queries 0).pos .queries (0 : Fin 1))) ∅ =
      some {pfx}ScanList.toFinset ∧
    {pfx}ScanList.toFinset.card = 21 := by
  rw [{pfx}Script_queries_0]; dsimp only
  exact scan_3blocks tr_probe_{q0} tr_probe_{q1} tr_probe_{q2} {pfx}ScanList_len {pfx}ScanList_nodup

private noncomputable def {pfx}Sample : Sample :=
  ⟨_, by rw [Finset.mem_powersetCard_univ]; exact {pfx}ScanCore.2.2⟩

private theorem {pfx}Read_queries :
    Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr {pfx}Recorded .queries =
      some {pfx}Sample := by
  refine readCoins_nonRound_eq v2EquivF_comp v2Geometry v2Packing_comp tr {pfx}Recorded .queries
    (by decide) (by decide) (fun _ : Fin 1 => {pfx}Sample) ?_
  exact {pfx}ScanCore.2.1

theorem {pfx}Success : ∀ i, (Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr {pfx}Recorded i).isSome := by
  intro i; cases i
  case copy => rw [{pfx}Read_copy]; rfl
  case theta => rw [{pfx}Read_theta]; rfl
  case equality => rw [{pfx}Read_equality]; rfl
  case mu => rw [{pfx}Read_mu]; rfl
  case eta => rw [{pfx}Read_eta]; rfl
  case masked => rw [{pfx}Read_masked]; rfl
  case ood => rw [{pfx}Read_ood]; rfl
  case affineBatch => rw [{pfx}Read_affineBatch]; rfl
  case kappa => rw [{pfx}Read_kappa]; rfl
  case fold₀ => rw [{pfx}Read_fold₀]; rfl
  case fold₁ => rw [{pfx}Read_fold₁]; rfl
  case queries => rw [{pfx}Read_queries]; rfl
  case residual => rw [{pfx}Read_residual]; rfl
  case finalBatch => rw [{pfx}Read_finalBatch]; rfl
  case finalRounds => rw [{pfx}Read_finalRounds]; rfl

noncomputable def {pfx}Leaves : Leaves Bytes := leavesOfOrd {pfx}Proof {ord_name}

noncomputable def {pfx}Attempt : Attempt v2Geometry 2535 :=
  Online.attempt v2EquivF_comp v2Geometry v2Packing_comp tr {pfx}Recorded {pfx}Success {pfx}Leaves

private theorem {pfx}Attempt_w_eq (i : Test) (x : (Game v2Geometry Record.excluded i).coins)
    (h : Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp tr {pfx}Recorded i = some x) :
    {pfx}Attempt.w i = x :=
  {pfx}Option_get_eq h

theorem {pfx}W_copy : ({pfx}Attempt.w .copy : (F × F) × (F × F)) =
    (({pfx}Copy_0.toF, {pfx}Copy_1.toF), ({pfx}Copy_2.toF, {pfx}Copy_3.toF)) :=
  {pfx}Attempt_w_eq .copy _ {pfx}Read_copy

theorem {pfx}W_theta : ({pfx}Attempt.w .theta : F) = {pfx}Theta.toF :=
  {pfx}Attempt_w_eq .theta _ {pfx}Read_theta

theorem {pfx}W_equality : ({pfx}Attempt.w .equality : Fin 10 → F) = fun i => ({pfx}Eq i).toF :=
  {pfx}Attempt_w_eq .equality _ {pfx}Read_equality

theorem {pfx}W_mu : ({pfx}Attempt.w .mu : F) = {pfx}Mu.toF :=
  {pfx}Attempt_w_eq .mu _ {pfx}Read_mu

theorem {pfx}W_eta : ({pfx}Attempt.w .eta : F) = {pfx}Eta.toF :=
  {pfx}Attempt_w_eq .eta _ {pfx}Read_eta

theorem {pfx}W_masked : ({pfx}Attempt.w .masked : Fin 10 → F) = fun i => ({pfx}Masked i).toF :=
  {pfx}Attempt_w_eq .masked _ {pfx}Read_masked

theorem {pfx}W_ood : IOP.points v2Geometry Record.excluded {pfx}Attempt.w =
    ({pfx}Ood_0.toF, {pfx}Ood_1.toF, {pfx}Ood_2.toF) := by
  have h : ({pfx}Attempt.w .ood : Triple (Outside Record.excluded)) = ({pfx}OodOut 0, {pfx}OodOut 1, {pfx}OodOut 2) :=
    {pfx}Attempt_w_eq .ood _ {pfx}Read_ood
  unfold IOP.points; rw [h]; rfl

theorem {pfx}W_affineBatch : ({pfx}Attempt.w .affineBatch : Coeff G) = fun j => ({pfx}Affine j).toG :=
  {pfx}Attempt_w_eq .affineBatch _ {pfx}Read_affineBatch

theorem {pfx}W_kappa : ({pfx}Attempt.w .kappa : F) = {pfx}Kappa.toF :=
  {pfx}Attempt_w_eq .kappa _ {pfx}Read_kappa

theorem {pfx}W_fold0 : ({pfx}Attempt.w .fold₀ : G) = {pfx}Fold0.toG :=
  {pfx}Attempt_w_eq .fold₀ _ {pfx}Read_fold₀

theorem {pfx}W_fold1 : ({pfx}Attempt.w .fold₁ : G) = {pfx}Fold1.toG :=
  {pfx}Attempt_w_eq .fold₁ _ {pfx}Read_fold₁

private theorem {pfx}W_queries : {pfx}Attempt.w .queries = {pfx}Sample :=
  {pfx}Attempt_w_eq .queries {pfx}Sample {pfx}Read_queries

theorem {pfx}W_queries_set : ({pfx}Attempt.w .queries : Sample).val = Finset.univ.image {ord_name} := by
  rw [{pfx}W_queries]
  ext u
  dsimp only [{pfx}Sample]
  rw [List.mem_toFinset, {pfx}ScanList_ofFn, List.mem_ofFn]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

theorem {pfx}W_residual : ({pfx}Attempt.w .residual : F) = {pfx}Residual.toF :=
  {pfx}Attempt_w_eq .residual _ {pfx}Read_residual

theorem {pfx}W_finalBatch : ({pfx}Attempt.w .finalBatch : F) = {pfx}FinalBatch.toF :=
  {pfx}Attempt_w_eq .finalBatch _ {pfx}Read_finalBatch

theorem {pfx}W_finalRounds : ({pfx}Attempt.w .finalRounds : Fin 6 → F) = fun i => ({pfx}FinalR i).toF :=
  {pfx}Attempt_w_eq .finalRounds _ {pfx}Read_finalRounds

theorem {pfx}ScanTuple :
    traceScanTuple v2EquivF_comp tr (Run.script {pfx}Recorded .queries 0).pos = some {ord_name} := by
  have h := traceScanTuple_of_partial {pfx}ScanCore.1 {pfx}ScanList_len
  rw [h]; congr 1; funext i; exact {pfx}ScanList_eq_ord i

theorem {pfx}Distinct :
    let o := IOP.points v2Geometry Record.excluded {pfx}Attempt.w
    o.1 ≠ o.2.1 ∧ o.1 ≠ o.2.2 ∧ o.2.1 ≠ o.2.2 := by
  dsimp only
  rw [{pfx}W_ood]
  refine ⟨fun h => absurd (F5.toF_injective h) (by decide),
          fun h => absurd (F5.toF_injective h) (by decide),
          fun h => absurd (F5.toF_injective h) (by decide)⟩

#print axioms {pfx}Success
#print axioms {pfx}ScanTuple
#print axioms {pfx}Distinct
end V2Model.D1Replay
"""
    )
    return "\n".join(lines)


def emit_power_chain(name: str, target_exp: int, indent: str = "  ") -> tuple[tuple[int, int], list[str]]:
    """Emit a binary doubling proof of `PowerAt target_exp x y` starting from `seed`."""
    bits = bin(target_exp)[2:]
    assert bits[0] == "1"
    cur_n = 1
    cur_pt = rd.GEN
    out = [f"{indent}have {name}_0 : PowerAt 1 {cur_pt[0]} {cur_pt[1]} := seed"]
    for idx, ch in enumerate(bits[1:], 1):
        dbl = rd.cmul(cur_pt, cur_pt)
        if ch == "0":
            cur_n = cur_n * 2
            cur_pt = dbl
            out.append(
                f"{indent}have {name}_{idx} : PowerAt {cur_n} {cur_pt[0]} {cur_pt[1]} := "
                f"doubleAt {name}_{idx - 1} {cur_pt[0]} {cur_pt[1]} (by decide)"
            )
        else:
            cur_n = cur_n * 2 + 1
            cur_pt = rd.cmul(dbl, rd.GEN)
            out.append(
                f"{indent}have {name}_{idx} : PowerAt {cur_n} {cur_pt[0]} {cur_pt[1]} := "
                f"oddAt {name}_{idx - 1} {cur_pt[0]} {cur_pt[1]} (by decide)"
            )
    assert cur_n == target_exp
    return cur_pt, out


def gen_geom_module(pfx: str, ord_name: str, coins_mod: str, open0_mod: str, open1_mod: str, d: dict) -> str:
    """Emit `TGeom.lean` or `WGeom.lean`: 21×3 circle points, `fibrePt`/`line*`/`zNode`, and `Run.hints`."""
    lines: list[str] = [
        f"""import d1replay.{coins_mod}
import d1replay.{open0_mod}
import d1replay.{open1_mod}

/-!
# {pfx.upper()} circle geometry points (`fibrePt`, `lineX/Y/Z`, `zNode`) and `Run.hints`
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Concrete V2.Sound.Geom
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
"""
    ]

    for j, gd in enumerate(d["geom_data"]):
        u = gd["u"]
        v = gd["v"]
        lane = gd["lane"]
        xu, yu = gd["xu"], gd["yu"]
        a_pt = gd["a_pt"]
        c_pt = gd["c_pt"]
        lx, ly, lz, zn = gd["lx"], gd["ly"], gd["lz"], gd["znode"]
        hints = gd["hints"]

        # Prove `factored u = point xu yu`, `factored (4*v) = point a0 a1`, `factored (4*v+3) = point c0 c1`
        # Deduplicate when lane == 0 or lane == 3!
        pts_needed = [(f"{pfx}Fact_lo_{j}", 4 * v, a_pt), (f"{pfx}Fact_hi_{j}", 4 * v + 3, c_pt)]
        if lane not in (0, 3):
            pts_needed.append((f"{pfx}Fact_u_{j}", u, (xu, yu)))

        for fname, idx_u, expected_pt in pts_needed:
            exp_n = rd.factored_exp(idx_u)
            got_pt, chain = emit_power_chain("hp", exp_n)
            assert got_pt == expected_pt
            last_step = f"hp_{len(bin(exp_n)[2:]) - 1}"
            lines.append(
                f"private theorem {fname} : V2.ZK.Honest.Trial.Domain.factored {idx_u} = point {got_pt[0]} {got_pt[1]} := by\n"
                + "\n".join(chain)
                + f"\n  exact fibre {idx_u} {last_step} (by decide)"
            )

        u_fact = f"{pfx}Fact_lo_{j}" if lane == 0 else (f"{pfx}Fact_hi_{j}" if lane == 3 else f"{pfx}Fact_u_{j}")
        lines.append(
            f"""theorem {pfx}Geom_{j} :
    fibrePt ({ord_name} ⟨{j}, by decide⟩) = (({xu} : M), ({yu} : M)) ∧
    lineX ({ord_name} ⟨{j}, by decide⟩).1 = ({lx} : M) ∧
    lineY ({ord_name} ⟨{j}, by decide⟩).1 = ({ly} : M) ∧
    lineZ ({ord_name} ⟨{j}, by decide⟩).1 = ({lz} : M) ∧
    zNode ({ord_name} ⟨{j}, by decide⟩).1 = ({zn} : M) := by
  have hu : (Exchange.line ({ord_name} ⟨{j}, by decide⟩)).val = {u} := by decide
  have hlo : (Exchange.line (({ord_name} ⟨{j}, by decide⟩).1, 0)).val = {4 * v} := by decide
  have hhi : (Exchange.line (({ord_name} ⟨{j}, by decide⟩).1, 3)).val = {4 * v + 3} := by decide
  have hpt : fibrePt ({ord_name} ⟨{j}, by decide⟩) = (({xu} : M), ({yu} : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact {u_fact})
  have hlx : lineX ({ord_name} ⟨{j}, by decide⟩).1 = ({lx} : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact {pfx}Fact_lo_{j})).trans (by decide)
  have hly : lineY ({ord_name} ⟨{j}, by decide⟩).1 = ({ly} : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact {pfx}Fact_hi_{j})).trans (by decide)
  have hlz : lineZ ({ord_name} ⟨{j}, by decide⟩).1 = ({lz} : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode ({ord_name} ⟨{j}, by decide⟩).1 = ({zn} : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem {pfx}GoodRow_{j} :
    GoodRow ({ord_name} ⟨{j}, by decide⟩) (fun k => Run.hint {pfx}Proof ⟨{j}, by decide⟩ k) := by
  have hu : (Exchange.line ({ord_name} ⟨{j}, by decide⟩)).val = {u} := by decide
  have hlo : (Exchange.line (({ord_name} ⟨{j}, by decide⟩).1, 0)).val = {4 * v} := by decide
  have hhi : (Exchange.line (({ord_name} ⟨{j}, by decide⟩).1, 3)).val = {4 * v + 3} := by decide
  have hw : (fun k => Run.hint {pfx}Proof ⟨{j}, by decide⟩ k) = row {hints[0]} {hints[1]} {hints[2]} {hints[3]} {hints[4]} := by
    funext k; fin_cases k
    · exact {pfx}Hints_{j}.1
    · exact {pfx}Hints_{j}.2.1
    · exact {pfx}Hints_{j}.2.2.1
    · exact {pfx}Hints_{j}.2.2.2.1
    · exact {pfx}Hints_{j}.2.2.2.2
  rw [hw]
  refine verifyRow ({ord_name} ⟨{j}, by decide⟩) _ (by rw [hu]; exact {u_fact})
    (by rw [hlo]; exact {pfx}Fact_lo_{j}) (by rw [hhi]; exact {pfx}Fact_hi_{j}) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩
"""
        )

    lines.append(
        f"""theorem {pfx}Hints : Run.hints {pfx}Proof {ord_name} := by
  intro ⟨jv, hjv⟩ k; interval_cases jv"""
    )
    for j in range(21):
        lines.append(f"  · exact {pfx}GoodRow_{j} k")

    lines.append(f"\n#print axioms {pfx}Geom_0")
    lines.append(f"#print axioms {pfx}Hints")
    lines.append("end V2Model.D1Replay\n")
    return "\n".join(lines)
