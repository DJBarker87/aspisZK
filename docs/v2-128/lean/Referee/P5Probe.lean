import P5.Wire
import P5.Joint
import P5.RawRows
import P5.Conflict
import P5.Tree
import P5.Extract
import P5.Lookup
import P5.Matrices
import Referee.P4Probe

/-!
Independent referee probes for Pass 5 (`docs/v2-128/lean/P5/*.lean`).

Part 1 (F5): V2 byte grammar verification (`Grammar.parse`), routing fallback diagnostic
  (`Reserve.proposed` / `Reserve.once`), joint non-degenerate satisfiability of
  `V2.Sound.RO.Exchange.payment` and `Wire.wireRestoration`, and non-vacuity of `Wire ∧ Paths ∧ Clean`.
Part 2 (F8 & F9): Joint non-degenerate satisfiability of `V2.ZK.Hybrid.Lazy.joint` with
  non-trivial `Certificate`, `Perturbation`, `Circuit` (including hidden seed, retry chain,
  two salts, two leaves, two-child parent, and public squeeze into `B`), `Wiring`, `RawRows.blocks`,
  and witness separation; plus structural diagnostics on `Wiring.protects`, `Screen.fails`,
  and `Liveness` exhaustion.
Part 3 (F6): Instantiation of `V2.Dense.extract_solution`, concrete computable evaluation of
  `V2.Eliminate.counted` and `V2.Sound.RO.descend` without `Classical.choice`, and a diagnostic
  showing `Eliminate.counted`'s `(width, height)` arguments are decoupled from matrix dimensions.
-/

open Polynomial Finset
open scoped Classical V2.Sound.Concrete

namespace V2.Referee.P5

open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Referee.Sound V2.Referee.P4

/-! ### Part 1: F5 Byte Grammar, Routing Fallback, and `Reader.payment` / `Wire` Probes -/

noncomputable section

section F5Probes

private def padBytes (n : ℕ) : Bytes := List.replicate n 0

private lemma padBytes_length (n : ℕ) : (padBytes n).length = n := List.length_replicate

private def framedRecWithPrev (prev : Digest) (r : ℕ) (tag : Bytes) (payload : Bytes) : Bytes :=
  octets prev ++ [0, (160 + r).toUInt8] ++ tag ++ le32 payload.length ++ payload

private lemma octets_length (d : Digest) : (octets d).length = 32 := by
  simp [octets]

private lemma octets_getElem? (l : Digest) (j : Fin 32) :
    (octets l)[j.val]? = some ((finFunctionFinEquiv (m := 256) (n := 32)).symm l j).val.toUInt8 := by
  unfold octets
  rw [List.getElem?_ofFn, dif_pos j.isLt]

private lemma digest_append_octets (l : Digest) (rest : Bytes) :
    digest (octets l ++ rest) 0 = l := by
  have hfn : (fun j : Fin 32 =>
      (⟨((octets l ++ rest)[0 + j.val]?.getD 0).toNat, UInt8.toNat_lt _⟩ : Fin 256)) =
      (finFunctionFinEquiv (m := 256) (n := 32)).symm l := by
    funext j
    rw [Nat.zero_add, List.getElem?_append_left (by rw [octets_length]; exact j.isLt),
      octets_getElem?]
    simp only [Option.getD_some, Nat.toUInt8]
    apply Fin.ext
    exact Nat.mod_eq_of_lt ((finFunctionFinEquiv (m := 256) (n := 32)).symm l j).isLt
  unfold digest
  rw [hfn]
  exact (finFunctionFinEquiv (m := 256) (n := 32)).apply_symm_apply l

private lemma digest_octets_at (pre : Bytes) (l : Digest) (rest : Bytes) :
    digest (pre ++ octets l ++ rest) pre.length = l := by
  have hfn : (fun j : Fin 32 =>
      (⟨((pre ++ octets l ++ rest)[pre.length + j.val]?.getD 0).toNat, UInt8.toNat_lt _⟩ : Fin 256)) =
      (finFunctionFinEquiv (m := 256) (n := 32)).symm l := by
    funext j
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [octets_length]; exact j.isLt), octets_getElem?]
    simp only [Option.getD_some, Nat.toUInt8]
    apply Fin.ext
    exact Nat.mod_eq_of_lt ((finFunctionFinEquiv (m := 256) (n := 32)).symm l j).isLt
  unfold digest
  rw [hfn]
  exact (finFunctionFinEquiv (m := 256) (n := 32)).apply_symm_apply l

private lemma digest_octets (l r : Digest) :
    digest (branch l r) 2 = l ∧ digest (branch l r) 34 = r := by
  constructor
  · have h := digest_octets_at [0x52, 2] l (octets r)
    simpa [branch] using h
  · have h := digest_octets_at ([0x52, 2] ++ octets l) r []
    have hlen : ([0x52, 2] ++ octets l).length = 34 := by simp [octets_length]
    rw [hlen, List.append_nil] at h
    simpa [branch, List.append_assoc] using h

private lemma parse_framedRecWithPrev (prev : Digest) (r : ℕ) (tag : Bytes) (payload : Bytes)
    (hsh : shape r = some (tag, payload.length))
    (hr : r < 96)
    (h66 : 38 + tag.length + payload.length ≠ 66)
    (h194 : 38 + tag.length + payload.length ≠ 194)
    (h546 : 38 + tag.length + payload.length ≠ 546)
    (h2139 : 38 + tag.length + payload.length ≠ 2139) :
    parse (framedRecWithPrev prev r tag payload) =
      let i := stageOf r
      .ask i.1 i.2 (framedRecWithPrev prev r tag payload) prev
        (if r = 4 then digest (framedRecWithPrev prev r tag payload) 39
         else if r = 33 then digest (framedRecWithPrev prev r tag payload) 38 else 0) := by
  let x := framedRecWithPrev prev r tag payload
  have hlen : x.length = 38 + tag.length + payload.length := by
    simp [x, framedRecWithPrev, octets_length, le32]; omega
  have hrow : row x = r := by
    have hget : x[33]? = some ((160 + r).toUInt8) := by
      simp only [x, framedRecWithPrev, List.append_assoc]
      rw [List.getElem?_append_right (by rw [octets_length]; omega), octets_length]
      rfl
    unfold row
    rw [hget]
    simp only [Option.getD_some, Nat.toUInt8]
    have hnat : (UInt8.ofNat (160 + r)).toNat = (160 + r) % 256 := rfl
    rw [hnat, Nat.mod_eq_of_lt (by omega : 160 + r < 256)]; omega
  have hfr : framed x r := by
    refine ⟨tag, payload.length, hsh, hlen, ?_⟩
    simp only [x, framedRecWithPrev, List.append_assoc]
    have hdrop : (octets prev ++ ([0, (160 + r).toUInt8] ++ (tag ++ (le32 payload.length ++ payload)))).drop 32 =
        [0, (160 + r).toUInt8] ++ (tag ++ (le32 payload.length ++ payload)) := by
      rw [← octets_length prev]
      exact List.drop_left
    rw [hdrop]
    have h1 : ([0, (160 + r).toUInt8] ++ tag ++ le32 payload.length).length = 6 + tag.length := by
      simp [le32]; omega
    have hassoc : [0, (160 + r).toUInt8] ++ (tag ++ (le32 payload.length ++ payload)) =
        ([0, (160 + r).toUInt8] ++ tag ++ le32 payload.length) ++ payload := by
      simp [List.append_assoc]
    rw [hassoc, List.take_left' h1]
    simp
  have hnb : x ≠ branch (digest x 2) (digest x 34) := by
    intro h; have := congrArg List.length h; simp [branch, octets_length, hlen] at this; exact h66 this
  have hnl : ¬ leaf x := by
    rintro (⟨hl, _⟩ | ⟨hl, _⟩)
    · rw [hlen] at hl; exact h546 hl
    · rw [hlen] at hl; exact h194 hl
  have hnh : ¬ (x.length = header.length + 2037 + 32 ∧ x.take header.length = header) := by
    intro h
    have hh : header.length = 70 := by decide
    have hx : x.length = 2139 := by rw [h.1, hh]
    rw [hlen] at hx; exact h2139 hx
  have hnr : ¬ (x.length = 66 ∧ x.take 34 = reseed) := fun h => h66 (hlen ▸ h.1)
  have hprev : digest x 0 = prev := by
    simpa [x, framedRecWithPrev, List.append_assoc] using
      digest_append_octets prev ([0, (160 + r).toUInt8] ++ tag ++ le32 payload.length ++ payload)
  change parse x = _
  simp only [parse, hnb, hnl, hnh, hnr, hrow, hfr, hprev, ↓reduceIte]
  rfl

/-- Probe 1a (F5 grammar): Verifies `Grammar.parse` on concrete V2 byte inputs matching
    `V2-RECORD.md` (`b = 21, q = 21`). -/
theorem grammar_v2_prefixes_probe (l r : Digest) :
    parse (branch l r) = .parent l r ∧
    parse ([0x10, 0x71] ++ padBytes 544) = .leaf ([0x10, 0x71] ++ padBytes 544) ∧
    parse ([0x10, 0xf1] ++ padBytes 192) = .leaf ([0x10, 0xf1] ++ padBytes 192) ∧
    parse ([0x10, 0x72] ++ padBytes 192) = .leaf ([0x10, 0x72] ++ padBytes 192) ∧
    parse (header ++ padBytes 2037 ++ octets l) =
      .ask .copy 0 (header ++ padBytes 2037 ++ octets l) 0 l ∧
    parse (reseed ++ octets l) = .ask .copy 5 (reseed ++ octets l) l 0 ∧
    parse (framedRecWithPrev r 4 [1] (octets l)) =
      .ask .theta 0 (framedRecWithPrev r 4 [1] (octets l)) r l ∧
    parse (framedRecWithPrev r 33 [] (octets l ++ padBytes 240)) =
      .ask .fold₁ 0 (framedRecWithPrev r 33 [] (octets l ++ padBytes 240)) r l ∧
    parse (framedRecWithPrev r 34 [] (padBytes 2560)) =
      .ask .queries 0 (framedRecWithPrev r 34 [] (padBytes 2560)) r 0 ∧
    parse (framedRecWithPrev r 49 [] (padBytes 80)) =
      .ask .finalBatch 0 (framedRecWithPrev r 49 [] (padBytes 80)) r 0 ∧
    parse (framedRecWithPrev r 50 [] (padBytes 80)) =
      .ask .finalRounds 0 (framedRecWithPrev r 50 [] (padBytes 80)) r 0 := by
  have hbr : branch (digest (branch l r) 2) (digest (branch l r) 34) = branch l r := by
    rw [(digest_octets l r).1, (digest_octets l r).2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold parse
    rw [if_pos hbr.symm, (digest_octets l r).1, (digest_octets l r).2]
  · let x := [0x10, 0x71] ++ padBytes 544
    have hlen : x.length = 546 := by simp [x, padBytes_length]
    have hnb : x ≠ branch (digest x 2) (digest x 34) := by
      intro h; have := congrArg List.length h; simp [branch, octets_length, hlen] at this
    have hlf : leaf x := Or.inl ⟨hlen, rfl⟩
    change parse x = .leaf x; simp only [parse, hnb, hlf, ↓reduceIte]
  · let x := [0x10, 0xf1] ++ padBytes 192
    have hlen : x.length = 194 := by simp [x, padBytes_length]
    have hnb : x ≠ branch (digest x 2) (digest x 34) := by
      intro h; have := congrArg List.length h; simp [branch, octets_length, hlen] at this
    have hlf : leaf x := Or.inr ⟨hlen, Or.inl rfl⟩
    change parse x = .leaf x; simp only [parse, hnb, hlf, ↓reduceIte]
  · let x := [0x10, 0x72] ++ padBytes 192
    have hlen : x.length = 194 := by simp [x, padBytes_length]
    have hnb : x ≠ branch (digest x 2) (digest x 34) := by
      intro h; have := congrArg List.length h; simp [branch, octets_length, hlen] at this
    have hlf : leaf x := Or.inr ⟨hlen, Or.inr rfl⟩
    change parse x = .leaf x; simp only [parse, hnb, hlf, ↓reduceIte]
  · let x := header ++ padBytes 2037 ++ octets l
    have hlen : x.length = header.length + 2037 + 32 := by simp [x, padBytes_length, octets_length]
    have htake : x.take header.length = header := by
      rw [show x = header ++ (padBytes 2037 ++ octets l) by simp [x, List.append_assoc]]
      exact List.take_left
    have hh : header.length = 70 := by decide
    have hnb : x ≠ branch (digest x 2) (digest x 34) := by
      intro h; have := congrArg List.length h; rw [hlen, hh] at this; simp [branch, octets_length] at this
    have hnl : ¬ leaf x := by
      intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hlen, hh] at h <;> omega
    have hdig : digest x (header.length + 2037) = l := by
      have hplen : (header ++ padBytes 2037).length = header.length + 2037 := by simp [padBytes_length]
      have h1 := digest_octets_at (header ++ padBytes 2037) l []
      rw [hplen, List.append_nil] at h1; exact h1
    change parse x = .ask .copy 0 x 0 l
    simp only [parse, hnb, hnl, hlen, htake, hdig, and_self, ↓reduceIte]
  · let x := reseed ++ octets l
    have hrlen : reseed.length = 34 := by decide
    have hlen : x.length = 66 := by simp [x, hrlen, octets_length]
    have htake : x.take 34 = reseed := by simp [x, hrlen]
    have hnb : x ≠ branch (digest x 2) (digest x 34) := fun h =>
      (separated (digest x 2) (digest x 34) (octets l)) h.symm
    have hnl : ¬ leaf x := by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hnh : ¬ (x.length = header.length + 2037 + 32 ∧ x.take header.length = header) := by
      intro h
      have hh : header.length = 70 := by decide
      have h1 := h.1
      rw [hlen, hh] at h1
      omega
    have hdig : digest x 34 = l := by
      have h1 := digest_octets_at reseed l []
      rw [hrlen, List.append_nil] at h1; exact h1
    change parse x = .ask .copy 5 x l 0
    rw [parse, if_neg hnb, if_neg hnl, if_neg hnh, if_pos ⟨hlen, htake⟩, hdig]
  · have h := parse_framedRecWithPrev r 4 [1] (octets l)
      (by rw [octets_length]; decide) (by decide)
      (by simp [octets_length]) (by simp [octets_length]) (by simp [octets_length]) (by simp [octets_length])
    have hdig : digest (framedRecWithPrev r 4 [1] (octets l)) 39 = l := by
      let pre : Bytes := octets r ++ ([0, (160 + 4).toUInt8] : Bytes) ++ [1] ++ le32 (octets l).length
      have hpre : pre.length = 39 := by simp [pre, octets_length, le32]
      have h1 := digest_octets_at pre l []
      rw [hpre, List.append_nil] at h1; exact h1
    have hst : stageOf 4 = (.theta, 0) := by decide
    dsimp only at h; rw [hst, if_pos rfl, hdig] at h; exact h
  · have h := parse_framedRecWithPrev r 33 [] (octets l ++ padBytes 240)
      (by rw [List.length_append, octets_length, padBytes_length]; decide) (by decide)
      (by simp [octets_length, padBytes_length]) (by simp [octets_length, padBytes_length])
      (by simp [octets_length, padBytes_length]) (by simp [octets_length, padBytes_length])
    have hdig : digest (framedRecWithPrev r 33 [] (octets l ++ padBytes 240)) 38 = l := by
      let pre : Bytes := octets r ++ ([0, (160 + 33).toUInt8] : Bytes) ++ [] ++
          le32 (octets l ++ padBytes 240).length
      have hpre : pre.length = 38 := by simp [pre, octets_length, le32]
      have h1 := digest_octets_at pre l (padBytes 240)
      rw [hpre] at h1
      simpa only [pre, framedRecWithPrev, List.append_assoc] using h1
    have hst : stageOf 33 = (.fold₁, 0) := by decide
    dsimp only at h; rw [hst, if_neg (by decide), if_pos rfl, hdig] at h; exact h
  · have h := parse_framedRecWithPrev r 34 [] (padBytes 2560)
      (by rw [padBytes_length]; decide) (by decide)
      (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length])
    have hst : stageOf 34 = (.queries, 0) := by decide
    dsimp only at h; rw [hst, if_neg (by decide), if_neg (by decide)] at h; exact h
  · have h := parse_framedRecWithPrev r 49 [] (padBytes 80)
      (by rw [padBytes_length]; decide) (by decide)
      (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length])
    have hst : stageOf 49 = (.finalBatch, 0) := by decide
    dsimp only at h; rw [hst, if_neg (by decide), if_neg (by decide)] at h; exact h
  · have h := parse_framedRecWithPrev r 50 [] (padBytes 80)
      (by rw [padBytes_length]; decide) (by decide)
      (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length])
    have hst : stageOf 50 = (.finalRounds, 0) := by decide
    dsimp only at h; rw [hst, if_neg (by decide), if_neg (by decide)] at h; exact h

/-- Probe 1b (F5 diagnostic — `Reserve.once` fallback): An unframed predecessor causes
    `Reserve.proposed` to return `none`, so `Lift.link` supplies the ordinary word `(w 1).1`
    rather than a reservoir slot, illustrating why `transfer` in `Reader.payment` remains
    an unproved verifier-side obligation. -/
theorem reserve_fallback_diagnostic (e : Fin orderF ≃ F) :
    let u : User := fun n l => match n with
      | 1 => [0]
      | _ => match l with
        | (_, d) :: _ => octets d ++ [1]
        | [] => [1]
    ∀ (d : Noise e 2) (w : Group e 2),
      once (proposed e u) ⟨1, by decide⟩ (past ⟨1, by decide⟩ (exposed e u d w)) = none ∧
      exposed e u d w ⟨1, by decide⟩ = (w ⟨1, by decide⟩).1 := by
  intro u d w
  have hprop : proposed e u ⟨1, by decide⟩ (past ⟨1, by decide⟩ (exposed e u d w)) = none := by
    have hhist : history u ⟨1, by decide⟩ (past ⟨1, by decide⟩ (exposed e u d w)) =
        [([0], exposed e u d w 0)] := by
      change byteRun (fun n => u (2 - 1 + n)) 1 [] (past ⟨1, by decide⟩ (exposed e u d w)) = _
      simp [byteRun, u, past]
    have hreq : request u ⟨1, by decide⟩ (past ⟨1, by decide⟩ (exposed e u d w)) =
        octets (exposed e u d w 0) ++ [1] := by
      unfold request; rw [hhist]; rfl
    have hdig : digest (octets (exposed e u d w 0) ++ [1]) 0 = exposed e u d w 0 :=
      digest_append_octets _ _
    have hprod : producer [([0], exposed e u d w 0)] (exposed e u d w 0) = some (0, [0]) := by
      unfold producer producer
      simp
    have hnf : ¬ framed ([0] : Bytes) (row ([0] : Bytes)) := by
      rintro ⟨tag, n, _, hlen, _⟩
      simp at hlen; omega
    have hloc : Exchange.locate [([0], exposed e u d w 0)] (exposed e u d w 0) 0 8 = none := by
      unfold Exchange.locate
      dsimp only [bind, Option.bind]
      rw [hprod]
      simp [hnf]
    unfold proposed
    dsimp only [bind, Option.bind]
    rw [hreq, hhist, hdig, hloc]
  have honce : once (proposed e u) ⟨1, by decide⟩ (past ⟨1, by decide⟩ (exposed e u d w)) = none := by
    unfold once
    split_ifs
    · rfl
    · exact hprop
  refine ⟨honce, ?_⟩
  rw [oracleOffer, honce]
  rfl

private def p5DecodeF : Fin orderF ≃ F :=
  (Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card, card_f]
    exact_mod_cast (show (p : ℚ) ^ 5 = (orderF : ℚ) by
      rw [f_size]; unfold p V2.Sound.base; norm_num))).symm

private def p5Packing : Packing (v2 p5DecodeF) (Game probeGeometry Record.excluded) :=
  Classical.choice (V2.Sound.RO.encodable p5DecodeF probeGeometry)

private def bits21 (n : ℕ) : List Bool :=
  (List.range 21).map (fun k => (n / 2 ^ k) % 2 == 1)

private lemma bits21_length (n : ℕ) : (bits21 n).length = 21 := by simp [bits21]

private lemma bits21_inj {a b : ℕ} (ha : a < 2 ^ 21) (hb : b < 2 ^ 21) (h : bits21 a = bits21 b) :
    a = b := by
  have hbits : ∀ k < 21, (a / 2 ^ k) % 2 = (b / 2 ^ k) % 2 := by
    intro k hk
    have hget := congrArg (fun l => l[k]?) h
    simp only [bits21, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.some.injEq] at hget
    have hiff : (a / 2 ^ k) % 2 = 1 ↔ (b / 2 ^ k) % 2 = 1 := by
      simpa [beq_iff_eq] using congrArg (· = true) hget
    have ha2 : a / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
    have hb2 : b / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
    omega
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 21
  · simp only [Nat.testBit_eq_decide_div_mod_eq, hbits k hk]
  · have h1 : a / 2 ^ k = 0 :=
      Nat.div_eq_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 : b / 2 ^ k = 0 :=
      Nat.div_eq_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [Nat.testBit_eq_decide_div_mod_eq, h1, h2]

private def p5Layout : Layout M F G Bytes where
  zero := [0x10, 0x71] ++ padBytes 544
  c1 _ _ := (0, 0)
  c2 _ _ := 0
  fold _ _ := 0
  path i := bits21 (finProdFinEquiv i).val
  height _ := bits21_length _
  distinct a b hab := finProdFinEquiv.injective (Fin.ext (bits21_inj (finProdFinEquiv a).isLt
    (finProdFinEquiv b).isLt hab))
  foldedPath i := bits21 (Fintype.equivFin Line₂ i).val
  foldedHeight _ := bits21_length _
  foldedDistinct a b hab := by
    have hcard : Fintype.card Line₂ ≤ 2 ^ 21 := by
      simp [Line₂]
    exact (Fintype.equivFin Line₂).injective (Fin.ext (bits21_inj
      (lt_of_lt_of_le (Fintype.equivFin Line₂ a).isLt hcard)
      (lt_of_lt_of_le (Fintype.equivFin Line₂ b).isLt hcard) hab))

private abbrev P5R0 := Raw (v2 p5DecodeF)
private abbrev P5S := Game probeGeometry Record.excluded
private def p5Sample : Sampler P5S P5R0 := grouped (v2 p5DecodeF) P5S p5Packing

private def p5Aux : Auxiliary probeGeometry P5R0 := fun pre path key i =>
  let z := partialMessages p5Layout pre key path (fun _ => 0)
  let w := coin probeGeometry p5Sample path
  play P5S (p4Strategy (constant probeGeometry z)) i w

/-- Probe 1c (F5 joint satisfiability): Jointly instantiates `Reader.payment` over
    `(M, F, G)` with `probeGeometry`, `probeCodes`, and `p4Relation` (unsatisfiable). -/
theorem f5_payment_wire_joint_probe (bch : BCH25_Theorem_4_6 G)
    (user : User) (order : IOP.Scan) (Q : ℕ) :
    let reader := readPrefix probeGeometry p5Layout p5Sample (fun _ _ => 0) p5Aux
    let valid : Log Bytes P5R0 → Submission probeGeometry Bytes P5R0 → Prop :=
      fun log u => u.A = p4Air ∧ u.air = p4Relation ∧ u.perm = Equiv.refl IOP.Row ∧
        ∀ b, Decoded probeGeometry p5Sample reader b log (completed probeGeometry p5Layout u) u.w →
          ∃ bits perm, Tables probeGeometry p4Air Record.excluded
            (completed probeGeometry p5Layout u) u.w (combine probeGeometry reader b) bits perm
    let E : Exchange.Trace → Prop :=
      fun t => ∀ l, Lift p5DecodeF user Q t l → Clean (fun _ _ _ => False) l →
        win probeGeometry p5Layout order (parsed probeGeometry p5Sample reader p5Layout valid) l
    prob (event fun y => E (byteRun user Q [] y)) ≤ Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R := by
  intro reader valid E
  refine payment probeGeometry p5Layout p5DecodeF user order p5Packing (fun _ _ => 0) p5Aux
    probeCodes bch Q valid E ?_ ?_
  · intro log u b hv _ _
    dsimp only
    intro hdec
    obtain ⟨hA, hair, hperm, htab⟩ := hv
    rcases u with ⟨A, air, perm, w, roots, leaves, msgs⟩
    dsimp only at hA hair hperm
    subst hA; subst hair; subst hperm
    exact ⟨p4RowLayout, htab b hdec⟩
  · intro t l hlift hclean hE
    exact hE l hlift hclean

private def dOf (n : ℕ) : Digest := ⟨n % radix, Nat.mod_lt _ (NeZero.pos _)⟩

private lemma dOf_val {n : ℕ} (h : n < 1000) : (dOf n).val = n :=
  Nat.mod_eq_of_lt (lt_trans h (by unfold radix; norm_num))

private lemma exists_p5_raw :
    ∃ x0 : P5R0, ∀ i : Test, ∃ y : (P5S i).coins, p5Sample i x0 = some y := by
  have hstream (i : Test) :
      ∃ xi : Fin (v2 p5DecodeF i).count → (v2 p5DecodeF i).X,
        ∃ y, pack (v2 p5DecodeF i).draw (p5Packing i) xi = some y := by
    suffices h1 : ∃ u : (v2 p5DecodeF i).X, ∃ v, (v2 p5DecodeF i).draw u = some v by
      obtain ⟨u, v, huv⟩ := h1
      refine ⟨fun _ => u, p5Packing i (fun _ => v), ?_⟩
      unfold pack
      have hall : ∀ k : Fin (v2 p5DecodeF i).count,
          ∃ w, (v2 p5DecodeF i).draw u = some w := fun _ => ⟨v, huv⟩
      rw [dif_pos hall]
      congr 1; congr 1; funext k
      exact Option.some.inj ((Classical.choose_spec (hall k)).symm.trans huv)
    cases i <;> first | exact ⟨(0 : Digest), reduce p5DecodeF 0, rfl⟩ | skip
    · obtain ⟨z, hz⟩ := (inferInstance : Nonempty (Outside Record.excluded))
      let k : Fin orderF := p5DecodeF.symm z
      have hk : k.val < radix := by
        have hle : orderF < radix := by
          have hf : (orderF : ℚ) = base ^ 5 := f_size
          have hb : base < (2 : ℚ) ^ 31 := sub_lt_self _ zero_lt_one
          have h5 : base ^ 5 < ((2 : ℚ) ^ 31) ^ 5 :=
            pow_lt_pow_left₀ hb ((by norm_num : (0 : ℚ) ≤ 200).trans base_lower) (by decide)
          have hq : (orderF : ℚ) < (radix : ℚ) := by
            rw [hf]; unfold radix; push_cast
            calc base ^ 5 < ((2 : ℚ) ^ 31) ^ 5 := h5
              _ = (2 : ℚ) ^ 155 := by rw [← pow_mul]
              _ < (2 : ℚ) ^ 256 := pow_lt_pow_right₀ (by norm_num) (by decide)
          exact_mod_cast hq
        exact lt_trans k.isLt hle
      let d : Digest := ⟨k.val, hk⟩
      have hred : reduce p5DecodeF d = z := by
        unfold reduce
        have hmod : d.val % orderF = k.val := Nat.mod_eq_of_lt k.isLt
        have : (⟨d.val % orderF, Nat.mod_lt _ (NeZero.pos _)⟩ : Fin orderF) = k := Fin.ext hmod
        rw [this]; exact p5DecodeF.apply_symm_apply z
      refine ⟨fun _ => d, ⟨z, hz⟩, ?_⟩
      dsimp only [v2, circleStream]
      rw [outsideDraw, dif_neg (by rw [hred]; exact hz)]
      congr 1; exact Subtype.ext hred
    · have hcardL1 : Fintype.card Line₁ = 2097152 := by
        simp only [Line₁, Fintype.card_prod, Fintype.card_fin]
      have h21 : 21 ≤ (Finset.univ : Finset Line₁).card := by
        rw [Finset.card_univ, hcardL1]; omega
      obtain ⟨sVal, _, hsCard⟩ := Finset.exists_subset_card_eq h21
      let s : Picked Line₁ := asSet sVal hsCard
      have hs21 : s.val.card = 21 := hsCard
      let e : Fin 21 ≃ {x // x ∈ s.val} := (s.val.equivFinOfCardEq hs21).symm
      let w : Fin 64 → Line₁ := fun k =>
        if hk : k.val < 21 then (e ⟨k.val, hk⟩).val else (e 0).val
      refine ⟨w, s, ?_⟩
      change chooseSet w = some s
      rw [scan_event]
      have hgo : ∀ (n : ℕ) (hn : n ≤ 21),
          collect (64 - n) (fun j => w ⟨n + j.val, by omega⟩)
            ((Finset.range n).attach.image fun k => (e ⟨k.val, lt_of_lt_of_le (Finset.mem_range.mp k.property) hn⟩).val) = s.val := by
        intro n hn
        induction hrem : 21 - n generalizing n with
        | zero =>
          have hn21 : n = 21 := by omega
          subst hn21
          have hset : ((Finset.range 21).attach.image fun k =>
              (e ⟨k.val, Finset.mem_range.mp k.property⟩).val) = s.val := by
            ext x
            simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
            constructor
            · rintro ⟨k, hk, rfl⟩; exact (e ⟨k, Finset.mem_range.mp hk⟩).property
            · intro hx
              refine ⟨(e.symm ⟨x, hx⟩).val, Finset.mem_range.mpr (e.symm ⟨x, hx⟩).isLt, ?_⟩
              exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
          rw [hset]
          change RO.collect (42 + 1) _ s.val = s.val
          unfold RO.collect; rw [if_pos hs21]
        | succ r ih =>
          have hlt : n < 21 := by omega
          have hcard : ((Finset.range n).attach.image fun k =>
              (e ⟨k.val, lt_of_lt_of_le (Finset.mem_range.mp k.property) hn⟩).val).card = n := by
            rw [Finset.card_image_of_injective]
            · simp
            · intro a b hab
              have := e.injective (Subtype.ext hab)
              exact Subtype.ext (Fin.mk.inj this)
          have hstep : 64 - n = (64 - (n + 1)) + 1 := by omega
          have hcast : ∀ (m₁ m₂ : ℕ) (he : m₁ = m₂) (f : Fin m₁ → Line₁) (t : Finset Line₁),
              RO.collect m₁ f t = RO.collect m₂ (f ∘ finCongr he.symm) t := by
            intro m₁ m₂ he; subst he; intro f t; rfl
          rw [hcast (64 - n) ((64 - (n + 1)) + 1) hstep]
          unfold RO.collect; rw [if_neg (by rw [hcard]; omega)]
          have hhead : w ⟨n + (finCongr hstep.symm 0).val, by omega⟩ = (e ⟨n, hlt⟩).val := by
            simp [w, hlt]
          dsimp only [Function.comp_apply]
          rw [hhead]
          have htail : Fin.tail ((fun j : Fin (64 - n) => w ⟨n + j.val, by omega⟩) ∘ finCongr hstep.symm) =
              fun j : Fin (64 - (n + 1)) => w ⟨n + 1 + j.val, by omega⟩ := by
            funext j
            simp [Fin.tail, Nat.add_assoc, Nat.add_comm 1]
          have hset_eq : (@insert Line₁ (Finset Line₁)
              (@Finset.instInsert Line₁ (fun a b => Classical.propDecidable (a = b))) (e ⟨n, hlt⟩).val
              ((Finset.range n).attach.image fun k =>
                (e ⟨k.val, lt_of_lt_of_le (Finset.mem_range.mp k.property) hn⟩).val) : Finset Line₁) =
              ((Finset.range (n + 1)).attach.image fun k =>
                (e ⟨k.val, lt_of_lt_of_le (Finset.mem_range.mp k.property) (by omega)⟩).val) := by
            ext x
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and,
              Subtype.exists, Finset.mem_range]
            constructor
            · rintro (rfl | ⟨k, hk, rfl⟩)
              · exact ⟨n, Nat.lt_succ_self n, rfl⟩
              · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
            · rintro ⟨k, hk, rfl⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h1 | rfl
              · exact Or.inr ⟨k, h1, rfl⟩
              · exact Or.inl rfl
          exact (congrArg₂ (RO.collect (64 - (n + 1))) htail hset_eq).trans
            (ih (n + 1) (by omega) (by omega))
      simpa using hgo 0 (by decide)
  choose xf hy using hstream
  exact ⟨xf, hy⟩

private def mLog (x0 : P5R0) : ℕ → Log Bytes P5R0
  | 0 => [(.leaf p5Layout.zero, dOf 0, x0)]
  | k + 1 => (.parent (dOf k) (dOf k), dOf (k + 1), x0) :: mLog x0 k

private lemma mLog_marked_le (x0 : P5R0) (k : ℕ) (hk : k < 500) :
    ∀ d ∈ marked (mLog x0 k), d.val ≤ k := by
  induction k with
  | zero =>
    intro d hd
    simp only [mLog, marked, refs, union_empty, mem_insert, notMem_empty, or_false] at hd
    rw [hd, dOf_val (by omega)]
  | succ k ih =>
    intro d hd
    simp only [mLog, marked, refs, mem_insert, mem_union, mem_singleton] at hd
    rcases hd with rfl | (rfl | rfl) | hd
    · rw [dOf_val (by omega)]
    · rw [dOf_val (by omega)]; omega
    · rw [dOf_val (by omega)]; omega
    · exact (ih (by omega) d hd).trans (Nat.le_succ _)

private lemma mLog_clean (x0 : P5R0) (k : ℕ) (hk : k < 500) :
    Clean (fun _ _ _ => False) (mLog x0 k) := by
  induction k with
  | zero =>
    refine ⟨trivial, ?_, False.elim⟩
    unfold RO.Safe; simp [refs, marked]
  | succ k ih =>
    refine ⟨ih (by omega), ?_, False.elim⟩
    intro hmem
    simp only [refs, mem_union, mem_insert, mem_singleton] at hmem
    rcases hmem with (h | h) | h
    · have := congrArg Fin.val h; rw [dOf_val (by omega), dOf_val (by omega)] at this; omega
    · have := congrArg Fin.val h; rw [dOf_val (by omega), dOf_val (by omega)] at this; omega
    · have := mLog_marked_le x0 k (by omega) _ h; rw [dOf_val (by omega)] at this; omega

private lemma mLog_opens (x0 : P5R0) : ∀ (k : ℕ) (bs : List Bool), bs.length = k →
    Opens (mLog x0 k) (dOf k) bs p5Layout.zero := by
  intro k
  induction k with
  | zero =>
    intro bs hbs
    cases bs with
    | nil => exact ⟨x0, List.mem_cons_self⟩
    | cons _ _ => simp at hbs
  | succ k ih =>
    intro bs hbs
    cases bs with
    | nil => simp at hbs
    | cons b bs =>
      have hsub : Opens (mLog x0 k) (dOf k) bs p5Layout.zero := ih bs (by simpa using hbs)
      have hlift : ∀ (e : Entry Bytes P5R0) (l : Log Bytes P5R0) (d : Digest) (cs : List Bool) (v : Bytes),
          Opens l d cs v → Opens (e :: l) d cs v := by
        intro e l d cs v hop
        induction cs generalizing d with
        | nil => obtain ⟨x, hx⟩ := hop; exact ⟨x, List.mem_cons_of_mem _ hx⟩
        | cons c cs ihc =>
          obtain ⟨u, w, x, hx, h1⟩ := hop
          exact ⟨u, w, x, List.mem_cons_of_mem _ hx, ihc _ h1⟩
      refine ⟨dOf k, dOf k, x0, List.mem_cons_self, ?_⟩
      cases b <;> exact hlift _ _ _ _ _ hsub

private lemma opens_append (extra l : Log Bytes P5R0) (d : Digest) (bs : List Bool) (v : Bytes)
    (h : Opens l d bs v) : Opens (extra ++ l) d bs v := by
  induction bs generalizing d with
  | nil => obtain ⟨x, hx⟩ := h; exact ⟨x, List.mem_append_right _ hx⟩
  | cons b bs ih =>
    obtain ⟨u, w, x, hx, h1⟩ := h
    exact ⟨u, w, x, List.mem_append_right _ hx, ih _ h1⟩

private def p5SpecStage : Fin 29 → Test × ℕ := fun idx =>
  match idx.val with
  | 0 => (.copy, 0) | 1 => (.theta, 0) | 2 => (.equality, 0) | 3 => (.mu, 0)
  | 4 => (.eta, 0) | 5 => (.masked, 0) | 6 => (.masked, 1) | 7 => (.masked, 2)
  | 8 => (.masked, 3) | 9 => (.masked, 4) | 10 => (.masked, 5) | 11 => (.masked, 6)
  | 12 => (.masked, 7) | 13 => (.masked, 8) | 14 => (.masked, 9) | 15 => (.ood, 0)
  | 16 => (.affineBatch, 0) | 17 => (.kappa, 0) | 18 => (.fold₀, 0) | 19 => (.fold₁, 0)
  | 20 => (.queries, 0) | 21 => (.residual, 0) | 22 => (.finalBatch, 0)
  | 23 => (.finalRounds, 0) | 24 => (.finalRounds, 1) | 25 => (.finalRounds, 2)
  | 26 => (.finalRounds, 3) | 27 => (.finalRounds, 4) | _ => (.finalRounds, 5)

private lemma p5SpecStage_uniq (m : Fin 29) (t : Test)
    (h1 : (p5SpecStage m).1 = t) (h2 : (p5SpecStage m).2 = 0) :
    (t = .copy → m.val = 0) ∧ (t = .theta → m.val = 1) ∧
    (t = .affineBatch → m.val = 16) ∧ (t = .fold₀ → m.val = 18) := by
  fin_cases m <;> simp only [p5SpecStage] at h1 h2 <;>
    first | (exact absurd h2 (by decide)) | (cases h1; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h <;> rfl)

/-- Probe 1d (F5 non-vacuity of `Wire.wireRestoration` + `Wire.decodeWire`):
    Constructs a concrete hash-clean log `l` containing a 21-level binary Merkle tree and
    a 29-step `Linked` V2-framed absorption chain rooted at `.ask .copy 0`, proving
    `Clean ∧ Paths ∧ Wire ∧ Decoded` holds non-vacuously. -/
theorem f5_wire_nonvacuous :
    ∃ (l : Log Bytes P5R0) (u : Submission probeGeometry Bytes P5R0) (calls : PathData P5R0),
      Clean (fun _ _ _ => False) l ∧
      Paths probeGeometry Record.excluded u.w p5Layout u.roots u.leaves l ∧
      Wire probeGeometry p5Sample (fun _ _ => 0) l u calls ∧
      Decoded probeGeometry p5Sample
        (readPrefix probeGeometry p5Layout p5Sample (fun _ _ => 0) p5Aux)
        calls l (completed probeGeometry p5Layout u) u.w := by
  obtain ⟨x0, hx0⟩ := exists_p5_raw
  let w0 : Coins probeGeometry Record.excluded := fun i => (hx0 i).choose
  have hw0 : ∀ i, p5Sample i x0 = some (w0 i) := fun i => (hx0 i).choose_spec
  let r21 : Digest := dOf 21
  let baseLog : Log Bytes P5R0 := mLog x0 21
  let specStage := p5SpecStage
  let specPrev : Fin 29 → Digest := fun idx =>
    match idx.val with
    | 0 => 0
    | n + 1 => dOf (22 + n)
  let specExtra : Fin 29 → Digest := fun idx =>
    match idx.val with
    | 0 | 1 | 19 => r21
    | _ => 0
  let specBytes : Fin 29 → Bytes := fun idx =>
    match idx.val with
    | 0 => header ++ padBytes 2037 ++ octets r21
    | 1 => framedRecWithPrev (dOf 22) 4 [1] (octets r21)
    | 2 => framedRecWithPrev (dOf 23) 5 [0] []
    | 3 => framedRecWithPrev (dOf 24) 15 [0] []
    | 4 => framedRecWithPrev (dOf 25) 16 [2] (padBytes 20)
    | 5 => framedRecWithPrev (dOf 26) 17 [2] (padBytes 540)
    | 6 => framedRecWithPrev (dOf 27) 18 [2] (padBytes 540)
    | 7 => framedRecWithPrev (dOf 28) 19 [2] (padBytes 540)
    | 8 => framedRecWithPrev (dOf 29) 20 [2] (padBytes 540)
    | 9 => framedRecWithPrev (dOf 30) 21 [2] (padBytes 540)
    | 10 => framedRecWithPrev (dOf 31) 22 [2] (padBytes 540)
    | 11 => framedRecWithPrev (dOf 32) 23 [2] (padBytes 540)
    | 12 => framedRecWithPrev (dOf 33) 24 [2] (padBytes 540)
    | 13 => framedRecWithPrev (dOf 34) 25 [2] (padBytes 540)
    | 14 => framedRecWithPrev (dOf 35) 26 [2] (padBytes 540)
    | 15 => framedRecWithPrev (dOf 36) 27 [3] (padBytes 2400)
    | 16 => framedRecWithPrev (dOf 37) 30 [] (padBytes 1800)
    | 17 => framedRecWithPrev (dOf 38) 31 [] (padBytes 40)
    | 18 => framedRecWithPrev (dOf 39) 32 [] (padBytes 240)
    | 19 => framedRecWithPrev (dOf 40) 33 [] (octets r21 ++ padBytes 240)
    | 20 => framedRecWithPrev (dOf 41) 34 [] (padBytes 2560)
    | 21 => framedRecWithPrev (dOf 42) 35 [] []
    | 22 => framedRecWithPrev (dOf 43) 49 [] (padBytes 80)
    | 23 => framedRecWithPrev (dOf 44) 50 [] (padBytes 80)
    | 24 => framedRecWithPrev (dOf 45) 51 [] (padBytes 80)
    | 25 => framedRecWithPrev (dOf 46) 52 [] (padBytes 80)
    | 26 => framedRecWithPrev (dOf 47) 53 [] (padBytes 80)
    | 27 => framedRecWithPrev (dOf 48) 54 [] (padBytes 80)
    | _ => framedRecWithPrev (dOf 49) 55 [] (padBytes 80)
  let keyOf (idx : Fin 29) : Key Bytes :=
    .ask (specStage idx).1 (specStage idx).2 (specBytes idx) (specPrev idx) (specExtra idx)
  have hparse : ∀ idx : Fin 29, parse (specBytes idx) = keyOf idx := by
    have hfr_eq (prev : Digest) (r : ℕ) (tag payload : Bytes) (t : Test) (slot : ℕ)
        (hsh : shape r = some (tag, payload.length)) (hr : r < 96)
        (h66 : 38 + tag.length + payload.length ≠ 66)
        (h194 : 38 + tag.length + payload.length ≠ 194)
        (h546 : 38 + tag.length + payload.length ≠ 546)
        (h2139 : 38 + tag.length + payload.length ≠ 2139)
        (hr4 : r ≠ 4) (hr33 : r ≠ 33) (hst : stageOf r = (t, slot)) :
        parse (framedRecWithPrev prev r tag payload) =
          .ask t slot (framedRecWithPrev prev r tag payload) prev 0 := by
      have h := parse_framedRecWithPrev prev r tag payload hsh hr h66 h194 h546 h2139
      dsimp only at h
      rw [hst, if_neg hr4, if_neg hr33] at h
      exact h
    intro idx
    fin_cases idx
    · exact (grammar_v2_prefixes_probe r21 0).2.2.2.2.1
    · exact (grammar_v2_prefixes_probe r21 (dOf 22)).2.2.2.2.2.2.1
    · exact hfr_eq _ 5 [0] [] .equality 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hfr_eq _ 15 [0] [] .mu 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hfr_eq _ 16 [2] (padBytes 20) .eta 0 (by rw [padBytes_length]; decide) (by decide) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by decide) (by decide) (by decide)
    · exact hfr_eq _ 17 [2] (padBytes 540) .masked 0 (by rw [padBytes_length]; decide) (by decide) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by decide) (by decide) (by decide)
    · exact hfr_eq _ 18 [2] (padBytes 540) .masked 1 (by rw [padBytes_length]; decide) (by decide) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by decide) (by decide) (by decide)
    · exact hfr_eq _ 19 [2] (padBytes 540) .masked 2 (by rw [padBytes_length]; decide) (by decide) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by decide) (by decide) (by decide)
    · exact hfr_eq _ 20 [2] (padBytes 540) .masked 3 (by rw [padBytes_length]; decide) (by decide) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by decide) (by decide) (by decide)
    · exact hfr_eq _ 21 [2] (padBytes 540) .masked 4 (by rw [padBytes_length]; decide) (by decide) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by decide) (by decide) (by decide)
    · exact hfr_eq _ 22 [2] (padBytes 540) .masked 5 (by rw [padBytes_length]; decide) (by decide) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by decide) (by decide) (by decide)
    · exact hfr_eq _ 23 [2] (padBytes 540) .masked 6 (by rw [padBytes_length]; decide) (by decide) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by decide) (by decide) (by decide)
    · exact hfr_eq _ 24 [2] (padBytes 540) .masked 7 (by rw [padBytes_length]; decide) (by decide) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by decide) (by decide) (by decide)
    · exact hfr_eq _ 25 [2] (padBytes 540) .masked 8 (by rw [padBytes_length]; decide) (by decide) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by decide) (by decide) (by decide)
    · exact hfr_eq _ 26 [2] (padBytes 540) .masked 9 (by rw [padBytes_length]; decide) (by decide) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by decide) (by decide) (by decide)
    · exact hfr_eq _ 27 [3] (padBytes 2400) .ood 0 (by rw [padBytes_length]; decide) (by decide) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by decide) (by decide) (by decide)
    · exact hfr_eq _ 30 [] (padBytes 1800) .affineBatch 0 (by rw [padBytes_length]; decide) (by decide) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by decide) (by decide) (by decide)
    · exact hfr_eq _ 31 [] (padBytes 40) .kappa 0 (by rw [padBytes_length]; decide) (by decide) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by decide) (by decide) (by decide)
    · exact hfr_eq _ 32 [] (padBytes 240) .fold₀ 0 (by rw [padBytes_length]; decide) (by decide) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by decide) (by decide) (by decide)
    · exact (grammar_v2_prefixes_probe r21 (dOf 40)).2.2.2.2.2.2.2.1
    · exact (grammar_v2_prefixes_probe r21 (dOf 41)).2.2.2.2.2.2.2.2.1
    · exact hfr_eq _ 35 [] [] .residual 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact (grammar_v2_prefixes_probe r21 (dOf 43)).2.2.2.2.2.2.2.2.2.1
    · exact (grammar_v2_prefixes_probe r21 (dOf 44)).2.2.2.2.2.2.2.2.2.2
    · exact hfr_eq _ 51 [] (padBytes 80) .finalRounds 1 (by rw [padBytes_length]; decide) (by decide) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by decide) (by decide) (by decide)
    · exact hfr_eq _ 52 [] (padBytes 80) .finalRounds 2 (by rw [padBytes_length]; decide) (by decide) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by decide) (by decide) (by decide)
    · exact hfr_eq _ 53 [] (padBytes 80) .finalRounds 3 (by rw [padBytes_length]; decide) (by decide) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by decide) (by decide) (by decide)
    · exact hfr_eq _ 54 [] (padBytes 80) .finalRounds 4 (by rw [padBytes_length]; decide) (by decide) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by decide) (by decide) (by decide)
    · exact hfr_eq _ 55 [] (padBytes 80) .finalRounds 5 (by rw [padBytes_length]; decide) (by decide) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by simp [padBytes_length]) (by decide) (by decide) (by decide)
  let logN : ℕ → Log Bytes P5R0 := Nat.rec baseLog (fun k prevLog =>
    if hk : k < 29 then (keyOf ⟨k, hk⟩, (dOf (22 + k), x0)) :: prevLog else prevLog)
  have hrefs_lt : ∀ idx : Fin 29, ∀ d ∈ refs (keyOf idx), d.val < 22 + idx.val := by
    have hrefs_ask (t : Test) (slot : ℕ) (x : Bytes) (a b : Digest) (m : ℕ)
        (ha : a.val < m) (hb : b.val < m) : ∀ d ∈ refs (.ask t slot x a b), d.val < m := by
      intro d hd
      simp only [refs, mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl <;> assumption
    have h0 : ∀ m, 0 < m → (0 : Digest).val < m := fun _ h => h
    have hdv : ∀ n m, n < 100 → n < m → (dOf n).val < m := fun n _ hn hm => by
      rw [dOf_val (by omega)]; exact hm
    intro ⟨n, hn⟩
    match n with
    | 0 => exact hrefs_ask _ _ _ _ _ _ (h0 _ (by dsimp only; omega)) (hdv 21 _ (by decide) (by dsimp only; omega))
    | 1 => exact hrefs_ask _ _ _ _ _ _ (hdv 22 _ (by decide) (by dsimp only; omega)) (hdv 21 _ (by decide) (by dsimp only; omega))
    | 2 => exact hrefs_ask _ _ _ _ _ _ (hdv 23 _ (by decide) (by dsimp only; omega)) (h0 _ (by dsimp only; omega))
    | 3 => exact hrefs_ask _ _ _ _ _ _ (hdv 24 _ (by decide) (by dsimp only; omega)) (h0 _ (by dsimp only; omega))
    | 4 => exact hrefs_ask _ _ _ _ _ _ (hdv 25 _ (by decide) (by dsimp only; omega)) (h0 _ (by dsimp only; omega))
    | 5 => exact hrefs_ask _ _ _ _ _ _ (hdv 26 _ (by decide) (by dsimp only; omega)) (h0 _ (by dsimp only; omega))
    | 6 => exact hrefs_ask _ _ _ _ _ _ (hdv 27 _ (by decide) (by dsimp only; omega)) (h0 _ (by dsimp only; omega))
    | 7 => exact hrefs_ask _ _ _ _ _ _ (hdv 28 _ (by decide) (by dsimp only; omega)) (h0 _ (by dsimp only; omega))
    | 8 => exact hrefs_ask _ _ _ _ _ _ (hdv 29 _ (by decide) (by dsimp only; omega)) (h0 _ (by dsimp only; omega))
    | 9 => exact hrefs_ask _ _ _ _ _ _ (hdv 30 _ (by decide) (by dsimp only; omega)) (h0 _ (by dsimp only; omega))
    | 10 => exact hrefs_ask _ _ _ _ _ _ (hdv 31 _ (by decide) (by dsimp only; omega)) (h0 _ (by dsimp only; omega))
    | 11 => exact hrefs_ask _ _ _ _ _ _ (hdv 32 _ (by decide) (by dsimp only; omega)) (h0 _ (by dsimp only; omega))
    | 12 => exact hrefs_ask _ _ _ _ _ _ (hdv 33 _ (by decide) (by dsimp only; omega)) (h0 _ (by dsimp only; omega))
    | 13 => exact hrefs_ask _ _ _ _ _ _ (hdv 34 _ (by decide) (by dsimp only; omega)) (h0 _ (by dsimp only; omega))
    | 14 => exact hrefs_ask _ _ _ _ _ _ (hdv 35 _ (by decide) (by dsimp only; omega)) (h0 _ (by dsimp only; omega))
    | 15 => exact hrefs_ask _ _ _ _ _ _ (hdv 36 _ (by decide) (by dsimp only; omega)) (h0 _ (by dsimp only; omega))
    | 16 => exact hrefs_ask _ _ _ _ _ _ (hdv 37 _ (by decide) (by dsimp only; omega)) (h0 _ (by dsimp only; omega))
    | 17 => exact hrefs_ask _ _ _ _ _ _ (hdv 38 _ (by decide) (by dsimp only; omega)) (h0 _ (by dsimp only; omega))
    | 18 => exact hrefs_ask _ _ _ _ _ _ (hdv 39 _ (by decide) (by dsimp only; omega)) (h0 _ (by dsimp only; omega))
    | 19 => exact hrefs_ask _ _ _ _ _ _ (hdv 40 _ (by decide) (by dsimp only; omega)) (hdv 21 _ (by decide) (by dsimp only; omega))
    | 20 => exact hrefs_ask _ _ _ _ _ _ (hdv 41 _ (by decide) (by dsimp only; omega)) (h0 _ (by dsimp only; omega))
    | 21 => exact hrefs_ask _ _ _ _ _ _ (hdv 42 _ (by decide) (by dsimp only; omega)) (h0 _ (by dsimp only; omega))
    | 22 => exact hrefs_ask _ _ _ _ _ _ (hdv 43 _ (by decide) (by dsimp only; omega)) (h0 _ (by dsimp only; omega))
    | 23 => exact hrefs_ask _ _ _ _ _ _ (hdv 44 _ (by decide) (by dsimp only; omega)) (h0 _ (by dsimp only; omega))
    | 24 => exact hrefs_ask _ _ _ _ _ _ (hdv 45 _ (by decide) (by dsimp only; omega)) (h0 _ (by dsimp only; omega))
    | 25 => exact hrefs_ask _ _ _ _ _ _ (hdv 46 _ (by decide) (by dsimp only; omega)) (h0 _ (by dsimp only; omega))
    | 26 => exact hrefs_ask _ _ _ _ _ _ (hdv 47 _ (by decide) (by dsimp only; omega)) (h0 _ (by dsimp only; omega))
    | 27 => exact hrefs_ask _ _ _ _ _ _ (hdv 48 _ (by decide) (by dsimp only; omega)) (h0 _ (by dsimp only; omega))
    | 28 => exact hrefs_ask _ _ _ _ _ _ (hdv 49 _ (by decide) (by dsimp only; omega)) (h0 _ (by dsimp only; omega))
    | _ + 29 => omega
  have hlog_step : ∀ k (hk : k < 29),
      logN (k + 1) = (keyOf ⟨k, hk⟩, (dOf (22 + k), x0)) :: logN k := by
    intro k hk; simp [logN, hk]
  have hlog_marked : ∀ k ≤ 29, ∀ d ∈ marked (logN k), d.val ≤ 21 + k := by
    intro k hk
    induction k with
    | zero => exact mLog_marked_le x0 21 (by decide)
    | succ k ih =>
      intro d hd
      have hlt : k < 29 := by omega
      rw [hlog_step k hlt] at hd
      simp only [marked, mem_insert, mem_union] at hd
      rcases hd with rfl | h | h
      · rw [dOf_val (by omega)]; omega
      · have := hrefs_lt ⟨k, hlt⟩ d h; dsimp only at this; omega
      · have := ih (by omega) d h; omega
  have hlog_clean : ∀ k ≤ 29, Clean (fun _ _ _ => False) (logN k) := by
    intro k hk
    induction k with
    | zero => exact mLog_clean x0 21 (by decide)
    | succ k ih =>
      have hlt : k < 29 := by omega
      rw [hlog_step k hlt]
      refine ⟨ih (by omega), ?_, False.elim⟩
      intro hmem
      simp only [refs, mem_union] at hmem
      rcases hmem with h | h
      · have := hrefs_lt ⟨k, hlt⟩ _ h; dsimp only at this; rw [dOf_val (by omega)] at this; omega
      · have := hlog_marked k (by omega) _ h; rw [dOf_val (by omega)] at this; omega
  let lFull := logN 29
  have hAt : ∀ idx : Fin 29, At lFull (logN idx.val) (keyOf idx) (dOf (22 + idx.val), x0) := by
    intro idx
    suffices ∀ m, idx.val + 1 ≤ m → m ≤ 29 →
        At (logN m) (logN idx.val) (keyOf idx) (dOf (22 + idx.val), x0) from
      this 29 idx.isLt le_rfl
    intro m hle hm
    induction m, hle using Nat.le_induction with
    | base =>
      refine ⟨[], ?_⟩
      exact hlog_step idx.val idx.isLt
    | succ m hle ih =>
      obtain ⟨extra, hextra⟩ := ih (by omega)
      have hlt : m < 29 := by omega
      refine ⟨(keyOf ⟨m, hlt⟩, (dOf (22 + m), x0)) :: extra, ?_⟩
      rw [hlog_step m hlt, hextra]; rfl
  let cellOf (idx : Fin 29) : Cell P5R0 :=
    ⟨logN idx.val, keyOf idx, (dOf (22 + idx.val), x0)⟩
  let pathOf : ℕ → List (Cell P5R0) :=
    Nat.rec [] (fun k prev => if hk : k < 29 then cellOf ⟨k, hk⟩ :: prev else [])
  have hpath_step : ∀ k (hk : k < 29), pathOf (k + 1) = cellOf ⟨k, hk⟩ :: pathOf k := by
    intro k hk; simp [pathOf, hk]
  have hpath_len : ∀ k ≤ 29, (pathOf k).length = k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hpath_step k (by omega), List.length_cons, ih (by omega)]
  have hLinked : ∀ idx : Fin 29, Linked lFull (keyOf idx) (pathOf idx.val) := by
    intro idx
    rcases idx with ⟨k, hk⟩
    induction k with
    | zero => exact Linked.start rfl
    | succ k ih =>
      have hk' : k < 29 := by omega
      have hprev : previousState (keyOf ⟨k + 1, hk⟩) = some (dOf (22 + k)) := by
        have : k < 28 := by omega
        interval_cases k <;> rfl
      have hprev_eq : specPrev ⟨k + 1, hk⟩ = dOf (22 + k) := rfl
      have href : dOf (22 + k) ∈ refs (keyOf ⟨k + 1, hk⟩) := by
        rw [← hprev_eq]
        exact Finset.mem_insert_self _ _
      rw [hpath_step k hk']
      exact Linked.step hprev href (hAt ⟨k, hk'⟩) (ih hk')
  let absOf (idx : Fin 29) : Absorption P5R0 :=
    ⟨logN idx.val, pathOf idx.val, specBytes idx, specPrev idx, specExtra idx,
     (dOf (22 + idx.val), x0)⟩
  let idxOf : Test → ℕ → Fin 29
    | .copy, _ => ⟨0, by decide⟩
    | .theta, _ => ⟨1, by decide⟩
    | .equality, _ => ⟨2, by decide⟩
    | .mu, _ => ⟨3, by decide⟩
    | .eta, _ => ⟨4, by decide⟩
    | .masked, j => if hj : j < 10 then ⟨5 + j, by omega⟩ else ⟨5, by decide⟩
    | .ood, _ => ⟨15, by decide⟩
    | .affineBatch, _ => ⟨16, by decide⟩
    | .kappa, _ => ⟨17, by decide⟩
    | .fold₀, _ => ⟨18, by decide⟩
    | .fold₁, _ => ⟨19, by decide⟩
    | .queries, _ => ⟨20, by decide⟩
    | .residual, _ => ⟨21, by decide⟩
    | .finalBatch, _ => ⟨22, by decide⟩
    | .finalRounds, j => if hj : j < 6 then ⟨23 + j, by omega⟩ else ⟨23, by decide⟩
  let calls : PathData P5R0 := fun i j => absOf (idxOf i j)
  let mkRoot (idx : Fin 29) : Root Bytes P5R0 :=
    ⟨logN idx.val, specPrev idx, r21, specBytes idx, (dOf (22 + idx.val), x0)⟩
  let uRoots : Roots Bytes P5R0 := ⟨mkRoot ⟨0, by decide⟩, mkRoot ⟨1, by decide⟩, mkRoot ⟨19, by decide⟩⟩
  let uLeaves : Leaves Bytes := ⟨fun _ => p5Layout.zero, fun _ => p5Layout.zero, fun _ => p5Layout.zero⟩
  let uMsg : Messages M F G :=
    { base := 0, mask := 0, helpers := 0, V := 0, final := 0, total := 0,
      semantic := fun _ => ⟨0, by simp⟩, answers := 0, inactive := 0,
      first := ⟨0, by simp⟩, second := ⟨0, by simp⟩, certificate := fun _ => ⟨0, by simp⟩ }
  let u : Submission probeGeometry Bytes P5R0 := ⟨p4Air, p4Relation, Equiv.refl IOP.Row, w0, uRoots, uLeaves, uMsg⟩
  have hlog_ext : ∀ k ≤ 29, ∃ extra, logN k = extra ++ baseLog := by
    intro k hk
    induction k with
    | zero => exact ⟨[], rfl⟩
    | succ k ih =>
      obtain ⟨extra, hex⟩ := ih (by omega)
      refine ⟨(keyOf ⟨k, by omega⟩, (dOf (22 + k), x0)) :: extra, ?_⟩
      rw [hlog_step k (by omega), hex]; rfl
  have hPaths : Paths probeGeometry Record.excluded u.w p5Layout u.roots u.leaves lFull := by
    obtain ⟨extra, hex⟩ := hlog_ext 29 le_rfl
    refine ⟨?_, ?_, ?_, fun k => ?_⟩
    · exact hAt ⟨0, by decide⟩
    · exact hAt ⟨1, by decide⟩
    · exact hAt ⟨19, by decide⟩
    · exact ⟨by change Opens (logN 29) _ _ _; rw [hex]; exact opens_append _ _ _ _ _ (mLog_opens x0 21 _ (p5Layout.height _)),
             by change Opens (logN 29) _ _ _; rw [hex]; exact opens_append _ _ _ _ _ (mLog_opens x0 21 _ (p5Layout.height _)),
             by change Opens (logN 29) _ _ _; rw [hex]; exact opens_append _ _ _ _ _ (mLog_opens x0 21 _ (p5Layout.foldedHeight _))⟩
  have hrec : ∀ (k : ℕ) (hk : k ≤ 29) (t : Test) (idx : Fin 29),
      idx.val < k →
      (specStage idx).1 = t ∧ (specStage idx).2 = 0 →
      (∀ m : Fin 29, idx.val < m.val → m.val < k → ¬ ((specStage m).1 = t ∧ (specStage m).2 = 0)) →
      recordedAt t (pathOf k) = some (cellOf idx) := by
    intro k hk t idx hilt hmatch hnone
    induction k with
    | zero => omega
    | succ k ih =>
      have hk' : k < 29 := by omega
      rw [hpath_step k hk']
      unfold recordedAt
      rw [List.find?_cons]
      by_cases he : k = idx.val
      · subst he
        have hEq : (⟨idx.val, hk'⟩ : Fin 29) = idx := Fin.ext rfl
        rw [hEq]
        simp only [cellOf, keyOf, hmatch.1, hmatch.2, decide_true]
      · have hgt : idx.val < k := by omega
        have hnot := hnone ⟨k, hk'⟩ hgt (Nat.lt_succ_self k)
        split
        · rename_i htrue
          exfalso
          simp only [cellOf, keyOf] at htrue
          cases hslot : (specStage ⟨k, hk'⟩).2 with
          | zero =>
            rw [hslot] at htrue
            exact hnot ⟨(of_decide_eq_true htrue).symm, hslot⟩
          | succ _ =>
            rw [hslot] at htrue
            cases htrue
        · exact ih (by omega) hgt (fun m hm1 hm2 => hnone m hm1 (Nat.lt_succ_of_lt hm2))
  have hStageUniq := p5SpecStage_uniq
  have hWire : Wire probeGeometry p5Sample (fun _ _ => 0) lFull u calls := by
    have hPres : ∀ idx : Fin 29, Present lFull (absOf idx) (specStage idx).1 (specStage idx).2 := fun idx =>
      ⟨hparse idx, hAt idx, hLinked idx, by rw [hpath_len idx.val idx.isLt.le]; omega⟩
    have hPresAt : ∀ (i : Test) (idx : Fin 29),
        idxOf i 0 = idx → (specStage idx).1 = i → (specStage idx).2 = 0 →
        Present lFull (calls i 0) i 0 := by
      intro i idx h1 h2 h3
      simpa only [calls, h1, h2, h3] using hPres idx
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hm hf
      cases i
      · exact ⟨hPresAt .copy ⟨0, by decide⟩ rfl rfl rfl, hw0 .copy⟩
      · exact ⟨hPresAt .theta ⟨1, by decide⟩ rfl rfl rfl, hw0 .theta⟩
      · exact ⟨hPresAt .equality ⟨2, by decide⟩ rfl rfl rfl, hw0 .equality⟩
      · exact ⟨hPresAt .mu ⟨3, by decide⟩ rfl rfl rfl, hw0 .mu⟩
      · exact ⟨hPresAt .eta ⟨4, by decide⟩ rfl rfl rfl, hw0 .eta⟩
      · exact (hm rfl).elim
      · exact ⟨hPresAt .ood ⟨15, by decide⟩ rfl rfl rfl, hw0 .ood⟩
      · exact ⟨hPresAt .affineBatch ⟨16, by decide⟩ rfl rfl rfl, hw0 .affineBatch⟩
      · exact ⟨hPresAt .kappa ⟨17, by decide⟩ rfl rfl rfl, hw0 .kappa⟩
      · exact ⟨hPresAt .fold₀ ⟨18, by decide⟩ rfl rfl rfl, hw0 .fold₀⟩
      · exact ⟨hPresAt .fold₁ ⟨19, by decide⟩ rfl rfl rfl, hw0 .fold₁⟩
      · exact ⟨hPresAt .queries ⟨20, by decide⟩ rfl rfl rfl, hw0 .queries⟩
      · exact ⟨hPresAt .residual ⟨21, by decide⟩ rfl rfl rfl, hw0 .residual⟩
      · exact ⟨hPresAt .finalBatch ⟨22, by decide⟩ rfl rfl rfl, hw0 .finalBatch⟩
      · exact (hf rfl).elim
    · intro j
      have hj : j.val < 10 := j.isLt
      have hidx : idxOf .masked j.val = ⟨5 + j.val, by omega⟩ := dif_pos hj
      have hspec : (specStage ⟨5 + j.val, by omega⟩).1 = .masked ∧
          (specStage ⟨5 + j.val, by omega⟩).2 = j.val := by
        fin_cases j <;> exact ⟨rfl, rfl⟩
      refine ⟨?_, w0 .masked, hw0 .masked, rfl⟩
      simpa only [calls, hidx, hspec.1, hspec.2] using hPres ⟨5 + j.val, by omega⟩
    · intro j
      have hj : j.val < 6 := j.isLt
      have hidx : idxOf .finalRounds j.val = ⟨23 + j.val, by omega⟩ := dif_pos hj
      have hspec : (specStage ⟨23 + j.val, by omega⟩).1 = .finalRounds ∧
          (specStage ⟨23 + j.val, by omega⟩).2 = j.val := by
        fin_cases j <;> exact ⟨rfl, rfl⟩
      refine ⟨?_, w0 .finalRounds, hw0 .finalRounds, rfl⟩
      simpa only [calls, hidx, hspec.1, hspec.2] using hPres ⟨23 + j.val, by omega⟩
    · rintro i (rfl | rfl | rfl | rfl)
      · refine ⟨?_, ?_⟩
        · exact hrec 15 (by decide) .copy ⟨0, by decide⟩ (by decide) ⟨rfl, rfl⟩
            (fun m hm1 _ ⟨h1, h2⟩ => by have := (hStageUniq m .copy h1 h2).1 rfl; dsimp only at hm1; omega)
        · exact hrec 15 (by decide) .theta ⟨1, by decide⟩ (by decide) ⟨rfl, rfl⟩
            (fun m hm1 _ ⟨h1, h2⟩ => by have := (hStageUniq m .theta h1 h2).2.1 rfl; dsimp only at hm1; omega)
      · refine ⟨?_, ?_⟩
        · exact hrec 16 (by decide) .copy ⟨0, by decide⟩ (by decide) ⟨rfl, rfl⟩
            (fun m hm1 _ ⟨h1, h2⟩ => by have := (hStageUniq m .copy h1 h2).1 rfl; dsimp only at hm1; omega)
        · exact hrec 16 (by decide) .theta ⟨1, by decide⟩ (by decide) ⟨rfl, rfl⟩
            (fun m hm1 _ ⟨h1, h2⟩ => by have := (hStageUniq m .theta h1 h2).2.1 rfl; dsimp only at hm1; omega)
      · refine ⟨?_, ?_⟩
        · exact hrec 18 (by decide) .copy ⟨0, by decide⟩ (by decide) ⟨rfl, rfl⟩
            (fun m hm1 _ ⟨h1, h2⟩ => by have := (hStageUniq m .copy h1 h2).1 rfl; dsimp only at hm1; omega)
        · exact hrec 18 (by decide) .theta ⟨1, by decide⟩ (by decide) ⟨rfl, rfl⟩
            (fun m hm1 _ ⟨h1, h2⟩ => by have := (hStageUniq m .theta h1 h2).2.1 rfl; dsimp only at hm1; omega)
      · refine ⟨?_, ?_⟩
        · exact hrec 20 (by decide) .copy ⟨0, by decide⟩ (by decide) ⟨rfl, rfl⟩
            (fun m hm1 _ ⟨h1, h2⟩ => by have := (hStageUniq m .copy h1 h2).1 rfl; dsimp only at hm1; omega)
        · exact hrec 20 (by decide) .theta ⟨1, by decide⟩ (by decide) ⟨rfl, rfl⟩
            (fun m hm1 _ ⟨h1, h2⟩ => by have := (hStageUniq m .theta h1 h2).2.1 rfl; dsimp only at hm1; omega)
    · exact hrec 20 (by decide) .fold₁ ⟨19, by decide⟩ (by decide) ⟨rfl, rfl⟩
        (fun m hm1 hm2 => by dsimp only at hm1; omega)
    · exact ⟨rfl, rfl⟩
    · exact hrec 18 (by decide) .affineBatch ⟨16, by decide⟩ (by decide) ⟨rfl, rfl⟩
        (fun m hm1 _ ⟨h1, h2⟩ => by have := (hStageUniq m .affineBatch h1 h2).2.2.1 rfl; dsimp only at hm1; omega)
    · refine ⟨?_, ?_, ?_⟩
      · exact hrec 20 (by decide) .affineBatch ⟨16, by decide⟩ (by decide) ⟨rfl, rfl⟩
          (fun m hm1 _ ⟨h1, h2⟩ => by have := (hStageUniq m .affineBatch h1 h2).2.2.1 rfl; dsimp only at hm1; omega)
      · exact hrec 20 (by decide) .fold₀ ⟨18, by decide⟩ (by decide) ⟨rfl, rfl⟩
          (fun m hm1 _ ⟨h1, h2⟩ => by have := (hStageUniq m .fold₀ h1 h2).2.2.2 rfl; dsimp only at hm1; omega)
      · exact hrec 20 (by decide) .fold₁ ⟨19, by decide⟩ (by decide) ⟨rfl, rfl⟩
          (fun m hm1 hm2 => by dsimp only at hm1; omega)
    · rfl
  exact ⟨lFull, u, calls, hlog_clean 29 le_rfl, hPaths, hWire,
    decodeWire probeGeometry p5Layout p5Sample (fun _ _ => 0) p5Aux lFull u calls hWire⟩

end F5Probes

/-! ### Part 2: F8 & F9 Joint Satisfiability of `V2.ZK.Hybrid.Lazy.joint` and Diagnostics -/

section ZKP5Probes

open PMF LinearMap Module V2.ZK V2.ZK.Honest V2.ZK.Hybrid V2.ZK.Hybrid.Lazy

private def truncMap (K : Type) [Field K] (n m k : ℕ) (hkn : k ≤ n) (_hkm : k ≤ m) :
    V K n →ₗ[K] V K m where
  toFun v i := if h : i.val < k then v ⟨i.val, lt_of_lt_of_le h hkn⟩ else 0
  map_add' x y := by ext i; by_cases h : i.val < k <;> simp [h]
  map_smul' c x := by ext i; by_cases h : i.val < k <;> simp [h]

private lemma finrank_range_truncMap (K : Type) [Field K] (n m k : ℕ)
    (hkn : k ≤ n) (hkm : k ≤ m) :
    finrank K (LinearMap.range (truncMap K n m k hkn hkm)) = k := by
  let f : V K k →ₗ[K] V K m :=
    { toFun := fun v i => if h : i.val < k then v ⟨i.val, h⟩ else 0
      map_add' := fun x y => by ext i; by_cases h : i.val < k <;> simp [h]
      map_smul' := fun c x => by ext i; by_cases h : i.val < k <;> simp [h] }
  have hrange : LinearMap.range (truncMap K n m k hkn hkm) = LinearMap.range f := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      refine ⟨fun j => x ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩, ?_⟩
      ext i; by_cases h : i.val < k <;> simp [truncMap, f, h]
    · rintro y ⟨x, rfl⟩
      refine ⟨fun j => if h : j.val < k then x ⟨j.val, h⟩ else 0, ?_⟩
      ext i; by_cases h : i.val < k <;> simp [truncMap, f, h]
  have hinj : Function.Injective f := by
    intro x y hxy
    ext j
    have hj := congrFun hxy ⟨j.val, lt_of_lt_of_le j.isLt hkm⟩
    simpa [f, j.isLt] using hj
  rw [hrange, finrank_range_of_inj hinj]
  simp [V]

private lemma finrank_F_G : finrank F G = 2 := by
  have hne : quadratic F ≠ 0 := field_tower.1.ne_zero
  rw [(AdjoinRoot.powerBasis hne).finrank, AdjoinRoot.powerBasis_dim,
    quadratic, natDegree_sub_C, natDegree_X_pow]

private def gToF2 : G ≃ₗ[F] (Fin 2 → F) :=
  (AdjoinRoot.powerBasis field_tower.1.ne_zero).basis.equivFun.trans
    (LinearEquiv.funCongrLeft F F (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_fin, AdjoinRoot.powerBasis_dim, quadratic, natDegree_sub_C, natDegree_X_pow])))

private def rowEquiv5 : IOP.Row ≃ Fin 1024 :=
  Fintype.equivFinOfCardEq (by simp [IOP.Row, IOP.Mid, IOP.Tail, IOP.Lane])

private def p5Full : Witness M →ₗ[M] Base M where
  toFun w col j := w col (rowEquiv5.symm ⟨j.val, by omega⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def p5Free : V M 8250 →ₗ[M] Witness M where
  toFun x col r :=
    if h : (rowEquiv5 r).val < 119 then
      x ⟨col.val * 119 + (rowEquiv5 r).val, by omega⟩
    else 0
  map_add' x y := by ext col r; by_cases h : (rowEquiv5 r).val < 119 <;> simp [h]
  map_smul' c x := by ext col r; by_cases h : (rowEquiv5 r).val < 119 <;> simp [h]

/-- Full-rank `Blocks F` with exact V2 dimensions `(509, 510, 510)` where coordinate `270`
    (in `ker positive`) maps to slot `509` of `V F 600`. -/
private def p5Blocks : Blocks F where
  spare := truncMap F 2378 600 509 (by decide) (by decide)
  selected :=
    { toFun := fun v i => if i.val = 509 then v ⟨270, by decide⟩ else 0
      map_add' := fun x y => by ext i; by_cases h : i.val = 509 <;> simp [h]
      map_smul' := fun c x => by ext i; by_cases h : i.val = 509 <;> simp [h] }
  active := 0

private def p5ZeroBlocks : Blocks F where
  spare := 0
  selected := 0
  active := 0

private def p5AirZK : Relation M F where
  lanes w _ _ := algebraMap M F (w 1 (rowEquiv5.symm ⟨0, by decide⟩))
  copies _ _ := 0

private def p5Triple : Fin 3 ↪ Outside Record.excluded := by
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  unfold Outside
  rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe,
    Record.excluded_size, ← Nat.card_eq_fintype_card, card_f]
  have h : 3 ≤ p := by unfold p; omega
  have h' := pow_le_pow_right₀ prime_p.one_lt.le (by decide : 2 ≤ 5)
  apply Nat.le_sub_of_add_le; nlinarith

private def p5GoodTape : Honest.Tape M F Record.excluded where
  circle := some p5Triple
  scan := some (Classical.arbitrary _)
  full := p5Full
  free := p5Free
  joint := p5Blocks
  balance := 0

private def p5BadTape : Honest.Tape M F Record.excluded where
  circle := some p5Triple
  scan := some (Classical.arbitrary _)
  full := p5Full
  free := p5Free
  joint := p5ZeroBlocks
  balance := 0

private def p5Minors : Minors p5GoodTape G :=
  let Hmap := truncMap G 817 254 209 (by decide) (by decide)
  let allowedSub : Submodule G (V G 254) := LinearMap.range Hmap
  let Dmap := truncMap F 744 416 319 (by decide) (by decide)
  let allDmap := truncMap F 1024 416 320 (by decide) (by decide)
  let Tmap : V F 416 →ₗ[F] F := LinearMap.proj (⟨319, by decide⟩ : Fin 416)
  let Wmap : V F 416 →ₗ[F] V F 91 := truncMap F 416 91 91 (by decide) (by decide)
  let embedMap : (allowedSub × V F 91) →ₗ[F] V F 600 :=
    { toFun := fun p i =>
        if h : i.val < 418 then
          gToF2 (p.1.val ⟨i.val / 2, by omega⟩) ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
        else if h2 : i.val < 509 then
          p.2 ⟨i.val - 418, by omega⟩
        else 0
      map_add' := fun x y => by
        ext i; by_cases h : i.val < 418
        · simp [h, map_add]
        · by_cases h2 : i.val < 509 <;> simp [h, h2]
      map_smul' := fun c x => by
        ext i; by_cases h : i.val < 418
        · simp only [h, ↓reduceDIte, Prod.smul_fst, Submodule.coe_smul_of_tower,
            Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          exact congrFun (map_smul gToF2 c (x.1.val ⟨i.val / 2, by omega⟩))
            ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
        · by_cases h2 : i.val < 509 <;> simp [h, h2] }
  let totalMap : V F 600 →ₗ[F] F := LinearMap.proj (⟨509, by decide⟩ : Fin 600)
  { degree := finrank_F_G
    circle := by simp [p5GoodTape]
    scan := by simp [p5GoodTape]
    A := fun _ => truncMap M 221 119 119 (by decide) (by decide)
    traceRank := fun _ => finrank_range_truncMap M 221 119 119 (by decide) (by decide)
    common := fun x => by
      refine ⟨fun idx =>
        if h : idx.val < 27 * 119 then
          x ⟨idx.val / 119, by omega⟩ ⟨idx.val % 119, by omega⟩
        else 0, ?_⟩
      ext col j
      simp only [Tape.pub, p5GoodTape, LinearMap.comp_apply, p5Full, p5Free,
        LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply, j.isLt, ↓reduceDIte, truncMap]
      have hlt : col.val * 119 + j.val < 27 * 119 := by omega
      rw [dif_pos hlt]
      have hc : (⟨(col.val * 119 + j.val) / 119, by omega⟩ : Fin 27) = col :=
        Fin.ext (by dsimp only; omega)
      have hj : (⟨(col.val * 119 + j.val) % 119, by omega⟩ : Fin 221) = ⟨j.val, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hc, hj]
    H := Hmap
    allowed := allowedSub
    equations := le_rfl
    helperRank := finrank_range_truncMap G 817 254 209 (by decide) (by decide)
    constraints := (finrank_range_truncMap G 817 254 209 (by decide) (by decide)).le
    D := Dmap
    allD := allDmap
    T := Tmap
    sub := by
      rintro y ⟨x, rfl⟩
      refine ⟨fun i => if h : i.val < 319 then x ⟨i.val, by omega⟩ else 0, ?_⟩
      ext i; by_cases h : i.val < 319
      · have h2 : i.val < 320 := by omega
        simp [Dmap, allDmap, truncMap, h, h2]
      · by_cases h2 : i.val < 320 <;> simp [Dmap, allDmap, truncMap, h, h2]
    zero := by
      rintro y ⟨x, rfl⟩
      change Dmap x ⟨319, by decide⟩ = 0
      simp [Dmap, truncMap]
    unit := ⟨allDmap (fun _ => 1), ⟨fun _ => 1, rfl⟩, by
      change allDmap (fun _ => 1) ⟨319, by decide⟩ ≠ 0
      simp [allDmap, truncMap]⟩
    spareRank := finrank_range_truncMap F 744 416 319 (by decide) (by decide)
    fullBound := (finrank_range_truncMap F 1024 416 320 (by decide) (by decide)).le
    W := Wmap
    project := fun y => by
      let v : V F 416 := fun i => if h : i.val < 91 then y ⟨i.val, h⟩ else 0
      refine ⟨v, ⟨?_, ?_⟩, ?_⟩
      · refine ⟨fun i => if h : i.val < 91 then y ⟨i.val, h⟩ else 0, ?_⟩
        ext i; by_cases h : i.val < 91
        · have h2 : i.val < 320 := by omega
          simp [v, allDmap, truncMap, h, h2]
        · by_cases h2 : i.val < 320 <;> simp [v, allDmap, truncMap, h, h2]
      · change v ⟨319, by decide⟩ = 0; simp [v]
      · ext i; simp [v, Wmap, truncMap, i.isLt]
    embed := embedMap
    inj := by
      intro x y hxy
      apply Prod.ext
      · apply Subtype.ext; ext j
        by_cases hj : j.val < 209
        · apply gToF2.injective; ext b
          have hi : 2 * j.val + b.val < 418 := by omega
          have he := congrFun hxy ⟨2 * j.val + b.val, by omega⟩
          simp only [embedMap, LinearMap.coe_mk, AddHom.coe_mk, hi, ↓reduceDIte] at he
          have hj_eq : (⟨(2 * j.val + b.val) / 2, by omega⟩ : Fin 254) = j := by
            have := b.isLt; exact Fin.ext (by dsimp only; omega)
          have hb_eq : (⟨(2 * j.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = b := by
            have := b.isLt; exact Fin.ext (by dsimp only; omega)
          rw [hj_eq, hb_eq] at he; exact he
        · obtain ⟨ax, hax⟩ := x.1.property
          obtain ⟨ay, hay⟩ := y.1.property
          rw [← hax, ← hay]; simp [Hmap, truncMap, hj]
      · ext j
        have hi1 : ¬ (418 + j.val < 418) := by omega
        have hi2 : 418 + j.val < 509 := by omega
        have he := congrFun hxy ⟨418 + j.val, by omega⟩
        simp only [embedMap, LinearMap.coe_mk, AddHom.coe_mk, hi1, ↓reduceDIte, hi2] at he
        have hj_eq : (⟨418 + j.val - 418, by omega⟩ : Fin 91) = j := Fin.ext (by dsimp only; omega)
        rw [hj_eq] at he; exact he
    lift := fun _ d z _ => by
      refine ⟨fun j => if h : j.val < 509 then embedMap (z, Wmap (Dmap d)) ⟨j.val, by omega⟩ else 0, ?_⟩
      ext i
      by_cases h : i.val < 509
      · simp [p5GoodTape, p5Blocks, truncMap, h]
      · have h1 : ¬ i.val < 418 := by omega
        simp [p5GoodTape, p5Blocks, truncMap, embedMap, h, h1]
    total := totalMap
    vanishes := by
      rintro y ⟨x, rfl⟩
      change p5Blocks.spare x ⟨509, by decide⟩ = 0
      simp [p5Blocks, truncMap]
    selected := ⟨p5Blocks.random (0, fun _ => 1), ⟨(0, fun _ => 1), rfl⟩, by
      change (p5Blocks.spare 0 + p5Blocks.selected (fun _ => 1)) ⟨509, by decide⟩ ≠ 0
      simp [p5Blocks, truncMap]⟩
    upper := by
      have hle : LinearMap.range p5GoodTape.joint.whole ≤
          LinearMap.range (truncMap F 600 600 510 (by decide) (by decide)) := by
        rintro y ⟨⟨⟨s, sel⟩, act⟩, rfl⟩
        refine ⟨p5Blocks.spare s + p5Blocks.selected sel, ?_⟩
        ext i
        change (if h : i.val < 510 then (p5Blocks.spare s + p5Blocks.selected sel) ⟨i.val, _⟩ else 0) =
          (p5Blocks.spare s + p5Blocks.selected sel + 0) i
        rw [add_zero]
        by_cases h509 : i.val < 509
        · simp [show i.val < 510 by omega, p5Blocks, truncMap, h509]
        · by_cases heq : i.val = 509
          · simp [heq, p5Blocks, truncMap]
          · have h510 : ¬ i.val < 510 := by omega
            simp [h510, h509, heq, p5Blocks, truncMap]
      exact (Submodule.finrank_mono hle).trans
        (finrank_range_truncMap F 600 600 510 (by decide) (by decide)).le }

private def jHelper : Fin 4 ↪ Fin 5 :=
  ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩

private def kEta : Fin 5 := ⟨4, by decide⟩

private def p5BadCond (r : {i : Fin 5 // i ≠ kEta} → Digest) : Prop :=
  let v (i : Fin 4) : F :=
    reduce p5DecodeF (r ⟨jHelper i, by intro h; have := congrArg Fin.val h; dsimp [jHelper, kEta] at this; omega⟩)
  v 0 * v 3 = v 1 * v 2 ∨ v 0 = 0 ∨ v 1 = 0

/-- Non-constant `setup` on `{i : Fin 5 // i ≠ 4} → Digest`: returns the full-rank V2
    `Minors` tape off the singular determinant / degree-1 screen roots, and returns the
    failing zero-`Blocks` tape on them (so `guard` genuinely retries on bad draws). -/
private def p5Setup (r : {i : Fin 5 // i ≠ kEta} → Digest) : Honest.Tape M F Record.excluded :=
  if p5BadCond r then p5BadTape else p5GoodTape

private lemma reduceM_prob_le (c : M) :
    V2.Sound.prob (V2.Sound.event fun d : Digest => (d.val : M) = c) ≤
      (⌈(radix : ℚ) / p⌉₊ : ℚ) / radix := by
  have hcard : (V2.Sound.event fun d : Digest => (d.val : M) = c).card ≤ ⌈(radix : ℚ) / p⌉₊ := by
    have hsub : (V2.Sound.event fun d : Digest => (d.val : M) = c) ⊆
        (Finset.range ⌈(radix : ℚ) / p⌉₊).image
          (fun q => ⟨(q * p + c.val) % radix, Nat.mod_lt _ (NeZero.pos _)⟩) := by
      intro d hd
      rw [V2.Sound.occurs] at hd
      have hmod : d.val % p = c.val := by
        have := congrArg ZMod.val hd
        simpa [ZMod.val_natCast] using this
      refine Finset.mem_image.mpr ⟨d.val / p, Finset.mem_range.mpr ?_, ?_⟩
      · have hp_pos : (0 : ℚ) < p := by exact_mod_cast prime_p.pos
        have hlt : ((d.val / p : ℕ) : ℚ) < (radix : ℚ) / p := by
          rw [lt_div_iff₀ hp_pos]
          have hle : d.val / p * p ≤ d.val := Nat.div_mul_le_self d.val p
          exact_mod_cast lt_of_le_of_lt hle d.isLt
        exact_mod_cast lt_of_lt_of_le hlt (Nat.le_ceil _)
      · apply Fin.ext
        have heq : d.val / p * p + c.val = d.val := by
          rw [← hmod, mul_comm]; exact Nat.div_add_mod d.val p
        simp only [heq, Nat.mod_eq_of_lt d.isLt]
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (by simp)
  unfold V2.Sound.prob
  rw [Fintype.card_fin]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

private lemma ceil_p_le_density :
    ((⌈(radix : ℚ) / p⌉₊ : ℚ) / radix) ≤ (Rate.density : ℚ) / V2.Sound.base := by
  have hp_eq : (p : ℚ) = V2.Sound.base := by unfold p V2.Sound.base; norm_num
  have hp_pos : (0 : ℚ) < V2.Sound.base := lt_of_lt_of_le (by norm_num) V2.Sound.base_lower
  have hu_pos : (0 : ℚ) < radix := by unfold radix; positivity
  have ha_lo : 1 ≤ V2.Sound.atom * V2.Sound.base ^ 5 := by
    unfold V2.Sound.atom
    have hu : (0 : ℚ) < 2 ^ 256 := by positivity
    rw [div_mul_eq_mul_div, one_le_div hu]
    exact (div_le_iff₀ (pow_pos hp_pos 5)).mp (Nat.le_ceil _)
  have hc_lo : 1 + 1 / (2 : ℚ) ^ 125 ≤ V2.Sound.accepted * V2.Sound.base ^ 5 := by
    unfold V2.Sound.accepted
    have hf : V2.Sound.base ^ 5 ≤ (2 : ℚ) ^ 155 := by
      rw [show 155 = 31 * 5 by decide, pow_mul]
      exact pow_le_pow_left₀ hp_pos.le (sub_le_self _ zero_le_one) _
    have ha_pos : 1 / (2 : ℚ) ^ 155 ≤ V2.Sound.atom := by
      have hu : (0 : ℚ) < 2 ^ 256 := by positivity
      apply le_trans (one_div_le_one_div_of_le (pow_pos hp_pos 5) hf)
      apply le_trans _ (div_le_div_of_nonneg_right (Nat.le_ceil _) hu.le)
      rw [div_right_comm, div_self hu.ne']
    have hba_lt : V2.Sound.base * V2.Sound.atom < 1 / (2 : ℚ) ^ 100 := by
      have hb_lt : V2.Sound.base ≤ 2 ^ 31 := sub_le_self _ zero_le_one
      have hbf : (2 : ℚ) ^ 150 ≤ V2.Sound.base ^ 5 := by
        have hb2 : (2 : ℚ) ^ 30 ≤ V2.Sound.base := by unfold V2.Sound.base; norm_num
        calc (2 : ℚ) ^ 150 = ((2 : ℚ) ^ 30) ^ 5 := by norm_num
          _ ≤ V2.Sound.base ^ 5 := pow_le_pow_left₀ (by positivity) hb2 5
      have ha_lt : V2.Sound.atom ≤ 2 / (2 : ℚ) ^ 150 := by
        have := V2.Sound.RO.rounding; nlinarith
      nlinarith
    have hba_lo : 1 / (2 : ℚ) ^ 125 ≤ V2.Sound.base * V2.Sound.atom := by
      have hb_lo : (2 : ℚ) ^ 30 ≤ V2.Sound.base := by unfold V2.Sound.base; norm_num
      nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith
  have hdens : 1 + 1 / (2 : ℚ) ^ 125 ≤ Rate.density := by
    unfold Rate.density
    have h10 : 1 ≤ (V2.Sound.atom * V2.Sound.base ^ 5) ^ 10 := one_le_pow₀ ha_lo
    have h3 : 1 + 1 / (2 : ℚ) ^ 125 ≤ (V2.Sound.accepted * V2.Sound.base ^ 5) ^ 3 := by
      have hnn : (0 : ℚ) ≤ 1 / (2 : ℚ) ^ 125 := by positivity
      calc 1 + 1 / (2 : ℚ) ^ 125
          ≤ (1 + 1 / (2 : ℚ) ^ 125) ^ 3 := by nlinarith [sq_nonneg (1 / (2 : ℚ) ^ 125)]
        _ ≤ (V2.Sound.accepted * V2.Sound.base ^ 5) ^ 3 := pow_le_pow_left₀ (by positivity) hc_lo 3
    nlinarith
  have hceil_lt : (⌈(radix : ℚ) / p⌉₊ : ℚ) ≤ (radix : ℚ) / p + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg hu_pos.le (by exact_mod_cast prime_p.pos.le))).le
  have h1 : (⌈(radix : ℚ) / p⌉₊ : ℚ) / radix ≤ (1 + (p : ℚ) / radix) / p := by
    rw [div_le_div_iff₀ hu_pos (by exact_mod_cast prime_p.pos)]
    have hp_ne : (p : ℚ) ≠ 0 := by exact_mod_cast prime_p.ne_zero
    have hmul : ((radix : ℚ) / p + 1) * p = radix + p := by field_simp [hp_ne]
    have hrhs : (1 + (p : ℚ) / radix) * radix = radix + p := by field_simp [hu_pos.ne']
    rw [hrhs]; linarith [mul_le_mul_of_nonneg_right hceil_lt (Nat.cast_nonneg p)]
  have hp_small : (p : ℚ) / radix ≤ 1 / (2 : ℚ) ^ 125 := by
    unfold p radix; norm_num
  rw [← hp_eq]
  exact h1.trans (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg p))

set_option linter.constructorNameAsVariable false in
attribute [-instance] Fintype.decidablePiFintype in
private lemma reduceM_chance_le (idx : Fin 5) (g : Draws 5 → M)
    (blind : ∀ x y, (∀ l, l ≠ idx → x l = y l) → g x = g y) :
    chance (uniformOfFintype (Draws 5)) (fun x => g x = ((x idx).val : M)) ≤
      (Rate.density : ℝ) / (V2.Sound.base : ℝ) := by
  let s := Equiv.piSplitAt idx (fun _ => Digest)
  let f := fun r => g (s.symm (0, r))
  have h := V2.Sound.sections s
    (fun r => V2.Sound.event (fun v : Digest => (v.val : M) = f r))
    (fun r => reduceM_prob_le (f r))
  have b : V2.Sound.prob (V2.Sound.event fun x : Draws 5 => g x = ((x idx).val : M)) ≤
      (Rate.density : ℚ) / V2.Sound.base := by
    refine le_trans ?_ (h.trans ceil_p_le_density)
    apply V2.Sound.prob_mono
    intro x hx
    rw [V2.Sound.occurs] at hx ⊢
    rw [V2.Sound.occurs]
    exact hx.symm.trans (blind x _ fun l hl => by simp [s, Equiv.piSplitAt, hl])
  rw [V2.Sound.mass_eq] at b
  have cast := Rat.cast_le (K := ℝ) |>.mpr b
  rw [Rat.cast_div, Rat.cast_div, Rat.cast_natCast, div_eq_inv_mul, Rat.cast_sum] at cast
  unfold chance avg
  simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum]
  refine le_trans (le_of_eq ?_) cast
  apply congrArg (((Fintype.card (Draws 5) : ℝ))⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp

private lemma density_over_base_le_line :
    (Rate.density : ℝ) / (V2.Sound.base : ℝ) ≤ 1 / ((2097152 : ℝ) - 20) := by
  have hq : (Rate.density : ℚ) / V2.Sound.base ≤ 1 / (2097152 - 20) := by
    have hd := Rate.density_bound
    have hb : (2 ^ 30 : ℚ) ≤ V2.Sound.base := by unfold V2.Sound.base; norm_num
    have hb_pos : (0 : ℚ) < V2.Sound.base := by linarith
    rw [div_le_div_iff₀ hb_pos (by norm_num)]
    nlinarith
  have := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at this
  exact this

private lemma atom_le_accepted_real : (V2.Sound.atom : ℝ) ≤ (V2.Sound.accepted : ℝ) := by
  have hq : V2.Sound.atom ≤ V2.Sound.accepted := by
    unfold V2.Sound.accepted
    have hpos : 0 < 1 - V2.Sound.base * V2.Sound.atom := by
      have ha : V2.Sound.atom ≤ 1 / 2 ^ 70 := (le_div_iff₀ (by positivity)).mpr V2.Sound.small_atom
      have hb : V2.Sound.base ≤ 2 ^ 31 := sub_le_self _ zero_le_one
      have hb0 : 0 ≤ V2.Sound.base := (by norm_num : (0 : ℚ) ≤ 200).trans V2.Sound.base_lower
      nlinarith [V2.Sound.atom_nonneg]
    rw [le_div_iff₀ hpos]
    have hb0 : 0 ≤ V2.Sound.base := (by norm_num : (0 : ℚ) ≤ 200).trans V2.Sound.base_lower
    have hsq : 0 ≤ V2.Sound.base * V2.Sound.atom * V2.Sound.atom :=
      mul_nonneg (mul_nonneg hb0 V2.Sound.atom_nonneg) V2.Sound.atom_nonneg
    linarith
  exact_mod_cast hq

private def p5Cert :
    Certificate (uniformOfFintype (Draws 5)) (p5Setup ∘ Honest.other kEta) (Draws 5) G where
  lines :=
    { degree := fun j => if j.val = 0 then 1 else 0
      total := by decide
      other := fun _ x => Function.update x 0 0
      point := fun _ x => ((x 0).val : M)
      test := fun j _ => if j.val = 0 then Polynomial.X else 1
      small := fun j _ => by by_cases h : j.val = 0 <;> simp [h]
      fresh := fun _ g =>
        (reduceM_chance_le 0 (fun x => g (Function.update x 0 0)) fun x y h => by
          congr 1; funext l; by_cases hl : l = 0
          · subst hl; simp
          · simp [hl, h l hl]).trans density_over_base_le_line }
  trace :=
    { degree := fun j => if j.val = 0 then 1 else 0
      total := by decide
      other := fun _ x => Function.update x 0 0
      point := fun _ x => ((x 0).val : M)
      test := fun j _ => if j.val = 0 then Polynomial.X else 1
      small := fun j _ => by by_cases h : j.val = 0 <;> simp [h]
      fresh := fun _ g =>
        reduceM_chance_le 0 (fun x => g (Function.update x 0 0)) fun x y h => by
          congr 1; funext l; by_cases hl : l = 0
          · subst hl; simp
          · simp [hl, h l hl] }
  helper :=
    { degree := fun j => if j.val = 0 then 1 else 0
      total := by decide
      other := fun _ x => Function.update x 0 0
      point := fun _ x => value p5DecodeF 0 x
      test := fun j _ => if j.val = 0 then Polynomial.X else 1
      small := fun j _ => by by_cases h : j.val = 0 <;> simp [h]
      fresh := fun _ g => by
        have h := predict p5DecodeF 0 (fun x => g (Function.update x 0 0)) fun x y h => by
          congr 1; funext l; by_cases hl : l = 0
          · subst hl; simp
          · simp [hl, h l hl]
        simpa only [eq_comm] using h.trans atom_le_accepted_real }
  mask :=
    { degree := fun j => if j.val = 0 then 1 else 0
      total := by decide
      other := fun _ x => Function.update x 1 0
      point := fun _ x => value p5DecodeF 1 x
      test := fun j _ => if j.val = 0 then Polynomial.X else 1
      small := fun j _ => by by_cases h : j.val = 0 <;> simp [h]
      fresh := fun _ g => by
        have h := predict p5DecodeF 1 (fun x => g (Function.update x 1 0)) fun x y h => by
          congr 1; funext l; by_cases hl : l = 1
          · subst hl; simp
          · simp [hl, h l hl]
        simpa only [eq_comm] using h.trans atom_le_accepted_real }
  vectors := pairDraws p5DecodeF jHelper
  circle := by
    change chance (uniformOfFintype (Draws 5)) (fun i => (p5Setup (other kEta i)).circle = none) ≤ _
    have h0 : chance (uniformOfFintype (Draws 5)) (fun i => (p5Setup (other kEta i)).circle = none) = 0 := by
      unfold chance avg
      apply Finset.sum_eq_zero; intro i _
      have : (p5Setup (other kEta i)).circle ≠ none := by unfold p5Setup; split_ifs <;> simp [p5BadTape, p5GoodTape]
      simp [this]
    rw [h0]
    exact_mod_cast (by
      unfold Rate.circle
      have hb0 : 0 ≤ V2.Sound.base := (by norm_num : (0 : ℚ) ≤ 200).trans V2.Sound.base_lower
      have := V2.Sound.atom_nonneg
      have := V2.Sound.accepted_bound.1
      positivity : (0 : ℚ) ≤ Rate.circle)
  scan := by
    change chance (uniformOfFintype (Draws 5)) (fun i => (p5Setup (other kEta i)).scan = none) ≤ _
    have h0 : chance (uniformOfFintype (Draws 5)) (fun i => (p5Setup (other kEta i)).scan = none) = 0 := by
      unfold chance avg
      apply Finset.sum_eq_zero; intro i _
      have : (p5Setup (other kEta i)).scan ≠ none := by unfold p5Setup; split_ifs <;> simp [p5BadTape, p5GoodTape]
      simp [this]
    rw [h0]
    exact_mod_cast (by unfold Rate.scan; positivity : (0 : ℚ) ≤ Rate.scan)
  minors := by
    intro i _ _ _ _ hH hM hV
    have hv0 : value p5DecodeF 0 i ≠ 0 := by
      intro h0
      apply hH
      exact ⟨0, by simp [Polynomial.X_ne_zero], by simpa using h0⟩
    have hv1 : value p5DecodeF 1 i ≠ 0 := by
      intro h1
      apply hM
      exact ⟨0, by simp [Polynomial.X_ne_zero], by simpa using h1⟩
    have hnb : ¬ p5BadCond (other kEta i) := by
      rintro (hs | h0 | h1)
      · exact hV hs
      · exact hv0 h0
      · exact hv1 h1
    change Minors (if p5BadCond (other kEta i) then p5BadTape else p5GoodTape) G
    rw [if_neg hnb]
    exact p5Minors

private def p5Slope : ValidTrace p5AirZK → V M 8250 → ∀ r : ({i : Fin 5 // i ≠ kEta} → Digest),
    (p5Setup r).joint.balanced (p5Setup r).balance →ₗ[F] V F 270 :=
  fun _ _ _ =>
    { toFun := fun y _ => y.val.2 ⟨0, by decide⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private def p5Compute : Honest.Computation (p5Setup ∘ Honest.other kEta) p5AirZK where
  batch _ _ _ := 0
  linear v i x :=
    maskPart (p5Setup (other kEta i)).joint (p5Setup (other kEta i)).balance +
      value p5DecodeF kEta i • p5Slope v x (other kEta i)
  constant _ _ _ := 0

private lemma two_ne_zero_F : (2 : F) ≠ 0 := by
  intro h
  have h2M : (2 : M) = 0 := by
    apply (algebraMap M F).injective
    rw [map_ofNat, map_zero]; exact h
  have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2M
  unfold p at this; omega

private lemma p5BadTape_not_ready : ¬ p5BadTape.ready := by
  intro hr
  have hpass := hr.2.2.2
  have hsp : finrank F (LinearMap.range p5BadTape.joint.spare) = 0 := by
    change finrank F (LinearMap.range (0 : V F 2378 →ₗ[F] V F 600)) = 0
    simp
  have h1 : finrank F (LinearMap.range p5BadTape.joint.random) = 0 := by
    have : p5BadTape.joint.random = 0 := by
      apply LinearMap.ext; rintro ⟨s, sel⟩; ext i; simp [Blocks.random, p5BadTape, p5ZeroBlocks]
    rw [this]; simp
  have := hpass.1
  omega

private def p5Pert : Perturbation p5DecodeF kEta jHelper p5Setup p5AirZK p5Compute where
  two := two_ne_zero_F
  terminal _ := LinearMap.proj (⟨509, by decide⟩ : Fin 600)
  vanish r hr := by
    have hnb : ¬ p5BadCond r := fun hb => p5BadTape_not_ready (by simpa [p5Setup, hb] using hr)
    rw [show p5Setup r = p5GoodTape from if_neg hnb]
    rintro y ⟨x, rfl⟩
    change p5Blocks.spare x ⟨509, by decide⟩ = 0
    simp [p5Blocks, truncMap]
  unit r hr := by
    have hnb : ¬ p5BadCond r := fun hb => p5BadTape_not_ready (by simpa [p5Setup, hb] using hr)
    rw [show p5Setup r = p5GoodTape from if_neg hnb]
    refine ⟨Pi.single ⟨270, by decide⟩ 1, ?_, ?_⟩
    · funext j
      simp only [positive, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        Pi.zero_apply]
      have hne : (⟨j.val, by omega⟩ : Fin 280) ≠ ⟨270, by decide⟩ := by
        intro h; have hj := j.isLt; have := Fin.mk.inj h; omega
      simp only [Pi.single_eq_of_ne hne, smul_zero]
    · simp [p5GoodTape, p5Blocks]
  slope := p5Slope
  offset _ _ _ _ _ := ⟨Submodule.zero_mem _, map_zero _⟩
  affine _ _ _ _ _ := rfl

private abbrev ZKP5Z := Bool × Option (Base M × V F 600 × V F 270)

private def p5Encode : List Reason → Draws 5 → Decode M F ZKP5Z :=
  fun rs _ x y => PMF.pure (rs.isEmpty, some (x, y))

private def p5Error : List Reason → Bool → PMF ZKP5Z :=
  fun rs _ => PMF.pure (rs.isEmpty, none)

private def p5Failure : PMF ZKP5Z := PMF.pure (false, none)

private def p5Witness (u : M) : ValidTrace p5AirZK :=
  ⟨fun col _ => if col = 0 then u else 0, by simp [Valid, p5AirZK]⟩

theorem p5_zk_witnesses_separated :
    p5Full (p5Witness 0).val ≠ p5Full (p5Witness 1).val := by
  intro h
  have h0 := congrFun (congrFun h 0) 0
  exact zero_ne_one (show (0 : M) = 1 from h0)

-- Build the coupled Circuit combining Tree.lean's 9-slot hidden DAG (n = 8, slot 8 = public squeeze)
-- with Bulk (Pairs radix reserve × (Fin 8 → Draws 5)) and X = Fin 8250 → Fin 2 → Digest (raw 512-bit
-- M31 draws with TV distance ≤ 8250 * p / 2^512 < tail radix).
private abbrev Bulk5 := Bulk radix (Draws 5)
private abbrev XRaw5 := Fin 8250 → Fin 2 → Digest
private abbrev B5 := Digest × Bulk5 × XRaw5
private abbrev M5 : ℕ := 8 + 1 + 2 * reserve + 8 * 5 + 8250 * 2

private lemma m5_le_internal : M5 ≤ internal := by
  unfold M5 reserve internal; decide

private def b5Equiv : (Fin (1 + 2 * reserve + 8 * 5 + 8250 * 2) → Digest) ≃ B5 :=
  Fintype.equivOfCardEq (by
    simp only [B5, Bulk5, Bulk, Pairs, Draws, XRaw5, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_fin]
    ring)

private def split5 : Labels M5 radix ≃ B5 × Labels 8 radix :=
  (Fintype.equivOfCardEq (by
    simp only [Labels, B5, Bulk5, Bulk, Pairs, Draws, XRaw5, M5, Fintype.card_fun,
      Fintype.card_prod, Fintype.card_fin]
    ring))

-- Even better: make `split5` explicit on indices `0..7` and `8` so `Tree.key` wiring is trivial!
private def splitExplicit : Labels M5 radix ≃ B5 × Labels 8 radix :=
  let eIdx : Fin M5 ≃ (Fin 8 ⊕ Fin (1 + 2 * reserve + 8 * 5 + 8250 * 2)) :=
    (finCongr (by unfold M5; omega : M5 = 8 + (1 + 2 * reserve + 8 * 5 + 8250 * 2))).trans
      finSumFinEquiv.symm
  let e1 : Labels M5 radix ≃ Labels 8 radix × (Fin (1 + 2 * reserve + 8 * 5 + 8250 * 2) → Digest) :=
    (Equiv.arrowCongr eIdx (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  let eRest : (Fin (1 + 2 * reserve + 8 * 5 + 8250 * 2) → Digest) ≃ B5 :=
    let e0 : Fin (1 + 2 * reserve + 8 * 5 + 8250 * 2) ≃
        Fin 1 ⊕ Fin (2 * reserve + 8 * 5 + 8250 * 2) :=
      (finCongr (by omega)).trans finSumFinEquiv.symm
    ((Equiv.arrowCongr e0 (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)).trans
      (Equiv.prodCongr (Equiv.funUnique (Fin 1) Digest)
        (Fintype.equivOfCardEq (by
          simp only [Bulk5, Bulk, Pairs, Draws, XRaw5, Fintype.card_fun, Fintype.card_prod,
            Fintype.card_fin]
          ring)))
  (e1.trans (Equiv.prodComm _ _)).trans (Equiv.prodCongr eRest (Equiv.refl _))

private lemma splitExplicit_symm_lt8 (b : B5) (x : Labels 8 radix) (k : ℕ) (hk : k < 8) :
    splitExplicit.symm (b, x) ⟨k, by unfold M5; omega⟩ = x ⟨k, hk⟩ := by
  have hcast : finSumFinEquiv.symm
      (⟨k, by omega⟩ : Fin (8 + (1 + 2 * reserve + 8 * 5 + 8250 * 2))) = Sum.inl ⟨k, hk⟩ := by
    apply finSumFinEquiv.injective
    rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]; rfl
  change (Sum.elim x _) (finSumFinEquiv.symm (⟨k, _⟩)) = x ⟨k, hk⟩
  rw [hcast]; rfl

private def red2M (d : Fin 2 → Digest) : M :=
  (((d 0).val + radix * (d 1).val : ℕ) : M)

set_option linter.constructorNameAsVariable false in
attribute [-instance] Fintype.decidablePiFintype in
private lemma red2M_close :
    Close ((uniformOfFintype (Fin 2 → Digest)).map red2M) (uniformOfFintype M)
      ((p : ℝ) / (radix : ℝ) ^ 2) := by
  intro test
  rw [bind_map, yes_bind, yes_bind]
  let f : M → ℝ := fun a => yes (test a)
  have hf0 : ∀ a, 0 ≤ f a := fun a => ENNReal.toReal_nonneg
  have hf1 : ∀ a, f a ≤ 1 := fun a => by
    unfold f yes
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one (test a) true)
  have hmap : avg (uniformOfFintype (Fin 2 → Digest)) (fun x => f (red2M x)) =
      ∑ a : M, (((Finset.univ.filter fun x : Fin 2 → Digest => red2M x = a).card : ℝ) /
        (radix : ℝ) ^ 2) * f a := by
    unfold avg
    have hcard : (Fintype.card (Fin 2 → Digest) : ℝ) = (radix : ℝ) ^ 2 := by
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard,
      ← Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := red2M) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have hsum : ∀ S : Finset (Fin 2 → Digest), (∀ x ∈ S, red2M x = a) →
        ∑ x ∈ S, f (red2M x) = (S.card : ℝ) * f a := by
      intro S hS
      calc ∑ x ∈ S, f (red2M x)
          = ∑ _ ∈ S, f a := Finset.sum_congr rfl fun x hx => by rw [hS x hx]
        _ = (S.card : ℝ) * f a := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum _ (fun x hx => (Finset.mem_filter.mp hx).2)]; ring
  change |avg (uniformOfFintype (Fin 2 → Digest)) (fun x => f (red2M x)) - avg (uniformOfFintype M) f| ≤ _
  rw [hmap]
  have hunif : avg (uniformOfFintype M) f = ∑ a : M, (1 / (p : ℝ)) * f a := by
    unfold avg
    apply Finset.sum_congr rfl; intro a _
    simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, ZMod.card, one_div]
  rw [hunif, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpre : ∀ a : M, |(((Finset.univ.filter fun x : Fin 2 → Digest => red2M x = a).card : ℝ) /
      (radix : ℝ) ^ 2) - 1 / (p : ℝ)| ≤ 1 / (radix : ℝ) ^ 2 := by
    intro a
    let N : ℕ := radix ^ 2
    let q : ℕ := N / p
    have hcard_eq : (Finset.univ.filter fun x : Fin 2 → Digest => red2M x = a).card =
        (Finset.univ.filter fun n : Fin N => (n.val : M) = a).card := by
      apply Finset.card_bij (fun x _ => ⟨(x 0).val + radix * (x 1).val, by
        have h0 := (x 0).isLt; have h1 := (x 1).isLt
        change (x 0).val + radix * (x 1).val < radix ^ 2
        nlinarith⟩)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx
      · intro x _ y _ hxy
        have hval := Fin.mk.inj hxy
        have h0 : (x 0).val = (y 0).val := by
          have := congrArg (· % radix) hval
          simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (x 0).isLt,
            Nat.mod_eq_of_lt (y 0).isLt] using this
        have h1 : (x 1).val = (y 1).val := by
          have := congrArg (· / radix) hval
          have hr : 0 < radix := NeZero.pos _
          rw [Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt (x 0).isLt, zero_add,
              Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt (y 0).isLt, zero_add] at this
          exact this
        funext i; fin_cases i
        · exact Fin.ext h0
        · exact Fin.ext h1
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
        let x : Fin 2 → Digest := fun i =>
          if i = 0 then ⟨n.val % radix, Nat.mod_lt _ (NeZero.pos _)⟩
          else ⟨n.val / radix, (Nat.div_lt_iff_lt_mul (NeZero.pos _)).mpr
            (by simpa [sq, N] using n.isLt)⟩
        refine ⟨x, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, red2M, x, ↓reduceIte,
            show (1 : Fin 2) ≠ 0 by decide]
          rw [Nat.mod_add_div]; exact hn
        · apply Fin.ext; simp [x]; exact Nat.mod_add_div n.val radix
    rw [hcard_eq]
    have hbounds : q ≤ (Finset.univ.filter fun n : Fin N => (n.val : M) = a).card ∧
        (Finset.univ.filter fun n : Fin N => (n.val : M) = a).card ≤ q + 1 := by
      have hp_pos : 0 < p := prime_p.pos
      have hN_pos : 0 < N := pow_pos (NeZero.pos radix) 2
      constructor
      · let f : {t // t ∈ Finset.range q} → Fin N := fun t =>
          ⟨t.1 * p + a.val, by
            have ht : t.1 < q := Finset.mem_range.mp t.2
            have ha := a.val_lt
            have hle : q * p ≤ N := Nat.div_mul_le_self N p
            nlinarith⟩
        have hinj : (Finset.range q).attach.image f ⊆
            Finset.univ.filter fun n : Fin N => (n.val : M) = a := by
          intro n hn
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hn
          simp [f]
        calc q = (Finset.range q).attach.card := by simp
          _ = ((Finset.range q).attach.image f).card := by
            symm; apply Finset.card_image_of_injective
            intro t1 t2 h
            have hval := Fin.mk.inj h
            apply Subtype.ext; nlinarith
          _ ≤ _ := Finset.card_le_card hinj
      · have hsub : (Finset.univ.filter fun n : Fin N => (n.val : M) = a) ⊆
            (Finset.range (q + 1)).image (fun t => ⟨(t * p + a.val) % N, Nat.mod_lt _ hN_pos⟩) := by
          intro n hn
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
          have hmod : n.val % p = a.val := by
            have := congrArg ZMod.val hn; simpa [ZMod.val_natCast] using this
          refine Finset.mem_image.mpr ⟨n.val / p, Finset.mem_range.mpr ?_, ?_⟩
          · have : n.val / p ≤ N / p := Nat.div_le_div_right n.isLt.le
            omega
          · apply Fin.ext
            have : n.val / p * p + a.val = n.val := by
              rw [← hmod, mul_comm]; exact Nat.div_add_mod n.val p
            change (n.val / p * p + a.val) % N = n.val
            rw [this, Nat.mod_eq_of_lt n.isLt]
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hq_lo : (q : ℝ) * p ≤ (radix : ℝ) ^ 2 := by exact_mod_cast Nat.div_mul_le_self N p
    have hq_hi : (radix : ℝ) ^ 2 < ((q : ℝ) + 1) * p := by
      have : N < (q + 1) * p := by
        have hq_def : q = N / p := rfl
        rw [hq_def, add_mul, one_mul]
        exact Nat.lt_div_mul_add prime_p.pos
      exact_mod_cast this
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast prime_p.pos
    have hr_pos : (0 : ℝ) < (radix : ℝ) ^ 2 := by unfold radix; positivity
    have hlo : (q : ℝ) / (radix : ℝ) ^ 2 ≤
        ((Finset.univ.filter fun n : Fin N => (n.val : M) = a).card : ℝ) / (radix : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by exact_mod_cast hbounds.1) hr_pos.le
    have hhi : ((Finset.univ.filter fun n : Fin N => (n.val : M) = a).card : ℝ) / (radix : ℝ) ^ 2 ≤
        ((q : ℝ) + 1) / (radix : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by exact_mod_cast hbounds.2) hr_pos.le
    have h1p_lo : (q : ℝ) / (radix : ℝ) ^ 2 ≤ 1 / (p : ℝ) := by
      rw [div_le_div_iff₀ hr_pos hp_pos]; linarith
    have h1p_hi : 1 / (p : ℝ) ≤ ((q : ℝ) + 1) / (radix : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hp_pos hr_pos]; linarith
    rw [abs_le]
    constructor <;> linarith [add_div (q : ℝ) 1 ((radix : ℝ) ^ 2)]
  calc ∑ a : M, |(((Finset.univ.filter fun x : Fin 2 → Digest => red2M x = a).card : ℝ) /
        (radix : ℝ) ^ 2) * f a - (1 / (p : ℝ)) * f a|
      ≤ ∑ a : M, (1 / (radix : ℝ) ^ 2) := by
        apply Finset.sum_le_sum; intro a _
        rw [← sub_mul, abs_mul, abs_of_nonneg (hf0 a)]
        exact (mul_le_mul_of_nonneg_left (hf1 a) (abs_nonneg _)).trans (by rw [mul_one]; exact hpre a)
    _ = (p : ℝ) / (radix : ℝ) ^ 2 := by
        simp [ZMod.card, nsmul_eq_mul, div_eq_mul_inv]

private lemma red2M_vec_close :
    Close ((uniformOfFintype XRaw5).map fun x i => red2M (x i))
      (uniformOfFintype (V M 8250)) (8250 * ((p : ℝ) / (radix : ℝ) ^ 2)) := by
  have hprod : ∀ (n : ℕ),
      Close ((uniformOfFintype (Fin n → Fin 2 → Digest)).map fun x i => red2M (x i))
        (uniformOfFintype (V M n)) (n * ((p : ℝ) / (radix : ℝ) ^ 2)) := by
    intro n
    induction n with
    | zero =>
      have hsub : Subsingleton (V M 0) := ⟨fun a b => funext fun i => Fin.elim0 i⟩
      have heq : (uniformOfFintype (Fin 0 → Fin 2 → Digest)).map (fun x i => red2M (x i)) =
          uniformOfFintype (V M 0) := by
        apply PMF.ext; intro v
        have h1 : ∀ w : V M 0, w = v := fun w => Subsingleton.elim w v
        simp [PMF.map_apply, uniformOfFintype_apply, h1]
      rw [heq, Nat.cast_zero, zero_mul]
      exact Close.same _
    | succ n ih =>
      let e1 : (Fin (n + 1) → Fin 2 → Digest) ≃ (Fin 2 → Digest) × (Fin n → Fin 2 → Digest) :=
        (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 2 → Digest)).symm
      let e2 : V M (n + 1) ≃ M × V M n := (Fin.consEquiv (fun _ : Fin (n + 1) => M)).symm
      have hl : (uniformOfFintype (Fin (n + 1) → Fin 2 → Digest)).map (fun x i => red2M (x i)) =
          ((uniformOfFintype (Fin 2 → Digest)).map red2M).bind fun a =>
            ((uniformOfFintype (Fin n → Fin 2 → Digest)).map fun y i => red2M (y i)).map
              (fun v : V M n => (Fin.cons a v : V M (n + 1))) := by
        rw [PMF.map, split e1, bind_map]
        apply congrArg (PMF.bind _); funext d
        dsimp only [Function.comp_def]
        rw [PMF.map_comp, PMF.map]
        apply congrArg (PMF.bind _); funext y
        congr 1; funext i
        refine Fin.cases ?_ ?_ i <;> simp [e1]
      have hr : uniformOfFintype (V M (n + 1)) =
          (uniformOfFintype M).bind fun a =>
            (uniformOfFintype (V M n)).map (fun v : V M n => (Fin.cons a v : V M (n + 1))) := by
        have hsp := split e2 (f := fun v : V M (n + 1) => PMF.pure v)
        rw [PMF.bind_pure] at hsp
        rw [hsp]
        apply congrArg (PMF.bind _); funext a
        simp only [PMF.map, e2, Equiv.symm_symm]
        rfl
      rw [hl, hr]
      have hstep1 : Close
          (((uniformOfFintype (Fin 2 → Digest)).map red2M).bind fun a =>
            ((uniformOfFintype (Fin n → Fin 2 → Digest)).map fun y i => red2M (y i)).map
              (fun v : V M n => (Fin.cons a v : V M (n + 1))))
          (((uniformOfFintype (Fin 2 → Digest)).map red2M).bind fun a =>
            (uniformOfFintype (V M n)).map (fun v : V M n => (Fin.cons a v : V M (n + 1))))
          (n * ((p : ℝ) / (radix : ℝ) ^ 2)) := by
        have havg : avg ((uniformOfFintype (Fin 2 → Digest)).map red2M)
            (fun _ => (n : ℝ) * ((p : ℝ) / (radix : ℝ) ^ 2)) =
            (n : ℝ) * ((p : ℝ) / (radix : ℝ) ^ 2) := by
          rw [avg, ← Finset.sum_mul, mass, one_mul]
        refine (mixture _ _ _ _ fun a => ?_).mono havg.le
        exact post ih (fun y => PMF.pure (Fin.cons a y : V M (n + 1)))
      have hstep2 : Close
          (((uniformOfFintype (Fin 2 → Digest)).map red2M).bind fun a =>
            (uniformOfFintype (V M n)).map (fun v : V M n => (Fin.cons a v : V M (n + 1))))
          ((uniformOfFintype M).bind fun a =>
            (uniformOfFintype (V M n)).map (fun v : V M n => (Fin.cons a v : V M (n + 1))))
          ((p : ℝ) / (radix : ℝ) ^ 2) :=
        post red2M_close (fun a =>
          (uniformOfFintype (V M n)).map (fun v : V M n => (Fin.cons a v : V M (n + 1))))
      have hcomb := hstep1.trans hstep2
      have hsum : (n : ℝ) * ((p : ℝ) / (radix : ℝ) ^ 2) + (p : ℝ) / (radix : ℝ) ^ 2 =
          ((n + 1 : ℕ) : ℝ) * ((p : ℝ) / (radix : ℝ) ^ 2) := by push_cast; ring
      rwa [hsum] at hcomb
  simpa using hprod 8250

private lemma raw_base_le_tail : 8250 * ((p : ℝ) / (radix : ℝ) ^ 2) ≤ tail radix := by
  have hp : (p : ℝ) ≤ (2 : ℝ) ^ 31 := by unfold p; norm_num
  have hr : (radix : ℝ) = (2 : ℝ) ^ 256 := by unfold radix; norm_num
  have h1 : 8250 * ((p : ℝ) / (radix : ℝ) ^ 2) ≤ 24 / (radix : ℝ) := by
    rw [hr]
    have h8250 : (8250 : ℝ) * (2 : ℝ) ^ 31 ≤ 24 * (2 : ℝ) ^ 256 := by norm_num
    have hpos : (0 : ℝ) < (2 : ℝ) ^ 256 := by positivity
    calc 8250 * ((p : ℝ) / ((2 : ℝ) ^ 256) ^ 2)
        ≤ 8250 * ((2 : ℝ) ^ 31 / ((2 : ℝ) ^ 256) ^ 2) := by
          gcongr
      _ = (8250 * (2 : ℝ) ^ 31) / ((2 : ℝ) ^ 256 * (2 : ℝ) ^ 256) := by ring
      _ ≤ (24 * (2 : ℝ) ^ 256) / ((2 : ℝ) ^ 256 * (2 : ℝ) ^ 256) := by gcongr
      _ = 24 / (2 : ℝ) ^ 256 := by field_simp [hpos.ne']
  unfold tail
  have hnn : (0 : ℝ) ≤ 8 * (29595 / (2 : ℝ) ^ 496) := by positivity
  have heq : (8 : ℝ) * (3 / (radix : ℝ) + 29595 / (2 : ℝ) ^ 496) =
      24 / (radix : ℝ) + 8 * (29595 / (2 : ℝ) ^ 496) := by
    rw [mul_add]; congr 1; ring
  linarith

private def p5ObsGo (v : ValidTrace p5AirZK) (y : V F reserve) (xRaw : XRaw5) :
    (n : ℕ) → (Fin n → Draws 5) → List Reason → ZKP5Z
  | 0, _, rs => (rs.isEmpty, none)
  | n + 1, arr, rs =>
    match Honest.guard (p5Setup ∘ Honest.other kEta) (arr 0) with
    | .inl r => p5ObsGo v y xRaw n (Fin.tail arr) (rs ++ [r])
    | .inr none => (rs.isEmpty, none)
    | .inr (some a) =>
      let P := publicData (p5Setup ∘ Honest.other kEta) a
      let D := Honest.data (p5Setup ∘ Honest.other kEta) p5AirZK p5Compute v a
      let xM : V M 8250 := fun i => red2M (xRaw i)
      (rs.isEmpty, some (P.trace xM + D.offset,
        (P.O.openings P.B (project P y) + D.batch xM,
         D.linear xM (project P y) + D.constant xM)))

private def p5Obs (v : ValidTrace p5AirZK) (b : B5) : ZKP5Z :=
  let bulk := b.2.1
  let xRaw := b.2.2
  let xs := List.ofFn (samplePair p5DecodeF ∘ bulk.1)
  if h : ∃ y : V F reserve, xs = List.ofFn (some ∘ y) then
    p5ObsGo v h.choose xRaw 8 bulk.2 []
  else (false, none)

private lemma p5Obs_blocks (v : ValidTrace p5AirZK) :
    Close ((uniformOfFintype B5).map (p5Obs v))
      (rows (twice p5DecodeF radix)
        (supply (publicData (p5Setup ∘ Honest.other kEta))
          (Honest.data (p5Setup ∘ Honest.other kEta) p5AirZK p5Compute v)
          p5Encode p5Error (uniformOfFintype (Draws 5))
          (Honest.guard (p5Setup ∘ Honest.other kEta)) p5Failure) reserve [])
      (tail radix) := by
  have hnn : (0 : ℝ) ≤ 8250 * ((p : ℝ) / (radix : ℝ) ^ 2) := by positivity
  let decomp : B5 ≃ Bulk5 × (Digest × XRaw5) :=
    (Equiv.prodAssoc Digest Bulk5 XRaw5).symm.trans
      (Equiv.prodCongr (Equiv.prodComm Digest Bulk5) (Equiv.refl XRaw5)) |>.trans
      (Equiv.prodAssoc Bulk5 Digest XRaw5)
  refine V2.ZK.Hybrid.Lazy.blocks p5DecodeF (Honest.guard (p5Setup ∘ Honest.other kEta))
    (publicData (p5Setup ∘ Honest.other kEta))
    (Honest.data (p5Setup ∘ Honest.other kEta) p5AirZK p5Compute v)
    p5Encode p5Error p5Failure (p5Obs v) decomp
    (fun _ => 8250 * ((p : ℝ) / (radix : ℝ) ^ 2))
    (by rw [avg, ← Finset.sum_mul, mass, one_mul]; exact raw_base_le_tail) ?_
  intro bulk
  have hmap : (uniformOfFintype (Digest × XRaw5)).map (fun rx => p5Obs v (decomp.symm (bulk, rx))) =
      (uniformOfFintype XRaw5).map (fun xRaw => p5Obs v (0, bulk, xRaw)) := by
    rw [PMF.map, split (Equiv.refl (Digest × XRaw5))]
    simp only [Equiv.refl_symm, Equiv.refl_apply, Function.comp_apply]
    have hconst : ∀ d : Digest,
        (uniformOfFintype XRaw5).bind (fun xRaw => PMF.pure (p5Obs v (decomp.symm (bulk, (d, xRaw))))) =
        (uniformOfFintype XRaw5).map (fun xRaw => p5Obs v (0, bulk, xRaw)) := fun _ => rfl
    rw [show (fun d => (uniformOfFintype XRaw5).bind (fun xRaw => PMF.pure (p5Obs v (decomp.symm (bulk, (d, xRaw)))))) =
        (fun _ => (uniformOfFintype XRaw5).map (fun xRaw => p5Obs v (0, bulk, xRaw))) from funext hconst]
    exact bind_const _ _
  have hmap_const : ∀ z : ZKP5Z, (uniformOfFintype XRaw5).map (fun _ => z) = PMF.pure z := by
    intro z; rw [PMF.map]; exact bind_const _ _
  rw [hmap]
  unfold remaining p5Obs
  dsimp only
  split_ifs with h
  · suffices ∀ (n : ℕ) (arr : Fin n → Draws 5) (rs : List Reason),
        Close
          ((uniformOfFintype XRaw5).map fun xRaw =>
            p5ObsGo v h.choose xRaw n arr rs)
          (stop (Honest.guard (p5Setup ∘ Honest.other kEta))
            (ZK.terminal p5Error fun rs' a =>
              fixed (publicData (p5Setup ∘ Honest.other kEta) a)
                (Honest.data (p5Setup ∘ Honest.other kEta) p5AirZK p5Compute v a)
                (p5Encode rs' a) h.choose) n arr rs)
          (8250 * ((p : ℝ) / (radix : ℝ) ^ 2)) from this 8 bulk.2 []
    intro n arr rs
    induction n generalizing rs with
    | zero =>
      simp only [p5ObsGo, stop, ZK.terminal, p5Error, hmap_const]
      exact (Close.same _).mono hnn
    | succ n ih =>
      simp only [p5ObsGo, stop]
      cases hg : Honest.guard (p5Setup ∘ Honest.other kEta) (arr 0) with
      | inl r => exact ih (Fin.tail arr) (rs ++ [r])
      | inr t =>
        cases t with
        | none =>
          simp only [ZK.terminal, p5Error, hmap_const]
          exact (Close.same _).mono hnn
        | some a =>
          simp only [ZK.terminal, fixed, p5Encode]
          let fOut : V M 8250 → ZKP5Z := fun xM =>
            let P := publicData (p5Setup ∘ Honest.other kEta) a
            let D := Honest.data (p5Setup ∘ Honest.other kEta) p5AirZK p5Compute v a
            (rs.isEmpty, some (P.trace xM + D.offset,
              (P.O.openings P.B (project P h.choose) + D.batch xM,
               D.linear xM (project P h.choose) + D.constant xM)))
          have hl : ((uniformOfFintype XRaw5).map fun xRaw => fOut (fun i => red2M (xRaw i))) =
              ((uniformOfFintype XRaw5).map fun xRaw i => red2M (xRaw i)).bind (fun xM => PMF.pure (fOut xM)) := by
            rw [PMF.bind_map]; rfl
          rw [hl]
          exact post red2M_vec_close (fun xM => PMF.pure (fOut xM))
  · simp only [p5Failure, hmap_const]
    exact (Close.same _).mono hnn

private abbrev P5TreeInput := V2.ZK.Hybrid.Lazy.Tree.Input radix
private abbrev P5TreeState := ZKP5Z × List Digest
private abbrev P5View := Option P5TreeState

private def p5PublicView (ask : P5TreeState → P5TreeInput) (z : ZKP5Z) :
    Lazy.Session P5TreeInput P5TreeState P5View radix 8 2 where
  hide i := decide (i ≠ 7)
  saved _ _ := none
  start vis := (z, [(vis 7).getD 0])
  ask := ask
  update st y := (st.1, y :: st.2)
  finish st := PMF.pure (some st)
  abort := PMF.pure none

private def p5Circuit (data : ValidTrace p5AirZK → Bool → List UInt8)
    (ask : P5TreeState → P5TreeInput) (v : ValidTrace p5AirZK) :
    Circuit P5TreeInput P5TreeState P5View B5 ZKP5Z radix 8 M5 2 where
  input i w :=
    match i.val with
    | 0 => none
    | 1 => some (w ⟨0, by unfold M5; omega⟩, .retry)
    | 2 => some (w ⟨1, by unfold M5; omega⟩, .state)
    | 3 => some (w ⟨0, by unfold M5; omega⟩, .salt false)
    | 4 => some (w ⟨0, by unfold M5; omega⟩, .salt true)
    | 5 => some (w ⟨3, by unfold M5; omega⟩, .leaf (data v false))
    | 6 => some (w ⟨4, by unfold M5; omega⟩, .leaf (data v true))
    | 7 => some (w ⟨5, by unfold M5; omega⟩, .parent (w ⟨6, by unfold M5; omega⟩))
    | _ => none
  causal := by
    intro i x y he
    rcases i with ⟨n, hn⟩
    match n with
    | 0 => rfl
    | 1 => exact congrArg (fun d => some (d, Tree.Tag.retry)) (he ⟨0, by unfold M5; omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
    | 2 => exact congrArg (fun d => some (d, Tree.Tag.state)) (he ⟨1, by unfold M5; omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
    | 3 => exact congrArg (fun d => some (d, Tree.Tag.salt false)) (he ⟨0, by unfold M5; omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
    | 4 => exact congrArg (fun d => some (d, Tree.Tag.salt true)) (he ⟨0, by unfold M5; omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
    | 5 => exact congrArg (fun d => some (d, Tree.Tag.leaf (data v false))) (he ⟨3, by unfold M5; omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
    | 6 => exact congrArg (fun d => some (d, Tree.Tag.leaf (data v true))) (he ⟨4, by unfold M5; omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
    | 7 =>
      have h5 := he ⟨5, by unfold M5; omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      have h6 := he ⟨6, by unfold M5; omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      change some (x ⟨5, _⟩, Tree.Tag.parent (x ⟨6, _⟩)) = some (y ⟨5, _⟩, Tree.Tag.parent (y ⟨6, _⟩))
      rw [h5, h6]
    | n + 8 => rfl
  split := splitExplicit
  observe := p5Obs v
  publicView := p5PublicView ask
  start w := (p5Obs v (splitExplicit w).1, [w ⟨7, by unfold M5; omega⟩])

private def p5Wiring (data : ValidTrace p5AirZK → Bool → List UInt8)
    (ask : P5TreeState → P5TreeInput) (v : ValidTrace p5AirZK) (b : B5) :
    Wiring (p5Circuit data ask v) b where
  pin i := match i.val with
    | 2 => 1
    | 5 => 3
    | 6 => 4
    | 7 => 5
    | _ => 0
  field _ := Prod.fst
  separate := by
    intro x inj i j k ei ej
    let idxOfKey : P5TreeInput → Fin M5 := fun (d, z) => match z with
      | .retry => ⟨1, by unfold M5; omega⟩
      | .state => ⟨2, by unfold M5; omega⟩
      | .salt false => ⟨3, by unfold M5; omega⟩
      | .salt true => ⟨4, by unfold M5; omega⟩
      | .leaf _ => if d = x 3 then ⟨5, by unfold M5; omega⟩ else ⟨6, by unfold M5; omega⟩
      | .parent _ => ⟨7, by unfold M5; omega⟩
      | .squeeze => ⟨0, by unfold M5; omega⟩
    have hslot : ∀ l : Fin M5,
        (p5Circuit data ask v).input l (splitExplicit.symm (b, x)) = some k → idxOfKey k = l := by
      intro l hl
      have hne : x 4 ≠ x 3 := inj.ne (by decide)
      rcases l with ⟨n, hn⟩
      match n with
      | 0 => cases hl
      | 1 => cases Option.some.inj hl; rfl
      | 2 => cases Option.some.inj hl; rfl
      | 3 => cases Option.some.inj hl; rfl
      | 4 => cases Option.some.inj hl; rfl
      | 5 =>
        cases Option.some.inj hl
        change (if splitExplicit.symm (b, x) ⟨3, by unfold M5; omega⟩ = x 3
            then (⟨5, by unfold M5; omega⟩ : Fin M5) else ⟨6, by unfold M5; omega⟩) = ⟨5, hn⟩
        rw [splitExplicit_symm_lt8 b x 3 (by decide)]; simp
      | 6 =>
        cases Option.some.inj hl
        change (if splitExplicit.symm (b, x) ⟨4, by unfold M5; omega⟩ = x 3
            then (⟨5, by unfold M5; omega⟩ : Fin M5) else ⟨6, by unfold M5; omega⟩) = ⟨6, hn⟩
        rw [splitExplicit_symm_lt8 b x 4 (by decide)]; simp [hne]
      | 7 => cases Option.some.inj hl; rfl
      | n + 8 => cases hl
    exact (hslot i ei).symm.trans (hslot j ej)
  protects := by
    intro x i k hi
    rcases i with ⟨n, hn⟩
    match n with
    | 0 => cases hi
    | 1 => cases Option.some.inj hi; exact splitExplicit_symm_lt8 b x 0 (by decide)
    | 2 => cases Option.some.inj hi; exact splitExplicit_symm_lt8 b x 1 (by decide)
    | 3 => cases Option.some.inj hi; exact splitExplicit_symm_lt8 b x 0 (by decide)
    | 4 => cases Option.some.inj hi; exact splitExplicit_symm_lt8 b x 0 (by decide)
    | 5 => cases Option.some.inj hi; exact splitExplicit_symm_lt8 b x 3 (by decide)
    | 6 => cases Option.some.inj hi; exact splitExplicit_symm_lt8 b x 4 (by decide)
    | 7 => cases Option.some.inj hi; exact splitExplicit_symm_lt8 b x 5 (by decide)
    | n + 8 => cases hi
  start := by
    intro x
    dsimp only [p5Circuit, p5PublicView]
    rw [Equiv.apply_symm_apply, splitExplicit_symm_lt8 b x 7 (by decide)]
    simp [visible]
  publicEntry := by
    intro x k y h; simp [p5Circuit, p5PublicView] at h
  hidden := by
    intro x i k hi _
    rcases i with ⟨n, hn⟩
    match n with
    | 0 => cases hi
    | 1 => simp [p5Circuit, p5PublicView]
    | 2 => simp [p5Circuit, p5PublicView]
    | 3 => simp [p5Circuit, p5PublicView]
    | 4 => simp [p5Circuit, p5PublicView]
    | 5 => simp [p5Circuit, p5PublicView]
    | 6 => simp [p5Circuit, p5PublicView]
    | 7 => simp [p5Circuit, p5PublicView]
    | n + 8 => cases hi

/-- Probe 2a (F8 & F9 joint satisfiability): Jointly instantiates `V2.ZK.Hybrid.Lazy.joint`
    at `Q = 2^96` over `(M, F, G)`. -/
theorem zk_joint_probe
    (h : History P5TreeInput radix 1)
    (data : ValidTrace p5AirZK → Bool → List UInt8)
    (ask : P5TreeState → P5TreeInput)
    (v : ValidTrace p5AirZK) (test : P5View → PMF Bool) :
    9387089 / 10000000 < chance (uniformOfFintype (Draws 5))
      (fun i => Honest.guard (p5Setup ∘ Honest.other kEta) i = .inr (some i)) ∧
    yes (retry (uniformOfFintype (Draws 5))
      (Honest.guard (p5Setup ∘ Honest.other kEta)) (fun _ t => PMF.pure t.isNone) 8 []) < 1992 / 10 ^ 13 ∧
    |yes ((experiment (execute h (p5Circuit data ask v))).bind test) -
      yes ((simulator h (p5Setup ∘ Honest.other kEta) (uniformOfFintype (Draws 5))
        p5Encode p5Error (p5PublicView ask)).bind test)| < (2 : ℝ) ^ (-130.9998 : ℝ) := by
  refine V2.ZK.Hybrid.Lazy.joint p5DecodeF kEta jHelper p5Setup p5AirZK p5Compute h
    p5Encode p5Error p5Cert p5Pert (Q := 2 ^ 96) le_rfl (by unfold M5 reserve; norm_num)
    m5_le_internal (by norm_num) (p5PublicView ask)
    (p5Circuit data ask) (fun _ => rfl) (p5Wiring data ask) p5Failure ?_ v test
  intro v'
  have hobs : (p5Circuit data ask v').observe = p5Obs v' := by dsimp only [p5Circuit]
  rw [hobs]
  exact p5Obs_blocks v'

/-- Probe 2b (F8 structural diagnostic): If a `Circuit` over `U ≥ 2` has any slot `i`
    making an oracle query `c.input i (c.split.symm (b, x)) = some k` whose key `k` is
    independent of `x : Labels n U` (such as a Fiat–Shamir call chained purely from a
    `B`-resident digest without an `x`-coordinate in its key), then `Wiring c b` is empty. -/
theorem wiring_forbids_unpinned_b_query {U n m q : ℕ} {K S V B Z : Type}
    (hU : 2 ≤ U) (c : Circuit K S V B Z U n m q) (b : B)
    (i : Fin m) (k : K)
    (hconst : ∀ x : Labels n U, c.input i (c.split.symm (b, x)) = some k) :
    IsEmpty (Wiring c b) := by
  refine ⟨fun d => ?_⟩
  let x0 : Labels n U := fun _ => ⟨0, by omega⟩
  let x1 : Labels n U := fun _ => ⟨1, by omega⟩
  have h0 := d.protects x0 i k (hconst x0)
  have h1 := d.protects x1 i k (hconst x1)
  have hval := congrArg Fin.val (h0.symm.trans h1)
  simp [x0, x1] at hval

/-- Probe 2c (F9 structural diagnostic): A `Screen` coordinate whose specialized polynomial
    is identically zero (`s.test j (s.other j i) = 0`) never triggers `Screen.fails`,
    confirming that non-vanishing of leading-coefficient chains must be proved inside
    `Certificate.minors`. -/
theorem screen_zero_poly_vacuous {A K E : Type} [Fintype A] [Field K]
    (p : PMF A) {n d : ℕ} {a : ℝ} (s : Screen p K E n d a) (i : A)
    (hzero : ∀ j, s.test j (s.other j i) = 0) :
    ¬ Screen.fails p s i := by
  rintro ⟨j, hne, _⟩
  exact hne (hzero j)

/-- Probe 2d (F9 structural diagnostic): A guard that aborts (`scan = none`, `.inr none`) on
    every draw has retry-exhaustion probability `0 < 1992 / 10^13` while having publication
    probability `0`, confirming that `Liveness.publication`'s third conjunct bounds 8-retry
    exhaustion only and not early aborts. -/
theorem exhaustion_excludes_scan_abort :
    let draw : Unit → Honest.Tape M F Record.excluded := fun _ =>
      { circle := some p5Triple, scan := none, full := p5Full, free := p5Free,
        joint := p5Blocks, balance := 0 }
    chance (uniformOfFintype Unit) (fun i => Honest.guard draw i = .inr (some i)) = 0 ∧
    yes (retry (uniformOfFintype Unit) (Honest.guard draw) (fun _ t => PMF.pure t.isNone) 8 []) = 0 := by
  intro draw
  have hg : Honest.guard draw () = .inr none := by simp [Honest.guard, draw]
  constructor
  · simp [chance, avg, hg]
  · simp [retry, hg, yes]

end ZKP5Probes

end

/-! ### Part 3: F6 Executable Extractor and Cost-Counter Probes -/

section F6Probes

open V2.Eliminate V2.Dense

/-- Probe 3a (F6 `Extract.extract_solution` instantiation over `(M, F, G)`):
    Instantiates `V2.Dense.extract_solution`, `V2.Dense.checked`, and `V2.Dense.run_cost`
    on `probeGeometry`, `probeCodes`, and `p4Air` / `p4Relation`. -/
theorem f6_dense_extract_probe (T : Messages M F G) (w : Coins probeGeometry Record.excluded)
    (scan : IOP.Scan) {v} (s : Solution probeGeometry p4Air Record.excluded T w v) :
    let d : V2.Dense.Data M G :=
      { good := fun i => decide (i ∈ support probeGeometry Record.excluded T w)
        left := fun i j => (probeGeometry.line.poly (Pi.single j 1)).eval (probeGeometry.nodes.y i)
        right := fun i j => observation probeGeometry T j.1 j.2 i
        down := Function.invFun (probeGeometry.e.comp probeGeometry.b)
        move := id
        check := fun a => decide (Valid p4Relation a) }
    (V2.Dense.run d scan).2 ≤ 47617280 ∧
    ∃ a, (V2.Dense.run d scan).1 = some a ∧ Valid p4Relation a ∧
      ∀ j i, probeGeometry.b (a j i) = trace probeGeometry v j i := by
  intro d
  have hAg : Agreement probeGeometry Record.excluded T w (Equiv.refl IOP.Row) p4Relation d :=
    { good := fun i => by simp [d]
      left := fun _ _ => rfl
      right := fun _ _ => rfl
      down := fun a => Function.leftInverse_invFun
        (probeGeometry.e.injective.comp probeGeometry.b.injective) a
      move := fun _ => rfl
      check := fun a => by simp [d] }
  exact ⟨V2.Dense.run_cost d scan,
    V2.Dense.extract_solution p4Air hAg probeCodes p4RowLayout scan s⟩

/-- Concrete computable 2×2 system over `M = ZMod (2^31 - 1)`:
    `x₀ + 2 x₁ = 5`, `3 x₀ + 4 x₁ = 11` (unique solution `x₀ = 1, x₁ = 2`). -/
def smallSys : System (Fin 2) (Fin 1) M := fun r c =>
  match r.val, c with
  | 0, .inl ⟨0, _⟩ => 1
  | 0, .inl ⟨1, _⟩ => 2
  | 0, .inr _      => 5
  | _, .inl ⟨0, _⟩ => 3
  | _, .inl ⟨1, _⟩ => 4
  | _, .inr _      => 11

/-- Concrete computable 2-level binary Merkle log over `Digest` with leaf `[0x10, 0x71]`. -/
def smallMerkleLog : Log Bytes Unit :=
  [ (.parent 1 1, (2, ())),
    (.parent 0 0, (1, ())),
    (.leaf [0x10, 0x71], (0, ())) ]

/-- Concrete computable run of `V2.Eliminate.counted` (compiles without `noncomputable`). -/
def runSmallElim : Option (M × M) × ℕ :=
  let res := V2.Eliminate.counted id 3 2 smallSys [0, 1]
  (res.1.map fun B => (B 0 (.inr 0), B 1 (.inr 0)), res.2)

/-- Concrete computable run of `V2.Sound.RO.descend` (compiles without `noncomputable`). -/
def runSmallDescend : Option Bytes × ℕ :=
  V2.Sound.RO.descend smallMerkleLog 2 [false, true]

/-- Probe 3b (F6 genuine executability):
    Both `runSmallElim` (calling `V2.Eliminate.counted` over `M = ZMod (2^31 - 1)`) and
    `runSmallDescend` (calling `V2.Sound.RO.descend`) compile as computable `def`s without
    `noncomputable`, and produce exact outputs `some (1, 2)`, cost `20`, and `(some [0x10, 0x71], 6)`. -/
theorem f6_executable_eval_probe :
    runSmallElim = (some (1, 2), 20) ∧
    runSmallDescend = (some [0x10, 0x71], 6) := by
  refine ⟨?_, rfl⟩
  have s00 : smallSys 0 (.inl 0) = 1 := rfl
  have s01 : smallSys 0 (.inl 1) = 2 := rfl
  have s0r : smallSys 0 (.inr 0) = 5 := rfl
  have s10 : smallSys 1 (.inl 0) = 3 := rfl
  have s11 : smallSys 1 (.inl 1) = 4 := rfl
  have s1r : smallSys 1 (.inr 0) = 11 := rfl
  have h1ne : (1 : M) ≠ 0 := one_ne_zero
  have hm2 : (-2 : M) ≠ 0 := by
    intro h
    have h2 : (2 : M) = 0 := by linear_combination -h
    have hval := congrArg ZMod.val h2
    revert hval; unfold p; decide
  have h_pivot1 : V2.Eliminate.pivot smallSys 0 0 1 (.inl 1) = -2 := by
    dsimp [V2.Eliminate.pivot]
    change (4 : M) - 3 * ((1 : M)⁻¹ * 2) = -2
    simp; ring
  have h_pivot1_rhs : V2.Eliminate.pivot smallSys 0 0 1 (.inr 0) = -4 := by
    dsimp [V2.Eliminate.pivot]
    change (11 : M) - 3 * ((1 : M)⁻¹ * 5) = -4
    simp; ring
  have h_pivot0_1 : V2.Eliminate.pivot smallSys 0 0 0 (.inl 1) = 2 := by
    dsimp [V2.Eliminate.pivot]
    change (1 : M)⁻¹ * 2 = 2
    simp
  have h_pivot0_rhs : V2.Eliminate.pivot smallSys 0 0 0 (.inr 0) = 5 := by
    dsimp [V2.Eliminate.pivot]
    change (1 : M)⁻¹ * 5 = 5
    simp
  have h_m4_div_m2 : (-2 : M)⁻¹ * (-4 : M) = 2 := by
    apply (mul_left_cancel₀ hm2); rw [← mul_assoc, mul_inv_cancel₀ hm2, one_mul]; ring
  have h_x0 : (5 : M) - 2 * ((-2 : M)⁻¹ * (-4 : M)) = 1 := by
    rw [h_m4_div_m2]; ring
  unfold runSmallElim
  simp only [V2.Eliminate.counted, List.find?, s00, h1ne, ne_eq, not_false_eq_true, decide_true,
    id_eq, h_pivot1, hm2, Option.map_some]
  refine Prod.ext (congrArg some (Prod.ext ?_ ?_)) (by decide)
  · generalize hA1 : V2.Eliminate.pivot smallSys 0 0 = A1
    have h1 : A1 1 (.inl 1) = -2 := hA1 ▸ h_pivot1
    have h2 : A1 1 (.inr 0) = -4 := hA1 ▸ h_pivot1_rhs
    have h3 : A1 0 (.inl 1) = 2 := hA1 ▸ h_pivot0_1
    have h4 : A1 0 (.inr 0) = 5 := hA1 ▸ h_pivot0_rhs
    dsimp [V2.Eliminate.pivot]
    change A1 0 (.inr 0) - A1 0 (.inl 1) * ((A1 1 (.inl 1))⁻¹ * A1 1 (.inr 0)) = 1
    rw [h1, h2, h3, h4, h_x0]
  · generalize hA1 : V2.Eliminate.pivot smallSys 0 0 = A1
    have h1 : A1 1 (.inl 1) = -2 := hA1 ▸ h_pivot1
    have h2 : A1 1 (.inr 0) = -4 := hA1 ▸ h_pivot1_rhs
    dsimp [V2.Eliminate.pivot]
    change (A1 1 (.inl 1))⁻¹ * A1 1 (.inr 0) = 2
    rw [h1, h2, h_m4_div_m2]

/-- Probe 3c (F6 cost-counter decoupling diagnostic):
    For any `256 × 364` matrix `A : V2.Dense.Aug M`, calling `Eliminate.counted id 0 0 A order`
    executes the full 256-pivot elimination while reporting cost `≤ 256` (`1` per pivot instead
    of `186,005`), showing that the `47,617,280` bound in `V2.Dense.cost` is an externally
    supplied constant per pivot step rather than an operational cost proof of `pivot` and
    `storeRows`. -/
theorem f6_counted_width_decoupled_diagnostic (A : V2.Dense.Aug M) :
    (V2.Eliminate.counted id 0 0 A V2.Dense.order).2 ≤ 256 := by
  have h := (V2.Eliminate.accounting A id (fun _ => rfl) 0 0 V2.Dense.order).2
  rw [V2.Eliminate.operations, V2.Dense.order, List.length_ofFn] at h
  exact h

end F6Probes

#print axioms grammar_v2_prefixes_probe
#print axioms reserve_fallback_diagnostic
#print axioms f5_payment_wire_joint_probe
#print axioms f5_wire_nonvacuous
#print axioms p5_zk_witnesses_separated
#print axioms zk_joint_probe
#print axioms wiring_forbids_unpinned_b_query
#print axioms screen_zero_poly_vacuous
#print axioms exhaustion_excludes_scan_abort
#print axioms f6_dense_extract_probe
#print axioms f6_executable_eval_probe
#print axioms f6_counted_width_decoupled_diagnostic

end V2.Referee.P5
