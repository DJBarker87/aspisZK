import Priv.P14.Measure
import Priv.P16.Binding

noncomputable section
namespace V2.SimSound
open PMF V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK V2.ZK.Honest V2.ZK.Hybrid V2.ZK.Hybrid.Lazy V2.ZK.Hybrid.Lazy.Forest
open V2.ZK.Hybrid.Lazy.Forest.Derivation
open V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK.Campaign.Deferred
open V2.ZK.Campaign.Seeded.Online
open V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local notation "node" => V2.ZK.Honest.Trial.Domain.node
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
local instance : NeZero N := ⟨by decide⟩
local instance : NeZero (2 * N - 1) := ⟨by decide⟩

/-! ### Part 1: Simulator core factorisation and Spare-coordinate disjointness -/

/-- The statement-independent core draw of one simulated payment: either a passing
attempt `(rs, z, b, v)` or a failure flag `isScan : Bool` (`true` = `failedScan`,
`false` = `exhausted`). -/
abbrev SimCore :=
  (List Reason × Trial.Pool × V2.ZK.Base M × (V2.ZK.V F 600 × V2.ZK.V F 270)) ⊕ Bool

def simCoreLaw (e : Fin orderF ≃ F) : PMF SimCore :=
  ZK.retry (uniformOfFintype Trial.Pool) (V2.ZK.StrictRank.check e node)
    (simulated (publicData (Trial.model e node))
      (fun rs z b v => PMF.pure (.inl (rs, z, b, v)))
      (fun _ isScan => PMF.pure (.inr isScan))) 8 []

def evalSimCore (render : Renderer) (u : Schedule.Rest) : SimCore → Outcome
  | .inl (rs, z, b, v) => render u rs z b v
  | .inr isScan => failed [] isScan

theorem retry_map_pure {A R T V W : Type} (p : PMF A) (g : A → R ⊕ Option T)
    (pub : T → V2.ZK.Public M F)
    (enc : List R → T → V2.ZK.Base M → V2.ZK.V F 600 × V2.ZK.V F 270 → V)
    (err : List R → Bool → V) (f : V → W) (n : ℕ) (rs : List R) :
    (ZK.retry p g (simulated pub (fun rs t b v => PMF.pure (enc rs t b v))
        (fun rs z => PMF.pure (err rs z))) n rs).map f =
      ZK.retry p g (simulated pub (fun rs t b v => PMF.pure (f (enc rs t b v)))
        (fun rs z => PMF.pure (f (err rs z)))) n rs := by
  induction n generalizing rs with
  | zero =>
    simp only [ZK.retry, simulated, terminal, PMF.map, PMF.pure_bind, Function.comp_apply]
  | succ n ih =>
    rw [ZK.retry, ZK.retry, PMF.map_bind]
    apply congrArg (PMF.bind p)
    funext a
    cases hg : g a with
    | inl r =>
      simpa only [hg] using ih (rs ++ [r])
    | inr opt =>
      cases opt with
      | none =>
        simp only [simulated, terminal, PMF.map, PMF.pure_bind, Function.comp_apply]
      | some t =>
        simp only [simulated, terminal, V2.ZK.simTape, PMF.map_bind]
        apply congrArg (PMF.bind _)
        funext b
        unfold V2.ZK.dummy
        rw [PMF.map_bind]
        apply congrArg (PMF.bind _)
        funext v
        simp only [PMF.map, PMF.pure_bind, Function.comp_apply]

theorem generate_eq_map_simCore (e : Fin orderF ≃ F) (render : Renderer) (u : Schedule.Rest) :
    generate e render u = (simCoreLaw e).map (evalSimCore render u) := by
  unfold generate simCoreLaw
  rw [retry_map_pure]
  rfl

theorem simulate_eq_bind_simCore (e : Fin orderF ≃ F) (render : Renderer) :
    V2.ZK.Campaign.Seeded.Online.simulate e render = (simCoreLaw e).bind fun core =>
      (uniformOfFintype Schedule.Rest).map fun u => evalSimCore render u core := by
  unfold V2.ZK.Campaign.Seeded.Online.simulate
  rw [show generate e render = fun u => (simCoreLaw e).map (evalSimCore render u) from
    funext (generate_eq_map_simCore e render)]
  change (uniformOfFintype Schedule.Rest).bind
    (fun u => (simCoreLaw e).bind fun core => PMF.pure (evalSimCore render u core)) =
    (simCoreLaw e).bind
    (fun core => (uniformOfFintype Schedule.Rest).bind fun u => PMF.pure (evalSimCore render u core))
  exact PMF.bind_comm _ _ _

/-- Every `treeSlot` (both leaf salts and Merkle node digests) avoids `selected`,
so it lives in `Spare = rest selected → Digest`. -/
theorem treeSlot_not_selected (o : Outputs) : treeSlot o ∉ Set.range selected := by
  rintro ⟨c, hc⟩
  have h := Schedule.disjoint (a₁ := Sum.inl c) (a₂ := Sum.inr o) hc
  cases h

theorem byQuery_tape (u : Schedule.Rest) (z : Trial.Pool) :
    byQuery (tape u z) = (bundle z, u) :=
  Equiv.apply_symm_apply byQuery (bundle z, u)

theorem byQuery_snd_snd (x : AllWords) (c : Forest.rest selected) :
    (byQuery x).2.2 c = x c.val := by
  simp only [byQuery, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.refl_apply, partition, Equiv.piEquivPiSubtypeProd_apply]
  rfl

theorem byQuery_fst_sel (x : AllWords) (ch : Chosen) :
    (extract.symm ((byQuery x).1, (byQuery x).2.1)) ch = x (selected ch) := by
  have h1 : ((byQuery x).1, (byQuery x).2.1) =
      extract (partition selected selectedInj x).1 := by
    simp only [byQuery, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply]
    rfl
  rw [h1, Equiv.symm_apply_apply]
  simp only [partition, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.piEquivPiSubtypeProd_apply, Equiv.arrowCongr_apply, Equiv.symm_symm]
  rfl

theorem tape_at_spare (u : Schedule.Rest) (z : Trial.Pool) (c : Forest.rest selected) :
    tape u z c.val = u.2 c := by
  rw [← byQuery_snd_snd (tape u z) c, byQuery_tape]

/-- Changing `u.2` at a `Spare` coordinate `c` only updates `tape u z` at `c.val`. -/
def updRest (u : Schedule.Rest) (c : Forest.rest selected) (d : Digest) : Schedule.Rest :=
  (u.1, Function.update u.2 c d)

theorem tape_updRest_self (u : Schedule.Rest) (z : Trial.Pool)
    (c : Forest.rest selected) (d : Digest) :
    tape (updRest u c d) z c.val = d := by
  rw [tape_at_spare]
  dsimp only [updRest]
  exact Function.update_self c d u.2

theorem tape_updRest_ne (u : Schedule.Rest) (z : Trial.Pool)
    (c : Forest.rest selected) (d : Digest) {s : Fin internal} (hne : s ≠ c.val) :
    tape (updRest u c d) z s = tape u z s := by
  by_cases hs : s ∈ Set.range selected
  · obtain ⟨ch, rfl⟩ := hs
    rw [← byQuery_fst_sel (tape (updRest u c d) z) ch, ← byQuery_fst_sel (tape u z) ch,
      byQuery_tape, byQuery_tape]
    rfl
  · let c' : Forest.rest selected := ⟨s, hs⟩
    have hc' : c' ≠ c := fun he => hne (congrArg Subtype.val he)
    change tape (updRest u c d) z c'.val = tape u z c'.val
    rw [tape_at_spare, tape_at_spare]
    dsimp only [updRest]
    exact Function.update_of_ne hc' d u.2

/-- None of the `parentAt` transcript indices is ever in `number` (the 78 challenge
squeeze slots), so every `parentAt` state digest lives in `Spare`. -/
theorem parentAt_ne_number (s : Strict.Sequential.Stops) (j : Fin 245) (_hj : j.val ≠ 0)
    (c : Challenge) :
    parentAt s j.val ≠ (number c).val := by
  have hjlt : j.val < 245 := j.isLt
  have hscan : s.scan.val < 8 := s.scan.isLt
  have hord : ∀ k : Fin 22,
      ((Schedule.ordinary k).val = 50 ∨
       (53 ≤ (Schedule.ordinary k).val ∧ (Schedule.ordinary k).val ≤ 80 ∧
         ((Schedule.ordinary k).val - 1) % 3 = 1) ∨
       (186 ≤ (Schedule.ordinary k).val ∧ (Schedule.ordinary k).val ≤ 191) ∨
       (Schedule.ordinary k).val = 194 ∨
       (Schedule.ordinary k).val = 197 ∨ (Schedule.ordinary k).val = 198 ∨
       (Schedule.ordinary k).val = 201 ∨ (Schedule.ordinary k).val = 202) := by
    intro k
    fin_cases k <;> decide
  rcases c with ⟨a, b⟩ | k | k
  · simp only [number]
    have ha : a.val < 3 := a.isLt
    have hb : b.val < 16 := b.isLt
    unfold parentAt
    split_ifs
    · unfold beginAt; split_ifs <;> omega
    · unfold middleAt; split_ifs <;> omega
    · unfold endAt; split_ifs <;> omega
  · simp only [number]
    have hk : k.val < 8 := k.isLt
    unfold parentAt
    split_ifs
    · unfold beginAt; split_ifs <;> omega
    · unfold middleAt; split_ifs <;> omega
    · unfold endAt; split_ifs <;> omega
  · simp only [number]
    have hok := hord k
    unfold parentAt
    split_ifs
    · unfold beginAt; split_ifs <;> omega
    · unfold middleAt; split_ifs <;> omega
    · unfold endAt; split_ifs <;> omega

theorem parentAt_not_selected (s : Strict.Sequential.Stops) (i : Fin 8) (j : Fin 245)
    (hj : j.val ≠ 0) :
    hashAt (i, ⟨parentAt s j.val, (backwards s j.val hj).trans j.isLt⟩) ∉ Set.range selected := by
  rintro ⟨⟨i', row⟩, h⟩
  rcases row with a | a | c
  · simp only [selected, atRow, old, hashAt, Equiv.apply_eq_iff_eq, reduceCtorEq] at h
  · simp only [selected, atRow, hashAt, Equiv.apply_eq_iff_eq, Sum.inr.injEq, reduceCtorEq] at h
  · simp only [selected, atRow, hashAt, Equiv.apply_eq_iff_eq, Sum.inr.injEq, Sum.inl.injEq,
      Prod.mk.injEq] at h
    exact parentAt_ne_number s j hj c (congrArg Fin.val h.2).symm

/-- `replies (nodes (tape u z)) att` does not read any `treeSlot`. -/
theorem replies_updRest_treeSlot (u : Schedule.Rest) (z : Trial.Pool)
    (o : Outputs) (d : Digest) (att : Fin 8) :
    replies (Wire.nodes (tape (updRest u ⟨treeSlot o, treeSlot_not_selected o⟩ d) z)) att =
      replies (Wire.nodes (tape u z)) att := by
  funext j
  change tape (updRest u ⟨treeSlot o, treeSlot_not_selected o⟩ d) z (hashAt (att, j)) =
    tape u z (hashAt (att, j))
  have hne : hashAt (att, j) ≠ treeSlot o := by
    intro h
    simp only [treeSlot, Schedule.prior, out, hashAt, Equiv.apply_eq_iff_eq, reduceCtorEq] at h
  exact tape_updRest_ne u z ⟨treeSlot o, treeSlot_not_selected o⟩ d hne

/-! ### Part 2: Bottom-up disclosed Merkle vertices and exact count ≤ 1,124 -/

theorem location_lt_N (t : Fin 3) (u : Line₁) : location t u < N := by
  unfold location N
  split_ifs
  · exact lt_trans u.1.isLt (by decide)
  · exact (Exchange.line u).isLt

theorem location_le_max (t : Fin 3) (u : Line₁) :
    location t u ≤ if t = 2 then 524287 else 2097151 := by
  unfold location
  split_ifs
  · exact Nat.le_of_lt_succ u.1.isLt
  · exact Nat.le_of_lt_succ (Exchange.line u).isLt

def ancNat (t : Fin 3) (u : Line₁) (d : Fin 22) : ℕ :=
  (N + location t u) / 2 ^ d.val

theorem ancNat_bounds (t : Fin 3) (u : Line₁) (d : Fin 22) :
    2 ^ (21 - d.val) ≤ ancNat t u d ∧ ancNat t u d < 2 ^ (22 - d.val) := by
  have hloc := location_lt_N t u
  have hd : d.val ≤ 21 := Nat.le_of_lt_succ d.isLt
  have hN : N = 2 ^ 21 := by decide
  have hpow : 2 ^ 21 = 2 ^ (21 - d.val) * 2 ^ d.val := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  have hpow2 : 2 * 2 ^ 21 = 2 ^ (22 - d.val) * 2 ^ d.val := by
    rw [← pow_add, show 22 - d.val + d.val = 22 by omega]; decide
  have hpos : 0 < 2 ^ d.val := Nat.two_pow_pos d.val
  unfold ancNat
  rw [hN] at hloc ⊢
  constructor
  · rw [Nat.le_div_iff_mul_le hpos, ← hpow]; omega
  · rw [Nat.div_lt_iff_lt_mul hpos, ← hpow2]; omega

theorem ancNat_pos (t : Fin 3) (u : Line₁) (d : Fin 22) : 1 ≤ ancNat t u d :=
  le_trans Nat.one_le_two_pow (ancNat_bounds t u d).1

theorem ancNat_lt (t : Fin 3) (u : Line₁) (d : Fin 22) : ancNat t u d < 2 * N := by
  have h2 := (ancNat_bounds t u d).2
  have hd : 22 - d.val ≤ 22 := Nat.sub_le _ _
  have hle : 2 ^ (22 - d.val) ≤ 2 ^ 22 := Nat.pow_le_pow_right (by decide) hd
  have h2N : 2 ^ 22 = 2 * N := by decide
  omega

def ancVertex (t : Fin 3) (u : Line₁) (d : Fin 22) : Vertex :=
  ⟨ancNat t u d - 1, by
    have h1 := ancNat_pos t u d
    have h2 := ancNat_lt t u d
    omega⟩

theorem ancVertex_val_succ (t : Fin 3) (u : Line₁) (d : Fin 22) :
    (ancVertex t u d).val + 1 = (N + location t u) / 2 ^ d.val := by
  dsimp only [ancVertex]
  have h1 := ancNat_pos t u d
  unfold ancNat at h1 ⊢
  omega

theorem ancVertex_ne_of_depth_ne {t : Fin 3} {u₁ u₂ : Line₁} {d₁ d₂ : Fin 22} (hne : d₁ ≠ d₂) :
    ancVertex t u₁ d₁ ≠ ancVertex t u₂ d₂ := by
  intro heq
  have hval : ancNat t u₁ d₁ = ancNat t u₂ d₂ := by
    have := congrArg Fin.val heq
    dsimp only [ancVertex] at this
    have := ancNat_pos t u₁ d₁
    have := ancNat_pos t u₂ d₂
    omega
  have b1 := ancNat_bounds t u₁ d₁
  have b2 := ancNat_bounds t u₂ d₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hle : 22 - d₂.val ≤ 21 - d₁.val := by omega
    have hp : 2 ^ (22 - d₂.val) ≤ 2 ^ (21 - d₁.val) := Nat.pow_le_pow_right (by decide) hle
    omega
  · have hle : 22 - d₁.val ≤ 21 - d₂.val := by omega
    have hp : 2 ^ (22 - d₁.val) ≤ 2 ^ (21 - d₂.val) := Nat.pow_le_pow_right (by decide) hle
    omega

def levelSet (s : Sound.Sample) (t : Fin 3) (d : Fin 22) : Finset Vertex :=
  s.val.image fun u => ancVertex t u d

def levelVerts (s : Sound.Sample) (t : Fin 3) (d : Fin 22) : List Vertex :=
  (levelSet s t d).sort (· ≤ ·)

def treeVerts (s : Sound.Sample) (t : Fin 3) : List (Fin 3 × Vertex) :=
  ((List.finRange 22).flatMap fun d => levelVerts s t d).map fun v => (t, v)

def disclosedVerts (s : Sound.Sample) : List (Fin 3 × Vertex) :=
  treeVerts s 0 ++ treeVerts s 1 ++ treeVerts s 2

theorem mem_levelVerts (s : Sound.Sample) (t : Fin 3) (d : Fin 22) (v : Vertex) :
    v ∈ levelVerts s t d ↔ ∃ u ∈ s.val, (N + location t u) / 2 ^ d.val = v.val + 1 := by
  simp only [levelVerts, Finset.mem_sort, levelSet, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, (ancVertex_val_succ t u d).symm⟩
  · rintro ⟨u, hu, h⟩
    refine ⟨u, hu, Fin.ext ?_⟩
    have := ancVertex_val_succ t u d
    omega

theorem mem_treeVerts (s : Sound.Sample) (t : Fin 3) (p : Fin 3 × Vertex) :
    p ∈ treeVerts s t ↔ p.1 = t ∧ ∃ u ∈ s.val, ∃ d : Fin 22,
      (N + location t u) / 2 ^ d.val = p.2.val + 1 := by
  simp only [treeVerts, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and, mem_levelVerts]
  constructor
  · rintro ⟨v, ⟨d, u, hu, h⟩, rfl⟩
    exact ⟨rfl, u, hu, d, h⟩
  · rcases p with ⟨t', v⟩
    rintro ⟨rfl, u, hu, d, h⟩
    exact ⟨v, ⟨d, u, hu, h⟩, rfl⟩

theorem mem_disclosedVerts_iff (att : Fin 8) (s : Sound.Sample) (t : Fin 3) (v : Vertex) :
    (t, v) ∈ disclosedVerts s ↔ disclose att s (.inl ((att, t), v)) := by
  simp only [disclosedVerts, List.mem_append, mem_treeVerts, disclose, true_and]
  constructor
  · rintro ((⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩) <;> exact h
  · intro h
    fin_cases t
    · exact Or.inl (Or.inl ⟨rfl, h⟩)
    · exact Or.inl (Or.inr ⟨rfl, h⟩)
    · exact Or.inr ⟨rfl, h⟩

theorem levelVerts_nodup (s : Sound.Sample) (t : Fin 3) (d : Fin 22) :
    (levelVerts s t d).Nodup :=
  Finset.sort_nodup _ _

theorem treeVerts_nodup (s : Sound.Sample) (t : Fin 3) : (treeVerts s t).Nodup := by
  unfold treeVerts
  apply List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2)
  rw [List.nodup_flatMap]
  refine ⟨fun d _ => levelVerts_nodup s t d, ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij v hv1 hv2
  have hi' : i < 22 := by simpa using hi
  have hj' : j < 22 := by simpa using hj
  have hcast1 : (List.finRange 22)[i]'hi = ⟨i, hi'⟩ := by
    apply Fin.ext; simp
  have hcast2 : (List.finRange 22)[j]'hj = ⟨j, hj'⟩ := by
    apply Fin.ext; simp
  rw [hcast1] at hv1
  rw [hcast2] at hv2
  obtain ⟨u1, _, h1⟩ := (mem_levelVerts s t ⟨i, hi'⟩ v).mp hv1
  obtain ⟨u2, _, h2⟩ := (mem_levelVerts s t ⟨j, hj'⟩ v).mp hv2
  have hne : (⟨i, hi'⟩ : Fin 22) ≠ ⟨j, hj'⟩ :=
    fun he => Nat.ne_of_lt hij (congrArg Fin.val he)
  apply ancVertex_ne_of_depth_ne (t := t) (u₁ := u1) (u₂ := u2) hne
  apply Fin.ext
  have a1 := ancVertex_val_succ t u1 ⟨i, hi'⟩
  have a2 := ancVertex_val_succ t u2 ⟨j, hj'⟩
  omega

theorem disclosedVerts_nodup (s : Sound.Sample) : (disclosedVerts s).Nodup := by
  unfold disclosedVerts
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨treeVerts_nodup s 0, treeVerts_nodup s 1, ?_⟩, treeVerts_nodup s 2, ?_⟩
  · intro x hx y hy hxy
    subst hxy
    have h0 := ((mem_treeVerts s 0 x).mp hx).1
    have h1 := ((mem_treeVerts s 1 x).mp hy).1
    rw [h0] at h1; exact (by decide : (0 : Fin 3) ≠ 1) h1
  · intro x hx y hy hxy
    subst hxy
    have h2 := ((mem_treeVerts s 2 x).mp hy).1
    rcases List.mem_append.mp hx with h0 | h1
    · have h0' := ((mem_treeVerts s 0 x).mp h0).1
      rw [h0'] at h2; exact (by decide : (0 : Fin 3) ≠ 2) h2
    · have h1' := ((mem_treeVerts s 1 x).mp h1).1
      rw [h1'] at h2; exact (by decide : (1 : Fin 3) ≠ 2) h2

theorem sample_card_eq (s : Sound.Sample) : s.val.card = 21 := by
  have h1 : Fintype.card ↥s.val = 21 := by
    rw [Fintype.card_congr (V2.Sound.IOP.enumSet s).symm, Fintype.card_fin]
  rwa [Fintype.card_coe] at h1

theorem levelSet_card_le (s : Sound.Sample) (t : Fin 3) (d : Fin 22) :
    (levelSet s t d).card ≤ min 21 ((if t = 2 then 524287 else 2097151) / 2 ^ d.val + 1) := by
  apply le_min
  · exact Finset.card_image_le.trans (le_of_eq (sample_card_eq s))
  · have hN : N = 2 ^ 21 := by decide
    have hpos : 0 < 2 ^ d.val := Nat.two_pow_pos d.val
    have hdiv : ∀ u : Line₁, ancNat t u d = 2 ^ (21 - d.val) + location t u / 2 ^ d.val := by
      intro u
      unfold ancNat
      have hd : d.val ≤ 21 := Nat.le_of_lt_succ d.isLt
      have hpow : N = 2 ^ d.val * 2 ^ (21 - d.val) := by
        rw [hN, ← pow_add, Nat.add_sub_cancel' hd]
      rw [hpow, Nat.mul_add_div hpos]
    let b := if t = 2 then 524287 else 2097151
    let f : ℕ → Vertex := fun q =>
      if h : 2 ^ (21 - d.val) + q - 1 < 2 * N - 1 then ⟨2 ^ (21 - d.val) + q - 1, h⟩ else 0
    have hsub : levelSet s t d ⊆ (Finset.range (b / 2 ^ d.val + 1)).image f := by
      intro v hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
      refine Finset.mem_image.mpr ⟨location t u / 2 ^ d.val, ?_, ?_⟩
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (location_le_max t u)))
      · apply Fin.ext
        have hlt : ancNat t u d - 1 < 2 * N - 1 := (ancVertex t u d).isLt
        rw [hdiv u] at hlt
        dsimp only [f, ancVertex]
        rw [dif_pos hlt, hdiv u]
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (by rw [Finset.card_range]))

theorem treeVerts_length_le (s : Sound.Sample) (t : Fin 3) :
    (treeVerts s t).length ≤ if t = 2 then 348 else 388 := by
  have hlen : (treeVerts s t).length = ∑ d : Fin 22, (levelSet s t d).card := by
    simp only [treeVerts, List.length_map, List.length_flatMap, levelVerts, Finset.length_sort]
    rw [← Fin.sum_univ_def]
  rw [hlen]
  have hsum : ∑ d : Fin 22, (levelSet s t d).card ≤
      ∑ d : Fin 22, min 21 ((if t = 2 then 524287 else 2097151) / 2 ^ d.val + 1) :=
    Finset.sum_le_sum fun d _ => levelSet_card_le s t d
  refine hsum.trans ?_
  fin_cases t <;> decide

theorem disclosedVerts_length_le (s : Sound.Sample) :
    (disclosedVerts s).length ≤ 1124 := by
  simp only [disclosedVerts, List.length_append]
  have h0 := treeVerts_length_le s 0
  have h1 := treeVerts_length_le s 1
  have h2 := treeVerts_length_le s 2
  simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ite_false, ite_true] at h0 h1 h2
  omega

/-! ### Part 3: Binary-heap parent uniqueness and bottom-up order -/

theorem vertex_inl_val (j : Leaf) : (vertex (.inl j)).val = N - 1 + j.val := by
  change (finSumFinEquiv (Sum.inr j)).val = N - 1 + j.val
  simp

theorem vertex_inr_val (j : Parent) : (vertex (.inr j)).val = j.val := by
  change (finSumFinEquiv (Sum.inl j)).val = j.val
  simp

theorem left_ne_right (a b : Parent) : left a ≠ right b := by
  intro h
  have := congrArg Fin.val h
  simp only [left, right] at this
  omega

theorem left_inj : Function.Injective left := by
  intro a b h
  have := congrArg Fin.val h
  simp only [left] at this
  exact Fin.ext (by omega)

theorem right_inj : Function.Injective right := by
  intro a b h
  have := congrArg Fin.val h
  simp only [right] at this
  exact Fin.ext (by omega)

theorem left_val_gt (j : Parent) : (vertex (.inr j)).val < (left j).val := by
  rw [vertex_inr_val]; simp [left]; omega

theorem right_val_gt (j : Parent) : (vertex (.inr j)).val < (right j).val := by
  rw [vertex_inr_val]; simp [right]; omega

/-- In `disclosedVerts s`, if an internal vertex `(t, vertex (.inr j))` appears at index `a`,
and a child `(t, c)` (`c = left j` or `c = right j`) appears at index `b`, then `b < a`. -/
theorem disclosedVerts_child_before_parent (s : Sound.Sample)
    (a b : Fin (disclosedVerts s).length) (t : Fin 3) (j : Parent) (c : Vertex)
    (ha : (disclosedVerts s)[a] = (t, vertex (.inr j)))
    (hb : (disclosedVerts s)[b] = (t, c))
    (hc : c = left j ∨ c = right j) : b.val < a.val := by
  have hdepth : ∀ (d : Fin 22) (v : Vertex), v ∈ levelVerts s t d →
      2 ^ (21 - d.val) ≤ v.val + 1 ∧ v.val + 1 < 2 ^ (22 - d.val) := by
    intro d v hv
    obtain ⟨u, _, h⟩ := (mem_levelVerts s t d v).mp hv
    rw [← h]
    exact ancNat_bounds t u d
  have hchild_half : (c.val + 1) / 2 = (vertex (.inr j)).val + 1 := by
    rw [vertex_inr_val]
    rcases hc with rfl | rfl <;> simp [left, right] <;> omega
  have htree_idx : ∀ (k : Fin (disclosedVerts s).length) (v : Vertex),
      (disclosedVerts s)[k] = (t, v) →
      ∃ k' : Fin (treeVerts s t).length,
        (treeVerts s t)[k'] = (t, v) ∧
        k.val = (if t = 0 then 0 else if t = 1 then (treeVerts s 0).length
          else (treeVerts s 0).length + (treeVerts s 1).length) + k'.val := by
    intro k v hk
    let n0 := (treeVerts s 0).length
    let n1 := (treeVerts s 1).length
    let n2 := (treeVerts s 2).length
    have hmem_t : ∀ (t₀ : Fin 3) (idx : ℕ) (hidx : idx < (treeVerts s t₀).length),
        ((treeVerts s t₀)[idx]).1 = t₀ := fun t₀ idx hidx =>
      ((mem_treeVerts s t₀ _).mp (List.getElem_mem hidx)).1
    have hlen : (disclosedVerts s).length = (n0 + n1) + n2 := by
      simp [disclosedVerts, n0, n1, n2, Nat.add_assoc]
    by_cases c0 : k.val < n0
    · have hc01 : k.val < (treeVerts s 0 ++ treeVerts s 1).length := by
        rw [List.length_append]; omega
      have hget : (disclosedVerts s)[k.val] = (treeVerts s 0)[k.val]'c0 := by
        unfold disclosedVerts
        rw [List.getElem_append_left hc01, List.getElem_append_left c0]
      have ht0 : t = 0 :=
        (congrArg Prod.fst (hk.symm.trans hget)).trans (hmem_t 0 k.val c0)
      subst ht0
      exact ⟨⟨k.val, c0⟩, hget.symm.trans hk, by simp⟩
    · by_cases c1 : k.val < n0 + n1
      · have hc01 : k.val < (treeVerts s 0 ++ treeVerts s 1).length := by
          rw [List.length_append]; exact c1
        have hget : (disclosedVerts s)[k.val] = (treeVerts s 1)[k.val - n0]'(by omega) := by
          unfold disclosedVerts
          rw [List.getElem_append_left hc01, List.getElem_append_right (Nat.le_of_not_lt c0)]
        have ht1 : t = 1 :=
          (congrArg Prod.fst (hk.symm.trans hget)).trans (hmem_t 1 (k.val - n0) (by omega))
        subst ht1
        exact ⟨⟨k.val - n0, by omega⟩, hget.symm.trans hk, by simp [n0]; omega⟩
      · have hge01 : (treeVerts s 0 ++ treeVerts s 1).length ≤ k.val := by
          rw [List.length_append]; omega
        have hget : (disclosedVerts s)[k.val] = (treeVerts s 2)[k.val - (n0 + n1)]'(by omega) := by
          unfold disclosedVerts
          rw [List.getElem_append_right hge01]
          simp [List.length_append, n0, n1]
        have ht2 : t = 2 :=
          (congrArg Prod.fst (hk.symm.trans hget)).trans (hmem_t 2 (k.val - (n0 + n1)) (by omega))
        subst ht2
        exact ⟨⟨k.val - (n0 + n1), by omega⟩, hget.symm.trans hk, by simp [n0, n1]; omega⟩
  obtain ⟨a', ha', ha_off⟩ := htree_idx a (vertex (.inr j)) ha
  obtain ⟨b', hb', hb_off⟩ := htree_idx b c hb
  rw [ha_off, hb_off]
  apply Nat.add_lt_add_left
  have hL_len : ((List.finRange 22).flatMap (levelVerts s t)).length = (treeVerts s t).length := by
    simp [treeVerts]
  have ha_lt : a'.val < ((List.finRange 22).flatMap (levelVerts s t)).length := by
    rw [hL_len]; exact a'.isLt
  have hb_lt : b'.val < ((List.finRange 22).flatMap (levelVerts s t)).length := by
    rw [hL_len]; exact b'.isLt
  have haL : ((List.finRange 22).flatMap (levelVerts s t))[a'.val]'ha_lt = vertex (.inr j) := by
    have h1 := congrArg Prod.snd ha'
    have h2 : (treeVerts s t)[a'.val]'a'.isLt = (t, ((List.finRange 22).flatMap (levelVerts s t))[a'.val]'ha_lt) := by
      unfold treeVerts
      exact List.getElem_map _
    exact (congrArg Prod.snd h2).symm.trans h1
  have hbL : ((List.finRange 22).flatMap (levelVerts s t))[b'.val]'hb_lt = c := by
    have h1 := congrArg Prod.snd hb'
    have h2 : (treeVerts s t)[b'.val]'b'.isLt = (t, ((List.finRange 22).flatMap (levelVerts s t))[b'.val]'hb_lt) := by
      unfold treeVerts
      exact List.getElem_map _
    exact (congrArg Prod.snd h2).symm.trans h1
  have hflat : ∀ (ds : List (Fin 22)) (p q : ℕ)
      (hp : p < (ds.flatMap (levelVerts s t)).length)
      (hq : q < (ds.flatMap (levelVerts s t)).length),
      ds.Pairwise (· < ·) →
      (∀ d₁ ∈ ds, ∀ d₂ ∈ ds,
        (ds.flatMap (levelVerts s t))[p] ∈ levelVerts s t d₁ →
        (ds.flatMap (levelVerts s t))[q] ∈ levelVerts s t d₂ → d₁ < d₂) →
      p < q := by
    intro ds
    induction ds with
    | nil => intro p _ hp; simp at hp
    | cons d rest ih =>
      intro p q hp hq hpw hlt
      simp only [List.flatMap_cons, List.length_append] at hp hq
      have hpw' := List.pairwise_cons.mp hpw
      by_cases hp0 : p < (levelVerts s t d).length
      · by_cases hq0 : q < (levelVerts s t d).length
        · exfalso
          have hpm : ((d :: rest).flatMap (levelVerts s t))[p] ∈ levelVerts s t d := by
            simp only [List.flatMap_cons, List.getElem_append_left hp0]
            exact List.getElem_mem hp0
          have hqm : ((d :: rest).flatMap (levelVerts s t))[q] ∈ levelVerts s t d := by
            simp only [List.flatMap_cons, List.getElem_append_left hq0]
            exact List.getElem_mem hq0
          exact lt_irrefl d (hlt d (List.mem_cons_self ..) d (List.mem_cons_self ..) hpm hqm)
        · omega
      · by_cases hq0 : q < (levelVerts s t d).length
        · exfalso
          have hmem : ((d :: rest).flatMap (levelVerts s t))[p] ∈
              rest.flatMap (levelVerts s t) := by
            simp only [List.flatMap_cons, List.getElem_append_right (Nat.le_of_not_lt hp0)]
            exact List.getElem_mem (by omega)
          obtain ⟨d₁, hd₁, hpm⟩ := List.mem_flatMap.mp hmem
          have hqm : ((d :: rest).flatMap (levelVerts s t))[q] ∈ levelVerts s t d := by
            simp only [List.flatMap_cons, List.getElem_append_left hq0]
            exact List.getElem_mem hq0
          exact lt_asymm
            (hlt d₁ (List.mem_cons_of_mem _ hd₁) d (List.mem_cons_self ..) hpm hqm)
            (hpw'.1 d₁ hd₁)
        · have hp' : p - (levelVerts s t d).length < (rest.flatMap (levelVerts s t)).length := by omega
          have hq' : q - (levelVerts s t d).length < (rest.flatMap (levelVerts s t)).length := by omega
          have hrec := ih (p - (levelVerts s t d).length) (q - (levelVerts s t d).length)
            hp' hq' hpw'.2 (fun d₁ hd₁ d₂ hd₂ hm1 hm2 => by
              apply hlt d₁ (List.mem_cons_of_mem _ hd₁) d₂ (List.mem_cons_of_mem _ hd₂)
              · simpa only [List.flatMap_cons, List.getElem_append_right (Nat.le_of_not_lt hp0)] using hm1
              · simpa only [List.flatMap_cons, List.getElem_append_right (Nat.le_of_not_lt hq0)] using hm2)
          omega
  apply hflat (List.finRange 22) b'.val a'.val hb_lt ha_lt
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_finRange]
    exact hij
  · intro d₁ _ d₂ _ hb1 ha2
    rw [hbL] at hb1
    rw [haL] at ha2
    have h1 := hdepth d₁ c hb1
    have h2 := hdepth d₂ (vertex (.inr j)) ha2
    by_contra hge
    have hle : d₂.val ≤ d₁.val := Fin.not_lt.mp hge
    have hpow_le : 2 ^ (22 - d₁.val) ≤ 2 ^ (22 - d₂.val) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h2mul : 2 * ((vertex (.inr j)).val + 1) ≤ c.val + 1 := by omega
    have hpow_eq : 2 * 2 ^ (21 - d₂.val) = 2 ^ (22 - d₂.val) := by
      have : 22 - d₂.val = (21 - d₂.val) + 1 := by omega
      rw [this, pow_succ, mul_comm]
    omega

/-! ### Part 4: Disjoint store, transcript-only invariant, and single-pay bounds -/

def combineStore (h_pure P_tx : Store) : Store := fun k =>
  if (h_pure k).isSome then h_pure k else P_tx k

def DisjointDom (h_pure P_tx : Store) : Prop :=
  ∀ k, (h_pure k).isSome → P_tx k = none

def releasedTx : Outcome → V2.ZK.Campaign.Seeded.Online.Event → Option (Bytes × Digest)
  | .published _ _ l, .inr j => l (.inr j)
  | _, _ => none

def publishTx (h_pure P_tx : Store) (o : Outcome) : Store := fun k =>
  if (P_tx k).isSome then P_tx k
  else if (h_pure k).isSome then none
  else if hit : ∃ z, ∃ j, releasedTx o j = some (k, z) then some hit.choose else none

theorem publishTx_disjoint {h_pure P_tx : Store} {o : Outcome}
    (hdisj : DisjointDom h_pure P_tx) :
    DisjointDom h_pure (publishTx h_pure P_tx o) := by
  intro k hk
  unfold publishTx
  have hp : P_tx k = none := hdisj k hk
  simp [hp, hk]

/-- Transcript-only domain and non-squeeze output invariant for `P_tx`:
every key in `P_tx` is neither a Merkle key nor `[]`, either is a `j = 0` initial key for
some queried payment `i ∈ qs` or has its state-digest field (`offset 34` at length 66,
`offset 0` otherwise) in `txParents`, and every non-squeeze key's output digest is in `txParents`. -/
def TxOnly {I : Type} (family : I → PublicPayment)
    (P_tx : Store) (qs : List I) (txParents : List Digest) : Prop :=
  ∀ k, (P_tx k).isSome →
    ¬ Exchange.leaf k ∧ (∀ l r, k ≠ Exchange.branch l r) ∧ k ≠ [] ∧
    ((∃ i ∈ qs, k.length = Exchange.header.length + 2037 + 32 ∧
        Strict.Sequential.slice k Exchange.header.length 2037 =
          Strict.Run.publicBytes (family i).data (family i).envelope) ∨
     (k.length = 66 ∧ Exchange.digest k 34 ∈ txParents) ∨
     (k.length ≠ 66 ∧ k.length ≠ Exchange.header.length + 2037 + 32 ∧
        Exchange.digest k 0 ∈ txParents)) ∧
    (∀ d, P_tx k = some d → ¬(33 ≤ k.length ∧ k.length ≤ 35 ∧ k[32]? = some 1) → d ∈ txParents)

/-- The list of `≤ 245` non-squeeze state digests (`parentAt` plus final step `244`)
for a single attempt `att`. -/
def txParentsOf (e : Fin orderF ≃ F) (x : AllWords) (att : Fin 8) : List Digest :=
  let y := replies (Wire.nodes x) att
  let s := stops e y
  (List.finRange 245).filterMap fun j =>
    if h : j.val = 0 then some (y ⟨244, by decide⟩)
    else some (y ⟨parentAt s j.val, (backwards s j.val h).trans j.isLt⟩)

theorem txParentsOf_length_le (e : Fin orderF ≃ F) (x : AllWords) (att : Fin 8) :
    (txParentsOf e x att).length ≤ 245 := by
  unfold txParentsOf
  exact (List.length_filterMap_le _ _).trans (by simp)

theorem mem_txParentsOf (e : Fin orderF ≃ F) (x : AllWords) (att : Fin 8)
    (j : Fin 245) (hj0 : j.val ≠ 0) :
    let y := replies (Wire.nodes x) att
    let s := stops e y
    y ⟨parentAt s j.val, (backwards s j.val hj0).trans j.isLt⟩ ∈ txParentsOf e x att := by
  unfold txParentsOf
  refine List.mem_filterMap.mpr ⟨j, List.mem_finRange j, ?_⟩
  simp only [hj0, dite_false]

theorem mem_txParentsOf_244 (e : Fin orderF ≃ F) (x : AllWords) (att : Fin 8) :
    replies (Wire.nodes x) att ⟨244, by decide⟩ ∈ txParentsOf e x att := by
  unfold txParentsOf
  refine List.mem_filterMap.mpr ⟨⟨0, by decide⟩, List.mem_finRange _, ?_⟩
  simp

theorem last244_not_selected (att : Fin 8) :
    hashAt (att, ⟨244, by decide⟩) ∉ Set.range selected := by
  rintro ⟨⟨i', row⟩, h⟩
  rcases row with a | a | c
  · simp only [selected, atRow, old, hashAt, Equiv.apply_eq_iff_eq, reduceCtorEq] at h
  · simp only [selected, atRow, hashAt, Equiv.apply_eq_iff_eq, Sum.inr.injEq, reduceCtorEq] at h
  · simp only [selected, atRow, hashAt, Equiv.apply_eq_iff_eq, Sum.inr.injEq, Sum.inl.injEq,
      Prod.mk.injEq] at h
    have hval : (number c).val = 244 := congrArg Fin.val h.2
    rcases c with ⟨a, b⟩ | k | k
    · simp only [number] at hval; omega
    · simp only [number] at hval; omega
    · simp only [number] at hval
      have hord : (Schedule.ordinary k).val ≠ 244 := by fin_cases k <;> decide
      exact hord hval

theorem nonSqueeze_is_parent_or_244 (s : Strict.Sequential.Stops) (j : Fin 245)
    (hns : operation s j.val ≠ .skip)
    (hnsq : ∀ tail, operation s j.val = .readAt tail →
      ¬(1 ≤ tail.length ∧ tail.length ≤ 3 ∧ tail[0]? = some 1)) :
    j.val = 244 ∨ ∃ k : Fin 245, k.val ≠ 0 ∧ parentAt s k.val = j.val := by
  rcases j with ⟨n, hjlt⟩
  dsimp only at hns hnsq ⊢
  by_cases h0 : n = 0
  · right; exact ⟨⟨1, by decide⟩, by decide, by simp [parentAt, beginAt, h0]⟩
  · by_cases h82 : n < 82
    · have hmod : (n - 1) % 3 = 0 ∨ (n - 1) % 3 = 1 ∨ (n - 1) % 3 = 2 := by omega
      rcases hmod with hm | hm | hm
      · right; refine ⟨⟨n + 1, by omega⟩, by dsimp; omega, ?_⟩
        dsimp only; unfold parentAt beginAt; split_ifs <;> omega
      · exfalso
        have hop : operation s n = .readAt [1] := by
          unfold operation tripleAt; simp [h0, h82, hm]
        exact hnsq [1] hop (by decide)
      · right; refine ⟨⟨n + 1, by omega⟩, by dsimp; omega, ?_⟩
        dsimp only; unfold parentAt beginAt; split_ifs <;> omega
    · by_cases heq82 : n = 82
      · right; exact ⟨⟨83, by decide⟩, by decide, by simp [parentAt, beginAt, heq82]⟩
      · by_cases h131 : n < 131
        · exfalso
          have hop : operation s n =
              (if (n - 83) % 16 ≤ (s.outside ⟨(n - 83) / 16, by omega⟩).val
               then .readAt [1, ((n - 83) / 16 : ℕ).toUInt8, ((n - 83) % 16 : ℕ).toUInt8]
               else .skip) := by
            unfold operation
            simp only [h0, h82, heq82, h131, ite_false, dite_true]
          split_ifs at hop
          · exact hnsq _ hop (by simp)
          · exact hns hop
        · by_cases h134 : n < 134
          · right; refine ⟨⟨n + 1, by omega⟩, by dsimp; omega, ?_⟩
            dsimp only; unfold parentAt beginAt; split_ifs <;> omega
          · by_cases h192 : n < 192
            · exfalso
              have hop : operation s n =
                  .readAt [1, ((n - 134) / 2 + 1).toUInt8, ((n - 134) % 2).toUInt8] := by
                unfold operation
                simp only [h0, h82, heq82, h131, h192, ite_false, dite_false, ite_true,
                  show n ≠ 131 by omega, show n ≠ 132 by omega, show n ≠ 133 by omega]
              exact hnsq _ hop (by simp)
            · by_cases h204 : n ≤ 204
              · have hcases : n = 192 ∨ n = 193 ∨ n = 194 ∨ n = 195 ∨ n = 196 ∨ n = 197 ∨
                    n = 198 ∨ n = 199 ∨ n = 200 ∨ n = 201 ∨ n = 202 ∨ n = 203 ∨ n = 204 := by omega
                rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · right; exact ⟨⟨193, by decide⟩, by decide, by simp [parentAt, middleAt]⟩
                · right; exact ⟨⟨194, by decide⟩, by decide, by simp [parentAt, middleAt]⟩
                · exfalso; exact hnsq [1] (by simp [operation, tripleAt]) (by decide)
                · right; exact ⟨⟨196, by decide⟩, by decide, by simp [parentAt, middleAt]⟩
                · right; exact ⟨⟨197, by decide⟩, by decide, by simp [parentAt, middleAt]⟩
                · exfalso; exact hnsq [1, 0] (by simp [operation, foldAt]) (by decide)
                · exfalso; exact hnsq [1, 1] (by simp [operation, foldAt]) (by decide)
                · right; exact ⟨⟨200, by decide⟩, by decide, by simp [parentAt, middleAt]⟩
                · right; exact ⟨⟨201, by decide⟩, by decide, by simp [parentAt, middleAt]⟩
                · exfalso; exact hnsq [1, 0] (by simp [operation, foldAt]) (by decide)
                · exfalso; exact hnsq [1, 1] (by simp [operation, foldAt]) (by decide)
                · right; exact ⟨⟨204, by decide⟩, by decide, by simp [parentAt, endAt]⟩
                · right; exact ⟨⟨205, by decide⟩, by decide, by simp [parentAt, endAt]⟩
              · by_cases h221 : n < 221
                · have hop : operation s n =
                      (if (n - 205) / 2 ≤ s.scan.val
                       then .readAt [if n % 2 = 1 then 1 else 2] else .skip) := by
                    unfold operation
                    have hn1 : ¬ n < 131 := by omega
                    have hn2 : ¬ n < 192 := by omega
                    have hn3 : ¬ n < 196 := by omega
                    have hn4 : ¬ n < 200 := by omega
                    have hn5 : ¬ n < 204 := by omega
                    simp only [h0, h82, heq82, hn1, hn2, hn3, hn4, hn5, h221, ite_false, dite_false, ite_true,
                      show n ≠ 131 by omega, show n ≠ 132 by omega, show n ≠ 133 by omega,
                      show n ≠ 192 by omega, show n ≠ 204 by omega]
                  by_cases hle : (n - 205) / 2 ≤ s.scan.val
                  · rw [if_pos hle] at hop
                    by_cases hodd : n % 2 = 1
                    · exfalso; rw [if_pos hodd] at hop; exact hnsq [1] hop (by decide)
                    · by_cases hlt : (n - 205) / 2 < s.scan.val
                      · right; refine ⟨⟨n + 1, by omega⟩, by dsimp; omega, ?_⟩
                        dsimp only; unfold parentAt endAt; split_ifs <;> omega
                      · right; refine ⟨⟨221, by decide⟩, by decide, ?_⟩
                        dsimp only; unfold parentAt endAt; split_ifs <;> omega
                  · exfalso; rw [if_neg hle] at hop; exact hns hop
                · by_cases h224 : n < 224
                  · have hcases : n = 221 ∨ n = 222 ∨ n = 223 := by omega
                    rcases hcases with rfl | rfl | rfl
                    · right; exact ⟨⟨222, by decide⟩, by decide, by simp [parentAt, endAt]⟩
                    · exfalso; exact hnsq [1] (by simp [operation, tripleAt]) (by decide)
                    · right; exact ⟨⟨224, by decide⟩, by decide, by simp [parentAt, endAt]⟩
                  · by_cases h244 : n = 244
                    · exact Or.inl h244
                    · have hmod : (n - 224) % 3 = 0 ∨ (n - 224) % 3 = 1 ∨ (n - 224) % 3 = 2 := by omega
                      rcases hmod with hm | hm | hm
                      · right; refine ⟨⟨n + 1, by omega⟩, by dsimp; omega, ?_⟩
                        dsimp only; unfold parentAt endAt; split_ifs <;> omega
                      · exfalso
                        have hop : operation s n = .readAt [1] := by
                          unfold operation tripleAt
                          have hn1 : ¬ n < 131 := by omega
                          have hn2 : ¬ n < 192 := by omega
                          have hn3 : ¬ n < 196 := by omega
                          have hn4 : ¬ n < 200 := by omega
                          have hn5 : ¬ n < 204 := by omega
                          have hn6 : ¬ n < 221 := by omega
                          simp [h0, h82, heq82, hn1, hn2, hn3, hn4, hn5, hn6, h224,
                            show n ≠ 131 by omega, show n ≠ 132 by omega, show n ≠ 133 by omega,
                            show n ≠ 192 by omega, show n ≠ 204 by omega, hm]
                        exact hnsq [1] hop (by decide)
                      · right; refine ⟨⟨n + 1, by omega⟩, by dsimp; omega, ?_⟩
                        dsimp only; unfold parentAt endAt; split_ifs <;> omega

theorem absorb_nonSqueeze_out_mem (e : Fin orderF ≃ F) (x : AllWords) (v : Fields)
    (a : V2.ZK.Campaign.Seeded.Online.Input) (att : Fin 8) (j : Fin 245) (k : Bytes)
    (hk : Wire.absorb x v e a att j = some k)
    (hnsq : ¬(33 ≤ k.length ∧ k.length ≤ 35 ∧ k[32]? = some 1)) :
    x (hashAt (att, j)) ∈ txParentsOf e x att := by
  set y := replies (Wire.nodes x) att
  set s := stops e y
  have hxj : x (hashAt (att, j)) = y j := by
    dsimp only [y]; unfold replies answer Wire.nodes; rfl
  rw [hxj]
  have hop_ns : operation s j.val ≠ .skip := by
    intro hsk
    unfold Wire.absorb at hk
    change (match operation s j.val with | .start => _ | .reseedAt => _ | .readAt _ => _ | .absorb _ => _ | .skip => none) = some k at hk
    rw [hsk] at hk; cases hk
  have hop_nsq : ∀ tail, operation s j.val = .readAt tail →
      ¬(1 ≤ tail.length ∧ tail.length ≤ 3 ∧ tail[0]? = some 1) := by
    intro tail hrt ⟨h1, h3, h0⟩
    unfold Wire.absorb at hk
    change (match operation s j.val with | .start => _ | .reseedAt => _ | .readAt _ => _ | .absorb _ => _ | .skip => none) = some k at hk
    rw [hrt] at hk
    obtain ⟨d₀, rfl⟩ : ∃ d₀, octets d₀ ++ tail = k := ⟨_, Option.some.inj hk⟩
    apply hnsq
    have hlen : (octets d₀ ++ tail).length = 32 + tail.length := by
      rw [List.length_append, octets, List.length_ofFn]
    have h32 : (octets d₀ ++ tail)[32]? = tail[0]? := by
      rw [List.getElem?_append_right (by simp [octets])]
      simp [octets]
    exact ⟨by omega, by omega, h32.trans h0⟩
  rcases nonSqueeze_is_parent_or_244 s j hop_ns hop_nsq with h244 | ⟨m, hm0, hpar⟩
  · have hjeq : j = ⟨244, by decide⟩ := Fin.ext h244
    rw [hjeq]
    exact mem_txParentsOf_244 e x att
  · have hjeq : j = ⟨parentAt s m.val, (backwards s m.val hm0).trans m.isLt⟩ := Fin.ext hpar.symm
    rw [hjeq]
    exact mem_txParentsOf e x att m hm0

attribute [local irreducible] Wire.nodes stops replies Wire.contents
  V2.ZK.Campaign.Seeded.Online.root txParentsOf

/-- Structural classification of a single `Wire.absorb` emission, factored over
arbitrary `(op, d₀)` so kernel reduction never touches `Wire.nodes` or `root`. -/
theorem absorb_op_satisfies_TxOnly (x : AllWords) (v : Fields)
    (a : V2.ZK.Campaign.Seeded.Online.Input) (att : Fin 8)
    (op : Op) (d₀ : Digest) (k : Bytes) (txParents : List Digest)
    (hnl : ¬ Exchange.leaf k) (hnb : ∀ l r, k ≠ Exchange.branch l r)
    (hk : (match op with
      | .start => some (initialKey a.bytes ++ octets d₀)
      | .reseedAt => some (Exchange.reseed ++ octets d₀)
      | .readAt tail => some (octets d₀ ++ tail)
      | .absorb r => (Exchange.shape r).map fun (tag, n) =>
          octets d₀ ++ [0, (160 + r).toUInt8] ++ tag ++ Exchange.le32 n ++ Wire.contents x v att r n
      | .skip => none) = some k)
    (hop_len : ∀ tail, op = .readAt tail → 1 ≤ tail.length ∧ tail.length ≤ 4)
    (hd_mem : op ≠ .start → op ≠ .skip → d₀ ∈ txParents) :
    ¬ Exchange.leaf k ∧ (∀ l r, k ≠ Exchange.branch l r) ∧ k ≠ [] ∧
    ((k.length = Exchange.header.length + 2037 + 32 ∧
        Strict.Sequential.slice k Exchange.header.length 2037 = List.ofFn a.bytes.bytes) ∨
     (k.length = 66 ∧ Exchange.digest k 34 ∈ txParents) ∨
     (k.length ≠ 66 ∧ k.length ≠ Exchange.header.length + 2037 + 32 ∧
        Exchange.digest k 0 ∈ txParents)) := by
  cases op with
  | skip => cases hk
  | start =>
    obtain rfl := Option.some.inj hk
    have hlen : (initialKey a.bytes ++ octets d₀).length =
        Exchange.header.length + 2037 + 32 := by
      rw [List.length_append, initLength, octets, List.length_ofFn]
    refine ⟨hnl, hnb, by intro he; rw [he] at hlen; simp [header_length] at hlen, Or.inl ?_⟩
    refine ⟨hlen, ?_⟩
    unfold initialKey Strict.Sequential.slice
    rw [List.append_assoc, List.drop_left]
    simpa only [List.length_ofFn] using
      List.take_left (l₁ := List.ofFn a.bytes.bytes) (l₂ := octets d₀)
  | reseedAt =>
    obtain rfl := Option.some.inj hk
    have hlen : (Exchange.reseed ++ octets d₀).length = 66 := by
      rw [List.length_append, reseed_length, octets, List.length_ofFn]
    have hdig : Exchange.digest (Exchange.reseed ++ octets d₀) 34 = d₀ := by
      have h := Forest.recover Exchange.reseed [] d₀
      rw [List.append_nil, reseed_length] at h
      exact h
    refine ⟨hnl, hnb, by intro he; rw [he] at hlen; simp at hlen,
      Or.inr (Or.inl ⟨hlen, by rw [hdig]; exact hd_mem (by intro h; cases h) (by intro h; cases h)⟩)⟩
  | readAt tail =>
    obtain rfl := Option.some.inj hk
    have htlen : 1 ≤ tail.length ∧ tail.length ≤ 4 := hop_len tail rfl
    have hlen : (octets d₀ ++ tail).length = 32 + tail.length := by
      rw [List.length_append, octets, List.length_ofFn]
    have hdig : Exchange.digest (octets d₀ ++ tail) 0 = d₀ := by
      simpa using Forest.recover [] tail d₀
    refine ⟨hnl, hnb, by intro he; rw [he] at hlen; simp at hlen; omega,
      Or.inr (Or.inr ⟨by omega, by rw [header_length]; omega,
        by rw [hdig]; exact hd_mem (by intro h; cases h) (by intro h; cases h)⟩)⟩
  | absorb r =>
    obtain ⟨⟨tg, n⟩, hsh, rfl⟩ := Option.map_eq_some_iff.mp hk
    dsimp only
    have hlen : (octets d₀ ++ [0, (160 + r).toUInt8] ++ tg ++ Exchange.le32 n ++
        Wire.contents x v att r n).length =
        38 + tg.length + (Wire.contents x v att r n).length := by
      simp only [List.length_append, octets, List.length_ofFn, Exchange.le32,
        List.length_cons, List.length_nil]
      omega
    have hdig : Exchange.digest
        (octets d₀ ++ [0, (160 + r).toUInt8] ++ tg ++ Exchange.le32 n ++ Wire.contents x v att r n) 0 = d₀ := by
      have h := Forest.recover []
        ([0, (160 + r).toUInt8] ++ tg ++ Exchange.le32 n ++ Wire.contents x v att r n) d₀
      simpa only [List.nil_append, List.append_assoc, List.length_nil] using h
    have hclen := contents_length x v att r n tg hsh
    have hsp := shape_props r tg n hsh
    have hne66 : 38 + tg.length + (Wire.contents x v att r n).length ≠ 66 := by
      rw [hclen]; exact hsp.2.1
    have hne2139 : 38 + tg.length + (Wire.contents x v att r n).length ≠
        Exchange.header.length + 2037 + 32 := by
      rw [hclen, header_length]; exact hsp.1
    refine ⟨hnl, hnb, by intro he; rw [he] at hlen; simp at hlen; omega,
      Or.inr (Or.inr ⟨by omega, by omega,
        by rw [hdig]; exact hd_mem (by intro h; cases h) (by intro h; cases h)⟩)⟩

/-- Auxiliary version of `absorb_satisfies_TxOnly` factored over arbitrary `a : Online.Input`. -/
theorem absorb_satisfies_TxOnly_aux (e : Fin orderF ≃ F) (x : AllWords) (v : Fields)
    (a : V2.ZK.Campaign.Seeded.Online.Input) (att : Fin 8) (j : Fin 245)
    (txParents : List Digest) (k : Bytes)
    (hk : Wire.absorb x v e a att j = some k) :
    ¬ Exchange.leaf k ∧ (∀ l r, k ≠ Exchange.branch l r) ∧ k ≠ [] ∧
    ((k.length = Exchange.header.length + 2037 + 32 ∧
        Strict.Sequential.slice k Exchange.header.length 2037 = List.ofFn a.bytes.bytes) ∨
     (k.length = 66 ∧ Exchange.digest k 34 ∈ txParentsOf e x att ++ txParents) ∨
     (k.length ≠ 66 ∧ k.length ≠ Exchange.header.length + 2037 + 32 ∧
        Exchange.digest k 0 ∈ txParentsOf e x att ++ txParents)) := by
  obtain ⟨hnl, hnb⟩ := absorb_ne_leaf_and_branch x v e a att j k hk
  refine absorb_op_satisfies_TxOnly x v a att
    (operation (stops e (replies (Wire.nodes x) att)) j.val)
    (if h : j.val = 0 then V2.ZK.Campaign.Seeded.Online.root (Wire.nodes x) att 0 else
      replies (Wire.nodes x) att ⟨parentAt (stops e (replies (Wire.nodes x) att)) j.val,
        (backwards _ j.val h).trans j.isLt⟩)
    k (txParentsOf e x att ++ txParents) hnl hnb hk
    (fun tail ht => operation_readAt_len _ j.val tail ht) ?_
  intro hns _
  have hj0 : j.val ≠ 0 := by
    intro h0; apply hns; rw [h0]; rfl
  rw [dif_neg hj0]
  exact List.mem_append_left _ (mem_txParentsOf e x att j hj0)

/-- Every key emitted by `Wire.absorb x v e (statement (family i)) att j` satisfies the
`TxOnly` predicate with `i :: qs` and `txParentsOf e x att ++ txParents`. -/
theorem absorb_satisfies_TxOnly {I : Type} (family : I → PublicPayment)
    (e : Fin orderF ≃ F) (x : AllWords) (v : Fields) (att : Fin 8) (j : Fin 245)
    (i : I) (qs : List I) (txParents : List Digest) (k : Bytes)
    (hk : Wire.absorb x v e (statement (family i)) att j = some k) :
    ¬ Exchange.leaf k ∧ (∀ l r, k ≠ Exchange.branch l r) ∧ k ≠ [] ∧
    ((∃ i' ∈ i :: qs, k.length = Exchange.header.length + 2037 + 32 ∧
        Strict.Sequential.slice k Exchange.header.length 2037 =
          Strict.Run.publicBytes (family i').data (family i').envelope) ∨
     (k.length = 66 ∧ Exchange.digest k 34 ∈ txParentsOf e x att ++ txParents) ∨
     (k.length ≠ 66 ∧ k.length ≠ Exchange.header.length + 2037 + 32 ∧
        Exchange.digest k 0 ∈ txParentsOf e x att ++ txParents)) := by
  obtain ⟨hnl, hnb, hne, hcase⟩ := absorb_satisfies_TxOnly_aux e x v (statement (family i)) att j txParents k hk
  refine ⟨hnl, hnb, hne, ?_⟩
  rcases hcase with ⟨hlen, hsl⟩ | h2 | h3
  · rw [statementBytes] at hsl
    exact Or.inl ⟨i, List.mem_cons_self .., hlen, hsl⟩
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

/-- Uniform coordinate-guessing lemma on `Schedule.Rest` for a `Spare` coordinate `c`. -/
theorem chance_updRest_eq (c : Forest.rest selected) (target : Schedule.Rest → Digest)
    (hindep : ∀ u d, target (updRest u c d) = target u) :
    chance (uniformOfFintype Schedule.Rest) (fun u => u.2 c = target u) = 1 / (radix : ℝ) := by
  rw [chance_uniform_eq]
  have hbij : Fintype.card ({u : Schedule.Rest // u.2 c = target u} × Digest) =
      Fintype.card Schedule.Rest := by
    apply Fintype.card_congr
    refine
      { toFun := fun ⟨⟨u, _⟩, d⟩ => updRest u c d
        invFun := fun v =>
          ⟨⟨updRest v c (target v), by
            rw [hindep]; dsimp only [updRest]; exact Function.update_self c (target v) v.2⟩, v.2 c⟩
        left_inv := fun ⟨⟨u, hu⟩, d⟩ => by
          apply Prod.ext
          · apply Subtype.ext
            dsimp only
            rw [hindep, ← hu]
            dsimp only [updRest]
            rw [Function.update_idem, Function.update_eq_self]
          · dsimp only [updRest]; exact Function.update_self c d u.2
        right_inv := fun v => by
          dsimp only [updRest]
          rw [Function.update_idem, Function.update_eq_self] }
  have hcard : (Finset.univ.filter (fun u : Schedule.Rest => u.2 c = target u)).card * radix =
      Fintype.card Schedule.Rest := by
    have h1 := hbij
    rw [Fintype.card_prod, Fintype.card_fin] at h1
    simpa only [Fintype.card_subtype] using h1
  have hrad : (radix : ℝ) ≠ 0 := by exact_mod_cast (by decide : radix ≠ 0)
  have hcardR :
      ((Finset.univ.filter (fun u : Schedule.Rest => u.2 c = target u)).card : ℝ) * (radix : ℝ) =
      (Fintype.card Schedule.Rest : ℝ) := by exact_mod_cast hcard
  have hpos : (Fintype.card Schedule.Rest : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_eq_div_iff hpos hrad]
  linarith

/-- Guard coordinate in `Spare` for a disclosed Merkle vertex `(att, t, v)`. -/
def merkleGuard (att : Fin 8) (t : Fin 3) (v : Vertex) : Forest.rest selected :=
  match vertex.symm v with
  | .inl leaf => ⟨treeSlot ((att, t), .inl leaf), treeSlot_not_selected _⟩
  | .inr par => ⟨V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, t), left par)), treeSlot_not_selected _⟩

theorem merkleGuard_offset (x : AllWords) (val : Fields) (att : Fin 8) (t : Fin 3) (v : Vertex) :
    let k := Wire.tree x val (att, t) v
    Exchange.digest k (match vertex.symm v with | .inl _ => 2 + Forest.width (att, t) | .inr _ => 2) =
      x (merkleGuard att t v).val := by
  dsimp only [Wire.tree, merkleGuard]
  cases hv : vertex.symm v with
  | inl leaf =>
    have h := Forest.recover
      ([0x10, Forest.tag (att, t)] ++
        List.ofFn (fun k : Fin (Forest.width (att, t)) =>
          octet (val.leaf t leaf (k.val / 4)) k.val))
      [] (x (treeSlot ((att, t), .inl leaf)))
    rw [List.append_nil, List.length_append, List.length_ofFn, List.length_cons,
      List.length_cons, List.length_nil] at h
    exact h
  | inr par =>
    have h := Forest.recover [0x52, 2]
      (octets (x (V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, t), right par)))))
      (x (V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, t), left par))))
    simpa only [Exchange.branch, List.length_cons, List.length_nil] using h

/-- Resampling `merkleGuard att t v` does not change `Wire.tree` at any vertex `(t', v') ≠ (t, v)`. -/
theorem tree_updRest_merkleGuard_ne (u : Schedule.Rest) (z : Trial.Pool)
    (val : Fields) (att : Fin 8) (t t' : Fin 3) (v v' : Vertex) (d : Digest)
    (hne : (t', v') ≠ (t, v)) :
    Wire.tree (tape (updRest u (merkleGuard att t v) d) z) val (att, t') v' =
      Wire.tree (tape u z) val (att, t') v' := by
  have hts_inj : Function.Injective treeSlot := fun a b h => by
    simpa only [treeSlot, Schedule.prior, out, Equiv.apply_eq_iff_eq, Sum.inl.injEq,
      Sum.inr.injEq] using h
  unfold Wire.tree
  cases hv' : vertex.symm v' with
  | inl leaf' =>
    dsimp only
    have hslot_ne : treeSlot ((att, t'), .inl leaf') ≠ (merkleGuard att t v).val := by
      unfold merkleGuard
      cases hv : vertex.symm v with
      | inl leaf =>
        intro heq
        have h1 := hts_inj heq
        obtain ⟨ht, hl⟩ := Prod.mk.inj h1
        obtain ⟨_, rfl⟩ := Prod.mk.inj ht
        obtain rfl := Sum.inl.inj hl
        have : v' = v := vertex.symm.injective (hv'.trans hv.symm)
        exact hne (by rw [this])
      | inr par =>
        intro heq
        have h1 := hts_inj heq
        cases (Prod.mk.inj h1).2
    rw [tape_updRest_ne u z (merkleGuard att t v) d hslot_ne]
  | inr par' =>
    dsimp only
    have hL_ne : V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, t'), left par')) ≠
        (merkleGuard att t v).val := by
      unfold merkleGuard
      cases hv : vertex.symm v with
      | inl leaf =>
        intro heq
        have h1 := hts_inj heq
        cases (Prod.mk.inj h1).2
      | inr par =>
        intro heq
        have h1 := hts_inj heq
        obtain ⟨ht, hl⟩ := Prod.mk.inj h1
        obtain ⟨_, rfl⟩ := Prod.mk.inj ht
        obtain rfl := left_inj (Sum.inr.inj hl)
        have : v' = v := vertex.symm.injective (hv'.trans hv.symm)
        exact hne (by rw [this])
    have hR_ne : V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, t'), right par')) ≠
        (merkleGuard att t v).val := by
      unfold merkleGuard
      cases hv : vertex.symm v with
      | inl leaf =>
        intro heq
        have h1 := hts_inj heq
        cases (Prod.mk.inj h1).2
      | inr par =>
        intro heq
        have h1 := hts_inj heq
        exact left_ne_right par par' (Sum.inr.inj (Prod.mk.inj h1).2).symm
    rw [tape_updRest_ne u z (merkleGuard att t v) d hL_ne,
      tape_updRest_ne u z (merkleGuard att t v) d hR_ne]

/-- Single-payment Merkle key freshness predicate in `Wire.interact`:
every disclosed Merkle key of `(att, s)` is absent from `priorKeys` and distinct from
all earlier disclosed Merkle keys of the same payment. -/
def FreshMerkleKeys (e : Fin orderF ≃ F) (a : V2.ZK.Campaign.Seeded.Online.Input)
    (priorKeys : List Bytes) (rs : List Reason)
    (z : Trial.Pool) (b : V2.ZK.Base M)
    (y : V2.ZK.V F 600 × V2.ZK.V F 270) (s : Sound.Sample) (u : Schedule.Rest) : Prop :=
  let att := Fin.ofNat 8 rs.length
  let x := tape u z
  let val := decode e (replies (Wire.nodes x) att) a z b y
  let vs := disclosedVerts s
  ∀ idx : Fin vs.length,
    let k := Wire.tree x val (att, (vs[idx]).1) (vs[idx]).2
    k ∉ priorKeys ∧ ∀ idx' : Fin vs.length, idx'.val < idx.val →
      k ≠ Wire.tree x val (att, (vs[idx']).1) (vs[idx']).2

/-- Single-payment Merkle collision bound: at most `1124 * (priorKeys.length + 1124) / radix`. -/
theorem chance_not_FreshMerkleKeys_le (e : Fin orderF ≃ F)
    (a : V2.ZK.Campaign.Seeded.Online.Input)
    (priorKeys : List Bytes) (rs : List Reason)
    (z : Trial.Pool) (b : V2.ZK.Base M)
    (y : V2.ZK.V F 600 × V2.ZK.V F 270) (s : Sound.Sample) :
    chance (uniformOfFintype Schedule.Rest)
        (fun u => ¬ FreshMerkleKeys e a priorKeys rs z b y s u) ≤
      1124 * ((priorKeys.length : ℝ) + 1124) / (radix : ℝ) := by
  set att := Fin.ofNat 8 rs.length
  set vs := disclosedVerts s
  have hnodup := disclosedVerts_nodup s
  have hvlen := disclosedVerts_length_le s
  have hrad0 : (0 : ℝ) ≤ radix := Nat.cast_nonneg _
  let kOf : Schedule.Rest → Fin vs.length → Bytes := fun u idx =>
    let x := tape u z
    let val := decode e (replies (Wire.nodes x) att) a z b y
    Wire.tree x val (att, (vs[idx]).1) (vs[idx]).2
  have hsub : ∀ u, ¬ FreshMerkleKeys e a priorKeys rs z b y s u →
      ∃ idx : Fin vs.length,
        kOf u idx ∈ priorKeys ∨ ∃ idx' : Fin vs.length, idx'.val < idx.val ∧ kOf u idx = kOf u idx' := by
    intro u hnf
    by_contra hnone
    apply hnf
    intro idx
    refine ⟨fun hp => hnone ⟨idx, Or.inl hp⟩, fun idx' hlt heq => hnone ⟨idx, Or.inr ⟨idx', hlt, heq⟩⟩⟩
  refine (chance_mono_uniform hsub).trans ((chance_exists_fintype _).trans ?_)
  have hidx : ∀ idx : Fin vs.length,
      chance (uniformOfFintype Schedule.Rest)
        (fun u => kOf u idx ∈ priorKeys ∨ ∃ idx' : Fin vs.length, idx'.val < idx.val ∧ kOf u idx = kOf u idx') ≤
        ((priorKeys.length : ℝ) + (vs.length : ℝ)) / (radix : ℝ) := by
    intro idx
    set t := (vs[idx]).1
    set v := (vs[idx]).2
    set c := merkleGuard att t v
    set off := match vertex.symm v with | .inl _ => 2 + Forest.width (att, t) | .inr _ => 2
    have hrec : ∀ u, Exchange.digest (kOf u idx) off = u.2 c := by
      intro u
      have h1 := merkleGuard_offset (tape u z) (decode e (replies (Wire.nodes (tape u z)) att) a z b y) att t v
      rw [tape_at_spare u z c] at h1
      exact h1
    have hother : ∀ idx' : Fin vs.length, idx' ≠ idx → ∀ u d,
        kOf (updRest u c d) idx' = kOf u idx' := by
      intro idx' hne' u d
      dsimp only [kOf]
      have hrep : replies (Wire.nodes (tape (updRest u c d) z)) att = replies (Wire.nodes (tape u z)) att := by
        dsimp only [c, merkleGuard]
        cases vertex.symm v with
        | inl leaf => exact replies_updRest_treeSlot u z ((att, t), .inl leaf) d att
        | inr par => exact replies_updRest_treeSlot u z ((att, t), .inr (left par)) d att
      rw [hrep]
      have hne_pair : vs[idx'] ≠ vs[idx] := fun he =>
        hne' ((List.nodup_iff_injective_getElem.mp hnodup) he)
      exact tree_updRest_merkleGuard_ne u z _ att t (vs[idx']).1 v (vs[idx']).2 d hne_pair
    refine (chance_union_uniform _ _).trans ?_
    have h1 : chance (uniformOfFintype Schedule.Rest) (fun u => kOf u idx ∈ priorKeys) ≤
        (priorKeys.length : ℝ) / (radix : ℝ) := by
      have hmem : ∀ u, kOf u idx ∈ priorKeys →
          ∃ p : Fin priorKeys.length, u.2 c = Exchange.digest priorKeys[p] off := by
        intro u hm
        obtain ⟨p, hp, hpeq⟩ := List.mem_iff_getElem.mp hm
        exact ⟨⟨p, hp⟩, by rw [← hrec u]; exact congrArg (fun b => Exchange.digest b off) hpeq.symm⟩
      refine (chance_mono_uniform hmem).trans ((chance_exists_fintype _).trans ?_)
      have hterm : ∀ p : Fin priorKeys.length,
          chance (uniformOfFintype Schedule.Rest) (fun u => u.2 c = Exchange.digest priorKeys[p] off) =
            1 / (radix : ℝ) :=
        fun p => chance_updRest_eq c (fun _ => Exchange.digest priorKeys[p] off) (fun _ _ => rfl)
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    have h2 : chance (uniformOfFintype Schedule.Rest)
        (fun u => ∃ idx' : Fin vs.length, idx'.val < idx.val ∧ kOf u idx = kOf u idx') ≤
        (vs.length : ℝ) / (radix : ℝ) := by
      refine (chance_exists_fintype _).trans ?_
      have hterm : ∀ idx' : Fin vs.length,
          chance (uniformOfFintype Schedule.Rest)
            (fun u => idx'.val < idx.val ∧ kOf u idx = kOf u idx') ≤ 1 / (radix : ℝ) := by
        intro idx'
        by_cases hlt : idx'.val < idx.val
        · have hne' : idx' ≠ idx := Fin.ne_of_lt hlt
          have himp : ∀ u, idx'.val < idx.val ∧ kOf u idx = kOf u idx' →
              u.2 c = Exchange.digest (kOf u idx') off := by
            intro u ⟨_, heq⟩
            rw [← hrec u, heq]
          refine (chance_mono_uniform himp).trans ?_
          rw [chance_updRest_eq c (fun u => Exchange.digest (kOf u idx') off)
            (fun u d => by rw [hother idx' hne' u d])]
        · have h0 : chance (uniformOfFintype Schedule.Rest)
              (fun u => idx'.val < idx.val ∧ kOf u idx = kOf u idx') = 0 := by
            rw [chance_uniform_eq]
            have : Finset.univ.filter (fun u : Schedule.Rest => idx'.val < idx.val ∧ kOf u idx = kOf u idx') = ∅ := by
              ext u; simp [hlt]
            rw [this, Finset.card_empty, Nat.cast_zero, zero_div]
          rw [h0]
          exact div_nonneg zero_le_one hrad0
      refine (Finset.sum_le_sum fun idx' _ => hterm idx').trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    rw [add_div]
    exact add_le_add h1 h2
  refine (Finset.sum_le_sum fun idx _ => hidx idx).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hvR : (vs.length : ℝ) ≤ 1124 := by exact_mod_cast hvlen
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right
    (mul_le_mul hvR (by linarith) (by positivity) (by positivity)) hrad0

/-- `stops` on `tape u z` depends only on `z` (not on `u` or `att`). -/
def stopsOf (e : Fin orderF ≃ F) (z : Trial.Pool) :
    Strict.Sequential.Stops where
  outside j := earliest fun k => reduce e (z.1.1 j k) ∉ Record.excluded
  scan := earliest fun k =>
    let s := Finset.univ.filter (fun j : Fin 64 => j.val < 8 * k.val + 7)
    21 ≤ (s.image z.1.2).card

theorem replies_nodes_eq (x : AllWords) (att : Fin 8) :
    replies (Wire.nodes x) att = fun j => x (hashAt (att, j)) := by
  funext j
  unfold replies answer Wire.nodes
  rfl

theorem challenges_fst_fst (f : Prefix) (j : Fin 3) (k : Fin 16) :
    (challenges f).1.1 j k = f (number (.inl (j, k))) := rfl

theorem stops_tape_eq (e : Fin orderF ≃ F) (u : Schedule.Rest)
    (z : Trial.Pool) (att : Fin 8) :
    stops e (replies (Wire.nodes (tape u z)) att) = stopsOf e z := by
  rw [replies_nodes_eq]
  have hch : challenges (fun j => tape u z (hashAt (att, j))) = z := challenged u z att
  have hout : ∀ j k, tape u z (hashAt (att, number (.inl (j, k)))) = z.1.1 j k := by
    intro j k
    rw [← challenges_fst_fst (fun j => tape u z (hashAt (att, j))) j k, hch]
  unfold stops stopsOf
  simp only [hout, hch]

/-- Single-payment transcript-parent collision bound: for any fixed list `priorOuts : List Digest`,
the probability over `u ← uniformOfFintype Schedule.Rest` that any `parentAt` state digest
of attempt `att` lands in `priorOuts` is at most `245 * priorOuts.length / radix`. -/
theorem chance_txParents_hit_le (e : Fin orderF ≃ F) (z : Trial.Pool)
    (att : Fin 8) (priorOuts : List Digest) :
    chance (uniformOfFintype Schedule.Rest)
        (fun u => ∃ d ∈ txParentsOf e (tape u z) att, d ∈ priorOuts) ≤
      245 * (priorOuts.length : ℝ) / (radix : ℝ) := by
  set s := stopsOf e z
  have hrad0 : (0 : ℝ) ≤ radix := Nat.cast_nonneg _
  have hsub : ∀ u, (∃ d ∈ txParentsOf e (tape u z) att, d ∈ priorOuts) →
      ∃ j : Fin 245, ∃ p : Fin priorOuts.length,
        tape u z (hashAt (att,
          if h : j.val = 0 then ⟨244, by decide⟩
          else ⟨parentAt s j.val, (backwards s j.val h).trans j.isLt⟩)) =
          priorOuts[p] := by
    intro u ⟨d, hd, hp⟩
    unfold txParentsOf at hd
    dsimp only at hd
    obtain ⟨j, _, hfm⟩ := List.mem_filterMap.mp hd
    obtain ⟨p, hp_lt, hpeq⟩ := List.mem_iff_getElem.mp hp
    refine ⟨j, ⟨p, hp_lt⟩, ?_⟩
    by_cases hj0 : j.val = 0
    · simp only [hj0, dite_true, Option.some.injEq] at hfm ⊢
      exact (congrFun (replies_nodes_eq (tape u z) att) ⟨244, by decide⟩).symm.trans (hfm.trans hpeq.symm)
    · simp only [hj0, dite_false, Option.some.injEq] at hfm ⊢
      have hst : stops e (replies (Wire.nodes (tape u z)) att) = s := stops_tape_eq e u z att
      have hfin : (⟨parentAt (stops e (replies (Wire.nodes (tape u z)) att)) j.val,
            (backwards _ j.val hj0).trans j.isLt⟩ : Fin 245) =
          ⟨parentAt s j.val, (backwards s j.val hj0).trans j.isLt⟩ :=
        Fin.ext (by rw [hst])
      rw [← hfin]
      exact (congrFun (replies_nodes_eq (tape u z) att) _).symm.trans (hfm.trans hpeq.symm)
  refine (chance_mono_uniform hsub).trans ((chance_exists_fintype _).trans ?_)
  have hj_bound : ∀ j : Fin 245,
      chance (uniformOfFintype Schedule.Rest)
        (fun u => ∃ p : Fin priorOuts.length,
          tape u z (hashAt (att,
            if h : j.val = 0 then ⟨244, by decide⟩
            else ⟨parentAt s j.val, (backwards s j.val h).trans j.isLt⟩)) =
            priorOuts[p]) ≤ (priorOuts.length : ℝ) / (radix : ℝ) := by
    intro j
    refine (chance_exists_fintype _).trans ?_
    have hp_bound : ∀ p : Fin priorOuts.length,
        chance (uniformOfFintype Schedule.Rest)
          (fun u =>
            tape u z (hashAt (att,
              if h : j.val = 0 then ⟨244, by decide⟩
              else ⟨parentAt s j.val, (backwards s j.val h).trans j.isLt⟩)) =
              priorOuts[p]) ≤ 1 / (radix : ℝ) := by
      intro p
      let idx : Fin 245 :=
        if h : j.val = 0 then ⟨244, by decide⟩
        else ⟨parentAt s j.val, (backwards s j.val h).trans j.isLt⟩
      have hnot : hashAt (att, idx) ∉ Set.range selected := by
        dsimp only [idx]
        split_ifs with hj0
        · exact last244_not_selected att
        · exact parentAt_not_selected s att j hj0
      let c : Forest.rest selected := ⟨hashAt (att, idx), hnot⟩
      have himp : ∀ u, tape u z (hashAt (att, idx)) = priorOuts[p] → u.2 c = priorOuts[p] := by
        intro u heq
        exact (tape_at_spare u z c).symm.trans heq
      refine (chance_mono_uniform himp).trans ?_
      rw [chance_updRest_eq c (fun _ => priorOuts[p]) (fun _ _ => rfl)]
    refine (Finset.sum_le_sum fun p _ => hp_bound p).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  refine (Finset.sum_le_sum fun j _ => hj_bound j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc']
  exact le_rfl

#print axioms simulate_eq_bind_simCore
#print axioms parentAt_not_selected
#print axioms mem_disclosedVerts_iff
#print axioms disclosedVerts_nodup
#print axioms disclosedVerts_length_le
#print axioms disclosedVerts_child_before_parent
#print axioms absorb_satisfies_TxOnly
#print axioms chance_not_FreshMerkleKeys_le
#print axioms chance_txParents_hit_le

end V2.SimSound
