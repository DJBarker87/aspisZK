import E2EUtxoConservation

/-!
# E2EPoseidon16 — Linear-Time Strictly-Evaluated `Nat` Mirror of `R0P.poseidonPermutation`

Avoids exponential lambda-unfolding of `R0P.poseidonPermutation : (Fin 16 → M31) → (Fin 16 → M31)`
(per `AGENTS.md` Rule 2) by evaluating each of the 22 rounds over a flat 16-word `Nat` record
`S16` modulo `P = 2147483647`, and proving exact equality `perm16_spec` against
`R0P.poseidonPermutation` (0 axioms beyond `[propext, Classical.choice, Quot.sound]`).

All compound helpers (`mat4P`, `extLin16`, `intPartSum`, `intLin16`, `fullRound16`, `intRound16`,
`perm16`, `spongeStep16`) are kept folded (`[local irreducible]`) after their spec lemmas so kernel
proof terms remain tiny.
-/

set_option autoImplicit false

namespace AspisE2E.Poseidon16

open R0P AspisV8R15.ExactTowerBase AspisE2E.UtxoConservation

abbrev PM : Nat := P

@[inline] def addP (a b : Nat) : Nat := (a + b) % PM
@[inline] def mulP (a b : Nat) : Nat := (a * b) % PM
@[inline] def subP (a b : Nat) : Nat := (PM + a % PM - b % PM) % PM
@[inline] def pow5P (a : Nat) : Nat :=
  let sq := mulP a a
  mulP (mulP sq sq) a

theorem addP_cast (a b : Nat) : ((addP a b : Nat) : M31) = (a : M31) + (b : M31) := by
  unfold addP PM
  rw [ZMod.natCast_mod, Nat.cast_add]

theorem mulP_cast (a b : Nat) : ((mulP a b : Nat) : M31) = (a : M31) * (b : M31) := by
  unfold mulP PM
  rw [ZMod.natCast_mod, Nat.cast_mul]

theorem subP_cast (a b : Nat) : ((subP a b : Nat) : M31) = (a : M31) - (b : M31) := by
  unfold subP PM
  have hlt : b % P < P := Nat.mod_lt b (by decide)
  have hle : b % P ≤ P + a % P := by omega
  rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod,
      ZMod.natCast_self, zero_add]

theorem pow5P_cast (a : Nat) : ((pow5P a : Nat) : M31) = poseidonPow5 (a : M31) := by
  unfold pow5P poseidonPow5
  rw [mulP_cast, mulP_cast, mulP_cast]

/-- Flat 16-word `Nat` state for linear-time Poseidon2 evaluation. -/
structure S16 where
  x0 : Nat
  x1 : Nat
  x2 : Nat
  x3 : Nat
  x4 : Nat
  x5 : Nat
  x6 : Nat
  x7 : Nat
  x8 : Nat
  x9 : Nat
  x10 : Nat
  x11 : Nat
  x12 : Nat
  x13 : Nat
  x14 : Nat
  x15 : Nat
  deriving DecidableEq

def S16.get (s : S16) (i : Fin 16) : Nat :=
  match i.val with
  | 0 => s.x0 | 1 => s.x1 | 2 => s.x2 | 3 => s.x3
  | 4 => s.x4 | 5 => s.x5 | 6 => s.x6 | 7 => s.x7
  | 8 => s.x8 | 9 => s.x9 | 10 => s.x10 | 11 => s.x11
  | 12 => s.x12 | 13 => s.x13 | 14 => s.x14 | _ => s.x15

def S16.toFn (s : S16) : Fin 16 → M31 := fun i => (s.get i : M31)

/-- Flat 8-word `Nat` digest. -/
structure D8 where
  d0 : Nat
  d1 : Nat
  d2 : Nat
  d3 : Nat
  d4 : Nat
  d5 : Nat
  d6 : Nat
  d7 : Nat
  deriving DecidableEq

def D8.get (d : D8) (i : Fin 8) : Nat :=
  match i.val with
  | 0 => d.d0 | 1 => d.d1 | 2 => d.d2 | 3 => d.d3
  | 4 => d.d4 | 5 => d.d5 | 6 => d.d6 | _ => d.d7

def D8.toDigest (d : D8) : DigestM31 := fun i => (d.get i : M31)

def D8.canon (d : D8) : D8 :=
  ⟨d.d0 % PM, d.d1 % PM, d.d2 % PM, d.d3 % PM,
   d.d4 % PM, d.d5 % PM, d.d6 % PM, d.d7 % PM⟩

theorem D8.canon_toDigest (d : D8) : d.canon.toDigest = d.toDigest := by
  funext i
  fin_cases i <;> simp [D8.toDigest, D8.get, D8.canon, PM, ZMod.natCast_mod]

theorem D8.toDigest_eq_iff_canon_eq (a b : D8) :
    a.toDigest = b.toDigest ↔ a.canon = b.canon := by
  constructor
  · intro h
    have hi : ∀ i : Fin 8, a.get i % PM = b.get i % PM := by
      intro i
      have h1 := congrFun h i
      have h2 := congrArg ZMod.val h1
      simpa [D8.toDigest, PM, ZMod.val_natCast] using h2
    have h0 := hi ⟨0, by decide⟩; have h1 := hi ⟨1, by decide⟩
    have h2 := hi ⟨2, by decide⟩; have h3 := hi ⟨3, by decide⟩
    have h4 := hi ⟨4, by decide⟩; have h5 := hi ⟨5, by decide⟩
    have h6 := hi ⟨6, by decide⟩; have h7 := hi ⟨7, by decide⟩
    simp only [D8.get] at h0 h1 h2 h3 h4 h5 h6 h7
    unfold D8.canon
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  · intro h
    rw [← D8.canon_toDigest a, ← D8.canon_toDigest b, h]

theorem D8.toDigest_ne_of_canon_ne {a b : D8} (h : a.canon ≠ b.canon) :
    a.toDigest ≠ b.toDigest :=
  fun heq => h ((D8.toDigest_eq_iff_canon_eq a b).mp heq)

def zeroD8 : D8 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

theorem zeroD8_toDigest : zeroD8.toDigest = zeroDigest := by
  funext i; fin_cases i <;> rfl

/-- Exact 4-element M31 MDS matrix (`R0P.poseidonMat4`). -/
def mat4P (a0 a1 a2 a3 : Nat) : Nat × Nat × Nat × Nat :=
  let t01 := addP a0 a1
  let t23 := addP a2 a3
  let t0123 := addP t01 t23
  let t01123 := addP t0123 a1
  let t01233 := addP t0123 a3
  let out3 := addP t01233 (addP a0 a0)
  let out1 := addP t01123 (addP a2 a2)
  let out0 := addP t01123 t01
  let out2 := addP t01233 t23
  (out0, out1, out2, out3)

private theorem mat4P_spec_gen (f : Fin 4 → M31) (a0 a1 a2 a3 : Nat)
    (h0 : f 0 = (a0 : M31)) (h1 : f 1 = (a1 : M31))
    (h2 : f 2 = (a2 : M31)) (h3 : f 3 = (a3 : M31)) :
    poseidonMat4 f 0 = ((mat4P a0 a1 a2 a3).1 : M31) ∧
    poseidonMat4 f 1 = ((mat4P a0 a1 a2 a3).2.1 : M31) ∧
    poseidonMat4 f 2 = ((mat4P a0 a1 a2 a3).2.2.1 : M31) ∧
    poseidonMat4 f 3 = ((mat4P a0 a1 a2 a3).2.2.2 : M31) := by
  simp only [mat4P, poseidonMat4, addP_cast, h0, h1, h2, h3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, and_self]

attribute [local irreducible] mat4P

def extLin16 (s : S16) : S16 :=
  let g0 := mat4P s.x0 s.x1 s.x2 s.x3
  let g1 := mat4P s.x4 s.x5 s.x6 s.x7
  let g2 := mat4P s.x8 s.x9 s.x10 s.x11
  let g3 := mat4P s.x12 s.x13 s.x14 s.x15
  let s0 := addP (addP (addP (addP 0 g0.1) g1.1) g2.1) g3.1
  let s1 := addP (addP (addP (addP 0 g0.2.1) g1.2.1) g2.2.1) g3.2.1
  let s2 := addP (addP (addP (addP 0 g0.2.2.1) g1.2.2.1) g2.2.2.1) g3.2.2.1
  let s3 := addP (addP (addP (addP 0 g0.2.2.2) g1.2.2.2) g2.2.2.2) g3.2.2.2
  ⟨addP g0.1 s0, addP g0.2.1 s1, addP g0.2.2.1 s2, addP g0.2.2.2 s3,
   addP g1.1 s0, addP g1.2.1 s1, addP g1.2.2.1 s2, addP g1.2.2.2 s3,
   addP g2.1 s0, addP g2.2.1 s1, addP g2.2.2.1 s2, addP g2.2.2.2 s3,
   addP g3.1 s0, addP g3.2.1 s1, addP g3.2.2.1 s2, addP g3.2.2.2 s3⟩

private theorem fin16_eq {α : Type} (f g : Fin 16 → α)
    (h0 : f ⟨0, by decide⟩ = g ⟨0, by decide⟩)
    (h1 : f ⟨1, by decide⟩ = g ⟨1, by decide⟩)
    (h2 : f ⟨2, by decide⟩ = g ⟨2, by decide⟩)
    (h3 : f ⟨3, by decide⟩ = g ⟨3, by decide⟩)
    (h4 : f ⟨4, by decide⟩ = g ⟨4, by decide⟩)
    (h5 : f ⟨5, by decide⟩ = g ⟨5, by decide⟩)
    (h6 : f ⟨6, by decide⟩ = g ⟨6, by decide⟩)
    (h7 : f ⟨7, by decide⟩ = g ⟨7, by decide⟩)
    (h8 : f ⟨8, by decide⟩ = g ⟨8, by decide⟩)
    (h9 : f ⟨9, by decide⟩ = g ⟨9, by decide⟩)
    (h10 : f ⟨10, by decide⟩ = g ⟨10, by decide⟩)
    (h11 : f ⟨11, by decide⟩ = g ⟨11, by decide⟩)
    (h12 : f ⟨12, by decide⟩ = g ⟨12, by decide⟩)
    (h13 : f ⟨13, by decide⟩ = g ⟨13, by decide⟩)
    (h14 : f ⟨14, by decide⟩ = g ⟨14, by decide⟩)
    (h15 : f ⟨15, by decide⟩ = g ⟨15, by decide⟩) : f = g := by
  funext ⟨i, hi⟩
  interval_cases i <;> assumption

private theorem extLin16_at_aux (s : S16) (idx : Fin 16) (c : Fin 4)
    (hc : (⟨idx.val % 4, by omega⟩ : Fin 4) = c)
    (v0 v1 v2 v3 vg : Nat)
    (hm0 : poseidonMat4 (fun lane => s.toFn ⟨4 * (0 : Fin 4).val + lane.val, by omega⟩) c = (v0 : M31))
    (hm1 : poseidonMat4 (fun lane => s.toFn ⟨4 * (1 : Fin 4).val + lane.val, by omega⟩) c = (v1 : M31))
    (hm2 : poseidonMat4 (fun lane => s.toFn ⟨4 * (2 : Fin 4).val + lane.val, by omega⟩) c = (v2 : M31))
    (hm3 : poseidonMat4 (fun lane => s.toFn ⟨4 * (3 : Fin 4).val + lane.val, by omega⟩) c = (v3 : M31))
    (hmg : poseidonMat4 (fun lane => s.toFn ⟨4 * (idx.val / 4) + lane.val, by omega⟩) c = (vg : M31))
    (hrhs : (extLin16 s).get idx = addP vg (addP (addP (addP (addP 0 v0) v1) v2) v3)) :
    poseidonExternalLinear s.toFn idx = (extLin16 s).toFn idx := by
  unfold poseidonExternalLinear
  dsimp only
  rw [hc, hmg, hm0, hm1, hm2, hm3]
  unfold S16.toFn
  rw [hrhs, addP_cast, addP_cast, addP_cast, addP_cast, addP_cast, Nat.cast_zero]

private theorem extLin16_spec_g (s : S16) (g : Fin 4) (c : Fin 4)
    (v0 v1 v2 v3 vg : Nat)
    (hm0 : poseidonMat4 (fun lane => s.toFn ⟨4 * (0 : Fin 4).val + lane.val, by omega⟩) c = (v0 : M31))
    (hm1 : poseidonMat4 (fun lane => s.toFn ⟨4 * (1 : Fin 4).val + lane.val, by omega⟩) c = (v1 : M31))
    (hm2 : poseidonMat4 (fun lane => s.toFn ⟨4 * (2 : Fin 4).val + lane.val, by omega⟩) c = (v2 : M31))
    (hm3 : poseidonMat4 (fun lane => s.toFn ⟨4 * (3 : Fin 4).val + lane.val, by omega⟩) c = (v3 : M31))
    (hmg : poseidonMat4 (fun lane => s.toFn ⟨4 * g.val + lane.val, by omega⟩) c = (vg : M31))
    (idx : Fin 16) (hg : idx.val / 4 = g.val) (hc : idx.val % 4 = c.val)
    (hrhs : (extLin16 s).get idx = addP vg (addP (addP (addP (addP 0 v0) v1) v2) v3)) :
    poseidonExternalLinear s.toFn idx = (extLin16 s).toFn idx := by
  have hmg' : poseidonMat4 (fun lane => s.toFn ⟨4 * (idx.val / 4) + lane.val, by omega⟩) c = (vg : M31) := by
    have hfun : (fun lane : Fin 4 => s.toFn ⟨4 * (idx.val / 4) + lane.val, by omega⟩) =
        (fun lane : Fin 4 => s.toFn ⟨4 * g.val + lane.val, by omega⟩) := by
      funext lane; congr 1; ext; dsimp only; rw [hg]
    rw [hfun]; exact hmg
  exact extLin16_at_aux s idx c (Fin.ext hc) v0 v1 v2 v3 vg hm0 hm1 hm2 hm3 hmg' hrhs

theorem extLin16_spec (s : S16) :
    poseidonExternalLinear s.toFn = (extLin16 s).toFn := by
  have m0 := mat4P_spec_gen (fun lane : Fin 4 => s.toFn ⟨4 * (0 : Fin 4).val + lane.val, by omega⟩)
    s.x0 s.x1 s.x2 s.x3 rfl rfl rfl rfl
  have m1 := mat4P_spec_gen (fun lane : Fin 4 => s.toFn ⟨4 * (1 : Fin 4).val + lane.val, by omega⟩)
    s.x4 s.x5 s.x6 s.x7 rfl rfl rfl rfl
  have m2 := mat4P_spec_gen (fun lane : Fin 4 => s.toFn ⟨4 * (2 : Fin 4).val + lane.val, by omega⟩)
    s.x8 s.x9 s.x10 s.x11 rfl rfl rfl rfl
  have m3 := mat4P_spec_gen (fun lane : Fin 4 => s.toFn ⟨4 * (3 : Fin 4).val + lane.val, by omega⟩)
    s.x12 s.x13 s.x14 s.x15 rfl rfl rfl rfl
  refine fin16_eq _ _
    (extLin16_spec_g s 0 0 _ _ _ _ _ m0.1 m1.1 m2.1 m3.1 m0.1 ⟨0, by decide⟩ rfl rfl rfl)
    (extLin16_spec_g s 0 1 _ _ _ _ _ m0.2.1 m1.2.1 m2.2.1 m3.2.1 m0.2.1 ⟨1, by decide⟩ rfl rfl rfl)
    (extLin16_spec_g s 0 2 _ _ _ _ _ m0.2.2.1 m1.2.2.1 m2.2.2.1 m3.2.2.1 m0.2.2.1 ⟨2, by decide⟩ rfl rfl rfl)
    (extLin16_spec_g s 0 3 _ _ _ _ _ m0.2.2.2 m1.2.2.2 m2.2.2.2 m3.2.2.2 m0.2.2.2 ⟨3, by decide⟩ rfl rfl rfl)
    (extLin16_spec_g s 1 0 _ _ _ _ _ m0.1 m1.1 m2.1 m3.1 m1.1 ⟨4, by decide⟩ rfl rfl rfl)
    (extLin16_spec_g s 1 1 _ _ _ _ _ m0.2.1 m1.2.1 m2.2.1 m3.2.1 m1.2.1 ⟨5, by decide⟩ rfl rfl rfl)
    (extLin16_spec_g s 1 2 _ _ _ _ _ m0.2.2.1 m1.2.2.1 m2.2.2.1 m3.2.2.1 m1.2.2.1 ⟨6, by decide⟩ rfl rfl rfl)
    (extLin16_spec_g s 1 3 _ _ _ _ _ m0.2.2.2 m1.2.2.2 m2.2.2.2 m3.2.2.2 m1.2.2.2 ⟨7, by decide⟩ rfl rfl rfl)
    (extLin16_spec_g s 2 0 _ _ _ _ _ m0.1 m1.1 m2.1 m3.1 m2.1 ⟨8, by decide⟩ rfl rfl rfl)
    (extLin16_spec_g s 2 1 _ _ _ _ _ m0.2.1 m1.2.1 m2.2.1 m3.2.1 m2.2.1 ⟨9, by decide⟩ rfl rfl rfl)
    (extLin16_spec_g s 2 2 _ _ _ _ _ m0.2.2.1 m1.2.2.1 m2.2.2.1 m3.2.2.1 m2.2.2.1 ⟨10, by decide⟩ rfl rfl rfl)
    (extLin16_spec_g s 2 3 _ _ _ _ _ m0.2.2.2 m1.2.2.2 m2.2.2.2 m3.2.2.2 m2.2.2.2 ⟨11, by decide⟩ rfl rfl rfl)
    (extLin16_spec_g s 3 0 _ _ _ _ _ m0.1 m1.1 m2.1 m3.1 m3.1 ⟨12, by decide⟩ rfl rfl rfl)
    (extLin16_spec_g s 3 1 _ _ _ _ _ m0.2.1 m1.2.1 m2.2.1 m3.2.1 m3.2.1 ⟨13, by decide⟩ rfl rfl rfl)
    (extLin16_spec_g s 3 2 _ _ _ _ _ m0.2.2.1 m1.2.2.1 m2.2.2.1 m3.2.2.1 m3.2.2.1 ⟨14, by decide⟩ rfl rfl rfl)
    (extLin16_spec_g s 3 3 _ _ _ _ _ m0.2.2.2 m1.2.2.2 m2.2.2.2 m3.2.2.2 m3.2.2.2 ⟨15, by decide⟩ rfl rfl rfl)

attribute [local irreducible] extLin16

def fullRound16 (s c : S16) : S16 :=
  extLin16
    ⟨pow5P (addP s.x0 c.x0), pow5P (addP s.x1 c.x1), pow5P (addP s.x2 c.x2), pow5P (addP s.x3 c.x3),
     pow5P (addP s.x4 c.x4), pow5P (addP s.x5 c.x5), pow5P (addP s.x6 c.x6), pow5P (addP s.x7 c.x7),
     pow5P (addP s.x8 c.x8), pow5P (addP s.x9 c.x9), pow5P (addP s.x10 c.x10), pow5P (addP s.x11 c.x11),
     pow5P (addP s.x12 c.x12), pow5P (addP s.x13 c.x13), pow5P (addP s.x14 c.x14), pow5P (addP s.x15 c.x15)⟩

theorem fullRound16_spec (s c : S16) :
    poseidonFullRound s.toFn c.toFn = (fullRound16 s c).toFn := by
  unfold poseidonFullRound fullRound16
  rw [← extLin16_spec]
  congr 1
  funext i
  fin_cases i <;> simp only [S16.toFn, S16.get, pow5P_cast, addP_cast]

attribute [local irreducible] fullRound16

def intPartSum (s : S16) : Nat :=
  addP (addP (addP (addP (addP (addP (addP (addP (addP (addP (addP (addP (addP (addP (addP 0 s.x1) s.x2) s.x3) s.x4) s.x5) s.x6) s.x7) s.x8) s.x9) s.x10) s.x11) s.x12) s.x13) s.x14) s.x15

private theorem intPartSum_spec (s : S16) :
    (List.ofFn (fun j : Fin 15 => s.toFn j.succ)).foldl (· + ·) 0 = (intPartSum s : M31) := by
  unfold intPartSum
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil,
    S16.toFn, S16.get, addP_cast, Nat.cast_zero, Fin.val_zero, Fin.val_succ]

attribute [local irreducible] intPartSum

def intLin16 (s : S16) : S16 :=
  let ps := intPartSum s
  let fs := addP ps s.x0
  ⟨subP ps s.x0,
   addP fs (mulP s.x1 (1 <<< 0)),
   addP fs (mulP s.x2 (1 <<< 1)),
   addP fs (mulP s.x3 (1 <<< 2)),
   addP fs (mulP s.x4 (1 <<< 3)),
   addP fs (mulP s.x5 (1 <<< 4)),
   addP fs (mulP s.x6 (1 <<< 5)),
   addP fs (mulP s.x7 (1 <<< 6)),
   addP fs (mulP s.x8 (1 <<< 7)),
   addP fs (mulP s.x9 (1 <<< 8)),
   addP fs (mulP s.x10 (1 <<< 10)),
   addP fs (mulP s.x11 (1 <<< 12)),
   addP fs (mulP s.x12 (1 <<< 13)),
   addP fs (mulP s.x13 (1 <<< 14)),
   addP fs (mulP s.x14 (1 <<< 15)),
   addP fs (mulP s.x15 (1 <<< 16))⟩

private theorem intLin16_zero (s : S16) :
    poseidonInternalLinear s.toFn ⟨0, by decide⟩ = (intLin16 s).toFn ⟨0, by decide⟩ := by
  unfold poseidonInternalLinear
  rw [intPartSum_spec s]
  have hcond : ((⟨0, by decide⟩ : Fin 16).val = 0) := rfl
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  have h0 : s.get 0 = s.x0 := rfl
  have hr0 : (intLin16 s).get ⟨0, by decide⟩ = subP (intPartSum s) s.x0 := rfl
  unfold S16.toFn
  rw [h0, hr0, subP_cast]

private theorem intLin16_succ (s : S16) (idx : Fin 16) (k : Fin 15) (xk sh : Nat)
    (hne : ¬ idx.val = 0)
    (hk : (⟨idx.val - 1, by omega⟩ : Fin 15) = k)
    (hxk : s.get idx = xk)
    (hsh : poseidonInternalShifts k = sh)
    (hrhs : (intLin16 s).get idx = addP (addP (intPartSum s) s.x0) (mulP xk (1 <<< sh))) :
    poseidonInternalLinear s.toFn idx = (intLin16 s).toFn idx := by
  unfold poseidonInternalLinear
  rw [intPartSum_spec s, dite_eq_right_of_eq_false (eq_false hne), hk, hsh]
  change ((intPartSum s : M31) + (s.x0 : M31)) + (s.get idx : M31) * ((1 <<< sh : Nat) : M31) =
    ((intLin16 s).get idx : M31)
  rw [hxk, hrhs, addP_cast, addP_cast, mulP_cast]

theorem intLin16_spec (s : S16) :
    poseidonInternalLinear s.toFn = (intLin16 s).toFn :=
  fin16_eq _ _
    (intLin16_zero s)
    (intLin16_succ s ⟨1, by decide⟩ ⟨0, by decide⟩ s.x1 0 (by decide) rfl rfl rfl rfl)
    (intLin16_succ s ⟨2, by decide⟩ ⟨1, by decide⟩ s.x2 1 (by decide) rfl rfl rfl rfl)
    (intLin16_succ s ⟨3, by decide⟩ ⟨2, by decide⟩ s.x3 2 (by decide) rfl rfl rfl rfl)
    (intLin16_succ s ⟨4, by decide⟩ ⟨3, by decide⟩ s.x4 3 (by decide) rfl rfl rfl rfl)
    (intLin16_succ s ⟨5, by decide⟩ ⟨4, by decide⟩ s.x5 4 (by decide) rfl rfl rfl rfl)
    (intLin16_succ s ⟨6, by decide⟩ ⟨5, by decide⟩ s.x6 5 (by decide) rfl rfl rfl rfl)
    (intLin16_succ s ⟨7, by decide⟩ ⟨6, by decide⟩ s.x7 6 (by decide) rfl rfl rfl rfl)
    (intLin16_succ s ⟨8, by decide⟩ ⟨7, by decide⟩ s.x8 7 (by decide) rfl rfl rfl rfl)
    (intLin16_succ s ⟨9, by decide⟩ ⟨8, by decide⟩ s.x9 8 (by decide) rfl rfl rfl rfl)
    (intLin16_succ s ⟨10, by decide⟩ ⟨9, by decide⟩ s.x10 10 (by decide) rfl rfl rfl rfl)
    (intLin16_succ s ⟨11, by decide⟩ ⟨10, by decide⟩ s.x11 12 (by decide) rfl rfl rfl rfl)
    (intLin16_succ s ⟨12, by decide⟩ ⟨11, by decide⟩ s.x12 13 (by decide) rfl rfl rfl rfl)
    (intLin16_succ s ⟨13, by decide⟩ ⟨12, by decide⟩ s.x13 14 (by decide) rfl rfl rfl rfl)
    (intLin16_succ s ⟨14, by decide⟩ ⟨13, by decide⟩ s.x14 15 (by decide) rfl rfl rfl rfl)
    (intLin16_succ s ⟨15, by decide⟩ ⟨14, by decide⟩ s.x15 16 (by decide) rfl rfl rfl rfl)

attribute [local irreducible] intLin16

def intRound16 (s : S16) (c : Nat) : S16 :=
  intLin16 { s with x0 := pow5P (addP s.x0 c) }

theorem intRound16_spec (s : S16) (c : Nat) :
    poseidonInternalRound s.toFn (c : M31) = (intRound16 s c).toFn := by
  unfold poseidonInternalRound intRound16
  rw [← intLin16_spec]
  congr 1
  funext i
  fin_cases i <;> simp only [S16.toFn, S16.get, pow5P_cast, addP_cast] <;> rfl

attribute [local irreducible] intRound16

/-! ### Exact Round Constants as `S16` / `Nat` -/

def extInitC : Fin 4 → S16
  | ⟨0, _⟩ => ⟨0x768bab52, 0x70e0ab7d, 0x3d266c8a, 0x6da42045, 0x600fef22, 0x41dace6b, 0x64f9bdd4, 0x5d42d4fe,
               0x76b1516d, 0x6fc9a717, 0x70ac4fb6, 0x00194ef6, 0x22b644e2, 0x1f7916d5, 0x47581be2, 0x2710a123⟩
  | ⟨1, _⟩ => ⟨0x6284e867, 0x018d3afe, 0x5df99ef3, 0x4c1e467b, 0x566f6abc, 0x2994e427, 0x538a6d42, 0x5d7bf2cf,
               0x7fda2dab, 0x0fd854c4, 0x46922fca, 0x3d7763a1, 0x19fd05ca, 0x0a4bbb43, 0x15075851, 0x3d903d76⟩
  | ⟨2, _⟩ => ⟨0x2d290ff7, 0x40809fa0, 0x59dac6ec, 0x127927a2, 0x6bbf0ea0, 0x0294140f, 0x24742976, 0x6e84c081,
               0x22484f4a, 0x354cae59, 0x0453ffe1, 0x3f47a3cc, 0x0088204e, 0x6066e109, 0x3b7c4b80, 0x6b55665d⟩
  | ⟨3, _⟩ => ⟨0x3bc4b897, 0x735bf378, 0x508daf42, 0x1884fc2b, 0x7214f24c, 0x7498be0a, 0x1a60e640, 0x3303f928,
               0x29b46376, 0x5c96bb68, 0x65d097a5, 0x1d358e9f, 0x4a9a9017, 0x4724cf76, 0x347af70f, 0x1e77e59a⟩

def extFinalC : Fin 4 → S16
  | ⟨0, _⟩ => ⟨0x57090613, 0x1fa42108, 0x17bbef50, 0x1ff7e11c, 0x047b24ca, 0x4e140275, 0x4fa086f5, 0x079b309c,
               0x1159bd47, 0x6d37e4e5, 0x075d8dce, 0x12121ca0, 0x7f6a7c40, 0x68e182ba, 0x5493201b, 0x0444a80e⟩
  | ⟨1, _⟩ => ⟨0x0064f4c6, 0x6467abe6, 0x66975762, 0x2af68f9b, 0x345b33be, 0x1b70d47f, 0x053db717, 0x381189cb,
               0x43b915f8, 0x20df3694, 0x0f459d26, 0x77a0e97b, 0x2f73e739, 0x1876c2f9, 0x65a0e29a, 0x4cabefbe⟩
  | ⟨2, _⟩ => ⟨0x5abd1268, 0x4d34a760, 0x12771799, 0x69a0c9ac, 0x39091e55, 0x7f611cd0, 0x3af055da, 0x7ac0bbdf,
               0x6e0f3a24, 0x41e3b6f7, 0x49b3756d, 0x568bc538, 0x20c079d8, 0x1701c72c, 0x7670dc6c, 0x5a439035⟩
  | ⟨3, _⟩ => ⟨0x7c93e00e, 0x561fbb4d, 0x1178907b, 0x02737406, 0x32fb24f1, 0x6323b60a, 0x6ab12418, 0x42c99cea,
               0x155a0b97, 0x53d1c6aa, 0x2bd20347, 0x279b3d73, 0x4f5f3c70, 0x0245af6c, 0x238359d3, 0x49966a59⟩

def intC : Fin 14 → Nat
  | ⟨0, _⟩ => 0x7f7ec4bf | ⟨1, _⟩ => 0x0421926f | ⟨2, _⟩ => 0x5198e669 | ⟨3, _⟩ => 0x34db3148
  | ⟨4, _⟩ => 0x4368bafd | ⟨5, _⟩ => 0x66685c7f | ⟨6, _⟩ => 0x78d3249a | ⟨7, _⟩ => 0x60187881
  | ⟨8, _⟩ => 0x76dad67a | ⟨9, _⟩ => 0x0690b437 | ⟨10, _⟩ => 0x1ea95311 | ⟨11, _⟩ => 0x40e5369a
  | ⟨12, _⟩ => 0x38f103fc | ⟨13, _⟩ => 0x1d226a21

private theorem extInitC_spec (r : Fin 4) :
    poseidonExternalInitial (K := M31) r = (extInitC r).toFn := by
  fin_cases r <;> funext i <;> fin_cases i <;> rfl

private theorem extFinalC_spec (r : Fin 4) :
    poseidonExternalFinal (K := M31) r = (extFinalC r).toFn := by
  fin_cases r <;> funext i <;> fin_cases i <;> rfl

private theorem intC_spec (r : Fin 14) :
    poseidonInternalConstants (K := M31) r = (intC r : M31) := by
  fin_cases r <;> rfl

attribute [local irreducible] extInitC extFinalC intC

def perm16 (s : S16) : S16 :=
  let s := extLin16 s
  let s := fullRound16 s (extInitC ⟨0, by decide⟩)
  let s := fullRound16 s (extInitC ⟨1, by decide⟩)
  let s := fullRound16 s (extInitC ⟨2, by decide⟩)
  let s := fullRound16 s (extInitC ⟨3, by decide⟩)
  let s := intRound16 s (intC ⟨0, by decide⟩)
  let s := intRound16 s (intC ⟨1, by decide⟩)
  let s := intRound16 s (intC ⟨2, by decide⟩)
  let s := intRound16 s (intC ⟨3, by decide⟩)
  let s := intRound16 s (intC ⟨4, by decide⟩)
  let s := intRound16 s (intC ⟨5, by decide⟩)
  let s := intRound16 s (intC ⟨6, by decide⟩)
  let s := intRound16 s (intC ⟨7, by decide⟩)
  let s := intRound16 s (intC ⟨8, by decide⟩)
  let s := intRound16 s (intC ⟨9, by decide⟩)
  let s := intRound16 s (intC ⟨10, by decide⟩)
  let s := intRound16 s (intC ⟨11, by decide⟩)
  let s := intRound16 s (intC ⟨12, by decide⟩)
  let s := intRound16 s (intC ⟨13, by decide⟩)
  let s := fullRound16 s (extFinalC ⟨0, by decide⟩)
  let s := fullRound16 s (extFinalC ⟨1, by decide⟩)
  let s := fullRound16 s (extFinalC ⟨2, by decide⟩)
  fullRound16 s (extFinalC ⟨3, by decide⟩)

theorem perm16_spec (s : S16) :
    R0P.poseidonPermutation s.toFn = (perm16 s).toFn := by
  unfold R0P.poseidonPermutation perm16
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil,
    extLin16_spec, extInitC_spec, extFinalC_spec, intC_spec,
    fullRound16_spec, intRound16_spec]
  rfl

attribute [local irreducible] perm16

/-! ### Exact `D8` Mirrors of `ownerKey`, `nullifierHash`, `noteCommitment`, `nodeCompress` -/

def S16.digest (s : S16) : D8 :=
  ⟨s.x0, s.x1, s.x2, s.x3, s.x4, s.x5, s.x6, s.x7⟩

theorem S16.digest_toDigest (s : S16) :
    digestOf s.toFn = s.digest.toDigest := by
  funext i; fin_cases i <;> rfl

def spongeInit16 (domain len : Nat) : S16 :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, domain, len, 0, 0, 0, 0, 0, 0⟩

theorem spongeInit16_spec (domain len : Nat) :
    spongeInit (domain : M31) (len : M31) = (spongeInit16 domain len).toFn := by
  funext i; fin_cases i <;> rfl

def absorb16 (s : S16) (c : D8) : S16 :=
  ⟨addP s.x0 c.d0, addP s.x1 c.d1, addP s.x2 c.d2, addP s.x3 c.d3,
   addP s.x4 c.d4, addP s.x5 c.d5, addP s.x6 c.d6, addP s.x7 c.d7,
   s.x8, s.x9, s.x10, s.x11, s.x12, s.x13, s.x14, s.x15⟩

theorem absorb16_spec (s : S16) (c : D8) :
    absorb s.toFn c.toDigest = (absorb16 s c).toFn := by
  funext i; fin_cases i <;> simp only [absorb, absorb16, S16.toFn, S16.get, D8.toDigest, D8.get, addP_cast] <;> rfl

def spongeStep16 (s : S16) (c : D8) : S16 := perm16 (absorb16 s c)

theorem spongeStep16_spec (s : S16) (c : D8) :
    spongeStep s.toFn c.toDigest = (spongeStep16 s c).toFn := by
  unfold spongeStep spongeStep16
  rw [absorb16_spec, perm16_spec]

attribute [local irreducible] spongeInit16 absorb16 spongeStep16

def ownerKey8 (sk : D8) : D8 :=
  (spongeStep16 (spongeInit16 0x4153_0001 8) sk).digest

theorem ownerKey8_spec (sk : D8) :
    ownerKey sk.toDigest = (ownerKey8 sk).toDigest := by
  unfold ownerKey ownerKey8
  rw [← S16.digest_toDigest]
  congr 1
  change spongeStep (spongeInit ((0x4153_0001 : Nat) : M31) ((8 : Nat) : M31)) sk.toDigest = _
  rw [spongeInit16_spec, spongeStep16_spec]

def nullifierHash8 (sk salt : D8) : D8 :=
  (spongeStep16 (spongeStep16 (spongeInit16 0x4153_0002 16) sk) salt).digest

theorem nullifierHash8_spec (sk salt : D8) :
    nullifierHash sk.toDigest salt.toDigest = (nullifierHash8 sk salt).toDigest := by
  unfold nullifierHash nullifierHash8
  rw [← S16.digest_toDigest]
  congr 1
  change spongeStep (spongeStep (spongeInit ((0x4153_0002 : Nat) : M31) ((16 : Nat) : M31)) sk.toDigest) salt.toDigest = _
  rw [spongeInit16_spec, spongeStep16_spec, spongeStep16_spec]

def noteCommitment8 (pk : D8) (value asset : Nat) (salt : D8) : D8 :=
  let chunk2 : D8 := ⟨value, asset, salt.d0, salt.d1, salt.d2, salt.d3, salt.d4, salt.d5⟩
  let chunk3 : D8 := ⟨salt.d6, salt.d7, 0, 0, 0, 0, 0, 0⟩
  (spongeStep16 (spongeStep16 (spongeStep16 (spongeInit16 0x4153_0003 18) pk) chunk2) chunk3).digest

theorem noteCommitment8_spec (pk : D8) (value asset : Nat) (salt : D8) :
    noteCommitment pk.toDigest (value : M31) (asset : M31) salt.toDigest =
      (noteCommitment8 pk value asset salt).toDigest := by
  unfold noteCommitment noteCommitment8
  dsimp only
  rw [← S16.digest_toDigest]
  congr 1
  have hc2 : (fun i : Fin 8 =>
      if i.val = 0 then (value : M31) else if i.val = 1 then (asset : M31)
      else salt.toDigest ⟨i.val - 2, by omega⟩) =
      (⟨value, asset, salt.d0, salt.d1, salt.d2, salt.d3, salt.d4, salt.d5⟩ : D8).toDigest := by
    funext i; fin_cases i <;> rfl
  have hc3 : (fun i : Fin 8 =>
      if h : i.val < 2 then salt.toDigest ⟨i.val + 6, by omega⟩ else (0 : M31)) =
      (⟨salt.d6, salt.d7, 0, 0, 0, 0, 0, 0⟩ : D8).toDigest := by
    funext i; fin_cases i <;> rfl
  change spongeStep (spongeStep (spongeStep (spongeInit ((0x4153_0003 : Nat) : M31) ((18 : Nat) : M31)) pk.toDigest) _) _ = _
  rw [hc2, hc3, spongeInit16_spec, spongeStep16_spec, spongeStep16_spec, spongeStep16_spec]

def nodeCompress8 (left right : D8) : D8 :=
  (perm16 ⟨left.d0, left.d1, left.d2, left.d3, left.d4, left.d5, left.d6, left.d7,
           right.d0, right.d1, right.d2, right.d3, right.d4, right.d5, right.d6,
           addP 1095962629 right.d7⟩).digest

theorem nodeCompress8_spec (left right : D8) :
    nodeCompress left.toDigest right.toDigest = (nodeCompress8 left right).toDigest := by
  unfold nodeCompress nodeCompress8
  rw [← S16.digest_toDigest]
  congr 1
  let s16 : S16 :=
    ⟨left.d0, left.d1, left.d2, left.d3, left.d4, left.d5, left.d6, left.d7,
     right.d0, right.d1, right.d2, right.d3, right.d4, right.d5, right.d6,
     addP 1095962629 right.d7⟩
  have h15 : (fun l : Fin 16 =>
      if h : l.val < 8 then left.toDigest ⟨l.val, h⟩
      else if l.val = 15 then right.toDigest 7 - (1051521018 : M31)
      else right.toDigest ⟨l.val - 8, by omega⟩) ⟨15, by decide⟩ =
      s16.toFn ⟨15, by decide⟩ := by
    dsimp only
    have hlt : ¬ (15 < 8) := by decide
    rw [dite_eq_right_of_eq_false (eq_false hlt)]
    simp only [↓reduceIte]
    have hl : right.get 7 = right.d7 := rfl
    have hr : s16.get ⟨15, by decide⟩ = addP 1095962629 right.d7 := rfl
    have hneg : ((1095962629 : Nat) : M31) = -(1051521018 : M31) := by
      have hsum : ((1095962629 : Nat) : M31) + ((1051521018 : Nat) : M31) = 0 := by
        rw [← Nat.cast_add]
        have hP : 1095962629 + 1051521018 = P := by decide
        rw [hP, ZMod.natCast_self]
      rw [Nat.cast_ofNat] at hsum
      exact eq_neg_of_add_eq_zero_left hsum
    unfold D8.toDigest S16.toFn
    rw [hl, hr, addP_cast, hneg, sub_eq_add_neg, add_comm]
  have hin : (fun l : Fin 16 =>
      if h : l.val < 8 then left.toDigest ⟨l.val, h⟩
      else if l.val = 15 then right.toDigest 7 - (1051521018 : M31)
      else right.toDigest ⟨l.val - 8, by omega⟩) = s16.toFn :=
    fin16_eq _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl h15
  rw [hin, perm16_spec]

#print axioms perm16_spec
#print axioms ownerKey8_spec
#print axioms nullifierHash8_spec
#print axioms noteCommitment8_spec
#print axioms nodeCompress8_spec

end AspisE2E.Poseidon16
