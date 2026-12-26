import Permutation
noncomputable section
namespace V2.Redirect
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK.P15
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
attribute [local irreducible] blockRowM partialRound full external

/-- A nullifier input consists of ten key words followed by ten salt words. -/
abbrev Input20 := Fin 20 → M

def first (x : Input20) : StateM := fun i => if h : i < 14 then x ⟨i, by omega⟩ else 0
def second (x : Input20) : StateM := fun i => if h : i < 6 then x ⟨14+i, by omega⟩ else 0
def initial25 : StateM := fun i => if i = 14 then 0x41530002 else if i = 15 then 20 else 0
def nf (x : Input20) : Payment.Digest :=
  fun i => blockState (blockState initial25 (first x) 11) (second x) 11 i.val

def word (a : Witness M) (r i : ℕ) : M :=
  a ⟨i%27, by omega⟩ (number.symm ⟨r%1024, by omega⟩)
def opening (a : Witness M) : Input20 := fun i =>
  if i.val < 14 then word a 412 i.val else word a 428 (i.val-14)

variable {s : Statement} {D : Geometry M F G} {a : Witness M}
local notation "v" => cell (ordered D a)

theorem word_eq (D : Geometry M F G) (a : Witness M) (r i : ℕ) :
    cell (ordered D a) r i = algebraMap M F (word a r i) := by
  have eq : D.b = algebraMap M F := by
    apply RingHom.ext
    intro x
    conv => lhs; rw [← ZMod.natCast_zmod_val x,map_natCast]
    conv => rhs; rw [← ZMod.natCast_zmod_val x,map_natCast]
  simp only [cell, ordered, Equiv.symm_apply_apply, eq, word]

theorem key_words (h : Valid (relation s D) a) (i : Fin 10) :
    opening a ⟨i.val, by omega⟩ = word a 12 i.val := by
  have e : v 12 i.val = v 412 i.val :=
    by simpa only [Nat.zero_add] using (show v 12 (0+i.val) = v 412 (0+i.val) from
      connected s (ordered D a) 5 (h.2 5) rfl i.val i.isLt i.isLt)
  rw [word_eq, word_eq] at e
  simp only [opening, show i.val < 14 by omega, ↓reduceIte]
  exact (algebraMap M F).injective e.symm

theorem salt_words (h : Valid (relation s D) a) (i : Fin 10) :
    opening a ⟨10+i.val, by omega⟩ =
      if i.val < 4 then word a 28 (10+i.val) else word a 44 (i.val-4) := by
  apply (algebraMap M F).injective
  by_cases lt : i.val < 4
  · have e : v 28 (10+i.val) = v 412 (10+i.val) :=
      connected s (ordered D a) 6 (h.2 6) rfl i.val lt lt
    rw [word_eq, word_eq] at e
    simp only [opening, ite_eq_left lt, show 10+i.val < 14 by omega, ↓reduceIte]
    exact e.symm
  · have hi : i.val-4 < 6 := by omega
    have e : v 44 (0+(i.val-4)) = v 428 (0+(i.val-4)) :=
      connected s (ordered D a) 7 (h.2 7) rfl _ hi hi
    rw [word_eq, word_eq, Nat.zero_add] at e
    simp only [opening, show ¬10+i.val < 14 by omega, ite_eq_right lt, ↓reduceIte,
      show 10+i.val-14 = i.val-4 by omega]
    exact e.symm

private theorem init (h : Valid (relation s D) a) :
    ∀ i < 24, v 400 i = liftState initial25 i := by
  apply unpackSame (smallCells D a _) (fun i => ⟨_, rfl⟩)
  intro g hg
  have z := packed D a h 400 (by decide) g (by omega)
  have entry (i : Fin 4) :
      payment s 400 (v 400) (v (400+1)) (v (400 ^^^ 12)) (4*g+i.val) =
      v 400 (4*g+i.val) - liftState initial25 (4*g+i.val) := by
    have lo : 4*g+i.val < 24 := by omega
    simp only [payment, ite_eq_left lo, initial, node, liftState, initial25,
      show 400 / 16 = 25 by decide, show 400 % 16 = 0 by decide]
    simp only [or_true, ite_true]
    split_ifs <;> first | contradiction | omega | simp only [map_ofNat, map_zero]
  unfold pack at *
  simp only [entry, mul_sub, Finset.sum_sub_distrib] at z
  exact sub_eq_zero.mp z

private theorem padding (h : Valid (relation s D) a) (c : ℕ) (hc : c < 14) (lo : 6 ≤ c) :
    v 428 c = 0 := by
  let g := (24+c)/4
  have entry (i : Fin 4) :
      payment s 428 (v 428) (v (428+1)) (v (428 ^^^ 12)) (4*g+i.val) =
      if 6 ≤ 4*g+i.val-24 then v 428 (4*g+i.val-24) else 0 := by
    have rg : 24 ≤ 4*g+i.val ∧ 4*g+i.val < 48 := by unfold g; omega
    simp only [payment, ite_eq_right (not_lt.mpr rg.1), ite_eq_left rg.2, chunk,
      show 428 / 16 = 26 by decide, fixed, show 428 % 16 = 12 by decide]
    simp
  have z := Payment.unpack _ g (fun i => by
    rw [entry]; split
    · exact smallCells D a _ _
    · exact small.zero_mem) (packed D a h 428 (by decide) g (by unfold g; omega))
      ⟨c%4, by omega⟩
  dsimp only at z
  rw [entry ⟨c%4, by omega⟩] at z
  dsimp only at z
  rw [show 4*g+c%4-24 = c by unfold g; omega, ite_eq_left lo] at z
  exact z

private theorem output (h : Valid (relation s D) a) (c : Fin 10) :
    v 427 c.val = algebraMap M F (s.nullifier c) := by
  let g := (84+c.val)/4
  let f := payment s 427 (v 427) (v 428) (v (427 ^^^ 12))
  have eq (i : ℕ) (lo : 84 ≤ i) (hi : i < 94) :
      f i = v 427 (i-84) - algebraMap M F (s.nullifier ⟨i-84, by omega⟩) := by
    have ne : 26 ≠ 33 + carry s := by omega
    simp [f, payment, show ¬i < 24 by omega, show ¬i < 48 by omega,
      show ¬i < 84 by omega, hi, digests, ne]
  have mem (i : Fin 4) : f (4*g+i.val) ∈ small := by
    have rg : 84 ≤ 4*g+i.val ∧ 4*g+i.val < 96 := by unfold g; omega
    by_cases hi : 4*g+i.val < 94
    · rw [eq _ rg.1 hi]
      exact small.sub_mem (smallCells D a _ _) ⟨_,rfl⟩
    · have zero : f (4*g+i.val) = 0 := by
        simp [f, payment, scalar, hi, show ¬4*g+i.val < 24 by omega,
          show ¬4*g+i.val < 48 by omega, show ¬4*g+i.val < 84 by omega]
      rw [zero]; exact small.zero_mem
  have z := Payment.unpack f g mem (packed D a h 427 (by decide) g (by unfold g; omega))
    ⟨c.val%4, by omega⟩
  dsimp only at z
  rw [show 4*g+c.val%4 = 84+c.val by unfold g; omega, eq _ (by omega) (by omega)] at z
  simp only [Nat.add_sub_cancel_left, Fin.eta] at z
  exact sub_eq_zero.mp z

theorem opened (h : Valid (relation s D) a) : nf (opening a) = s.nullifier := by
  have h25 := block h 25 (by decide) initial25 (first (opening a)) (init h) (by
    intro c hc
    change v 412 c = _
    rw [word_eq]
    simp [liftState, first, opening, hc]) 11 le_rfl
  have h26 := block h 26 (by decide) (blockState initial25 (first (opening a)) 11)
    (second (opening a)) (by
      intro c hc
      have e : v 411 c = v 416 c := by
        simpa only [Nat.zero_add] using (show v 411 (0+c) = v 416 (0+c) from
          connected s (ordered D a) 1 (h.2 1) rfl c hc hc)
      exact e.symm.trans (h25 c hc)) (by
      intro c hc
      change v 428 c = _
      by_cases lt : c < 6
      · rw [word_eq]
        simp [liftState, second, opening, lt]
      · rw [padding h c hc (by omega)]
        simp [second, liftState, lt]) 11 le_rfl
  funext c
  exact (algebraMap M F).injective ((h26 c.val (by omega)).symm.trans (output h c))

#print axioms key_words
#print axioms salt_words
#print axioms opened
end V2.Redirect
