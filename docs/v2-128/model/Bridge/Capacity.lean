import model.Bridge.Blocks

noncomputable section
namespace V2Model.Bridge
open Finset
open scoped Classical V2.Sound.Concrete
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
set_option maxRecDepth 4096
set_option maxHeartbeats 800000


open V2.Redirect
variable {s : Statement} {D : Geometry M F G} {a : Witness M}
local notation "v" => cell (ordered D a)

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


theorem finalRow (h : Valid (relation s D) a) (i : ℕ) (hi : i < 24) :
    cellM a 427 i =
      blockState (blockState initial25 (first (opening a)) 11) (second (opening a)) 11 i := by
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

  apply liftM24_injective
  rw [← cell_ordered_eq_lift D]
  exact h26 i hi

def noteSalt (a : Witness M) (r : ℕ) : Digest24 := fun i =>
  if i.val < 4 then cellM a r (10+i.val) else cellM a (r+16) (i.val-4)

theorem openedWords (h : Valid (relation s D) a) :
    opening a = joinInput (rowDigest a 12 0) (noteSalt a 28) := by
  funext i
  unfold joinInput
  by_cases lt : i.val < 10
  ·   erw [dite_eq_left lt]
      have he := key_words h ⟨i.val,lt⟩
      rw [show (⟨i.val,by omega⟩ : Fin 20) = i from rfl] at he
      unfold rowDigest
      rw [Nat.zero_add]
      exact he
  ·   erw [dite_eq_right lt]
      have he := salt_words h ⟨i.val-10,by omega⟩
      have e : (⟨10+(i.val-10),by omega⟩ : Fin 20) = i := Fin.ext (by dsimp; omega)
      simp only [e] at he
      exact he

theorem capacity (h : Valid (relation s D) a) (i : Fin 10) :
    cellM a 427 (14+i.val) = v2FaerieSaltSpec.changeSalt (rowDigest a 12 0) (noteSalt a 28) i := by
  rw [finalRow h _ (by omega),openedWords h]
  rfl

theorem derivedSalts (h : Pin3AirRelation s D a) :
    noteSalt a 492 = v2FaerieSaltSpec.changeSalt (rowDigest a 12 0) (noteSalt a 28) ∧
    (s.transfer = true → noteSalt a 444 =
      v2FaerieSaltSpec.recipientSalt (rowDigest a 12 0) (noteSalt a 28)) := by
  have ch : noteSalt a 492 = v2FaerieSaltSpec.changeSalt (rowDigest a 12 0) (noteSalt a 28) := by
    funext i
    rw [← capacity h.1]
    unfold noteSalt
    split
    · next lt => exact (h.2.link133_changeSaltHead ⟨_,lt⟩).symm
    · next lt =>
        rw [show 14+i.val = 18+(i.val-4) by omega]
        exact (h.2.link134_changeSaltTail ⟨i.val-4,by omega⟩).symm
  refine ⟨ch,fun ht => ?_⟩
  funext i
  have plus := congrArg (fun d : Digest24 => (show M from d i) + recipientSaltOffset24 i) ch
  refine Eq.trans ?_ plus
  by_cases lt : i.val < 4
  ·   dsimp only [noteSalt]
      rw [ite_eq_left lt,ite_eq_left lt]
      exact (h.2.link135_recipientSaltHead ht ⟨_,lt⟩).symm
  ·   dsimp only [noteSalt]
      rw [ite_eq_right lt,ite_eq_right lt]
      have he := h.2.link136_recipientSaltTail ht ⟨i.val-4,by omega⟩
      have eq : (⟨4+(i.val-4),by omega⟩ : Fin 10) = i := Fin.ext (by dsimp; omega)
      rw [eq] at he
      exact he.symm

#print axioms derivedSalts
end V2Model.Bridge
