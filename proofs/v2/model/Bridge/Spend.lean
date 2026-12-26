import model.Bridge.Notes
import model.Bridge.Capacity

noncomputable section
namespace V2Model.Bridge
open Finset
open scoped Classical V2.Sound.Concrete
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
set_option maxRecDepth 4096
set_option maxHeartbeats 800000


theorem outputSentinels {s : Statement} {D : Geometry M F G} {a : Witness M}
    (air : Pin3AirRelation s D a) :
    NonEmptySentinel s.change ∧ (s.transfer = true → NonEmptySentinel s.recipient) := by
  have nz : cellM a 540 9 ≠ 0 := (pin3Trace_sentinels_nonzero air.2).2
  constructor
  · rw [← pin_change D a air.1]
    change cellM a 507 9 ≠ 0
    cases ht : s.transfer with
    | false =>
      have e : cellM a 507 9 = cellM a 540 9 :=
        connectedM D a air.1 19 (by simp [enabled,edge,edges,ht]) 9 (by decide) (by decide)
      exact e.symm ▸ nz
    | true =>
      have e : cellM a 507 9 = cellM a 1018 11 :=
        connectedM D a air.1 17 (by simp [enabled,edge,edges,ht]) 9 (by decide) (by decide)
      have inv := payment_zero D a air.1 1018 (by decide) 1 (by decide)
      have bit := payment_zero D a air.1 1018 (by decide) 13 (by decide)
      simp [payment,occupancy,ht,cell_ordered_eq_lift] at inv bit
      intro z
      rw [← e,z,show liftM24 0 = 0 from map_zero _,zero_mul,sub_eq_zero.mp bit] at inv
      exact zero_ne_one (sub_eq_zero.mp inv)
  · intro ht
    rw [← pin_recipient D a air.1 ht]
    have e : cellM a 459 9 = cellM a 540 9 :=
      connectedM D a air.1 18 (by simp [enabled,edge,edges,ht]) 9 (by decide) (by decide)
    change cellM a 459 9 ≠ 0
    rw [e]
    exact nz

def vacant : PairLeaf24 := ⟨zeroDigest24,zeroDigest24,false,fun _ => rfl,by simp⟩

def readPair (y : Witness M) : PairLeaf24 :=
  let bit := decide (cellM y 1017 0 = 1)
  let right := rowDigest y 64 10
  if ok : (bit = false → right = zeroDigest24) ∧ (bit = true → right 9 ≠ 0)
  then ⟨rowDigest y 76 0,right,bit,ok⟩ else vacant

def rowAmount (x : M24) : Fin (2^30) := ⟨x.val % 2^30,Nat.mod_lt _ (by decide)⟩

/-- Project the rows used to construct the witness in Bridge.spendOfAir. -/
def readRows (s : Statement) (y : Witness M) : SpendWitness24 where
  sk := rowDigest y 12 0
  salt := noteSalt y 28
  inputValue := rowAmount (cellM y 44 6)
  outputValue := rowAmount (if s.transfer then cellM y 460 6 else s.amount)
  changeValue := rowAmount (cellM y 508 6)
  recipientOwner := rowDigest y 444 0
  recipientSalt := noteSalt y 444
  changeOwner := rowDigest y 492 0
  changeSalt := noteSalt y 492
  pair := readPair y
  path i :=
    let bit := decide (cellM y (913+4*i.val) 0 = 1)
    (bit,if bit then rowDigest y (914+4*i.val) 0 else rowDigest y (914+4*i.val) 10)

/- The value, occupancy and path arguments specialise funds3/AirToSpend24
to the pure model. We also identify the extracted opening and salts. -/
theorem readRows_valid (D : Geometry M F G)
    (u : Public) (s : Statement) (a : Witness M)
    (hVal : validate u = some s)

    (air : Pin3AirRelation s D a) :
    let w := readRows s a
    ProfileSpendRelation (pin3Profile modelPoseidon24Ops v2FaerieSaltSpec)
        (publicPaymentOfValidated u s hVal) w ∧
      w.sk = rowDigest a 12 0 ∧ w.salt = noteSalt a 28 ∧
      w.changeSalt = noteSalt a 492 ∧ w.recipientSalt = noteSalt a 444 := by
  dsimp only
  have hValid := air.1
  -- 1. Value conservation and range bounds from `P7/Spend.spend`
  obtain ⟨inputM, paidM, changeM, hInLt, hPaidLt, hChgLt, hInCell, hChgCell,
      hPaidTrans, hPaidWdr, hBalEq⟩ := spend D a u hVal hValid
  have hIn44 : cellM a 44 6 = inputM := by
    rw [cell_ordered_eq_lift] at hInCell; exact liftM24_injective hInCell
  have hChg508 : cellM a 508 6 = changeM := by
    rw [cell_ordered_eq_lift] at hChgCell; exact liftM24_injective hChgCell
  -- 2. Occupancy at row 1017 for the input pair leaf `(first, second)`
  have hOcc : ∀ i < 14, occupancy s 1017 (cell (ordered D a) 1017) i = 0 := by
    intro i hi
    have hz := payment_zero D a hValid 1017 (by decide) i (by omega)
    simp only [payment, show i < 24 by omega, ↓reduceIte, true_or] at hz
    exact hz
  have hBit1017 : cellM a 1017 0 = 0 ∨ cellM a 1017 0 = 1 := by
    have h0 := hOcc 0 (by decide)
    simp only [occupancy, ↓reduceIte] at h0
    rw [cell_ordered_eq_lift] at h0
    rcases mul_eq_zero.mp h0 with hZ | hO
    · exact Or.inl (liftM24_injective (by rw [hZ]; exact (map_zero _).symm))
    · exact Or.inr (liftM24_injective (by rw [sub_eq_zero.mp hO]; exact (map_one _).symm))
  let secondOcc : Bool := decide (cellM a 1017 0 = 1)
  have hEdge15 : ∀ k : Fin 10, cellM a 64 (10 + k.val) = cellM a 1017 (2 + k.val) :=
    fun k => connectedM D a hValid 15 rfl k.val k.isLt k.isLt
  have hEdge16 : cellM a 913 0 = cellM a 1017 12 :=
    connectedM D a hValid 16 rfl 0 (by decide) (by decide)
  have hOccValid : (secondOcc = false → rowDigest a 64 10 = zeroDigest24) ∧
      (secondOcc = true → rowDigest a 64 10 ⟨9, by decide⟩ ≠ 0) := by
    constructor
    · intro hF
      have h0 : cellM a 1017 0 = 0 := by
        rcases hBit1017 with h | h
        · exact h
        · simp [secondOcc, h] at hF
      funext k
      have hk := hOcc (3 + k.val) (by omega)
      simp only [occupancy, show 3 + k.val ≠ 0 by omega, show 3 + k.val ≠ 1 by omega,
        show 3 + k.val < 13 by omega, show 3 + k.val - 1 = 2 + k.val by omega, ↓reduceIte] at hk
      rw [cell_ordered_eq_lift, cell_ordered_eq_lift, h0, show liftM24 0 = 0 from map_zero _,
          sub_zero, one_mul] at hk
      have hZ : cellM a 1017 (2 + k.val) = 0 := liftM24_injective (by rw [hk]; exact (map_zero _).symm)
      exact (hEdge15 k).trans hZ
    · intro hT
      have h1 : cellM a 1017 0 = 1 := of_decide_eq_true hT
      have hInv := hOcc 1 (by decide)
      simp only [occupancy, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hInv
      rw [cell_ordered_eq_lift, cell_ordered_eq_lift, cell_ordered_eq_lift, h1,
          show liftM24 1 = 1 from map_one _] at hInv
      intro hZero
      have h11 : cellM a 1017 11 = 0 := by
        have hE := hEdge15 ⟨9, by decide⟩
        change cellM a 64 19 = cellM a 1017 11 at hE
        rw [← hE]; exact hZero
      rw [h11, show liftM24 0 = 0 from map_zero _, zero_mul, zero_sub] at hInv
      exact neg_ne_zero.mpr one_ne_zero hInv
  -- 3. 24-level Merkle path extraction
  have hPathStep : ∀ l : Fin 24,
      (cellM a (913 + 4 * l.val) 0 = 0 ∨ cellM a (913 + 4 * l.val) 0 = 1) ∧
      (cellM a (913 + 4 * l.val) 0 = 0 →
        rowDigest a (914 + 4 * l.val) 0 = rowDigest a (913 + 4 * l.val) 1) ∧
      (cellM a (913 + 4 * l.val) 0 = 1 →
        rowDigest a (914 + 4 * l.val) 10 = rowDigest a (913 + 4 * l.val) 1) := by
    intro l
    have hr := 913 + 4 * l.val
    have hPRow : ∀ i < 21, path (cell (ordered D a) (913 + 4 * l.val))
        (cell (ordered D a) (914 + 4 * l.val)) i = 0 := by
      intro i hi
      have hz := payment_zero D a hValid (913 + 4 * l.val) (by omega) (24 + i) (by omega)
      simp only [payment, show ¬ (24 + i < 24) by omega, show 24 + i < 48 by omega,
        show ¬ ((913 + 4 * l.val) / 16 < 57) by omega,
        show 57 ≤ (913 + 4 * l.val) / 16 by omega,
        show (913 + 4 * l.val) / 16 < 63 by omega,
        show (913 + 4 * l.val) % 4 = 1 by omega,
        show 913 + 4 * l.val + 1 = 914 + 4 * l.val by omega,
        show 24 + i - 24 = i by omega,
        ↓reduceIte, false_and, and_self] at hz
      exact hz
    have hBit : cellM a (913 + 4 * l.val) 0 = 0 ∨ cellM a (913 + 4 * l.val) 0 = 1 := by
      have h0 := hPRow 0 (by decide)
      simp only [path, ↓reduceIte] at h0
      rw [cell_ordered_eq_lift] at h0
      rcases mul_eq_zero.mp h0 with hZ | hO
      · exact Or.inl (liftM24_injective (by rw [hZ]; exact (map_zero _).symm))
      · exact Or.inr (liftM24_injective (by rw [sub_eq_zero.mp hO]; exact (map_one _).symm))
    refine ⟨hBit, ?_, ?_⟩
    · intro h0
      funext k
      have hk := hPRow (k.val + 1) (by omega)
      simp only [path, show k.val + 1 ≠ 0 by omega, show k.val + 1 ≤ 10 by omega,
        show k.val + 1 - 1 = k.val by omega, ↓reduceIte] at hk
      rw [cell_ordered_eq_lift, cell_ordered_eq_lift, cell_ordered_eq_lift, h0,
          show liftM24 0 = 0 from map_zero _, sub_zero, one_mul] at hk
      unfold rowDigest
      rw [Nat.zero_add, show 1 + k.val = k.val + 1 by omega]
      exact liftM24_injective (sub_eq_zero.mp hk)
    · intro h1
      funext k
      have hk := hPRow (k.val + 11) (by omega)
      simp only [path, show k.val + 11 ≠ 0 by omega, show ¬ (k.val + 11 ≤ 10) by omega,
        show k.val + 11 ≤ 20 by omega, show k.val + 11 - 1 = 10 + k.val by omega,
        show k.val + 11 - 10 = 1 + k.val by omega, ↓reduceIte] at hk
      rw [cell_ordered_eq_lift, cell_ordered_eq_lift, cell_ordered_eq_lift, h1,
          show liftM24 1 = 1 from map_one _, one_mul] at hk
      exact liftM24_injective (sub_eq_zero.mp hk)
  let pathWitness : Fin 24 → Bool × Digest24 := fun l =>
    let bit := decide (cellM a (913 + 4 * l.val) 0 = 1)
    let sib := if bit then rowDigest a (914 + 4 * l.val) 0 else rowDigest a (914 + 4 * l.val) 10
    (bit, sib)
  -- Check path fold induction up to `d ≤ 24`
  have hFold : ∀ d (hd : d ≤ 24),
      merklePathFold modelPoseidon24Ops.nodeCompress (rowDigest a 43 0) d (fun i => pathWitness ⟨i.val, by omega⟩) =
        if hd0 : d = 0 then rowDigest a 43 0
        else rowDigest a (16 * pathBlock (d - 1) + 11) 0 := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      have hPrev := ih (by omega)
      simp only [merklePathFold, show d + 1 ≠ 0 by omega, ↓reduceDIte, show d + 1 - 1 = d by omega]
      obtain ⟨heCur, heL, heR⟩ := path_edges_match ⟨d, by omega⟩
      have hCurEq : rowDigest a (913 + 4 * d) 1 =
          (if d = 0 then rowDigest a 43 0 else rowDigest a (16 * pathBlock (d - 1) + 11) 0) := by
        funext k
        have hc := connectedM D a hValid ⟨61 + 3 * d, by omega⟩ (by
          unfold enabled; rw [heCur]; rfl) k.val (by rw [heCur]; exact k.isLt) (by rw [heCur]; exact k.isLt)
        rw [heCur] at hc
        dsimp only at hc
        split_ifs with hd0
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hd0)] at hc; exact hc.symm
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hd0)] at hc; exact hc.symm
      have hLEq : rowDigest a (16 * pathBlock d + 12) 0 = rowDigest a (914 + 4 * d) 0 := by
        funext k
        have hc := connectedM D a hValid ⟨62 + 3 * d, by omega⟩ (by
          unfold enabled; rw [heL]; rfl) k.val (by rw [heL]; exact k.isLt) (by rw [heL]; exact k.isLt)
        rw [heL] at hc; exact hc.symm
      have hREq : rowDigest a (16 * pathBlock d) 10 = rowDigest a (914 + 4 * d) 10 := by
        funext k
        have hc := connectedM D a hValid ⟨63 + 3 * d, by omega⟩ (by
          unfold enabled; rw [heR]; rfl) k.val (by rw [heR]; exact k.isLt) (by rw [heR]; exact k.isLt)
        rw [heR] at hc; exact hc.symm
      have hNodeB : node (pathBlock d) := by
        unfold node pathBlock; split_ifs <;> omega
      have hBLt : pathBlock d < 57 := by
        unfold pathBlock; split_ifs <;> omega
      have hBlockOut := node_block_spec D a hValid (pathBlock d) hBLt hNodeB
      rw [hBlockOut, hLEq, hREq]
      obtain ⟨hBitD, hCase0, hCase1⟩ := hPathStep ⟨d, by omega⟩
      have hPrevEq : merklePathFold modelPoseidon24Ops.nodeCompress (rowDigest a 43 0) d
          (fun i => pathWitness ⟨i.castSucc.val, by omega⟩) = rowDigest a (913 + 4 * d) 1 := by
        change merklePathFold modelPoseidon24Ops.nodeCompress (rowDigest a 43 0) d
          (fun i => pathWitness ⟨i.val, by omega⟩) = _
        rw [hPrev, hCurEq]
        split_ifs <;> rfl
      rw [hPrevEq]
      unfold merkleStep pathWitness
      dsimp only
      have h01 : (0 : M24) ≠ 1 := by decide
      rcases hBitD with h0 | h1
      · have hFalse : decide (cellM a (913 + 4 * d) 0 = 1) = false := by
          simp [h0, h01]
        simp only [hFalse, Bool.false_eq_true, ↓reduceIte, hCase0 h0]
      · have hTrue : decide (cellM a (913 + 4 * d) 0 = 1) = true := by
          simp [h1]
        simp only [hTrue, ↓reduceIte, hCase1 h1]
  -- 4. Assemble `SpendWitness24` and prove every field of `SpendRelation24`
  have hOwnLink : rowDigest a 28 0 = rowDigest a 11 0 := by
    funext k; exact (connectedM D a hValid 4 rfl k.val k.isLt k.isLt).symm
  let saltIn : Digest24 := fun i =>
    if i.val < 4 then cellM a 28 (10 + i.val) else cellM a 44 (i.val - 4)
  have hNullEq : s.nullifier = modelPoseidon24Ops.nullifierHash (rowDigest a 12 0) saltIn := by

    have hn := V2.Redirect.opened hValid
    rw [openedWords hValid] at hn
    exact hn.symm
  have hInputNote : rowDigest a 43 0 =
      modelPoseidon24Ops.noteCommitment (modelPoseidon24Ops.ownerKey (rowDigest a 12 0)) inputM s.asset saltIn := by
    have hC0 : rowState a 32 = rowState a 27 := by
      funext i
      have hc : cellM a 32 (0 + i.val) = cellM a 27 (0 + i.val) :=
        (connectedM D a hValid 0 rfl i.val i.isLt i.isLt).symm
      rwa [Nat.zero_add] at hc
    have hNote := note_pair_spec D a hValid 1 (Or.inl rfl) hC0
    dsimp only at hNote
    rw [hNote, hOwnLink, block0_ownerKey D a hValid, hIn44, pin_asset_44 D a hValid]
  have hChangeNote : s.change =
      modelPoseidon24Ops.noteCommitment (rowDigest a 492 0) changeM s.asset
        (fun i => if i.val < 4 then cellM a 492 (10 + i.val) else cellM a 508 (i.val - 4)) := by
    have hC3 : rowState a 496 = rowState a 491 := by
      funext i
      have hc : cellM a 496 (0 + i.val) = cellM a 491 (0 + i.val) :=
        (connectedM D a hValid 3 rfl i.val i.isLt i.isLt).symm
      rwa [Nat.zero_add] at hc
    have hNote := note_pair_spec D a hValid 30 (Or.inr (Or.inl rfl)) hC3
    dsimp only at hNote
    rw [← pin_change D a hValid, hNote, hChg508, pin_asset_508 D a hValid]
  have hPairLeft : rowDigest a 914 0 = rowDigest a 76 0 := by
    funext k; exact connectedM D a hValid 62 rfl k.val k.isLt k.isLt
  have hPairRight : rowDigest a 914 10 = rowDigest a 64 10 := by
    funext k; exact connectedM D a hValid 63 rfl k.val k.isLt k.isLt
  have hCur0 : rowDigest a 913 1 = rowDigest a 43 0 := by
    funext k; exact (connectedM D a hValid 61 rfl k.val k.isLt k.isLt).symm
  let pairW : PairLeaf24 :=
    { firstCommitment := rowDigest a 76 0
      secondCommitment := rowDigest a 64 10
      secondOccupied := secondOcc
      occupancyValid := hOccValid }
  let w : SpendWitness24 := {
      sk := rowDigest a 12 0
      salt := saltIn
      inputValue := ⟨inputM.val, hInLt⟩
      outputValue := ⟨paidM.val, hPaidLt⟩
      changeValue := ⟨changeM.val, hChgLt⟩
      recipientOwner := rowDigest a 444 0
      recipientSalt := fun i => if i.val < 4 then cellM a 444 (10 + i.val) else cellM a 460 (i.val - 4)
      changeOwner := rowDigest a 492 0
      changeSalt := fun i => if i.val < 4 then cellM a 492 (10 + i.val) else cellM a 508 (i.val - 4)
      pair := pairW
      path := pathWitness
    }
  have hInputCast : ((inputM.val : Nat) : M24) = inputM := ZMod.natCast_zmod_val inputM
  have hPaidCast : ((paidM.val : Nat) : M24) = paidM := ZMod.natCast_zmod_val paidM
  have hChgCast : ((changeM.val : Nat) : M24) = changeM := ZMod.natCast_zmod_val changeM

  have core : SpendRelation24 modelPoseidon24Ops (publicPaymentOfValidated u s hVal) w := by
    unfold w
    constructor
    · exact hNullEq
    · exact hBalEq
    · unfold changeCommitment24 publicPaymentOfValidated
      dsimp only
      rw [hChgCast]
      exact hChangeNote
    · unfold publicPaymentOfValidated recipientCommitment24
      dsimp only
      by_cases ht : s.transfer = true
      · simp only [ht, ↓reduceIte]
        have hPaid460 : cellM a 460 6 = paidM := by
          have hF := hPaidTrans ht
          rw [cell_ordered_eq_lift] at hF
          exact liftM24_injective hF
        have hC2 : rowState a 448 = rowState a 443 := by
          funext i
          have hc : cellM a 448 (0 + i.val) = cellM a 443 (0 + i.val) :=
            (connectedM D a hValid 2 (by simp [enabled, edge, edges, ht]) i.val i.isLt i.isLt).symm
          rwa [Nat.zero_add] at hc
        have hRec := note_pair_spec D a hValid 27 (Or.inr (Or.inr ⟨ht, rfl⟩)) hC2
        dsimp only at hRec
        rw [hPaidCast, ← pin_recipient D a hValid ht, hRec, hPaid460, pin_asset_460 D a hValid ht]
      · have hf : s.transfer = false := Bool.eq_false_iff.mpr ht
        simp only [hf, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
        exact congrArg ZMod.val (hPaidWdr hf).1.symm
    · -- pairSelectedEq
      unfold PairLeaf24.selectedCommitment inputCommitment24 publicPaymentOfValidated pairW pathWitness
      dsimp only
      rw [hInputCast, ← hInputNote, ← hCur0]
      obtain ⟨hBit0, hC0, hC1⟩ := hPathStep ⟨0, by decide⟩
      simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero] at hBit0 hC0 hC1 ⊢
      have h01 : (0 : M24) ≠ 1 := by decide
      rcases hBit0 with h0 | h1
      · simp only [h0, h01, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [← hPairLeft, hC0 h0]
      · simp only [h1, decide_true, ↓reduceIte]
        rw [← hPairRight, hC1 h1]
    · -- pairSiblingEq
      unfold pairW pathWitness
      dsimp only
      simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero]
      rw [hPairLeft, hPairRight]
    · -- slotSpendable
      intro hPath0
      have h913 : cellM a 913 0 = 1 := of_decide_eq_true hPath0
      have h13 := hOcc 13 (by decide)
      simp only [occupancy, show (13 : Nat) ≠ 0 by decide, show (13 : Nat) ≠ 1 by decide,
        show ¬ (13 < 13) by decide, ↓reduceIte] at h13
      rw [cell_ordered_eq_lift, cell_ordered_eq_lift, ← hEdge16, h913,
          show liftM24 1 = 1 from map_one _, one_mul] at h13
      have h1 : cellM a 1017 0 = 1 :=
        liftM24_injective (by rw [show liftM24 1 = 1 from map_one _]; exact (sub_eq_zero.mp h13).symm)
      simp [pairW, secondOcc, h1]
    · -- merkleRootEq
      unfold publicPaymentOfValidated
      dsimp only
      rw [inputCommitment24, hInputCast, ← hInputNote]
      have h24 := hFold 24 (le_refl 24)
      simp only [show (24 : Nat) ≠ 0 by decide, ↓reduceDIte, show pathBlock (24 - 1) = 56 by rfl] at h24
      rw [h24, pin_anchor D a hValid]

  have paidCell : (if s.transfer then cellM a 460 6 else s.amount) = paidM := by
    cases ht : s.transfer with
    | false => exact (hPaidWdr ht).1.symm
    | true =>
      have e := hPaidTrans ht
      rw [cell_ordered_eq_lift] at e
      exact liftM24_injective e
  have pairEq : readPair a = pairW := by
    unfold readPair
    exact dite_eq_left hOccValid
  have eq : readRows s a = w := by
    unfold readRows
    rw [pairEq,hIn44,hChg508,paidCell]
    have small (x : M24) (hx : x.val < 2^30) : rowAmount x = ⟨x.val,hx⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hx)
    rw [small _ hInLt,small _ hPaidLt,small _ hChgLt]
    rfl
  rw [eq]
  refine ⟨⟨core, ?_⟩, rfl, rfl, rfl, rfl⟩
  have trans : (publicPaymentOfValidated u s hVal).kind = .privateTransfer → s.transfer = true := by
    cases ht : s.transfer <;> simp [publicPaymentOfValidated,ht]
  obtain ⟨change,recipient⟩ := outputSentinels air
  refine ⟨(derivedSalts air).1,fun ht => (derivedSalts air).2 (trans ht),?_,?_,?_⟩
  · unfold inputCommitment24 w publicPaymentOfValidated
    dsimp only
    rw [hInputCast,← hInputNote]
    exact (pin3Trace_sentinels_nonzero air.2).1
  · rw [← core.changeEq]
    exact change
  · intro ht
    have eq := core.variantEq
    have t := trans ht
    simp only [publicPaymentOfValidated,t,↓reduceIte] at eq
    have r : s.recipient = recipientCommitment24 modelPoseidon24Ops (publicPaymentOfValidated u s hVal) w := by
      apply Option.some.inj
      simp only [publicPaymentOfValidated,t,↓reduceIte]
      exact eq
    rw [← r]
    exact recipient t

theorem spendOfAir (D : Geometry M F G)
    (u : Public) (s : Statement) (a : Witness M)
    (hVal : validate u = some s)

    (air : Pin3AirRelation s D a) :
    ∃ w : SpendWitness24,
      ProfileSpendRelation (pin3Profile modelPoseidon24Ops v2FaerieSaltSpec)
        (publicPaymentOfValidated u s hVal) w ∧
      w.sk = rowDigest a 12 0 ∧ w.salt = noteSalt a 28 ∧
      w.changeSalt = noteSalt a 492 ∧ w.recipientSalt = noteSalt a 444 := by
  exact ⟨readRows s a, readRows_valid D u s a hVal air⟩

#print axioms readRows_valid
#print axioms spendOfAir
#print axioms outputSentinels
end V2Model.Bridge
