import AspisRRKSC5Final
import AspisRR215Dead
import AspisRRObligationConcreteGrammar
import AspisRRRealNativeCodec

/-! Native dead addresses for the v2-lite simulator segment (design memo H2).

* Byte shapes of the shared constructors (`nodeAddress_shape`, `saltedLeaf_shape`).
* `node_dead`: `NodeDec (nodeAddress l r) T = none` for all children and all tables.
* `leaf_dead`: `NodeDec (saltedLeafAddress tag payload salt) T = none` for all tags,
  salts and tables, for every payload of length 32 to 480 whose byte 31 is outside
  the row-label band 160..199 (`LabelDead`).  The unconditional leaf statement is FALSE
  (`AspisRRRealNativeLive.leafDeadAll_false`).
* `c1_dead`, `c2_dead`, `folded_dead`: every canonical native payload satisfies the
  condition (byte 31 is the top byte of an M31 limb, below 128), so the native C1
  (0x71/480), C2 (0xf1/128) and folded (0x72/128) leaves are dead for any tag and salt.
* `routeWeightDec_le_live`, `segmentRouteDec_le_live`, `routeMassDec_le_live`: route
  weight charges only honest reads at addresses that are not dead, each at most capMax.
* `campaign_split_live`: `campaign_split_final` with the route mass replaced by
  `N * capMax`, where `N` bounds, in every run, the honest-origin segment reads whose
  address is not dead.

Model and accounting theorems; nothing here says which reads the coupled program makes. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RealNativeDead
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4
open AspisPerStep.RowStarts AspisCharge40 AspisRowStarts40
open AspisRR.RoundKS2 AspisRR.RoundKS4 AspisRR.RoundKS14
open AspisRR.RoundKSC1 AspisRR.RoundKSC2 AspisRR.RoundKSC3 AspisRR.RoundKSW4
attribute [local instance] Classical.propDecidable

/-! ## Byte shapes of the shared constructors -/

theorem nodeAddress_shape (l r : State) :
    AspisRR.Fixed.nodeAddress l r = [0x12] ++ bytes l ++ [0xFF] ++ bytes r := rfl

theorem saltedLeaf_shape (tag : Fin 256) (payload : Bytes) (salt : State) :
    AspisRR.Fixed.saltedLeafAddress tag payload salt = 0x10 :: tag :: (payload ++ bytes salt) := rfl

/-- The shared node constructor is the lane's separated layout `nodeC 0xFF`. -/
theorem nodeAddress_eq_nodeC (l r : State) :
    AspisRR.Fixed.nodeAddress l r = AspisRR.RoundKS9.nodeC 0xFF l r := rfl

/-! ## Dead addresses -/

/-- An address on which the classifier is `none` at every table. -/
def DeadAddr (dec : AspisRows40.Starts.BDec) (a : Bytes) : Prop := ∀ T, dec a T = none

theorem nodeDec_none_iff (a : Bytes) (T : Table Bytes State) :
    NodeDec a T = none ↔ AspisRows40.FinalStarts.decFinal a T = none := by
  change NodeDecOf AspisRR.RoundKS23.node a T = none ↔ _
  rw [NodeDecOf_eq]
  exact decoder_domain _ a T

theorem node_dead (l r : State) (T : Table Bytes State) :
    NodeDec (AspisRR.Fixed.nodeAddress l r) T = none := by
  rw [nodeDec_none_iff, nodeAddress_eq_nodeC]
  exact AspisRR.RoundKS9.nodeC_ff_separated l r T

/-- The payload condition: byte 31 (address byte 33, the label position of an
absorb frame) is outside the row-label band. -/
def LabelDead (payload : Bytes) : Prop :=
  (payload.getD 31 0).val < 160 ∨ 200 ≤ (payload.getD 31 0).val

theorem leaf_byte33 (tag : Fin 256) (payload : Bytes) (salt : State)
    (h32 : 32 ≤ payload.length) :
    (AspisRR.Fixed.saltedLeafAddress tag payload salt).getD 33 0 = payload.getD 31 0 := by
  rw [saltedLeaf_shape]
  have e : (0x10 :: tag :: (payload ++ bytes salt) : Bytes) = [0x10, tag] ++ (payload ++ bytes salt) := rfl
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  have e2 : 33 - ([0x10, tag] : Bytes).length = 31 := by simp
  rw [e2, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]

theorem leaf_dead (tag : Fin 256) (payload : Bytes) (salt : State)
    (h32 : 32 ≤ payload.length) (h480 : payload.length ≤ 480) (hlab : LabelDead payload)
    (T : Table Bytes State) :
    NodeDec (AspisRR.Fixed.saltedLeafAddress tag payload salt) T = none := by
  rw [nodeDec_none_iff]
  have hlen : (AspisRR.Fixed.saltedLeafAddress tag payload salt).length = payload.length + 34 :=
    AspisR1.BinMerkle32Leaf.leaf_input_length tag payload (bytes salt) (bytes_length salt)
  apply AspisRR.Round215.decFinal_none_of_label _ (by
    rw [hlen]; simp only [BinHonestStartFrames.L, SelectedTranscriptParams.L]; omega)
  · rw [saltedLeaf_shape]; show (0x10 : Fin 256) ≠ 85; decide
  · rw [leaf_byte33 tag payload salt h32]; exact hlab

theorem labelDead_of_lt (payload : Bytes) (h : (payload.getD 31 0).val < 128) :
    LabelDead payload := Or.inl (by omega)

theorem c1_dead (tag : Fin 256) (c : MixedLeafEncoding.C1) (salt : State) (T : Table Bytes State) :
    NodeDec (AspisRR.Fixed.saltedLeafAddress tag (MixedLeafEncoding.encodeC1 c) salt) T = none :=
  leaf_dead tag _ salt (by rw [AspisRR.RealNativeCodec.c1_length]; norm_num)
    (by rw [AspisRR.RealNativeCodec.c1_length]) (labelDead_of_lt _ (AspisRR.RealNativeCodec.c1_byte31 c)) T

theorem c2_dead (tag : Fin 256) (c : MixedLeafEncoding.C2) (salt : State) (T : Table Bytes State) :
    NodeDec (AspisRR.Fixed.saltedLeafAddress tag (MixedLeafEncoding.encodeC2 c) salt) T = none :=
  leaf_dead tag _ salt (by rw [AspisRR.RealNativeCodec.c2_length]; norm_num)
    (by rw [AspisRR.RealNativeCodec.c2_length]; norm_num)
    (labelDead_of_lt _ (AspisRR.RealNativeCodec.c2_byte31 c)) T

theorem folded_dead (tag : Fin 256) (v : FoldedLeafCodec.Folded) (salt : State) (T : Table Bytes State) :
    NodeDec (AspisRR.Fixed.saltedLeafAddress tag (FoldedLeafCodec.encodeFolded v) salt) T = none :=
  leaf_dead tag _ salt (by rw [AspisRR.RealNativeCodec.folded_length]; norm_num)
    (by rw [AspisRR.RealNativeCodec.folded_length]; norm_num)
    (labelDead_of_lt _ (AspisRR.RealNativeCodec.folded_byte31 v)) T

/-- The v2-lite simulator's lazy-read grammar: inner nodes, and native leaves with
canonical payloads (any tag, any salt). -/
inductive NativeShape : Bytes → Prop
  | node (l r : State) : NativeShape (AspisRR.Fixed.nodeAddress l r)
  | c1 (tag : Fin 256) (c : MixedLeafEncoding.C1) (salt : State) :
      NativeShape (AspisRR.Fixed.saltedLeafAddress tag (MixedLeafEncoding.encodeC1 c) salt)
  | c2 (tag : Fin 256) (c : MixedLeafEncoding.C2) (salt : State) :
      NativeShape (AspisRR.Fixed.saltedLeafAddress tag (MixedLeafEncoding.encodeC2 c) salt)
  | folded (tag : Fin 256) (v : FoldedLeafCodec.Folded) (salt : State) :
      NativeShape (AspisRR.Fixed.saltedLeafAddress tag (FoldedLeafCodec.encodeFolded v) salt)

/-- LEMMA 1 (address part): every native-shape address is dead for `NodeDec`. -/
theorem native_dead (a : Bytes) (h : NativeShape a) : DeadAddr NodeDec a := by
  intro T
  cases h with
  | node l r => exact node_dead l r T
  | c1 tag c salt => exact c1_dead tag c salt T
  | c2 tag c salt => exact c2_dead tag c salt T
  | folded tag v salt => exact folded_dead tag v salt T

/-! ## Route weight charges only live honest reads -/

/-- Honest-origin entries whose address is not dead. -/
def liveHonest (dec : AspisRows40.Starts.BDec) : List Tagged → Nat
  | [] => 0
  | (ask, (a, _)) :: xs => (if ask = false ∧ ¬ DeadAddr dec a then 1 else 0) + liveHonest dec xs

def segLive (dec : AspisRows40.Starts.BDec) : Segments → Nat
  | [] => 0
  | (xs, _) :: rest => liveHonest dec xs + segLive dec rest

theorem routeWeightDec_le_live (dec : AspisRows40.Starts.BDec) :
    ∀ (T : Table Bytes State) (xs : List Tagged),
      routeWeightDec dec T xs ≤ (liveHonest dec xs : ℚ) * capMax := by
  intro T xs
  induction xs generalizing T with
  | nil => simp [routeWeightDec, liveHonest]
  | cons x xs ih =>
    rcases x with ⟨ask, a, v⟩
    simp only [routeWeightDec, liveHonest, Nat.cast_add]
    have hrest := ih (put T a v)
    have hcap := capMax_nonneg
    have hhead : (if ask = false ∧ (T a = none ∧ dec a T ≠ none) then charge40 a T else 0) ≤
        ((if ask = false ∧ ¬ DeadAddr dec a then 1 else 0 : Nat) : ℚ) * capMax := by
      by_cases hc : ask = false ∧ (T a = none ∧ dec a T ≠ none)
      · have hl : ask = false ∧ ¬ DeadAddr dec a := ⟨hc.1, fun hd => hc.2.2 (hd T)⟩
        rw [if_pos hc, if_pos hl]
        simpa using charge40_le_capMax a T
      · rw [if_neg hc]
        split_ifs <;> simp [hcap]
    linarith [add_mul ((if ask = false ∧ ¬ DeadAddr dec a then 1 else 0 : Nat) : ℚ)
      (liveHonest dec xs : ℚ) capMax]

theorem routeWeightDec_nonneg (dec : AspisRows40.Starts.BDec) :
    ∀ (T : Table Bytes State) (xs : List Tagged), 0 ≤ routeWeightDec dec T xs := by
  intro T xs
  induction xs generalizing T with
  | nil => simp [routeWeightDec]
  | cons x xs ih =>
    rcases x with ⟨ask, a, v⟩
    simp only [routeWeightDec]
    have := ih (put T a v)
    have : 0 ≤ (if ask = false ∧ (T a = none ∧ dec a T ≠ none) then charge40 a T else 0) := by
      split_ifs
      · exact charge40_nonneg a T
      · exact le_refl 0
    linarith

/-- A segment all of whose honest reads are dead has route weight exactly zero. -/
theorem routeWeightDec_dead (dec : AspisRows40.Starts.BDec) (T : Table Bytes State)
    (xs : List Tagged) (dead : ∀ e ∈ xs, e.1 = false → DeadAddr dec e.2.1) :
    routeWeightDec dec T xs = 0 := by
  have hz : liveHonest dec xs = 0 := by
    clear T
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rcases x with ⟨ask, a, v⟩
      simp only [liveHonest]
      have h1 : ¬ (ask = false ∧ ¬ DeadAddr dec a) := fun h =>
        h.2 (dead (ask, (a, v)) List.mem_cons_self h.1)
      rw [if_neg h1, ih (fun e he => dead e (List.mem_cons_of_mem _ he))]
  have hle := routeWeightDec_le_live dec T xs
  rw [hz] at hle
  have := routeWeightDec_nonneg dec T xs
  simp at hle
  linarith

theorem segmentRouteDec_le_live (dec : AspisRows40.Starts.BDec) :
    ∀ (T : Table Bytes State) (s : Segments),
      segmentRouteDec dec T s ≤ (segLive dec s : ℚ) * capMax := by
  intro T s
  induction s generalizing T with
  | nil => simp [segmentRouteDec, segLive]
  | cons x s ih =>
    rcases x with ⟨xs, vtr⟩
    simp only [segmentRouteDec, segLive, Nat.cast_add, add_mul]
    have h1 := routeWeightDec_le_live dec T xs
    have h2 := ih (DecodedFirstReadUnionBound.applyTrace
      (DecodedFirstReadUnionBound.applyTrace T (xs.map Prod.snd)) vtr)
    linarith

/-- Route mass is at most `N * capMax` when every run has at most `N` live honest
segment reads. With `N = 0` (every honest segment read dead) it is at most 0. -/
theorem routeMassDec_le_live (dec : AspisRows40.Starts.BDec) (D : LiteralByteProtocol.Decoder)
    (A : OriginAdv) (k N : Nat)
    (live : ∀ H : Bytes → State, segLive dec (eval H (campOrigins D A k [] [])).2.2 ≤ N) :
    routeMassDec dec D A k ≤ (N : ℚ) * capMax := by
  unfold routeMassDec
  have h := OracleProgramLawExt.lazyMean_le_of_eval (campOrigins D A k [] [])
    (Program.done () : Program Bytes State Unit)
    (fun v => segmentRouteDec dec emptyTable v.2.2) (fun _ => (N : ℚ) * capMax) (by
      intro H
      refine le_trans (segmentRouteDec_le_live dec emptyTable _) ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast live H) capMax_nonneg)
  exact le_trans h (le_of_eq rfl)

/-- `campaign_split_final` with the route mass bounded by live honest reads:
ask positions and live honest segment reads pay capMax, dead honest reads pay
nothing; every read (any origin) still enters the collision terms through `Q`. -/
theorem campaign_split_live
    (D : LiteralByteProtocol.Decoder) (A : OriginAdv) (k Q Z N : Nat)
    (readBudget : ∀ H : Bytes → State,
      advReads D (decision separatedNode) (eraseAdv A) H k [] [] ≤ Q)
    (askBudget : ∀ H : Bytes → State, segmentAsks (eval H (campOrigins D A k [] [])).2.2 ≤ Z)
    (liveBudget : ∀ H : Bytes → State, segLive NodeDec (eval H (campOrigins D A k [] [])).2.2 ≤ N) :
    nodeCampaignWin D (eraseAdv A) k ≤
      ((Z:ℚ) + N)*capMax + (k:ℚ)*verifierCharge40 +
      (6 * ((Q+(k+1)*1111:Nat):ℚ)^2/(2:ℚ)^256 +
        BinCombinedMerkleCollision.kappa (Q+(k+1)*1111)) + (k:ℚ)/(2:ℚ)^126 := by
  have h1 := AspisRR.RoundKSC5.campaign_split_final D A k Q Z readBudget askBudget
  have h2 := routeMassDec_le_live NodeDec D A k N liveBudget
  rw [add_mul]
  linarith

/-- The all-dead special case: route mass contributes nothing. -/
theorem campaign_split_dead
    (D : LiteralByteProtocol.Decoder) (A : OriginAdv) (k Q Z : Nat)
    (readBudget : ∀ H : Bytes → State,
      advReads D (decision separatedNode) (eraseAdv A) H k [] [] ≤ Q)
    (askBudget : ∀ H : Bytes → State, segmentAsks (eval H (campOrigins D A k [] [])).2.2 ≤ Z)
    (allDead : ∀ H : Bytes → State, segLive NodeDec (eval H (campOrigins D A k [] [])).2.2 = 0) :
    nodeCampaignWin D (eraseAdv A) k ≤
      (Z:ℚ)*capMax + (k:ℚ)*verifierCharge40 +
      (6 * ((Q+(k+1)*1111:Nat):ℚ)^2/(2:ℚ)^256 +
        BinCombinedMerkleCollision.kappa (Q+(k+1)*1111)) + (k:ℚ)/(2:ℚ)^126 := by
  have h := campaign_split_live D A k Q Z 0 readBudget askBudget (fun H => by rw [allDead H])
  simpa using h

#print axioms nodeAddress_shape
#print axioms saltedLeaf_shape
#print axioms node_dead
#print axioms leaf_dead
#print axioms c1_dead
#print axioms c2_dead
#print axioms folded_dead
#print axioms native_dead
#print axioms routeWeightDec_le_live
#print axioms routeWeightDec_dead
#print axioms segmentRouteDec_le_live
#print axioms routeMassDec_le_live
#print axioms campaign_split_live
#print axioms campaign_split_dead
end AspisRR.RealNativeDead
end
