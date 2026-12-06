import AspisRRKS9Layout
import AspisRRKS6Witness
import AspisRRKS6Data

/-! RR-KS round 9, step 2 (counterexample): the layout `nodeA t = 0x12 || t || l || r` is NOT
separated, for EVERY tag byte `t`.

The input `0x12 || t || l || r` has 66 bytes.  Taking the state `xg t` = (`0x12`, `t`, 30 zero bytes),
the input `bytes (xg t) ++ [0, label 1] ++ (32 zero bytes)` is an absorb frame of row 1 with a
32-byte message, and it is `nodeA t l r` for the explicit children `l = 0^30 || 0 || 161`, `r = 0^32`
(bytes 32 and 33 of the frame are the last two bytes of `l`).  A three-cell table `Tb9 t` (the
public-initialisation frame of the empty statement, the row-0 frame, the advance frame answering
`xg t`) makes `decFinal` decode it: `frame66_decodes`.  The table is the construction of round 6
(`AspisRRKS6Witness`), with the first-byte-`0x12` state `x1` replaced by `xg t`, and the message
length 31 replaced by 32 through `decFinal_sub`.

So the byte 32 of a decodable frame is a free byte of the left child, a length of 66 is an accepted
length (rows `1 .. 31` other than 26 read any message of at most 3717 bytes), and the tag at byte 1
does not separate.  Model theorem about the decoder; it is not a statement about the adversary. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS9
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.CanonicalAddressEmbedding
open AspisRR.RoundKS6

section tagged
variable (tg : Byte9)

/-- The state whose first bytes are `0x12`, `tg` and then zeros. -/
def x19 : State := fun j => if j.val = 0 then (0x12 : Byte9) else if j.val = 1 then tg else 0

theorem x1_first9 : x19 tg ⟨0, by norm_num⟩ = 0x12 := by simp [x19]

theorem s0_ne_x9 : s0 ≠ x19 tg := by
  intro h
  have := congrFun h ⟨0, by norm_num⟩
  simp [s0, x19, st] at this

theorem y_ne_x9 : yS ≠ x19 tg := by
  intro h
  have := congrFun h ⟨0, by norm_num⟩
  simp [yS, x19, st] at this

def addrD9 : Addr L := absorbA p (x19 tg) (p.lbl 1) d1 hd1

theorem canon_D9 : CanonicalByteAddress.Canonical (addrD9 tg) := by
  unfold addrD9 absorbA; exact CanonicalByteAddress.canonical_ofBytes _ _

def Tb9 : Table Bytes State := fun bs =>
  if bs = addrA.toBytes then some s0
  else if bs = addrB.toBytes then some yS
  else if bs = addrC.toBytes then some (x19 tg)
  else none


theorem table_cells9 (b : Addr L) (v : State) :
    RawBoundedTrace.table L (Tb9 tg) b = some v ↔
      (b = addrA ∧ v = s0) ∨ (b = addrB ∧ v = yS) ∨ (b = addrC ∧ v = (x19 tg)) := by
  by_cases hc : CanonicalByteAddress.Canonical b
  · rw [RawBoundedTrace.table_canonical L (Tb9 tg) b hc]
    have hAB : addrA.toBytes ≠ addrB.toBytes := fun h => by
      have := congrArg List.length h; rw [len_A, len_B] at this; omega
    have hAC : addrA.toBytes ≠ addrC.toBytes := fun h => by
      have := congrArg List.length h; rw [len_A, len_C] at this; omega
    have hBC : addrB.toBytes ≠ addrC.toBytes := fun h => by
      have := congrArg List.length h; rw [len_B, len_C] at this; omega
    unfold Tb9
    by_cases h1 : b.toBytes = addrA.toBytes
    · rw [if_pos h1]
      have hb := eq_of_bytes b addrA hc canon_A h1
      subst hb
      constructor
      · intro h; exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
      · rintro (h | h | h)
        · rw [h.2]
        · exact absurd h.1 (fun hh => hAB (by rw [hh]))
        · exact absurd h.1 (fun hh => hAC (by rw [hh]))
    · rw [if_neg h1]
      by_cases h2 : b.toBytes = addrB.toBytes
      · rw [if_pos h2]
        have hb := eq_of_bytes b addrB hc canon_B h2
        subst hb
        constructor
        · intro h; exact Or.inr (Or.inl ⟨rfl, (Option.some.inj h).symm⟩)
        · rintro (h | h | h)
          · exact absurd h.1 (fun hh => hAB (by rw [hh]))
          · rw [h.2]
          · exact absurd h.1 (fun hh => hBC (by rw [hh]))
      · rw [if_neg h2]
        by_cases h3 : b.toBytes = addrC.toBytes
        · rw [if_pos h3]
          have hb := eq_of_bytes b addrC hc canon_C h3
          subst hb
          constructor
          · intro h; exact Or.inr (Or.inr ⟨rfl, (Option.some.inj h).symm⟩)
          · rintro (h | h | h)
            · exact absurd h.1 (fun hh => hAC (by rw [hh]))
            · exact absurd h.1 (fun hh => hBC (by rw [hh]))
            · rw [h.2]
        · rw [if_neg h3]
          constructor
          · intro h; cases h
          · rintro (h | h | h)
            · exact absurd (by rw [h.1]) h1
            · exact absurd (by rw [h.1]) h2
            · exact absurd (by rw [h.1]) h3
  · rw [RawBoundedTrace.table_noncanonical L (Tb9 tg) b hc]
    constructor
    · intro h; cases h
    · intro h
      rcases h with h | h | h
      · exact (hc (by rw [h.1]; exact canon_A)).elim
      · exact (hc (by rw [h.1]; exact canon_B)).elim
      · exact (hc (by rw [h.1]; exact canon_C)).elim

abbrev TP9 : Table (Addr L) State := RawBoundedTrace.table L (Tb9 tg)

theorem find_s09 : ReseedBoundary.findCell (TP9 tg) s0 = some addrA := by
  refine find_of_cells (TP9 tg) s0 addrA ?_
  intro a
  rw [(table_cells9 tg)]
  constructor
  · rintro (h | h | h)
    · exact h.1
    · exact absurd h.2 s0_ne_y
    · exact absurd h.2 (s0_ne_x9 tg)
  · intro h; exact Or.inl ⟨h, rfl⟩

theorem find_y9 : ReseedBoundary.findCell (TP9 tg) yS = some addrB := by
  refine find_of_cells (TP9 tg) yS addrB ?_
  intro a
  rw [(table_cells9 tg)]
  constructor
  · rintro (h | h | h)
    · exact absurd h.2 s0_ne_y.symm
    · exact h.1
    · exact absurd h.2 (y_ne_x9 tg)
  · intro h; exact Or.inr (Or.inl ⟨h, rfl⟩)

theorem adv_x19 : theUnique (advPre p (TP9 tg) (x19 tg)) = some yS := by
  refine adv_of_cells p (TP9 tg) (x19 tg) yS ?_
  intro s'
  rw [(table_cells9 tg)]
  constructor
  · rintro (h | h | h)
    · exact absurd h.2 (s0_ne_x9 tg).symm
    · exact absurd h.2 (y_ne_x9 tg).symm
    · exact advanceA_inj s' yS h.1
  · intro h; exact Or.inr (Or.inr ⟨by rw [h]; rfl, rfl⟩)

theorem root_pub9 : InitialPublicWalk.rootAt (TP9 tg) s0 = some (pub0, root0) := by
  unfold InitialPublicWalk.rootAt
  rw [(find_s09 tg), Option.bind_some]
  exact RawPublicInitParser.of_fixed_parse pub0 addrA root0 rfl init_parse

theorem root_raw9 : InitialWalk.rootAt pub0.pubBytes (TP9 tg) s0 = some root0 := by
  unfold InitialWalk.rootAt
  rw [(find_s09 tg)]
  exact init_parse

def sSeq9 : Nat → State := fun j => if j = 0 then s0 else (x19 tg)

theorem select_x19 : SemanticPublicSelection.select p (TP9 tg) (x19 tg) = some pub0 := by
  unfold SemanticPublicSelection.select
  have h := InitialPublicWalk.walk_of_lookups p (TP9 tg) 27 1 (sSeq9 tg) (fun _ => yS) (fun _ => p.lbl 0)
    (fun _ => PublicInitFrame.emptyRecord) pub0 root0 (by norm_num) (by norm_num)
    (by intro j hj; have : j = 0 := by omega
        subst this; exact (adv_x19 tg))
    (by intro j hj; have : j = 0 := by omega
        subst this
        exact ⟨addrB, (find_y9 tg), parseAbsorb_absorbA p s0 (p.lbl 0) _ hd0⟩)
    (by simpa [sSeq9] using (root_pub9 tg))
    (by intro j hj hj'; omega)
  have e : (sSeq9 tg) 1 = (x19 tg) := by simp [sSeq9]
  rw [e] at h
  rw [h]
  rfl

theorem typed_x19 : ∃ rs : List (Rec SelectedTranscriptParams.Message), rs.length = 1 ∧
    UnifiedSemanticRecovery.typed p pub0.pubBytes (TP9 tg) 27 (x19 tg) = some (root0, rs) := by
  have h := InitialWalk.walk_of_lookups p pub0.pubBytes (TP9 tg) 27 1 (sSeq9 tg) (fun _ => yS)
    (fun _ => p.lbl 0) (fun _ => PublicInitFrame.emptyRecord) root0 (by norm_num) (by norm_num)
    (by intro j hj; have : j = 0 := by omega
        subst this; exact (adv_x19 tg))
    (by intro j hj; have : j = 0 := by omega
        subst this
        exact ⟨addrB, (find_y9 tg), parseAbsorb_absorbA p s0 (p.lbl 0) _ hd0⟩)
    (by simpa [sSeq9] using (root_raw9 tg))
    (by intro j hj hj'; omega)
  have h' : InitialWalk.walk p pub0.pubBytes (TP9 tg) 27 (x19 tg) = some (root0,
      [⟨s0, yS, p.lbl 0, PublicInitFrame.emptyRecord, (x19 tg)⟩]) := by
    simpa [sSeq9, InitialWalk.records] using h
  refine ⟨[(s0, yS, ⟨PublicInitFrame.emptyRecord, by exact hd0⟩, (x19 tg))], rfl, ?_⟩
  unfold UnifiedSemanticRecovery.typed
  rw [h', Option.bind_some]
  have hdec : p.dec PublicInitFrame.emptyRecord =
      some ⟨PublicInitFrame.emptyRecord, by exact hd0⟩ := by
    simp [p, SelectedTranscriptParams.params, SelectedTranscriptParams.dec,
      PublicInitFrame.emptyRecord, SelectedTranscriptParams.D]
  simp [RawRoundDecode.decode, hdec]

theorem parse_D9 : ∃ ctx : UnifiedSemanticContext.Context SelectedTranscriptParams.Message,
    UnifiedSemanticContext.parse p pub0.pubBytes (addrD9 tg) (TP9 tg) = some ctx ∧
      ctx.records.length = 1 := by
  obtain ⟨rs, hlen, hty⟩ := (typed_x19 tg)
  refine ⟨⟨root0, rs, ⟨d1, hd1⟩⟩, ?_, hlen⟩
  refine UnifiedSemanticContext.parse_of_checks p pub0.pubBytes (addrD9 tg) (TP9 tg) (x19 tg) (p.lbl 1) d1 root0 rs
    ⟨d1, hd1⟩ (parseAbsorb_absorbA p (x19 tg) (p.lbl 1) d1 hd1) hty ?_
  rw [hlen]
  exact IndexedMessage.read_encoded p 1 ⟨d1, hd1⟩

theorem component_D9 : UnifiedDecoder.component p hD pub0 1 (addrD9 tg) (TP9 tg) ≠ none := by
  rw [UnifiedDecoder.component_semantic p hD pub0 1 (by norm_num) (by norm_num)]
  apply (lift_ne_none _ _ _).2
  obtain ⟨ctx, hp, hlen⟩ := (parse_D9 tg)
  rw [UnifiedSemanticDecoder.decode_of_parse p pub0 (addrD9 tg) (TP9 tg) ctx hp (by omega) (by omega)]
  simp

theorem dec_D9 : RecordedBinaryExperimentBin.dec (addrD9 tg).toBytes (Tb9 tg) ≠ none := by
  have e : (addrD9 tg).toBytes = toBytes (⟨(addrD9 tg), (canon_D9 tg)⟩ : AddrC L) := rfl
  rw [e]
  refine (dec_ne_none_iff _ _).2 ⟨pub0, ?_, ?_⟩
  · unfold RawFullPublicSelection.select
    rw [RawPublicSelectionLift.of_canonical]
    change FullPublicSelection.select p (addrD9 tg) (TP9 tg) = some pub0
    unfold addrD9
    rw [FullPublicSelection.early p (TP9 tg) (x19 tg) d1 hd1 1 (by norm_num) (lbl_eq 1),
      EarlyPublicSelection.ordinary_absorb]
    exact (select_x19 tg)
  · rw [RawUnifiedDecoder.decode_of_canonical]
    have hu : UnifiedDecoder.decode p hD pub0 (addrD9 tg) (TP9 tg) ≠ none := by
      unfold addrD9
      rw [UnifiedDecoder.decode_of_absorb p hD pub0 _ (x19 tg) 1 d1 hd1 (by norm_num) (lbl_eq 1)]
      exact (component_D9 tg)
    obtain ⟨res, hres⟩ := Option.ne_none_iff_exists'.mp hu
    obtain ⟨s1, ps, g⟩ := res
    rw [RawUnifiedDecoder.atCanonical_of_decode p hD pub0 ⟨(addrD9 tg), (canon_D9 tg)⟩ (Tb9 tg) s1 ps g hres]
    simp

theorem decFinal_D9 : AspisRows40.FinalStarts.decFinal (addrD9 tg).toBytes (Tb9 tg) ≠ none := by
  have hf : AspisRows40.Starts.finalRow (addrD9 tg).toBytes = none := by
    unfold addrD9
    rw [AspisRows40.Starts.finalRow_absorb (x19 tg) 1 (by norm_num) d1 hd1, if_neg (by norm_num)]
  unfold AspisRows40.FinalStarts.decFinal
  rw [AspisRows40.Starts.decAspis_of_r1 _ _ (Tb9 tg) (dec_D9 tg)]
  exact (dec_D9 tg)
/-- 66 is an accepted frame length: at the table `Tb9 tg` the row-1 frame with a 32-byte message
decodes. -/
theorem frame66_decodes :
    AspisRows40.FinalStarts.decFinal (bytes (x19 tg) ++ [0, p.lbl 1] ++ List.replicate 32 0)
      (Tb9 tg) ≠ none := by
  have hdp : (List.replicate 32 (0 : Byte9)).length ≤ p.D := by
    norm_num [p, SelectedTranscriptParams.params, SelectedTranscriptParams.D]
  have hs := decFinal_sub (x19 tg) 1 le_rfl (by norm_num) (by norm_num) d1 hd1
    ⟨List.replicate 32 0, hdp⟩ (Tb9 tg) (decFinal_D9 tg)
  have e : (absorbA p (x19 tg) (p.lbl 1) (p.enc (⟨List.replicate 32 0, hdp⟩ :
      SelectedTranscriptParams.Message)) (p.encLen ⟨List.replicate 32 0, hdp⟩)).toBytes =
      bytes (x19 tg) ++ [0, p.lbl 1] ++ List.replicate 32 0 := by
    rw [toBytes_absorbA_eq]
    rfl
  rw [e] at hs
  exact hs

end tagged

theorem bytes_stateOfBytes (b : Bytes) (h : 32 ≤ b.length) :
    bytes (stateOfBytes b) = b.take 32 := by
  apply List.ext_getElem
  · simp [bl9, h]
  · intro i h1 h2
    simp only [bytes, stateOfBytes, List.getElem_ofFn, List.getElem_take]
    have h3 : i < 32 := by simpa [bl9] using h1
    rw [List.getD_eq_getElem _ _ (by omega)]

/-- Every 66-byte list that begins `0x12, tg` is `nodeA tg l r` for some children. -/
theorem exists_nodeA (tg : Byte9) (F : Bytes) (hl : F.length = 66) (h0 : F.getD 0 0 = 0x12)
    (h1 : F.getD 1 0 = tg) : ∃ l r : State, nodeA tg l r = F := by
  match F, hl, h0, h1 with
  | a :: b :: rest, hl, h0, h1 =>
    have hr : rest.length = 64 := by simpa using hl
    simp only [List.getD_cons_zero] at h0
    simp only [List.getD_cons_succ, List.getD_cons_zero] at h1
    refine ⟨stateOfBytes rest, stateOfBytes (rest.drop 32), ?_⟩
    rw [nodeA, bytes_stateOfBytes _ (by omega), bytes_stateOfBytes _ (by simp; omega), h0, h1]
    have e2 : (rest.drop 32).take 32 = rest.drop 32 :=
      List.take_of_length_le (by simp; omega)
    rw [e2]
    simp

/-- THE VERDICT ON `0x12 || t || l || r`: for every tag byte `t`, the node input is decoded at
some table for some children. -/
theorem nodeA_not_separated (tg : Byte9) : ¬ NodeTagSeparated (nodeA tg) := by
  intro h
  have hl : (bytes (x19 tg) ++ [0, p.lbl 1] ++ List.replicate 32 (0 : Byte9)).length = 66 := by
    simp [bl9]
  have h0 : (bytes (x19 tg) ++ [0, p.lbl 1] ++ List.replicate 32 (0 : Byte9)).getD 0 0 = 0x12 := by
    rw [getD_append_left' _ _ _ _ (by simp [bl9]), getD_append_left' _ _ _ _ (by simp [bl9])]
    simpa [bytes, List.getD_eq_getElem?_getD] using x1_first9 tg
  have h1 : (bytes (x19 tg) ++ [0, p.lbl 1] ++ List.replicate 32 (0 : Byte9)).getD 1 0 = tg := by
    rw [getD_append_left' _ _ _ _ (by simp [bl9]), getD_append_left' _ _ _ _ (by simp [bl9])]
    simp [bytes, x19, List.getD_eq_getElem?_getD]
  obtain ⟨l, r, e⟩ := exists_nodeA tg _ hl h0 h1
  apply frame66_decodes tg
  rw [← e]
  exact h l r (Tb9 tg)

#print axioms frame66_decodes
#print axioms exists_nodeA
#print axioms nodeA_not_separated
end AspisRR.RoundKS9
end
