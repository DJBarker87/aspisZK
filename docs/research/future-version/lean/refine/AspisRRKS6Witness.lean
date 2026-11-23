import AspisRRKS6Node
import AspisRRKS6Cells

/-! RR-KS round 6, step 1d: THE NODE CLASS IS INHABITED.  An explicit table and an explicit node
input at which the concrete decoder `decFinal` decodes.

The table `Tb` has three cells, all at canonical addresses: the public-initialisation frame of the
empty public statement (tag 2) answering the state `s0`, the row-0 absorb frame
`(s0, label 0, emptyRecord)` answering the state `y`, and the advance frame of `y` answering the
state `x1`, whose first byte is `0x12`.  The absorb frame `Dd = (x1, label 1, 31 zero bytes)` is
the row-1 frame of this chain; its bytes are `0x12 || left || right` with `left = x1[1..31] || 0`
and `right = 161 || 31 zero bytes`, so it is the input of a verifier node read.

`node_class_inhabited`: for this table, `decFinal` decodes `nodeInput c` for the explicit children
`c` (`witnessChildren`), `c 0 31 = 0`, `c 1 0 = 161`; the frame decodes as row 1 (semantic class).

What this establishes: the class of `node_class` (round 5) is not empty; a row-1 frame decodes with
a 31-byte message.  What it does not establish: that an attacker obtains such a table in the real
experiment (cost, freshness of the digests), nor anything about rows other than 1 (for the others
see `node_decodes_of_row_frame`, conditional on a decoding row frame). -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS6
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.CanonicalAddressEmbedding

/-- The state whose first byte is `a` and whose other bytes are `0`. -/
def st (a : AspisV8R19.DuplexFrames.Byte) : State := fun j => if j.val = 0 then a else 0

def s0 : State := st 1
def yS : State := st 2
def x1 : State := st 0x12
def root0 : State := st 0

theorem s0_ne_y : s0 ≠ yS := by
  intro h
  have := congrFun h ⟨0, by norm_num⟩
  simp [s0, yS, st] at this

theorem s0_ne_x : s0 ≠ x1 := by
  intro h
  have := congrFun h ⟨0, by norm_num⟩
  simp [s0, x1, st] at this

theorem y_ne_x : yS ≠ x1 := by
  intro h
  have := congrFun h ⟨0, by norm_num⟩
  simp [yS, x1, st] at this

theorem x1_first : x1 ⟨0, by norm_num⟩ = 0x12 := by simp [x1, st]

def pub0 : UnifiedSampler.Public L := ⟨[], by norm_num [L, SelectedTranscriptParams.L], 2⟩

theorem hd0 : PublicInitFrame.emptyRecord.length ≤ p.D := by
  norm_num [PublicInitFrame.emptyRecord, p, SelectedTranscriptParams.params,
    SelectedTranscriptParams.D]

def d1 : Bytes := List.replicate 31 0

theorem hd1 : d1.length ≤ p.D := by
  norm_num [d1, p, SelectedTranscriptParams.params, SelectedTranscriptParams.D]

/-- The public-initialisation frame. -/
def addrA : Addr L := PublicInitFrame.addr pub0.pubBytes pub0.initFits root0
/-- The row-0 absorb frame. -/
def addrB : Addr L := absorbA p s0 (p.lbl 0) PublicInitFrame.emptyRecord hd0
/-- The advance frame of row 0. -/
def addrC : Addr L := advanceA p yS
/-- The row-1 absorb frame, with 31 bytes of data. -/
def addrD : Addr L := absorbA p x1 (p.lbl 1) d1 hd1

theorem canon_A : CanonicalByteAddress.Canonical addrA := by
  unfold addrA PublicInitFrame.addr; exact CanonicalByteAddress.canonical_ofBytes _ _
theorem canon_B : CanonicalByteAddress.Canonical addrB := by
  unfold addrB absorbA; exact CanonicalByteAddress.canonical_ofBytes _ _
theorem canon_C : CanonicalByteAddress.Canonical addrC := by
  unfold addrC advanceA; exact CanonicalByteAddress.canonical_ofBytes _ _
theorem canon_D : CanonicalByteAddress.Canonical addrD := by
  unfold addrD absorbA; exact CanonicalByteAddress.canonical_ofBytes _ _

theorem len_A : addrA.toBytes.length = 75 := by
  unfold addrA
  rw [PublicInitFrame.addr_bytes]
  simp [PublicInitFrame.domain, PublicInitFrame.lengthBytes_length, pub0, bytes_length]

theorem len_B : addrB.toBytes.length = 39 := by
  unfold addrB
  rw [toBytes_absorbA_eq]
  simp [bytes_length, PublicInitFrame.emptyRecord]

theorem len_C : addrC.toBytes.length = 33 := by
  unfold addrC advanceA
  rw [Addr.toBytes_ofBytes]
  simp [advance, bytes_length]

/-- The byte table of the witness. -/
def Tb : Table Bytes State := fun bs =>
  if bs = addrA.toBytes then some s0
  else if bs = addrB.toBytes then some yS
  else if bs = addrC.toBytes then some x1
  else none

theorem eq_of_bytes (b a : Addr L) (hb : CanonicalByteAddress.Canonical b)
    (ha : CanonicalByteAddress.Canonical a) (h : b.toBytes = a.toBytes) : b = a :=
  congrArg Subtype.val (@toBytes_injective L ⟨b, hb⟩ ⟨a, ha⟩ h)

/-- The cells of the bounded table of `Tb`. -/
theorem table_cells (b : Addr L) (v : State) :
    RawBoundedTrace.table L Tb b = some v ↔
      (b = addrA ∧ v = s0) ∨ (b = addrB ∧ v = yS) ∨ (b = addrC ∧ v = x1) := by
  by_cases hc : CanonicalByteAddress.Canonical b
  · rw [RawBoundedTrace.table_canonical L Tb b hc]
    have hAB : addrA.toBytes ≠ addrB.toBytes := fun h => by
      have := congrArg List.length h; rw [len_A, len_B] at this; omega
    have hAC : addrA.toBytes ≠ addrC.toBytes := fun h => by
      have := congrArg List.length h; rw [len_A, len_C] at this; omega
    have hBC : addrB.toBytes ≠ addrC.toBytes := fun h => by
      have := congrArg List.length h; rw [len_B, len_C] at this; omega
    unfold Tb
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
  · rw [RawBoundedTrace.table_noncanonical L Tb b hc]
    constructor
    · intro h; cases h
    · intro h
      rcases h with h | h | h
      · exact (hc (by rw [h.1]; exact canon_A)).elim
      · exact (hc (by rw [h.1]; exact canon_B)).elim
      · exact (hc (by rw [h.1]; exact canon_C)).elim

theorem advanceA_inj (s t : State) (h : advanceA p s = advanceA p t) : s = t := by
  have h1 : (advanceA p s).toBytes = (advanceA p t).toBytes := by rw [h]
  unfold advanceA at h1
  rw [Addr.toBytes_ofBytes, Addr.toBytes_ofBytes] at h1
  simp only [advance, List.append_cancel_right_eq] at h1
  exact List.ofFn_injective h1

abbrev T' : Table (Addr L) State := RawBoundedTrace.table L Tb

theorem find_s0 : ReseedBoundary.findCell T' s0 = some addrA := by
  refine find_of_cells T' s0 addrA ?_
  intro a
  rw [table_cells]
  constructor
  · rintro (h | h | h)
    · exact h.1
    · exact absurd h.2 s0_ne_y
    · exact absurd h.2 s0_ne_x
  · intro h; exact Or.inl ⟨h, rfl⟩

theorem find_y : ReseedBoundary.findCell T' yS = some addrB := by
  refine find_of_cells T' yS addrB ?_
  intro a
  rw [table_cells]
  constructor
  · rintro (h | h | h)
    · exact absurd h.2 s0_ne_y.symm
    · exact h.1
    · exact absurd h.2 y_ne_x
  · intro h; exact Or.inr (Or.inl ⟨h, rfl⟩)

theorem adv_x1 : theUnique (advPre p T' x1) = some yS := by
  refine adv_of_cells p T' x1 yS ?_
  intro s'
  rw [table_cells]
  constructor
  · rintro (h | h | h)
    · exact absurd h.2 s0_ne_x.symm
    · exact absurd h.2 y_ne_x.symm
    · exact advanceA_inj s' yS h.1
  · intro h; exact Or.inr (Or.inr ⟨by rw [h]; rfl, rfl⟩)

theorem init_parse : PublicInitParse.parse pub0.pubBytes addrA = some root0 :=
  PublicInitParse.parse_addr pub0.pubBytes (by simp [pub0]) pub0.initFits root0

theorem root_pub : InitialPublicWalk.rootAt T' s0 = some (pub0, root0) := by
  unfold InitialPublicWalk.rootAt
  rw [find_s0, Option.bind_some]
  exact RawPublicInitParser.of_fixed_parse pub0 addrA root0 rfl init_parse

theorem root_raw : InitialWalk.rootAt pub0.pubBytes T' s0 = some root0 := by
  unfold InitialWalk.rootAt
  rw [find_s0]
  exact init_parse

def sSeq : Nat → State := fun j => if j = 0 then s0 else x1

theorem select_x1 : SemanticPublicSelection.select p T' x1 = some pub0 := by
  unfold SemanticPublicSelection.select
  have h := InitialPublicWalk.walk_of_lookups p T' 27 1 sSeq (fun _ => yS) (fun _ => p.lbl 0)
    (fun _ => PublicInitFrame.emptyRecord) pub0 root0 (by norm_num) (by norm_num)
    (by intro j hj; have : j = 0 := by omega
        subst this; exact adv_x1)
    (by intro j hj; have : j = 0 := by omega
        subst this
        exact ⟨addrB, find_y, parseAbsorb_absorbA p s0 (p.lbl 0) _ hd0⟩)
    (by simpa [sSeq] using root_pub)
    (by intro j hj hj'; omega)
  have e : sSeq 1 = x1 := by simp [sSeq]
  rw [e] at h
  rw [h]
  rfl

theorem typed_x1 : ∃ rs : List (Rec SelectedTranscriptParams.Message), rs.length = 1 ∧
    UnifiedSemanticRecovery.typed p pub0.pubBytes T' 27 x1 = some (root0, rs) := by
  have h := InitialWalk.walk_of_lookups p pub0.pubBytes T' 27 1 sSeq (fun _ => yS)
    (fun _ => p.lbl 0) (fun _ => PublicInitFrame.emptyRecord) root0 (by norm_num) (by norm_num)
    (by intro j hj; have : j = 0 := by omega
        subst this; exact adv_x1)
    (by intro j hj; have : j = 0 := by omega
        subst this
        exact ⟨addrB, find_y, parseAbsorb_absorbA p s0 (p.lbl 0) _ hd0⟩)
    (by simpa [sSeq] using root_raw)
    (by intro j hj hj'; omega)
  have h' : InitialWalk.walk p pub0.pubBytes T' 27 x1 = some (root0,
      [⟨s0, yS, p.lbl 0, PublicInitFrame.emptyRecord, x1⟩]) := by
    simpa [sSeq, InitialWalk.records] using h
  refine ⟨[(s0, yS, ⟨PublicInitFrame.emptyRecord, by exact hd0⟩, x1)], rfl, ?_⟩
  unfold UnifiedSemanticRecovery.typed
  rw [h', Option.bind_some]
  have hdec : p.dec PublicInitFrame.emptyRecord =
      some ⟨PublicInitFrame.emptyRecord, by exact hd0⟩ := by
    simp [p, SelectedTranscriptParams.params, SelectedTranscriptParams.dec,
      PublicInitFrame.emptyRecord, SelectedTranscriptParams.D]
  simp [RawRoundDecode.decode, hdec]

theorem parse_D : ∃ ctx : UnifiedSemanticContext.Context SelectedTranscriptParams.Message,
    UnifiedSemanticContext.parse p pub0.pubBytes addrD T' = some ctx ∧
      ctx.records.length = 1 := by
  obtain ⟨rs, hlen, hty⟩ := typed_x1
  refine ⟨⟨root0, rs, ⟨d1, hd1⟩⟩, ?_, hlen⟩
  refine UnifiedSemanticContext.parse_of_checks p pub0.pubBytes addrD T' x1 (p.lbl 1) d1 root0 rs
    ⟨d1, hd1⟩ (parseAbsorb_absorbA p x1 (p.lbl 1) d1 hd1) hty ?_
  rw [hlen]
  exact IndexedMessage.read_encoded p 1 ⟨d1, hd1⟩

theorem component_D : UnifiedDecoder.component p hD pub0 1 addrD T' ≠ none := by
  rw [UnifiedDecoder.component_semantic p hD pub0 1 (by norm_num) (by norm_num)]
  apply (lift_ne_none _ _ _).2
  obtain ⟨ctx, hp, hlen⟩ := parse_D
  rw [UnifiedSemanticDecoder.decode_of_parse p pub0 addrD T' ctx hp (by omega) (by omega)]
  simp

theorem dec_D : RecordedBinaryExperimentBin.dec addrD.toBytes Tb ≠ none := by
  have e : addrD.toBytes = toBytes (⟨addrD, canon_D⟩ : AddrC L) := rfl
  rw [e]
  refine (dec_ne_none_iff _ _).2 ⟨pub0, ?_, ?_⟩
  · unfold RawFullPublicSelection.select
    rw [RawPublicSelectionLift.of_canonical]
    change FullPublicSelection.select p addrD T' = some pub0
    unfold addrD
    rw [FullPublicSelection.early p T' x1 d1 hd1 1 (by norm_num) (lbl_eq 1),
      EarlyPublicSelection.ordinary_absorb]
    exact select_x1
  · rw [RawUnifiedDecoder.decode_of_canonical]
    have hu : UnifiedDecoder.decode p hD pub0 addrD T' ≠ none := by
      unfold addrD
      rw [UnifiedDecoder.decode_of_absorb p hD pub0 _ x1 1 d1 hd1 (by norm_num) (lbl_eq 1)]
      exact component_D
    obtain ⟨res, hres⟩ := Option.ne_none_iff_exists'.mp hu
    obtain ⟨s1, ps, g⟩ := res
    rw [RawUnifiedDecoder.atCanonical_of_decode p hD pub0 ⟨addrD, canon_D⟩ Tb s1 ps g hres]
    simp

theorem decFinal_D : AspisRows40.FinalStarts.decFinal addrD.toBytes Tb ≠ none := by
  have hf : AspisRows40.Starts.finalRow addrD.toBytes = none := by
    unfold addrD
    rw [AspisRows40.Starts.finalRow_absorb x1 1 (by norm_num) d1 hd1, if_neg (by norm_num)]
  unfold AspisRows40.FinalStarts.decFinal
  rw [AspisRows40.Starts.decAspis_of_r1 _ _ Tb dec_D]
  exact dec_D

/-- The children of the witness node: `left = x1[1..31] || 0`, `right = 161 || 31 zero bytes`. -/
def witnessChildren : BinMerkle32Path.Children :=
  (absorb_eq_node x1 (p.lbl 1) d1 (by simp [d1]) x1_first).choose

theorem witnessChildren_spec :
    witnessChildren 0 ⟨31, by norm_num⟩ = 0 ∧ witnessChildren 1 ⟨0, by norm_num⟩ = p.lbl 1 ∧
      BinMerkle32Path.nodeInput witnessChildren = bytes x1 ++ [0, p.lbl 1] ++ d1 :=
  (absorb_eq_node x1 (p.lbl 1) d1 (by simp [d1]) x1_first).choose_spec

/-- THE NODE CLASS IS INHABITED: a table and a verifier node input at which `decFinal` decodes.
The input is the row-1 absorb frame of a three-cell chain; its label byte is `161`, so it decodes
as row 1, the semantic class. -/
theorem node_class_inhabited :
    ∃ (T : Table Bytes State) (c : BinMerkle32Path.Children),
      c 0 ⟨31, by norm_num⟩ = 0 ∧ (c 1 ⟨0, by norm_num⟩).val = 161 ∧
        AspisRows40.FinalStarts.decFinal (BinMerkle32Path.nodeInput c) T ≠ none := by
  obtain ⟨h0, h1, hn⟩ := witnessChildren_spec
  refine ⟨Tb, witnessChildren, h0, ?_, ?_⟩
  · rw [h1]
    simp [p, SelectedTranscriptParams.params, SelectedTranscriptParams.label]
  · rw [hn]
    have e : addrD.toBytes = bytes x1 ++ [0, p.lbl 1] ++ d1 := by
      unfold addrD; exact toBytes_absorbA_eq _ _ _ _ _
    rw [← e]
    exact decFinal_D

#print axioms table_cells
#print axioms find_s0
#print axioms find_y
#print axioms adv_x1
#print axioms select_x1
#print axioms typed_x1
#print axioms parse_D
#print axioms component_D
#print axioms dec_D
#print axioms decFinal_D
#print axioms node_class_inhabited

end AspisRR.RoundKS6
end
