import AspisCampaignRound3Audit
import BinMerkle32Path

/-! First-read decoder audit. Concrete finite prefix table; model only. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.FirstRead
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1
attribute [local instance] Classical.propDecidable

abbrev p := SelectedTranscriptParams.params
abbrev L := SelectedTranscriptParams.L

def v (n : Fin 51) : State := fun i =>
  if i.val = 0 then 18 else if i.val = 1 then ⟨n.val, by omega⟩ else 0

theorem v_inj : Function.Injective v := by
  intro a b h
  have hh := congrFun h (⟨1, by omega⟩ : Fin 32)
  have : a.val = b.val := by simpa [v] using congrArg Fin.val hh
  exact Fin.ext this

def s (j : Fin 26) : State := v ⟨2*j.val, by omega⟩
def z (j : Fin 25) : State := v ⟨2*j.val+1, by omega⟩
def msg (j : Fin 25) : SelectedTranscriptParams.Message :=
  ⟨if j.val = 0 then PublicInitFrame.emptyRecord else [], by
    split <;> norm_num [PublicInitFrame.emptyRecord, SelectedTranscriptParams.D]⟩
def root : Addr L := PublicInitFrame.addr [] (by norm_num [L, SelectedTranscriptParams.L]) 0

def pub : LiteralTranscript.Public := ⟨[], by norm_num [SelectedTranscriptParams.L], 2⟩

def ab (j : Fin 25) : Addr L := absorbA p (s ⟨j.val, by omega⟩) (p.lbl j.val)
  (p.enc (msg j)) (p.encLen (msg j))
def ad (j : Fin 25) : Addr L := advanceA p (z j)

def addr : Fin 51 → Addr L := fun i =>
  if h : i.val = 0 then root else
  if ho : i.val % 2 = 1 then ab ⟨i.val / 2, by omega⟩
  else ad ⟨i.val / 2 - 1, by omega⟩

theorem root_len : root.toBytes.length = 75 := by
  simp only [root, PublicInitFrame.addr, Addr.toBytes_ofBytes,
    PublicInitFrame.frame_length, List.length_nil, Nat.add_zero]

theorem ab_len (j : Fin 25) : (ab j).toBytes.length = if j.val = 0 then 39 else 34 := by
  simp [ab, absorbA, Addr.toBytes_ofBytes, absorb, bytes_length,
    p, SelectedTranscriptParams.params, SelectedTranscriptParams.enc, msg, PublicInitFrame.emptyRecord]
  split <;> norm_num

theorem ad_len (j : Fin 25) : (ad j).toBytes.length = 33 := by
  simp [ad, advanceA, Addr.toBytes_ofBytes, advance, bytes_length]

theorem ab_inj : Function.Injective ab := by
  intro a b h
  have hh := congrArg parseAbsorb h
  simp only [ab, parseAbsorb_absorbA, Option.some.injEq, Prod.mk.injEq] at hh
  have hv := v_inj hh.1
  have hn := congrArg Fin.val hv
  apply Fin.ext
  dsimp only at hn
  omega

theorem ad_inj : Function.Injective ad := by
  intro a b h
  have hv := v_inj (advanceA_injective p h)
  have hn := congrArg Fin.val hv
  apply Fin.ext
  dsimp only [z] at hn
  omega

theorem addr_inj : Function.Injective addr := by
  intro a b h
  have hl := congrArg (fun x : Addr L => x.toBytes.length) h
  unfold addr at h hl
  split_ifs at h hl with ha hao hb hbo <;>
    simp only [root_len, ab_len, ad_len] at hl
  all_goals first
    | exact Fin.ext (by omega)
    | (have hv := congrArg Fin.val (ab_inj h); exact Fin.ext (by dsimp only at hv; omega))
    | (have hv := congrArg Fin.val (ad_inj h); exact Fin.ext (by dsimp only at hv; omega))
    | (split_ifs at hl <;> omega)

def table (a : Addr L) : Option State :=
  if h : ∃ i, addr i = a then some (v (Classical.choose h)) else none

theorem table_iff (a : Addr L) (w : State) :
    table a = some w ↔ ∃ i, addr i = a ∧ v i = w := by
  unfold table
  split_ifs with h
  · constructor
    · intro hv; exact ⟨Classical.choose h, Classical.choose_spec h, Option.some.inj hv⟩
    · rintro ⟨i, hi, rfl⟩
      have he : Classical.choose h = i := addr_inj ((Classical.choose_spec h).trans hi.symm)
      rw [he]
  · constructor
    · intro hv; cases hv
    · rintro ⟨i, hi, _⟩; exact (h ⟨i, hi⟩).elim

theorem table_addr (i : Fin 51) : table (addr i) = some (v i) :=
  (table_iff _ _).2 ⟨i, rfl, rfl⟩

attribute [local irreducible] table addr v root ab ad

theorem find (i : Fin 51) : ReseedBoundary.findCell table (v i) = some (addr i) := by
  classical
  unfold ReseedBoundary.findCell
  rw [theUnique_eq_some]
  ext a
  simp only [cellsWith, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨ht, _⟩
    obtain ⟨j, hj, hv⟩ := (table_iff a (v i)).1 ht
    have he := v_inj hv
    subst j
    exact hj.symm
  · rintro rfl
    exact ⟨table_addr i, trivial⟩

theorem table_v (a : Addr L) (i : Fin 51) :
    table a = some (v i) ↔ a = addr i := by
  rw [table_iff]
  constructor
  · rintro ⟨j, hj, hv⟩
    have := v_inj hv
    subst j
    exact hj.symm
  · rintro rfl
    exact ⟨i, rfl, rfl⟩

theorem addr_zero : addr 0 = root := by unfold addr; rfl

theorem addr_odd (j : Fin 25) : addr ⟨2*j.val+1, by omega⟩ = ab j := by
  unfold addr
  dsimp only
  rw [dif_neg (by omega), dif_pos (by omega)]
  congr 1
  apply Fin.ext
  dsimp only
  omega

theorem addr_even (j : Fin 25) : addr ⟨2*j.val+2, by omega⟩ = ad j := by
  unfold addr
  dsimp only
  rw [dif_neg (by omega), dif_neg (by omega)]
  congr 1
  apply Fin.ext
  dsimp only
  omega

theorem adv_lookup (j : Fin 25) :
    theUnique (advPre p table (s ⟨j.val+1, by omega⟩)) = some (z j) := by
  classical
  unfold advPre
  rw [theUnique_eq_some]
  ext w
  simp only [preimages, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rw [s, table_v]
  have hi : (⟨2*(j.val+1), by omega⟩ : Fin 51) = ⟨2*j.val+2, by omega⟩ := by
    apply Fin.ext; dsimp only; omega
  rw [hi, addr_even j, ad]
  exact (advanceA_injective p).eq_iff

theorem abs_lookup (j : Fin 25) : ReseedBoundary.findCell table (z j) = some (ab j) := by
  rw [z, find, addr_odd j]

theorem root_lookup : InitialWalk.rootAt [] table (s 0) = some 0 := by
  have hs : s 0 = v 0 := by unfold s; rfl
  unfold InitialWalk.rootAt
  rw [hs, find, addr_zero]
  simpa only [root] using PublicInitParse.parse_addr (L:=L) [] (by norm_num) (by norm_num [L,SelectedTranscriptParams.L]) 0

theorem public_root_lookup : InitialPublicWalk.rootAt table (s 0) = some (pub,0) := by
  have hs : s 0 = v 0 := by unfold s; rfl
  unfold InitialPublicWalk.rootAt
  rw [hs, find, addr_zero, Option.bind_some]
  apply RawPublicInitParser.of_fixed_parse
  · rfl
  · simpa only [root, pub] using PublicInitParse.parse_addr (L:=L) [] (by norm_num) (by norm_num [L,SelectedTranscriptParams.L]) 0

theorem stop (j : Fin 25) (hj : 0 < j.val) : InitialWalk.rootAt [] table (s ⟨j.val, by omega⟩) = none := by
  have hprev : j.val-1 < 25 := by omega
  have hi : (⟨2*j.val, by omega⟩ : Fin 51) = ⟨2*(j.val-1)+2, by omega⟩ := by
    apply Fin.ext; dsimp only; omega
  unfold InitialWalk.rootAt s
  rw [find, hi, addr_even ⟨j.val-1,hprev⟩]
  simp only [Option.bind_some]
  apply AspisRows40.Decoder.init_none_of_short
  rw [ad_len]
  omega

theorem public_stop (j : Fin 25) (hj : 0 < j.val) : InitialPublicWalk.rootAt table (s ⟨j.val, by omega⟩) = none := by
  have hprev : j.val-1 < 25 := by omega
  have hi : (⟨2*j.val, by omega⟩ : Fin 51) = ⟨2*(j.val-1)+2, by omega⟩ := by
    apply Fin.ext; dsimp only; omega
  unfold InitialPublicWalk.rootAt s
  rw [find, hi, addr_even ⟨j.val-1,hprev⟩]
  simp only [Option.bind_some]
  cases hp : RawPublicInitParser.parse (ad ⟨j.val-1,hprev⟩) with
  | none => rfl
  | some result =>
    have hb := (RawPublicInitParser.parse_sound _ result.1 result.2 hp).2
    have hn := AspisRows40.Decoder.init_none_of_short result.1.pubBytes
      (ad ⟨j.val-1,hprev⟩) (by rw [ad_len]; omega)
    rw [hn] at hb
    cases hb

def sn (j : Nat) : State := if h : j < 26 then s ⟨j,h⟩ else 0
def zn (j : Nat) : State := if h : j < 25 then z ⟨j,h⟩ else 0
def mn (j : Nat) : SelectedTranscriptParams.Message :=
  if h : j < 25 then msg ⟨j,h⟩ else ⟨[], by norm_num [SelectedTranscriptParams.D]⟩

def rawRecords (n : Nat) := InitialWalk.records sn zn p.lbl (fun j => p.enc (mn j)) n

theorem walks : InitialWalk.walk p [] table 27 (sn 25) = some (0,rawRecords 25) := by
  apply InitialWalk.walk_of_lookups p [] table 27 25 sn zn p.lbl (fun j => p.enc (mn j)) 0
    (by omega) (by omega)
  · intro j hj
    simpa only [sn, zn, dif_pos (show j+1 < 26 by omega), dif_pos hj] using adv_lookup ⟨j,hj⟩
  · intro j hj
    refine ⟨ab ⟨j,hj⟩, ?_, ?_⟩
    · simpa only [zn, dif_pos hj] using abs_lookup ⟨j,hj⟩
    · simpa only [sn, mn, dif_pos (show j < 26 by omega), dif_pos hj, ab] using
        parseAbsorb_absorbA p (s ⟨j,by omega⟩) (p.lbl j) (p.enc (msg ⟨j,hj⟩)) _
  · simpa only [sn, dif_pos (show 0 < 26 by omega), s, Fin.reduceOfNat, Fin.val_zero, Nat.mul_zero] using root_lookup
  · intro j hj hj25
    simpa only [sn, dif_pos (show j < 26 by omega)] using stop ⟨j,hj25⟩ hj

theorem public_walks : InitialPublicWalk.walk p table 27 (sn 25) =
    some ((pub,0),rawRecords 25) := by
  apply InitialPublicWalk.walk_of_lookups p table 27 25 sn zn p.lbl
    (fun j => p.enc (mn j)) pub 0 (by omega) (by omega)
  · intro j hj
    simpa only [sn, zn, dif_pos (show j+1 < 26 by omega), dif_pos hj] using adv_lookup ⟨j,hj⟩
  · intro j hj
    refine ⟨ab ⟨j,hj⟩, ?_, ?_⟩
    · simpa only [zn, dif_pos hj] using abs_lookup ⟨j,hj⟩
    · simpa only [sn, mn, dif_pos (show j < 26 by omega), dif_pos hj, ab] using
        parseAbsorb_absorbA p (s ⟨j,by omega⟩) (p.lbl j) (p.enc (msg ⟨j,hj⟩)) _
  · simpa only [sn, dif_pos (show 0 < 26 by omega), s, Fin.reduceOfNat, Fin.val_zero, Nat.mul_zero] using public_root_lookup
  · intro j hj hj25
    simpa only [sn, dif_pos (show j < 26 by omega)] using public_stop ⟨j,hj25⟩ hj

def records (n : Nat) : List (Rec SelectedTranscriptParams.Message) :=
  (List.range n).map fun j => (sn j, zn j, mn j, sn (j+1))

theorem decode_records (n : Nat) : RawRoundDecode.decode p 0 (rawRecords n) = some (records n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlen : (rawRecords n).length = n := by simp [rawRecords, InitialWalk.records]
    have hh := RawRoundDecode.decode_append_one p 0 (rawRecords n) (records n)
      (sn n,zn n,mn n,sn (n+1)) ih
    simpa only [rawRecords, InitialWalk.records, records, List.range_succ,
      List.map_append, List.map_singleton, RawRoundDecode.rawOf, hlen, Nat.zero_add,
      List.length_map, List.length_range] using hh

theorem typed : UnifiedSemanticRecovery.typed p [] table 27 (sn 25) = some (0,records 25) := by
  simp only [UnifiedSemanticRecovery.typed, walks, Option.bind_some, decode_records, Option.map_some]

/-- A 65-byte child-pair query with an ordinary row-25 absorb interpretation. -/
def data : Bytes := List.replicate 31 0
def query : Addr L := absorbA p (sn 25) (p.lbl 25) data
  (by simp [data, p, SelectedTranscriptParams.params, SelectedTranscriptParams.D])
def current : SelectedTranscriptParams.Message := ⟨data, by
  simp [data, SelectedTranscriptParams.D]⟩
def context : UnifiedSemanticContext.Context SelectedTranscriptParams.Message :=
  ⟨0,records 25,current⟩

theorem context_parses : UnifiedSemanticContext.parse p [] query table = some context := by
  apply UnifiedSemanticContext.parse_of_checks p [] query table (sn 25) (p.lbl 25) data
    0 (records 25) current
  · exact parseAbsorb_absorbA p _ _ _ _
  · exact typed
  · have hlen : (records 25).length = 25 := by simp [records]
    rw [hlen]
    exact IndexedMessage.read_encoded p 25 current

theorem component_decodes : UnifiedSemanticDecoder.decode p pub query table ≠ none := by
  have hp := UnifiedSemanticDecoder.decode_of_parse p pub query table context context_parses
    (by simp [context, records]) (by simp [context, records])
  rw [hp]
  exact Option.some_ne_none _

theorem query_parse : parseAbsorb query = some (sn 25,p.lbl 25,data) :=
  parseAbsorb_absorbA p _ _ _ _

theorem selected : FullPublicSelection.select p query table = some pub := by
  unfold FullPublicSelection.select
  rw [query_parse]
  simp only [Option.bind_some]
  have hr : UnifiedLabels.row (p.lbl 25) = 25 := by
    rw [AspisRows40.Labels.params_lbl, AspisRows40.Labels.row_label 25 (by omega)]
  rw [hr, if_pos (by omega)]
  unfold SemanticPublicSelection.select
  rw [public_walks]
  rfl

theorem unified_decodes : UnifiedDecoder.decode p
    (by norm_num [p,SelectedTranscriptParams.params,SelectedTranscriptParams.D]) pub query table ≠ none := by
  have hn := PublicInitAbsorbSeparation.parse_init_absorb_none p pub.pubBytes (sn 25) (p.lbl 25) data
    (by simp [data,p,SelectedTranscriptParams.params,SelectedTranscriptParams.D])
  have hnq : PublicInitParse.parse pub.pubBytes query = none := by simpa only [query] using hn
  unfold UnifiedDecoder.decode
  erw [hnq]
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false, query_parse, Option.bind_some]
  have hr : UnifiedLabels.row (p.lbl 25) = 25 := by
    rw [AspisRows40.Labels.params_lbl, AspisRows40.Labels.row_label 25 (by omega)]
  rw [hr, UnifiedDecoder.component_semantic p _ pub 25 (by omega) (by omega)]
  unfold DecoderStateList.lift
  cases hc : UnifiedSemanticDecoder.decode p pub query table with
  | none => exact (component_decodes hc).elim
  | some out => simp only [Option.map_some, ne_eq, Option.some_ne_none, not_false_eq_true]

theorem addr_canonical (i : Fin 51) : CanonicalByteAddress.Canonical (addr i) := by
  unfold addr
  split_ifs
  · unfold root PublicInitFrame.addr
    exact CanonicalByteAddress.canonical_ofBytes _ _
  · unfold ab absorbA
    exact CanonicalByteAddress.canonical_ofBytes _ _
  · unfold ad advanceA
    exact CanonicalByteAddress.canonical_ofBytes _ _

def rawTable (b : Bytes) : Option State :=
  (CanonicalRawTrace.decode L b).bind fun a => table a.val

theorem bounded_raw : RawBoundedTrace.table L rawTable = table := by
  funext a
  by_cases hc : CanonicalByteAddress.Canonical a
  · rw [RawBoundedTrace.table_canonical L rawTable a hc]
    have hd := CanonicalRawTrace.decode_canonical L (⟨a,hc⟩ : CanonicalAddressEmbedding.AddrC L)
    change CanonicalRawTrace.decode L a.toBytes = some ⟨a,hc⟩ at hd
    unfold rawTable
    rw [hd]
    rfl
  · rw [RawBoundedTrace.table_noncanonical L rawTable a hc]
    symm
    cases ht : table a with
    | none => rfl
    | some w =>
      obtain ⟨i,hi,_⟩ := (table_iff a w).1 ht
      exact (hc (hi ▸ addr_canonical i)).elim

def canonicalQuery : CanonicalAddressEmbedding.AddrC L :=
  ⟨query, by unfold query absorbA; exact CanonicalByteAddress.canonical_ofBytes _ _⟩

theorem raw_select : RawFullPublicSelection.select query.toBytes rawTable = some pub := by
  have hh := RawPublicSelectionLift.of_canonical L (FullPublicSelection.select p) canonicalQuery rawTable
  rw [bounded_raw] at hh
  exact hh.trans selected

theorem raw_decodes : RecordedBinaryExperimentBin.dec query.toBytes rawTable ≠ none := by
  have hu := unified_decodes
  rw [← bounded_raw] at hu
  cases hd : UnifiedDecoder.decode p
      (by norm_num [p,SelectedTranscriptParams.params,SelectedTranscriptParams.D]) pub query
      (RawBoundedTrace.table L rawTable) with
  | none => exact (hu hd).elim
  | some out =>
    rcases out with ⟨bs,pend,g⟩
    have hcan := RawUnifiedDecoder.atCanonical_of_decode p
      (by norm_num [p,SelectedTranscriptParams.params,SelectedTranscriptParams.D]) pub canonicalQuery rawTable bs pend g hd
    unfold RecordedBinaryExperimentBin.dec RawAdaptiveLiteralDecoder.decode
    rw [raw_select]
    simp only [Option.bind_some]
    unfold RawLiteralDecoderDensity.decode
    have hh := (RawUnifiedDecoder.decode_of_canonical p _ pub canonicalQuery rawTable).trans hcan
    change RawUnifiedDecoder.decode p _ pub query.toBytes rawTable = _ at hh
    erw [hh]
    simp only [Option.map_some, ne_eq, Option.some_ne_none, not_false_eq_true]

theorem query_length : query.toBytes.length = 65 := by
  simp only [query, absorbA, Addr.toBytes_ofBytes, absorb, List.length_append,
    bytes_length, List.length_cons, List.length_nil, data, List.length_replicate]

def children : BinMerkle32Path.Children := fun child byte =>
  if byte.val = 0 then if child.val = 0 then 50 else 185 else 0

theorem query_is_node : query.toBytes = BinMerkle32Path.nodeInput children := by
  simp only [query, absorbA, Addr.toBytes_ofBytes, absorb]
  simp only [sn, dif_pos (show 25 < 26 by omega), s, v, bytes, data,
    BinMerkle32Path.nodeInput, BinMerkle32Path.nodeBytes, BinMerkle32Path.childByte, children]
  unfold v BinMerkle32Path.childByte children
  decide

theorem query_fresh : table query = none := by
  cases ht : table query with
  | none => rfl
  | some w =>
    obtain ⟨i,hi,_⟩ := (table_iff query w).1 ht
    have hl := congrArg (fun a : Addr L => a.toBytes.length) hi
    rw [query_length] at hl
    unfold addr at hl
    split_ifs at hl <;> simp only [root_len,ab_len,ad_len] at hl
    all_goals first | omega | (split_ifs at hl <;> omega)

theorem raw_fresh : rawTable query.toBytes = none := by
  have hh := congrFun bounded_raw query
  rw [RawBoundedTrace.table_canonical L rawTable query canonicalQuery.property] at hh
  exact hh.trans query_fresh

theorem final_decodes : AspisRows40.FinalStarts.decFinal query.toBytes rawTable ≠ none := by
  unfold AspisRows40.FinalStarts.decFinal
  rw [AspisRows40.Starts.decAspis_of_r1 AspisRows40.FinalByte.fin _ _ raw_decodes]
  exact raw_decodes

/-- All fresh answers start the decoder; starting is not itself a bad-chain event. -/
theorem first_read_start (answer : State) :
    DecodedFirstReadUnionBound.decoderFirstReads AspisRows40.FinalStarts.decFinal
      rawTable [(query.toBytes,answer)] = 1 := by
  simp only [DecodedFirstReadUnionBound.decoderFirstReads, raw_fresh, final_decodes,
    ne_eq, not_false_eq_true, and_self, ite_true, Nat.add_zero]

theorem row25_bad (P : LiteralTranscript.Prefix) (hP : P.round = 25)
    (T : Table Bytes State) (b x : State) :
    AspisCharge40.classifier40 AspisOneTx.decodePairS P (.payload current) T
      (TranscriptView.Value.ordinary (p.σ 25 b),x) ↔
        R0P.SemSource.qm31Sample b = R0P.SemSource.circleFallbackParameter1 := by
  unfold AspisCharge40.classifier40
  rw [AspisAcceptance.bad_lt32 P _ _ (by omega)]
  simp only [LiteralClassifier.bad, hP, show ¬ (25:Nat) < 25 by omega, ite_false]
  simp only [LiteralOrdinaryDensity.event, LiteralTranscript.valid, hP,
    show (25:Nat) ≠ 0 by omega, show (25:Nat) ≠ 2 by omega,
    show (25:Nat) ≠ 30 by omega, show (25:Nat) < 33 by omega,
    and_self, true_and]
  norm_num only
  simp only [true_and]
  have hh := R0P.SemSource.circleSample0_bad_iff b
  simpa only [LiteralCircleDensity.bad0, SelectedTranscriptParams.params_sigma,
    SelectedChallengeMap.first_circle_view] using hh

#print axioms v_inj
#print axioms root_len
#print axioms ab_len
#print axioms ad_len
#print axioms ab_inj
#print axioms ad_inj
#print axioms addr_inj
#print axioms table_iff
#print axioms table_addr
#print axioms find
#print axioms table_v
#print axioms addr_zero
#print axioms addr_odd
#print axioms addr_even
#print axioms adv_lookup
#print axioms abs_lookup
#print axioms root_lookup
#print axioms public_root_lookup
#print axioms stop
#print axioms public_stop
#print axioms walks
#print axioms public_walks
#print axioms decode_records
#print axioms typed
#print axioms context_parses
#print axioms component_decodes
#print axioms query_parse
#print axioms selected
#print axioms unified_decodes
#print axioms addr_canonical
#print axioms bounded_raw
#print axioms raw_select
#print axioms raw_decodes
#print axioms query_length
#print axioms query_is_node
#print axioms query_fresh
#print axioms raw_fresh
#print axioms final_decodes
#print axioms first_read_start
#print axioms row25_bad
end AspisCampaign.FirstRead
end
