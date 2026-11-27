import AspisRR188End

/-! Round 189, item 1: `Round80.Outside2` on the honest two-call campaign with an
ARBITRARY continuation is EMPTY, for every oracle, every tape and every `post`.
Reason, checked here and not assumed: the first read of an honest salted leaf
address lies inside the two honest-call segments (the leaf address is issued by
the honest call), so a strictly earlier first definition has sampler or
simulator origin; adversary reads come only after both honest calls; sampler
reads have width 138 (derivation frames) or 0, the leaf frame has width 514,
and simulator reads are not an origin of `Outside2`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round189
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163Core.indexedValue Round163Core.jointRun
  Round163Core.indexedLog Round163Core.indexedBuild
  Round168.Fixed.readAll Round168.Fixed.inputs Round168.Fixed.sample Round168.Fixed.callCode
  Round168.Fixed.campaign Round168.campaign Round188.genFixed Round188.gen

/-- Every sampler read of the campaign has width 138 (a derivation frame) or 0. -/
theorem sample_entry_width (tape : Nat → State) (H : Bytes → State) (a : Nat)
    (e : Bytes × State) (he : e ∈ Round168.Fixed.sampleLog tape H a) :
    e.1.length = 138 ∨ e.1.length = 0 := by
  unfold Round168.Fixed.sampleLog at he
  rcases List.mem_append.mp he with m | m
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
    left
    unfold Round168.Fixed.inputs at hz
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
    norm_num [Round168.Fixed.derive,Round84.privateTag,bytes_length]
  · right
    have : e = ([],H []) := List.mem_singleton.mp m
    subst this
    rfl

/-- Every honest leaf address has the leaf-frame width 514. -/
theorem leaf_width (tape : Nat → State) (H : Bytes → State) (a : Fin 2)
    (p : Fin Round168.Fixed.L) : (Round173.leafAt tape H a p).address.length = 514 := by
  have frame := Round176.indexed_address_frame
    (Round168.Fixed.salts tape (Round168.Fixed.historyFor tape H a.val))
    (Round156.base a.val) p.val
  have eq : (Round173.leafAt tape H a p).address =
      Round163Core.indexedAddress
        (Round168.Fixed.salts tape (Round168.Fixed.historyFor tape H a.val))
        (Round156.base a.val) p.val := rfl
  rw [eq,frame]
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate,bytes_length]

/-- Every honest leaf address and label is issued inside the two honest-call
segments (the same membership as round 188's `coordinate_issued`, kept at the
`pairLog` level so the continuation's reads are excluded). -/
theorem coordinate_pairLog (tape : Nat → State) (H : Bytes → State) (a : Fin 2)
    (p : Fin Round168.Fixed.L) :
    ((Round173.leafAt tape H a p).address,(Round173.leafAt tape H a p).label) ∈
      Round174.pairLog tape H := by
  have mem := Round170.indexed_leaf_issued
    (Round168.Fixed.salts tape (Round168.Fixed.historyFor tape H a.val))
    (Round156.base a.val) H 18 0 p.val p.isLt
  simp only [Nat.mul_zero,Nat.zero_add] at mem
  have inCall : ((Round173.leafAt tape H a p).address,(Round173.leafAt tape H a p).label) ∈
      Round168.Fixed.jointLog tape (Round156.base a.val) 18 H Round155.fixedPublic := by
    exact List.mem_append_left _ (List.mem_append_left _ mem)
  simp only [Round174.pairLog,List.mem_append]
  rcases (show a.val = 0 ∨ a.val = 1 by omega) with eq | eq
  · rw [eq,← (Round168.Fixed.tracked_source tape H).1] at inCall
    exact Or.inl (Or.inl (Or.inr inCall))
  · rw [eq,← (Round168.Fixed.tracked_source tape H).2.1] at inCall
    exact Or.inr inCall

/-- Position bookkeeping, abstract in the four honest segments and the rest. -/
theorem sampler_or_adversary_position (X1 X2 X3 X4 S : List (Bytes × State))
    (E : List VisitTrace.Origin) (i : Nat) (input : Bytes) (answer : State)
    (o : VisitTrace.Origin)
    (hlog : (X1 ++ X2 ++ X3 ++ X4 ++ S)[i]? = some (input,answer))
    (hi : i < (X1 ++ X2 ++ X3 ++ X4).length)
    (horig : (List.replicate X1.length VisitTrace.Origin.sampler ++
      List.replicate X2.length VisitTrace.Origin.simulator ++
      List.replicate X3.length VisitTrace.Origin.sampler ++
      List.replicate X4.length VisitTrace.Origin.simulator ++ E)[i]? = some o)
    (ho : o = VisitTrace.Origin.adversary ∨ o = VisitTrace.Origin.sampler) :
    (∃ e ∈ X1, e.1 = input) ∨ (∃ e ∈ X3, e.1 = input) := by
  simp only [List.append_assoc,List.length_append] at hlog hi horig
  by_cases c1 : i < X1.length
  · rw [List.getElem?_append_left c1] at hlog
    exact Or.inl ⟨_,List.mem_of_getElem? hlog,rfl⟩
  rw [List.getElem?_append_right (by simp only [List.length_replicate]; omega)] at horig
  simp only [List.length_replicate] at horig
  rw [List.getElem?_append_right (by omega)] at hlog
  by_cases c2 : i - X1.length < X2.length
  · exfalso
    rw [List.getElem?_append_left (by simpa only [List.length_replicate] using c2),
      List.getElem?_replicate] at horig
    simp only [c2,ite_true] at horig
    cases horig
    rcases ho with h | h <;> cases h
  rw [List.getElem?_append_right (by simp only [List.length_replicate]; omega)] at horig
  simp only [List.length_replicate] at horig
  rw [List.getElem?_append_right (by omega)] at hlog
  by_cases c3 : i - X1.length - X2.length < X3.length
  · rw [List.getElem?_append_left c3] at hlog
    exact Or.inr ⟨_,List.mem_of_getElem? hlog,rfl⟩
  rw [List.getElem?_append_right (by simp only [List.length_replicate]; omega)] at horig
  simp only [List.length_replicate] at horig
  rw [List.getElem?_append_right (by omega)] at hlog
  by_cases c4 : i - X1.length - X2.length - X3.length < X4.length
  · exfalso
    rw [List.getElem?_append_left (by simpa only [List.length_replicate] using c4),
      List.getElem?_replicate] at horig
    simp only [c4,ite_true] at horig
    cases horig
    rcases ho with h | h <;> cases h
  exfalso; omega

/-- Round 80's widened Outside event never occurs in the honest two-call campaign
with an arbitrary continuation, for any oracle. -/
theorem not_outside2 (tape : Nat → State) (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ¬ Round80.Outside2 D (run H (Round188.genFixed tape post D)) := by
  rintro ⟨p,q,kind,k,v,id,t,cand,inst,pos,bound,at2⟩
  obtain ⟨event,l,i,answer,read,instEq,addrEq,earlier,atI,origin,first⟩ := at2
  generalize OraclePortSelectedDraft.leaf p kind pos = address at addrEq atI first
  have vmem : v ∈ (run H (Round188.genFixed tape post D)).2.2.2 :=
    List.mem_of_getElem? cand.2.2.2.1
  obtain ⟨fallback,pole,commit,orig,ev,_⟩ := read
  have saved : Round67.HonestSave (run H (Round188.genFixed tape post D)).2.2.2 t l :=
    ⟨v,vmem,fallback,pole,commit,orig,List.mem_of_getElem? ev⟩
  obtain ⟨a,pp,rfl⟩ := Round188.saved_exact tape post D H t l saved
  have width := leaf_width tape H a pp
  rw [addrEq] at width
  have inPair := coordinate_pairLog tape H a pp
  rw [addrEq] at inPair
  obtain ⟨m,hm⟩ := List.mem_iff_getElem?.mp inPair
  have mlt : m < (Round174.pairLog tape H).length := (List.getElem?_eq_some_iff.mp hm).1
  have actual := (Round188.actual tape post D H).1
  have hlogm : (run H (Round188.genFixed tape post D)).1[m]? = some (address,(Round173.leafAt tape H a pp).label) := by
    rw [actual,List.getElem?_append_left mlt]; exact hm
  have le : i ≤ m := by
    by_contra gt
    exact first m (by omega) _ hlogm rfl
  have ilt : i < (Round174.pairLog tape H).length := by omega
  have orig := Round188.actual_origins tape post D H
  rw [actual] at atI
  unfold Round174.pairLog at atI ilt
  obtain ⟨o,hoo,ho⟩ : ∃ o, (run H (Round188.genFixed tape post D)).2.2.1[i]? = some o ∧
      (o = VisitTrace.Origin.adversary ∨ o = VisitTrace.Origin.sampler) := by
    rcases origin with h | h
    · exact ⟨_,h,Or.inl rfl⟩
    · exact ⟨_,h,Or.inr rfl⟩
  rw [orig] at hoo
  rcases sampler_or_adversary_position _ _ _ _ _ _ i address answer o atI ilt hoo ho with
    ⟨e,he,eq⟩ | ⟨e,he,eq⟩ <;>
  · have w := sample_entry_width tape H _ e he
    rw [eq] at w
    omega

#print axioms sample_entry_width
#print axioms leaf_width
#print axioms coordinate_pairLog
#print axioms sampler_or_adversary_position
#print axioms not_outside2
end AspisRR.Round189
end
