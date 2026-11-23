import AspisRR195Reduce

/-! Round 195, item 2 (structural theorem): for every complete oracle `K`, tape,
campaign and decoder, `Round80.Outside2` on `run K (genN tape C D)` implies that
for some call `m < n` and position `pos < 2^18` the leaf address of the salt
`K (deriveN tape m pos)` is the address of an adversary-origin entry of the view
before call `m`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round195
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round192 AspisRR.Round193 AspisRR.Round194
attribute [local instance] Classical.propDecidable

theorem LA_length (s : State) : (LA s).length = 514 := by
  simp only [LA, List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    bytes_length]

theorem outside_reduce {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (out : Round80.Outside2 D (run K (genN tape C D))) :
    ∃ m, m < n ∧ ∃ pos, pos < 2 ^ 18 ∧
      LA (K (deriveN tape m pos)) ∈ advEntries (viewN tape K C m) := by
  obtain ⟨p,q,kind,k,v,id,t,cand,inst,pos,bound,at2⟩ := out
  obtain ⟨event,l,i,answer,read,instEq,addrEq,earlier,atI,origin,first⟩ := at2
  generalize OraclePortSelectedDraft.leaf p kind pos = address at addrEq atI first
  have vmem : v ∈ (run K (genN tape C D)).2.2.2 := List.mem_of_getElem? cand.2.2.2.1
  obtain ⟨fallback,pole,commit,orig,ev,_⟩ := read
  have saved : Round67.HonestSave (run K (genN tape C D)).2.2.2 t l :=
    ⟨v,vmem,fallback,pole,commit,orig,List.mem_of_getElem? ev⟩
  obtain ⟨V, pre, post, S, CL, v0, lg, og, eqb, lt, hCL, hS, hl, hpos⟩ :=
    saved_block tape C D K t l saved
  generalize hm : (pre.filter Blk.isCall).length = m at lt hCL hS hl
  have hladdr : l.address = LA (saltsN tape v0.history (baseN m) l.position) := by
    conv_lhs => rw [hl]
    exact indexedAddress_LA _ _ _
  have hmem : Blk.call S CL v0 ∈ cb tape K C := by rw [eqb]; simp
  have lpos : l.position < 262144 := by norm_num at hpos; exact hpos
  have hderive : deriveN tape m l.position ∈ S.map Prod.fst := by
    rw [hS, sampleN_eval, List.map_append, List.mem_append]
    left
    rw [List.map_map]
    refine List.mem_map.mpr ⟨deriveN tape m l.position, ?_, rfl⟩
    unfold inputsN
    exact List.mem_ofFn.mpr ⟨⟨l.position, lpos⟩, rfl⟩
  have htab := canon_table tape K C 0 Round168.Fixed.initial S CL v0 hmem _ hderive
  have hsalt : saltsN tape v0.history (baseN m) l.position = K (deriveN tape m l.position) := by
    have ea : (baseN m).instanceId.attempt = m := rfl
    simp only [saltsN, ea, htab, Option.getD_some]
  have hadd : address = LA (K (deriveN tape m l.position)) := by
    rw [← addrEq, hladdr, hsalt]
  have lmem : (l.address, K l.address) ∈ CL := by
    have mem := Round170.indexed_leaf_issued (saltsN tape v0.history) (baseN m) K 18 0 l.position
      hpos
    simp only [Nat.mul_zero, Nat.zero_add] at mem
    have e : l.address =
        Round163Core.indexedAddress (saltsN tape v0.history) (baseN m) l.position := by
      conv_lhs => rw [hl]
      rfl
    rw [e, hCL]
    exact List.mem_append_left _ (List.mem_append_left _ mem)
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp lmem
  have hjlt : j < CL.length := (List.getElem?_eq_some_iff.mp hj).1
  have hmm : (run K (genN tape C D)).1[(pre.flatMap Blk.log).length + S.length + j]? =
      some (l.address, K l.address) := by
    rw [lg, eqb]
    simp only [List.flatMap_append, List.flatMap_cons, Blk.log, List.append_assoc]
    rw [List.getElem?_append_right (by omega)]
    have e1 : (pre.flatMap Blk.log).length + S.length + j - (pre.flatMap Blk.log).length =
        S.length + j := by omega
    rw [e1, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hjlt]
    exact hj
  have le : i ≤ (pre.flatMap Blk.log).length + S.length + j := by
    by_contra gt
    exact first _ (by omega) _ hmm addrEq
  have hlen : address.length = 514 := by rw [hadd]; exact LA_length _
  refine ⟨m, lt, l.position, hpos, ?_⟩
  rw [← hadd]
  rcases origin with h | h
  · have iltlog : i < ((cb tape K C).flatMap Blk.log).length := by
      by_contra ge
      have ge' : ((cb tape K C).flatMap Blk.log).length ≤ i := by omega
      have h2 := h
      rw [og, List.getElem?_append_right (by rw [flat_orig_length]; exact ge'),
        List.getElem?_replicate] at h2
      split at h2 <;> simp at h2
    have ho : ((cb tape K C).flatMap Blk.orig)[i]? = some VisitTrace.Origin.adversary := by
      have h2 := h
      rw [og, List.getElem?_append_left (by rw [flat_orig_length]; exact iltlog)] at h2
      exact h2
    rcases entry_owner_blocks (cb tape K C) i iltlog with
      ⟨pre', L, post', eq', h1', h2', ho'⟩ | ⟨pre', S', CL', v', post', eq', h1', h2', hs', hm'⟩
    · have e : pre' ++ Blk.adv L :: post' = pre ++ Blk.call S CL v0 :: post := eq'.symm.trans eqb
      rcases List.append_eq_append_iff.mp e with ⟨a', hpre, hrest⟩ | ⟨c', hpre', hrest⟩
      · cases a' with
        | nil => simp at hrest
        | cons x a'' =>
          have hx : x = Blk.adv L := ((List.cons.inj hrest).1).symm
          subst hx
          have hip : i < (pre.flatMap Blk.log).length := by
            rw [hpre]
            simp only [List.flatMap_append, List.flatMap_cons, List.length_append, Blk.log]
            unfold plen at h2'
            omega
          have hb : before m (canonBlocks tape K 0 C Round168.Fixed.initial) = pre := by
            rw [← hm]
            exact (congrArg (before _) eqb).trans (before_pre pre post S CL v0)
          have hview : viewN tape K C m = (pre.flatMap Blk.log, pre.flatMap Blk.orig) := by
            unfold viewN
            rw [hb]
          have e1 : (run K (genN tape C D)).1[i]? = (pre.flatMap Blk.log)[i]? := by
            rw [lg, eqb, List.flatMap_append, List.flatMap_cons, Blk.log, List.append_assoc,
              List.getElem?_append_left hip]
          have hip' : i < (pre.flatMap Blk.orig).length := by rw [flat_orig_length]; exact hip
          have e2 : ((cb tape K C).flatMap Blk.orig)[i]? = (pre.flatMap Blk.orig)[i]? := by
            rw [eqb, List.flatMap_append, List.flatMap_cons, Blk.orig, List.append_assoc,
              List.getElem?_append_left hip']
          have := mem_advEntries (viewN tape K C m) i (address, answer)
            (by rw [hview]; exact e1.symm.trans atI)
            (by rw [hview]; exact (e2.symm.trans ho))
          exact this
      · cases c' with
        | nil => simp at hrest
        | cons x c'' =>
          have hx : x = Blk.call S CL v0 := ((List.cons.inj hrest).1).symm
          subst hx
          unfold plen at h1'
          rw [hpre'] at h1'
          simp only [List.flatMap_append, List.flatMap_cons, List.length_append, Blk.log] at h1'
          omega
    · exfalso
      by_cases c : i - plen pre' < S'.length
      · have := ho.symm.trans (hs' c)
        cases this
      · have := ho.symm.trans (hm' (by omega))
        cases this
  · exfalso
    have w := sampler_entries_narrow tape C D K i (address, answer) atI h
    simp only at w
    omega

#print axioms LA_length
#print axioms outside_reduce
end AspisRR.Round195
end
