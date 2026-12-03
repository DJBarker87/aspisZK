import AspisRR335Reduction
import AspisRR339Leaf

/-! Round 339 (L2): the earlier-verifier alternative of round 335's chronological reduction
is a `PrestartLeafRead`. Statements are generic in the sampler (arbitrary `sample`, `nc`,
`pc`) with the actual honest code `callCodeN node tape`; no layout of the payment statement
enters. FIXTURE SCOPE: the concrete honest calls use one fixed EMPTY public input, a
transcript fixture, not a spend; the generic statements do not use that fact. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round339
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft
open OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
open AspisOneTx AspisR33 AspisR33.Run
open AspisRR.Round77
attribute [local instance] Classical.propDecidable
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round318 AspisRR.Round320
open AspisRR.Round322 AspisRR.Round324 AspisRR.Round325 AspisRR.Round326
open AspisRR.Round98 AspisRR.Round331 AspisRR.Round321 AspisRR.Round50

theorem leaves_position (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf)
    (K : Bytes → State) (root : State) :
    ∀ (n i off j : Nat) (l : Leaf),
      (j,l) ∈ ((indexedBuild node σ) base K root n i off).leaves →
      l.position < (i+1) * 2^n := by
  intro n
  induction n with
  | zero =>
    intro i off j l mem
    simp only [indexedBuild, TreeBuild.leaves, List.mem_singleton, Prod.mk.injEq] at mem
    obtain ⟨_, rfl⟩ := mem
    show i < (i + 1) * 2 ^ 0
    simp
  | succ n ih =>
    intro i off j l mem
    simp only [indexedBuild, TreeBuild.leaves, List.mem_append] at mem
    rcases mem with h | h
    · have := ih (2*i) _ _ _ h
      calc l.position < (2*i+1) * 2^n := this
        _ ≤ (2*i+1+1) * 2^n := Nat.mul_le_mul_right _ (by omega)
        _ = (i+1) * 2^(n+1) := by ring
    · have := ih (2*i+1) _ _ _ h
      calc l.position < (2*i+1+1) * 2^n := this
        _ = (i+1) * 2^(n+1) := by ring

theorem published_commit_position (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf)
    (n : Nat) (seed : Fin 1) (x : Public) (hx : History) (K : Bytes → State)
    (j : Nat) (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (hit : (eval K (publishedCodeAt node σ base n seed x hx)).2.privateRun.eventAt j =
      some (.commit t l v p c o)) :
    l.position < 2^n := by
  rw [published_eval] at hit
  by_cases pub : Round84.SourcePublic x
  · simp only [codeAt, jointCode, if_pos pub, joint_eval, Round163Core.publish,
      Round320.replay] at hit
    have hit' : ((jointRun node σ) base n K x).eventAt j = some (.commit t l v p c o) := hit
    have h1 : ((indexedRun node σ) base K n).eventAt j = some (.commit t l v p c o) := by
      unfold jointRun at hit'
      exact (Round87.extended_structure _ _ j _ (by intro a h; cases h)).mp hit'
    rcases indexed_run_lookup node σ base K n j _ h1 with own | ⟨_, bad⟩
    · simp only [IndexedReceipt] at own
      obtain ⟨_, _, _, mem⟩ := own
      have := leaves_position node σ base K _ n 0 0 _ l mem
      simpa using this
    · cases bad
  · simp only [codeAt, jointCode, if_neg pub, eval, Round320.replay, Round163Core.publish,
      SRun.eventAt] at hit
    simp at hit

theorem call_commit_position (node : NodeAddress) (tape : Nat → State) (seed : Fin 1)
    (x : Public) (hx : History) (K : Bytes → State)
    (j : Nat) (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (hit : (eval K (callCodeN node tape seed x hx)).2.privateRun.eventAt j =
      some (.commit t l v p c o)) :
    l.position < 262144 := by
  have := published_commit_position node (Round196.saltsN tape hx)
    (Round196.baseN hx.replies.length) 18 seed x hx K j t l v p c o hit
  simpa using this

theorem decomp_lt {α : Type} (l before A : List α) (x y : α) (B C : List α)
    (h1 : l = before ++ x :: B) (h2 : l = A ++ y :: C) (hlt : before.length < A.length) :
    ∃ mid, A = before ++ x :: mid := by
  have e := h1.symm.trans h2
  rcases List.append_eq_append_iff.mp e with ⟨a', h3, h4⟩ | ⟨c', h3, h4⟩
  · cases a' with
    | nil => simp at h3; subst h3; omega
    | cons z rest =>
      simp only [List.cons_append, List.cons.injEq] at h4
      obtain ⟨rfl, _⟩ := h4
      exact ⟨rest, by simpa using h3⟩
  · have := congrArg List.length h3
    simp at this
    omega

theorem earlier_verifier_prestart (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp true V :: post)
    (v : Invocation SRun) (mem : v ∈ pre.flatMap KBlk.vis)
    (event : Nat) (t : Tree) (l : Leaf)
    (lr : Semantics.LeafRead node (submissionObservation pre L V inp true) v event t l)
    (before between : List KBlk) (L' V' : List (Bytes × State)) (inp' : Input) (ok' : Bool)
    (psplit : pre = before ++ .sub L' inp' ok' V' :: between)
    (lo : plenK before + L'.length ≤
      firstIdx l.address (submissionObservation pre L V inp true).1)
    (hi : firstIdx l.address (submissionObservation pre L V inp true).1 <
      plenK before + L'.length + V'.length) :
    Round338.PrestartLeafRead node 262144
      (blocksAt sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial) := by
  obtain ⟨b, hbmem, hvb⟩ := List.mem_flatMap.mp mem
  cases b with
  | adv _ => simp [KBlk.vis] at hvb
  | sub _ _ _ _ => simp [KBlk.vis] at hvb
  | call S CL w =>
    have hw : v = w := by simpa [KBlk.vis] using hvb
    subst hw
    obtain ⟨A, B, hAB⟩ := List.append_of_mem hbmem
    have hsplit2 : blocksAt sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial =
        A ++ KBlk.call S CL v :: (B ++ KBlk.sub L inp true V :: post) := by
      rw [split, hAB]; simp
    have runs := blocksAt_run sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial
      [] [] 0 []
    obtain ⟨hlog, hvis, _, _⟩ := runs
    have memRun : v ∈ (run H (campaign sample (callCodeN node tape) nc pc D d C)).2.2.2 := by
      have : (run H (campaign sample (callCodeN node tape) nc pc D d C)).2.2.2 =
          (blocksAt sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial).flatMap
            KBlk.vis := hvis
      rw [this, split]
      simp only [List.flatMap_append, List.mem_append]
      exact Or.inl mem
    have hafter := Round328.blocksAt_call_after sample (callCodeN node tape) nc pc D d H C 0
      Round168.Fixed.initial A (B ++ KBlk.sub L inp true V :: post) S CL v hsplit2
    have dec := campaign_visit_decomposition _ sample (callCodeN node tape)
      (callN_provider node tape) nc pc D d C H v memRun
    obtain ⟨_, _, rep⟩ := Round335.campaign_visit_data node tape sample nc pc D d C H v memRun
    obtain ⟨fb, pole, com, ori, atEvent, received, hread⟩ := lr
    have coord := Round328.commit_coordinate node v.publicInput v.history v.call.privateRun
      event t l fb pole com ori atEvent received
    have rb := (List.getElem?_eq_some_iff.mp coord).1
    have lg := congrArg (fun c : JointCall SRun => c.log) rep
    simp only [Round320.replay, execute_eq_raw] at lg
    have shlen : (Round321.sharedLog node v.publicInput v.history v.call.privateRun).length =
        v.history.log.length + v.call.log.length := by
      simp only [Round321.sharedLog, List.length_append]
      rw [lg]
    have tot : v.history.log.length + v.call.log.length = plenK A + S.length + CL.length := by
      have e1 : (run H (campaign sample (callCodeN node tape) nc pc D d C)).1 =
          (A ++ KBlk.call S CL v :: (B ++ KBlk.sub L inp true V :: post)).flatMap KBlk.log := by
        rw [← hsplit2]; exact hlog
      have e2 := dec.symm.trans e1
      simp only [List.flatMap_append, List.flatMap_cons, KBlk.log, hafter, List.append_assoc]
        at e2
      have := congrArg List.length e2
      simp only [List.length_append, plenK] at this ⊢
      omega
    have hread0 := hread
    have rd : Duplex.Read (submissionObservation pre L V inp true).1 l.address := by
      unfold Duplex.Read
      first
        | exact ⟨_, List.mem_of_getElem? hread0, rfl⟩
        | exact List.mem_map.mpr ⟨_, List.mem_of_getElem? hread0, rfl⟩
        | simpa using List.mem_of_getElem? hread0
    obtain ⟨ans, hans0⟩ := Round95.firstIdx_read _ _ rd
    have hle := Round95.firstIdx_le_at _ l.address l.label _ hread0
    have pref : ∃ tl, (blocksAt sample (callCodeN node tape) nc pc D d H C 0
        Round168.Fixed.initial).flatMap KBlk.log =
        (submissionObservation pre L V inp true).1 ++ tl :=
      ⟨post.flatMap KBlk.log, by
        rw [split]
        simp [submissionObservation, List.flatMap_append, List.flatMap_cons, KBlk.log,
          List.append_assoc]⟩
    have lift : ∀ (i : Nat) (x : Bytes × State), (submissionObservation pre L V inp true).1[i]? =
        some x → ((blocksAt sample (callCodeN node tape) nc pc D d H C 0
          Round168.Fixed.initial).flatMap KBlk.log)[i]? = some x := by
      obtain ⟨tl, e⟩ := pref
      intro i x h
      rw [e, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
      exact h
    have hpos : l.position < 262144 := by
      obtain ⟨_, vcall, _⟩ := Round335.campaign_visit_data node tape sample nc pc D d C H v memRun
      rw [vcall] at atEvent
      exact call_commit_position node tape 0 _ _ _ event t l fb pole com ori atEvent
    rcases lt_trichotomy before.length A.length with lt | eq | gt
    · obtain ⟨mid, hA⟩ := decomp_lt pre before A (KBlk.sub L' inp' ok' V') (KBlk.call S CL v)
        between B psplit hAB lt
      have hiA : firstIdx l.address (submissionObservation pre L V inp true).1 < plenK A := by
        rw [hA]
        simp only [plenK, List.flatMap_append, List.flatMap_cons, KBlk.log, List.length_append]
          at hi ⊢
        omega
      exact ⟨(A.flatMap KBlk.vis).length, A, B ++ KBlk.sub L inp true V :: post, S, CL, v,
        ⟨l.position, hpos⟩, event, t, l,
        firstIdx l.address (submissionObservation pre L V inp true).1, ans, hsplit2, rfl,
        ⟨fb, pole, com, ori, atEvent, received, lift _ _ hread0⟩, rfl, hiA, lift _ _ hans0⟩
    · exfalso
      have e := psplit.symm.trans hAB
      have inj := (List.append_inj e eq).2
      simp at inj
    · exfalso
      obtain ⟨mid, hB⟩ := decomp_lt pre A before (KBlk.call S CL v) (KBlk.sub L' inp' ok' V')
        B between hAB psplit gt
      rw [hB] at lo
      simp only [plenK, List.flatMap_append, List.flatMap_cons, KBlk.log, List.length_append]
        at lo
      have rbound : Semantics.readOffset node v event <
          v.history.log.length + v.call.log.length := by rw [← shlen]; exact rb
      simp only [plenK] at tot
      omega

#print axioms leaves_position
#print axioms call_commit_position
#print axioms decomp_lt
#print axioms earlier_verifier_prestart
end AspisRR.Round339
end
