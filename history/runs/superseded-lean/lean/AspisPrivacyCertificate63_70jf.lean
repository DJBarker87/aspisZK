import AspisPrivacyCertificate63_70je

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeChallenge40P PTOP.ComposeArithmetic27P PTOP.ComposeObligations26P PTOP.ComposeArithmetic23P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option linter.deprecated false
attribute [local irreducible] sim62 guarded33

/-- Exact OPEN residual, SAME original endpoints and chain invariant. -/
def PublishingOpeningRecordPayloadStep70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : Prop :=
  ∀ (x : ↥(AD57 s0 store) → State) (u v : J57 → State),
    Good65 s0 store publish0 Dc67 x u → Good65 s0 store publish0 Dc67 x v →
    classMap62 s0 store x u = classMap62 s0 store x v →
    (∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j) →
    ∀ (k : Fin 8) (pubU pubV : Publication),
    (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pubU →
    (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
      (guarded33 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome = .published k.val pubV →
    let readerU := nativeReader62 (nativeHistory68 s0 store x u) k.val
    let readerV := nativeReader62 (nativeHistory68 s0 store x v) k.val
    let gameU : GamePublication := ⟨pubU,transcriptAnswersX readerU⟩
    let gameV : GamePublication := ⟨pubV,transcriptAnswersX readerV⟩
    let invariant := fun (t : Fin 115) =>
      ∃ (i : Fin 28427056) (a b : (Occurrence33 × Bytes) × State),
        (nativeHistory68 s0 store x u)[i.val]? = some a ∧
        (nativeHistory68 s0 store x v)[i.val]? = some b ∧
        a.1.1 = (k.val,transcriptCoordinateX t.val) ∧
        b.1.1 = (k.val,transcriptCoordinateX t.val) ∧
        a.1.2 = b.1.2 ∧
        Sum.inl i ∉ commonInventory69 s0 store publish0 x u ∧
        Sum.inl i ∉ commonInventory69 s0 store publish0 x v ∧ a.2 = b.2 ∧
        (a.1.2,a.2) ∈ transcriptReads10 s0.publicInput gameU ∧
        (b.1.2,b.2) ∈ transcriptReads10 s0.publicInput gameV
    ∀ (t : Fin 115), (∀ r, transcriptChainOrder70 r t → invariant r) →
      (if 83 ≤ t.val ∧ t.val ≤ 92 ∧ (t.val-83)%3 = 0 then
         gameU.payload10 ((t.val-83)/3+27) = gameV.payload10 ((t.val-83)/3+27)
       else if t.val = 95 then gameU.payload10 31 = gameV.payload10 31 else True)



/-- ONE all-position payload step. Every semantic/arithmetic payload is
supplied from the original callback data and strictly earlier answers. The
opening/query records remain the sole explicitly named OPEN premise. -/
theorem publishing_payload_step_of_opening_records70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (opening_records_added : PublishingOpeningRecordPayloadStep70 s0 store publish0) :
    PublishingPayloadStep70 s0 store publish0 := by
  -- Bounded constructor inspection of the ORIGINAL ten-round source path.
  -- This is a local format calculation, not another transcript induction.
  have format {A : Type} (a : Arith4 A) (z : A) (sem : Semantic.Success)
      (publicInput : AspisRR.Public) (H : Hash) (o : SumResult4)
      (path : SumPath4 a z sem publicInput H 10 0 (initialCursor4 a z sem) o)
      (success : o.cut = none) (j : Fin 10) :
      ((o.rows[j.val]?).map Row4.payload).getD [] =
        (a.encodeRound (a.interpolate (a.roundValues z (o.cursor.alpha.take j.val) j.val))).val := by
    have one (n r : Nat) (c : Cursor4) (out : SumResult4)
        (hp : SumPath4 a z sem publicInput H (n+1) r c out) (hc : out.cut = none) :
        ∃ (row : Row4) (next : Cursor4) (tail : SumResult4),
          out.rows = row :: tail.rows ∧
          row.payload = (a.encodeRound (roundPolynomial4 a z c r)).val ∧
          next.alpha = c.alpha ++ [row.challenge] ∧
          SumPath4 a z sem publicInput H n (r+1) next tail ∧ tail.cut = none := by
      cases hp with
      | boundary => cases hc
      | extra => cases hc
      | next n r c out hb he tail => exact ⟨_,_,_,rfl,rfl,rfl,tail,hc⟩
    have rb := sumcheck_readback4 a z sem publicInput H 10 0 (initialCursor4 a z sem) o path
    rw [rb]
    simp only [initialCursor4,List.nil_append]
    fin_cases j <;>
      repeat' first
        | solve | simp_all only [roundPolynomial4,initialCursor4,Row4.challenge,List.getElem?_cons_zero,
            List.getElem?_cons_succ,List.map_cons,List.take,List.nil_append,List.cons_append,
            Option.map_some,Option.getD_some]
        | (have nextStep := one _ _ _ _ path success
           clear path success
           obtain ⟨row,next,tail,rows,payload,alpha,path,success⟩ := nextStep)
  apply publishing_payload_step_of_round_opening_records70 s0 store publish0 guard_added c2width_added
  intro x u v gu gv cl overlap k pu pv hu hv
  dsimp only
  intro t previous
  by_cases rich : t.val ≤ 81 ∧ (t.val-1)%3 = 0 ∧ (15 ≤ (t.val-1)/3 ∧ (t.val-1)/3 ≤ 24)
  · rw [if_pos rich]
    have current : 46 ≤ t.val := by omega
    let HU := nativeHash68 s0 store x u
    let HV := nativeHash68 s0 store x v
    let sU := withCoins50 s0 (jointCoins62 u)
    let sV := withCoins50 s0 (jointCoins62 v)
    obtain ⟨precheck,targetU,reachedU,⟨qU⟩⟩ := native_published_stage63 sU store HU k.val pu hu
    obtain ⟨_,targetV,reachedV,⟨qV⟩⟩ := native_published_stage63 sV store HV k.val pv hv
    have ready := native_publishing_callback_inputs70 s0 store publish0 x u v guard_added c2width_added
      gu gv cl k pu pv hu hv overlap targetU targetV reachedU reachedV qU qV
    have past (r : Fin 115) (hr : r.val < t.val) :
        nativeReader62 (nativeHistory68 s0 store x u) k.val (transcriptCoordinateX r.val).1 (transcriptCoordinateX r.val).2 =
        nativeReader62 (nativeHistory68 s0 store x v) k.val (transcriptCoordinateX r.val).1 (transcriptCoordinateX r.val).2 := by
      obtain ⟨i,a,b,ia,ib,la,lb,_,_,_,eq,_,_⟩ := previous r hr
      have va := nativeReader_index70 s0 store x u i.val a ia
      have vb := nativeReader_index70 s0 store x v i.val b ib
      have labsA := congrArg (fun z : Occurrence33 => (z.1,z.2.1,z.2.2)) la
      have labsB := congrArg (fun z : Occurrence33 => (z.1,z.2.1,z.2.2)) lb
      simp only [Prod.mk.injEq] at labsA labsB
      rw [labsA.1,labsA.2.1,labsA.2.2] at va
      rw [labsB.1,labsB.2.1,labsB.2.2] at vb
      exact va.trans (eq.trans vb.symm)
    have slotPair (r : Fin 115) (hr : r.val < t.val) (b : Block33) (j : Nat)
        (coord : transcriptCoordinateX r.val = (b,j))
        (block : b = .prefixTranscript ∨ b = .arithmetic ∨ b = .opening)
        (eU eV : Bytes × State)
        (slotU : (nativeAfterBlock36s HU sU k.val targetU b)[j]? = some eU)
        (slotV : (nativeAfterBlock36s HV sV k.val targetV b)[j]? = some eV) : eU.2 = eV.2 := by
      have vu := native_slot_value63 HU sU store precheck k.val targetU reachedU b block j eU slotU
      have vv := native_slot_value63 HV sV store precheck k.val targetV reachedV b block j eV slotV
      have p := past r hr
      rw [coord] at p
      exact vu.symm.trans (p.trans vv)
    obtain ⟨⟨a0,b0,read0,l0,_⟩,⟨a1,b1,read1,c0,_⟩,laterU,lenU⟩ := prefix_slots40 HU sU k.val targetU pu qU
    obtain ⟨⟨a2,b2,read2,l1,_⟩,⟨a3,b3,read3,c1,_⟩,laterV,lenV⟩ := prefix_slots40 HV sV k.val targetV pv qV
    have lam : qU.sem.lambda = qV.sem.lambda := by
      rw [l0,l1]
      apply congrArg Semantic.sample
      exact slotPair ⟨2,by omega⟩ (by change 2 < t.val; omega) .prefixTranscript (A40+1)
        (by simp [transcriptCoordinateX,posPrefix40,A40_eq]) (Or.inl rfl) (a0,b0) (a2,b2) read0 read2
    have chi : qU.sem.chi = qV.sem.chi := by
      rw [c0,c1]
      apply congrArg Semantic.sample
      exact slotPair ⟨5,by omega⟩ (by change 5 < t.val; omega) .prefixTranscript (A40+4)
        (by simp [transcriptCoordinateX,posPrefix40,A40_eq]) (Or.inl rfl) (a1,b1) (a3,b3) read1 read3
    have helper (H : Hash) (s : CallInputs21 C D) (st : Store) (p : Publication)
        (q : Stage27 H (attemptInput27 H s k.val st) (attemptData7 (backbone21 s).data k.val st) p) :
        ∃ raw, s.helper q.sem.lambda q.sem.chi = .ok raw ∧
          Semantic.applyPadding (s.padding (restrictReady21 q.ready)) raw = .ok q.sem.helper := by
      have semantic := q.semantic
      change (eval H (semanticCode _ _ _ _ _ _ _ _ _ _ _)).2.outcome = .success q.sem at semantic
      obtain ⟨raw,hraw,hpad⟩ := semantic_helper_data27 _ _ _ _ _ _ _ _ _ _ _ _ _ semantic
      rw [attempt_padding27 H s k.val st q.ready q.accepted] at hpad
      exact ⟨raw,hraw,hpad⟩
    obtain ⟨rawU,hrawU,hpadU⟩ := helper HU sU targetU pu qU
    obtain ⟨rawV,hrawV,hpadV⟩ := helper HV sV targetV pv qV
    have raw : rawU = rawV := by
      change s0.helper qU.sem.lambda qU.sem.chi = .ok rawU at hrawU
      change s0.helper qV.sem.lambda qV.sem.chi = .ok rawV at hrawV
      rw [lam,chi,hrawV] at hrawU
      exact Except.ok.inj hrawU.symm
    have padded : qU.sem.helper = qV.sem.helper := by
      change Semantic.applyPadding (s0.padding (restrictReady21 qU.ready)) rawU = .ok qU.sem.helper at hpadU
      change Semantic.applyPadding (s0.padding (restrictReady21 qV.ready)) rawV = .ok qV.sem.helper at hpadV
      rw [ready,raw,hpadV] at hpadU
      exact Except.ok.inj hpadU.symm

    have later : qU.sem.later = qV.sem.later := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < 13
      · obtain ⟨au,vu,ru,lu,_⟩ := laterU i hi
        obtain ⟨av,vv,rv,lv,_⟩ := laterV i hi
        have vals := slotPair ⟨8+3*i,by omega⟩ (by change 8+3*i < t.val; omega)
          .prefixTranscript (B40+5+3*i+1)
          (by simp only [transcriptCoordinateX,if_neg (by omega : 8+3*i ≠ 0),if_pos (by omega : 8+3*i ≤ 81),
              show (8+3*i-1)/3=2+i by omega, show (8+3*i-1)%3=1 by omega,if_pos (by omega : 2+i<15),posPrefix40,
              if_neg (by omega : ¬(2+i<2)),show 2+i-2=i by omega])
          (Or.inl rfl) (au,vu) (av,vv) ru rv
        change vu = vv at vals
        rw [lu,lv,vals]
      · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
    have next (H : Hash) (s : CallInputs21 C D) (st : Store) (p : Publication)
        (q : Stage27 H (attemptInput27 H s k.val st) (attemptData7 (backbone21 s).data k.val st) p) :
        q.sem.nextRow = 15 := by
      have semantic := q.semantic
      change (eval H (semanticCode _ _ _ _ _ _ _ _ _ _ _)).2.outcome = .success q.sem at semantic
      obtain ⟨raw,hs,_,_,_,_,he,_⟩ := semantic_data26 _ _ _ _ _ _ _ _ _ _ _ _ _ semantic
      have hn := congrArg Semantic.Success.nextRow he
      dsimp only at hn
      simpa only [Semantic.rows_next] using hn
    have sem : restrictSemantic21 qU.sem = restrictSemantic21 qV.sem := by
      have nu := next HU sU targetU pu qU
      have nv := next HV sV targetV pv qV
      simp only [restrictSemantic21,lam,chi,later,padded,nu,nv]
    have material : restrictMaterial21 (restrictMaterial4 (restrictMaterial4
        ⟨s0.publicInput,(attemptData7 (backbone21 sU).data k.val targetU).variant,
          (attemptData7 (backbone21 sU).data k.val targetU).witness,qU.ready,qU.sem⟩)) =
      restrictMaterial21 (restrictMaterial4 (restrictMaterial4
        ⟨s0.publicInput,(attemptData7 (backbone21 sV).data k.val targetV).variant,
          (attemptData7 (backbone21 sV).data k.val targetV).witness,qV.ready,qV.sem⟩)) := by
      simp only [material_restrict27]
      simp only [restrictMaterial21,ready,sem,
        attemptData7,backbone21,sU,sV,withCoins50,dif_pos k.isLt]
    let zU := (attemptInput27 HU sU k.val targetU).arith4.columns (restrictMaterial4 (restrictMaterial4
      ⟨s0.publicInput,(attemptData7 (backbone21 sU).data k.val targetU).variant,
        (attemptData7 (backbone21 sU).data k.val targetU).witness,qU.ready,qU.sem⟩))
    let zV := (attemptInput27 HV sV k.val targetV).arith4.columns (restrictMaterial4 (restrictMaterial4
      ⟨s0.publicInput,(attemptData7 (backbone21 sV).data k.val targetV).variant,
        (attemptData7 (backbone21 sV).data k.val targetV).witness,qV.ready,qV.sem⟩))
    have columns : zU = zV := congrArg s0.arith4.columns material
    obtain ⟨alphaU,z0U,z1U,alphaLenU⟩ := arith_slots40 HU sU k.val targetU pu qU
    obtain ⟨alphaV,z0V,z1V,alphaLenV⟩ := arith_slots40 HV sV k.val targetV pv qV

    let i : Fin 10 := ⟨(t.val-1)/3-15,by omega⟩
    have row : (t.val-1)/3 = 15+i.val := by dsimp only [i]; omega
    have now : t.val = 46+3*i.val := by dsimp only [i]; omega
    have alpha : qU.sc.cursor.alpha.take i.val = qV.sc.cursor.alpha.take i.val := by
      apply List.ext_getElem?
      intro j
      by_cases hj : j < i.val
      · have jb : j < 10 := lt_trans hj i.isLt
        obtain ⟨au,vu,ru,lu,_⟩ := alphaU j jb
        obtain ⟨av,vv,rv,lv,_⟩ := alphaV j jb
        have vals := slotPair ⟨47+3*j,by omega⟩ (by change 47+3*j < t.val; omega)
          .arithmetic (3*j+1)
          (by simp only [transcriptCoordinateX,if_neg (by omega : 47+3*j ≠ 0),if_pos (by omega : 47+3*j ≤ 81),
              show (47+3*j-1)/3=15+j by omega,show (47+3*j-1)%3=1 by omega,if_neg (by omega : ¬(15+j<15)),
              show 15+j-15=j by omega]) (Or.inr (Or.inl rfl)) (au,vu) (av,vv) ru rv
        change vu = vv at vals
        simp only [List.getElem?_take,hj,if_true,lu,lv,vals]
      · simp only [List.getElem?_take,hj,if_false]
    have stageFormat (H : Hash) (s : CallInputs21 C D) (st : Store) (p : Publication)
        (q : Stage27 H (attemptInput27 H s k.val st) (attemptData7 (backbone21 s).data k.val st) p)
        (j : Fin 10) :
        recordPayload23 p (15+j.val) =
          ((attemptInput27 H s k.val st).arith4.encodeRound
            ((attemptInput27 H s k.val st).arith4.interpolate
              ((attemptInput27 H s k.val st).arith4.roundValues
                ((attemptInput27 H s k.val st).arith4.columns (restrictMaterial4 (restrictMaterial4
                  ⟨s.publicInput,(attemptData7 (backbone21 s).data k.val st).variant,
                    (attemptData7 (backbone21 s).data k.val st).witness,q.ready,q.sem⟩)))
                (q.sc.cursor.alpha.take j.val) j.val))).val := by
      have source := body_sumcheck26 H (attemptInput27 H s k.val st)
        (attemptData7 (backbone21 s).data k.val st) q.ready q.sem q.sc q.circ
        q.accepted q.semantic q.body_cut q.sumcheck q.circle
      exact (published_round_payloadX H s k.val st p q j).trans
        (format _ _ _ _ _ _ source.1 source.2.1 j)
    rw [row]
    change recordPayload23 pu (15+i.val) = recordPayload23 pv (15+i.val)
    rw [stageFormat HU sU targetU pu qU i,stageFormat HV sV targetV pv qV i]
    change (s0.arith4.encodeRound (s0.arith4.interpolate (s0.arith4.roundValues zU (qU.sc.cursor.alpha.take i.val) i.val))).val =
      (s0.arith4.encodeRound (s0.arith4.interpolate (s0.arith4.roundValues zV (qV.sc.cursor.alpha.take i.val) i.val))).val
    rw [columns,alpha]
  · rw [if_neg rich]
    exact opening_records_added x u v gu gv cl overlap k pu pv hu hv t previous

#print axioms publishing_payload_step_of_opening_records70
end PTOP.AspisPrivacyCertificate62
