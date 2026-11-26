import AspisPrivacyCertificate63_70jg
import AspisPrivacyCertificate63_70ci
import AspisPrivacyCertificate63_70cp
import AspisPrivacyCertificate63_70cl

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeFactor38P PTOP.ComposeWidths35P PTOP.ComposeReadback49cP
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P
open PTOP.ComposeChallenge40P PTOP.ComposeArithmetic27P PTOP.ComposeObligations26P PTOP.ComposeArithmetic23P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option linter.deprecated false
attribute [local irreducible] sim62 guarded33 site33

/-- Payload case for EVERY chronological position, with no payload
construction premise. Original roots, restricted callbacks and already
unselected original producers supply all data in the single step. -/
theorem native_publishing_payload_step70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128) :
    PublishingPayloadStep70 s0 store publish0 := by
  apply publishing_payload_step_of_folded_root70 s0 store publish0 guard_added c2width_added
  intro x u v gu gv cl overlap k pu pv hu hv
  dsimp only
  intro t previous
  by_cases root : t.val = 92
  · rw [if_pos root]
    have current : 83 ≤ t.val := by omega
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
    have alpha : qU.sc.cursor.alpha = qV.sc.cursor.alpha := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < 10
      · obtain ⟨au,vu,ru,lu,_⟩ := alphaU i hi
        obtain ⟨av,vv,rv,lv,_⟩ := alphaV i hi
        have vals := slotPair ⟨47+3*i,by omega⟩ (by change 47+3*i < t.val; omega)
          .arithmetic (3*i+1)
          (by simp only [transcriptCoordinateX,if_neg (by omega : 47+3*i ≠ 0),if_pos (by omega : 47+3*i ≤ 81),
              show (47+3*i-1)/3=15+i by omega, show (47+3*i-1)%3=1 by omega,if_neg (by omega : ¬(15+i<15)),
              show 15+i-15=i by omega]) (Or.inr (Or.inl rfl)) (au,vu) (av,vv) ru rv
        change vu = vv at vals
        rw [lu,lv,vals]
      · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

    have z0 : qU.circ.z0 = qV.circ.z0 := by
      obtain ⟨au,vu,ru,lu,_⟩ := z0U
      obtain ⟨av,vv,rv,lv,_⟩ := z0V
      have vals := slotPair ⟨77,by omega⟩ (by change 77 < t.val; omega) .arithmetic 31
        (by simp [transcriptCoordinateX]) (Or.inr (Or.inl rfl)) (au,vu) (av,vv) ru rv
      change vu = vv at vals
      rw [lu,lv,vals]
    have z1 : qU.circ.z1 = qV.circ.z1 := by
      obtain ⟨au,vu,ru,lu,_⟩ := z1U
      obtain ⟨av,vv,rv,lv,_⟩ := z1V
      have vals := slotPair ⟨80,by omega⟩ (by change 80 < t.val; omega) .arithmetic 34
        (by simp [transcriptCoordinateX]) (Or.inr (Or.inl rfl)) (au,vu) (av,vv) ru rv
      change vu = vv at vals
      rw [lu,lv,vals]
    let a := liftArith521 s0.arith5
    let dU := attemptData7 (backbone21 sU).data k.val targetU
    let dV := attemptData7 (backbone21 sV).data k.val targetV
    let mU := mat50 (attemptInput27 HU sU k.val targetU) dU qU.ready qU.sem qU.sc qU.circ
    let mV := mat50 (attemptInput27 HV sV k.val targetV) dV qV.ready qV.sem qV.sc qV.circ
    have opening : restrictOpening21 (restrictMaterial5 mU) = restrictOpening21 (restrictMaterial5 mV) := by
      simp only [mU,mV,mat50,restrictMaterial5,restrictOpening21,material_restrict27]
      simp only [restrictMaterial21,ready,sem,alpha,z0,z1,dU,dV,
        attemptData7,backbone21,sU,sV,withCoins50,dif_pos k.isLt]
      rfl
    have zz1 : mU.z1 = mV.z1 := z1
    have variant : s0.variant = 2 := of_decide_eq_true (Bool.and_eq_true_iff.mp precheck).1
    obtain ⟨ctxU,seedU,wU,wordU,hopU,hwU,heU,firstU,secondU,queryU,treeU⟩ :=
      stage_ops50 HU (attemptInput27 HU sU k.val targetU) dU pu qU variant
    obtain ⟨ctxV,seedV,wV,wordV,hopV,hwV,heV,firstV,secondV,queryV,treeV⟩ :=
      stage_ops50 HV (attemptInput27 HV sV k.val targetV) dV pv qV variant
    have closedU : qU.op = closedOpening6 a mU s0.publicInput HU 2 qU.circ.state (nonceId dU.coins.1) ctxU seedU := by
      rw [openingCode_eval] at hopU
      exact hopU
    have closedV : qV.op = closedOpening6 a mV s0.publicInput HV 2 qV.circ.state (nonceId dV.coins.1) ctxV seedV := by
      rw [openingCode_eval] at hopV
      exact hopV
    have successU := qU.op_cut
    have successV := qV.op_cut
    rw [closedU] at successU
    rw [closedV] at successV
    have readsU : nativeAfterBlock36s HU sU k.val targetU .opening =
        (closedOpening6 a mU s0.publicInput HU 2 qU.circ.state (nonceId dU.coins.1) ctxU seedU).reads s0.publicInput := by
      change (sourceOpening36s HU sU k.val targetU).1 = _
      rw [stage_opening_readsX HU sU k.val targetU pu qU,closedU]
      rfl
    have readsV : nativeAfterBlock36s HV sV k.val targetV .opening =
        (closedOpening6 a mV s0.publicInput HV 2 qV.circ.state (nonceId dV.coins.1) ctxV seedV).reads s0.publicInput := by
      change (sourceOpening36s HV sV k.val targetV).1 = _
      rw [stage_opening_readsX HV sV k.val targetV pv qV,closedV]
      rfl
    obtain ⟨gammaU,kappaU,alpha0U⟩ := opening_slots40 a mU s0.publicInput HU qU.circ.state (nonceId dU.coins.1) ctxU seedU wU wordU hwU heU successU
    obtain ⟨gammaV,kappaV,alpha0V⟩ := opening_slots40 a mV s0.publicInput HV qV.circ.state (nonceId dV.coins.1) ctxV seedV wV wordV hwV heV successV
    have values (r : Fin 115) (hr : r.val < t.val) (j : Nat)
        (coord : transcriptCoordinateX r.val = (.opening,j))
        (eU eV : Bytes × State)
        (su : ((closedOpening6 a mU s0.publicInput HU 2 qU.circ.state (nonceId dU.coins.1) ctxU seedU).reads s0.publicInput)[j]? = some eU)
        (sv : ((closedOpening6 a mV s0.publicInput HV 2 qV.circ.state (nonceId dV.coins.1) ctxV seedV).reads s0.publicInput)[j]? = some eV) : eU.2 = eV.2 := by
      exact slotPair r hr .opening j coord (Or.inr (Or.inr rfl)) eU eV (readsU ▸ su) (readsV ▸ sv)
    have gamma : (gBlock24 a mU s0.publicInput HU qU.circ.state).squeezed =
        (gBlock24 a mV s0.publicInput HV qV.circ.state).squeezed := by
      obtain ⟨au,vu,ru,lu,_⟩ := gammaU
      obtain ⟨av,vv,rv,lv,_⟩ := gammaV
      have vals := values ⟨84,by omega⟩ (by change 84 < t.val; omega) 2
        (by simp [transcriptCoordinateX]) (au,vu) (av,vv) ru rv
      change vu = vv at vals
      rw [← lu,← lv,vals]
    have qvec : qVector24 a mU s0.publicInput HU qU.circ.state = qVector24 a mV s0.publicInput HV qV.circ.state := by
      change s0.arith5.batch (s0.arith5.columns (restrictOpening21 (restrictMaterial5 mU))) _ =
        s0.arith5.batch (s0.arith5.columns (restrictOpening21 (restrictMaterial5 mV))) _
      rw [opening,gamma]
    have kappa : (kBlock24 a mU s0.publicInput HU qU.circ.state).squeezed =
        (kBlock24 a mV s0.publicInput HV qV.circ.state).squeezed := by
      obtain ⟨au,vu,ru,lu,_⟩ := kappaU
      obtain ⟨av,vv,rv,lv,_⟩ := kappaV
      have vals := values ⟨87,by omega⟩ (by change 87 < t.val; omega) 5
        (by simp [transcriptCoordinateX]) (au,vu) (av,vv) ru rv
      change vu = vv at vals
      rw [← lu,← lv,vals]
    have weights : wU = wV := by
      change s0.arith5.weights (restrictOpening21 (restrictMaterial5 mU))
        (ordinarySample5 (kBlock24 a mU s0.publicInput HU qU.circ.state).squeezed) = some wU at hwU
      change s0.arith5.weights (restrictOpening21 (restrictMaterial5 mV))
        (ordinarySample5 (kBlock24 a mV s0.publicInput HV qV.circ.state).squeezed) = some wV at hwV
      rw [opening,kappa,hwV] at hwU
      exact Option.some.inj hwU.symm
    have alpha0 : (a0Block24 a mU s0.publicInput HU qU.circ.state wU).squeezed =
        (a0Block24 a mV s0.publicInput HV qV.circ.state wV).squeezed := by
      obtain ⟨au,vu,ru,lu,_⟩ := alpha0U
      obtain ⟨av,vv,rv,lv,_⟩ := alpha0V
      have vals := values ⟨90,by omega⟩ (by change 90 < t.val; omega) 8
        (by simp [transcriptCoordinateX]) (au,vu) (av,vv) ru rv
      change vu = vv at vals
      rw [← lu,← lv,vals]

    obtain ⟨fdU,_,_,_,ftU,_,_,slotsU⟩ := stage_folded_coordinates70 HU sU k.val targetU pu qU
    obtain ⟨fdV,_,_,_,ftV,_,_,slotsV⟩ := stage_folded_coordinates70 HV sV k.val targetV pv qV
    have bound : 0 < PModel.width 18 18 := by simp only [PModel.width,Nat.sub_self,Nat.pow_zero]; omega
    let ordinal := 10+2*2^18+(PModel.offset 18 18+0)
    have slotU := slotsU 18 0 (by omega) bound
    have slotV := slotsV 18 0 (by omega) bound
    obtain ⟨index,ia,ib⟩ := native_publishing_producer_alignment70 s0 store publish0 x u v
      guard_added c2width_added gu gv cl k pu pv hu hv overlap targetU targetV reachedU reachedV
      ⟨82,by omega⟩ .opening rfl ordinal _ _ slotU slotV
    have oneRun (w : J57 → State) (good : Good65 s0 store publish0 Dc67 x w) (d : PModel.Input)
        (hr : (nativeHistory68 s0 store x w)[index.val]? = some
          (((k.val,.opening,ordinal),nativeTreeAddress36s s0.publicInput (nativeHash68 s0 store x w) d .folded 18 0),
            PModel.foldRow s0.publicInput (foldedHash6 (nativeHash68 s0 store x w)) d 18 0)) :
        Sum.inl index ∉ commonInventory69 s0 store publish0 x w ∧
        nativeTreeAddress36s s0.publicInput (nativeHash68 s0 store x w) d .folded 18 0 ≠ s0.publicInput.pubBytes ∧
        (callSite36s (k.val,.opening,ordinal)).2 ≠ .poolBinding := by
      let e : (Occurrence33 × Bytes) × State :=
        (((k.val,.opening,ordinal),nativeTreeAddress36s s0.publicInput (nativeHash68 s0 store x w) d .folded 18 0),
          PModel.foldRow s0.publicInput (foldedHash6 (nativeHash68 s0 store x w)) d 18 0)
      have member : e ∈ nativeHistory68 s0 store x w := List.mem_of_getElem? hr
      have shape : Shape35 s0.publicInput.pubBytes.length .parent e.1.2 := parent_shape35 _ _ _
      have count := offset_lt49 18 0 (by omega) bound
      have site : callSite36s e.1.1 = (k.val,treeSite33 (treeNumber36s .folded) (PModel.offset 18 18+0)) := by
        have core := tree_coordinate_site70 .folded (PModel.offset 18 18+0) count
        change site33 .opening ordinal = _ at core
        exact congrArg (fun st : Site33 => (k.val,st)) core
      refine ⟨native_original_nonleft_unselected70 s0 store publish0 x w guard_added c2width_added good
        .folded k.val 18 0 bound (Or.inr ⟨rfl,by decide⟩) e member site .parent shape rfl index e hr rfl,?_,?_⟩
      · intro he
        have width := (public_guard35 s0.publicInput guard_added).1
        have len : e.1.2.length = 65 := shape.1
        change e.1.2 = s0.publicInput.pubBytes at he
        rw [he] at len
        omega
      · have no : treeSite33 (treeNumber36s .folded) (PModel.offset 18 18+0) ≠ Site33.poolBinding := by
          unfold treeSite33
          split_ifs <;> intro h <;> contradiction
        exact fun h => no ((congrArg Prod.snd site).symm.trans h)
    have safeU := oneRun u gu fdU ia
    have safeV := oneRun v gv fdV ib
    have rootValues := nativeReader_overlap70 s0 store publish0 x u v guard_added precheck c2width_added
      gu gv index _ _ ia ib safeU.2.1 safeV.2.1 safeU.2.2 safeV.2.2 safeU.1 safeV.1 overlap
    rw [nativeReader_index70 s0 store x u index.val _ ia,nativeReader_index70 s0 store x v index.val _ ib] at rootValues
    have roots : pu.roots.2.2 = pv.roots.2.2 := by
      rw [(stage_folded_openings70 HU sU k.val targetU pu qU fdU ftU).1,
        (stage_folded_openings70 HV sV k.val targetV pv qV fdV ftV).1]
      exact rootValues
    have concreteU := (stage_folded_openings70 HU sU k.val targetU pu qU
      (foldedInput24 a HU (nonceId dU.coins.1) ctxU seedU wordU) treeU).1
    have concreteV := (stage_folded_openings70 HV sV k.val targetV pv qV
      (foldedInput24 a HV (nonceId dV.coins.1) ctxV seedV wordV) treeV).1
    have actualRoot : foldedRoot6 s0.publicInput HU (foldedInput24 a HU (nonceId dU.coins.1) ctxU seedU wordU) 18 =
        foldedRoot6 s0.publicInput HV (foldedInput24 a HV (nonceId dV.coins.1) ctxV seedV wordV) 18 :=
      concreteU.symm.trans (roots.trans concreteV)
    obtain ⟨b0,b1,b2,b3,qr,_,second,_,_,_,_,_,_,_,_,p30,_⟩ := published_opening_payloadsX HU sU k.val targetU pu qU variant
    have rowU := p30.trans (congrArg Block5.payload (Option.some.inj (second.symm.trans secondU)))
    obtain ⟨c0,c1,c2,c3,qs,_,second,_,_,_,_,_,_,_,_,p30,_⟩ := published_opening_payloadsX HV sV k.val targetV pv qV variant
    have rowV := p30.trans (congrArg Block5.payload (Option.some.inj (second.symm.trans secondV)))
    change recordPayload23 pu 30 = recordPayload23 pv 30
    rw [rowU,rowV]
    change bytes (foldedRoot6 s0.publicInput HU (foldedInput24 a HU (nonceId dU.coins.1) ctxU seedU wordU) 18) ++
        (a.encode (a.round (q1Vector24 a mU s0.publicInput HU qU.circ.state wU) (w1Vector24 a mU s0.publicInput HU qU.circ.state wU))).val =
      bytes (foldedRoot6 s0.publicInput HV (foldedInput24 a HV (nonceId dV.coins.1) ctxV seedV wordV) 18) ++
        (a.encode (a.round (q1Vector24 a mV s0.publicInput HV qV.circ.state wV) (w1Vector24 a mV s0.publicInput HV qV.circ.state wV))).val
    unfold q1Vector24 w1Vector24
    rw [alpha0,qvec,weights,actualRoot]
  · rw [if_neg root]
    trivial

#print axioms native_publishing_payload_step70
end PTOP.AspisPrivacyCertificate62
