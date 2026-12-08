import R2LS57TreeValues

/-!
# Stage 6 Accepted Path: C2 All-Levels Tree + Rows 0–14 + Exact Wire Bytes (`R2LS57Stage6Accepted`)

Combines `R2LS57Semantic.stage6_scalar_step_eq`, `R2LS57TreeValues.stage6_c2_tree_all_levels_cps_eq`,
and `R2LModelSemantic.semanticCode_accepted_reads` into a single Stage 6 accepted theorem:
- Emitted reads `.1` = `(eval H (semanticCode ...)).1 ++ (eval H (cont ...)).1` for EVERY oracle `H`;
- Emitted outcome `.2` = `(eval H (cont ...)).2` for EVERY oracle `H`;
- All 19 levels of the C2 Merkle tree match `iterNodeRow x H (PModel.leafWord x (Semantic.c2Hash H) d2) lv j`
  and root = `sourceState c2Root`;
- Final transcript at row 15 equals `{ state := sourceState semSuccess.state, hash := H, next_row := 15#u8 }`;
- Accumulated `bytes15` equals `bytes0 ++ framed4 0 [] ++ framed4 0 [] ++ framed4 1 (bytes c2Root) ++
  ((List.range 11).flatMap fun _ => framed4 0 []) ++ framed4 3 (Semantic.wide maskSum)`.

Also records the exact wire-tag fact `r1_wire_record_tag_ne_row_index` (`semanticRowTag 2 = 1 ≠ 2`,
`semanticRowTag 14 = 3 ≠ 14`), documenting why `r1_wire.record` writes `framed4 (semanticRowTag r) p`
rather than `[r % 256] ++ le p.length 4 ++ p`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.S57

open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.Stages PTOP.R2L.Glue PTOP.R2L.Model PTOP.R2L.Facts

local instance : Inhabited host_commitment.Word :=
  ⟨host_commitment.Word.Base (alloc.vec.Vec.new aspis_core.field.M31)⟩

/-! ## 1. Chained Semantic Scalar Steps (`semanticScalarChainProgram`) -/

/-- Chain of `n` consecutive `semanticScalarStepProgram` calls starting at `row`,
accumulating the semantic transcript wire buffer `bytes` and passing `(bytesOut, trOut)` to `cont`. -/
def semanticScalarChainProgram {A : Type}
    (payloadSlice : Nat → Slice U8) (commitments : prover.Backend Hash) :
    Nat → alloc.vec.Vec U8 → r1_wire.SemanticTranscript Hash → U8 →
    (alloc.vec.Vec U8 → r1_wire.SemanticTranscript Hash → Program Bytes State (Result A)) →
    ((core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
      prover.Backend Hash → Program Bytes State (Result A)) →
    Program Bytes State (Result A)
  | 0, bytes, tr, _, cont, _ => cont bytes tr
  | n + 1, bytes, tr, row, cont, next =>
      semanticScalarStepProgram bytes tr row (payloadSlice row.val) commitments
        (fun _ bytes1 tr1 =>
          semanticScalarChainProgram payloadSlice commitments n bytes1 tr1
            (U8.wrapping_add row 1#u8) cont next)
        next

private theorem u8_wrapping_add_val' (a b : U8) (h : a.val + b.val < 256) :
    (U8.wrapping_add a b).val = a.val + b.val := by
  simp only [U8.wrapping_add, UScalar.val, BitVec.toNat_add, UScalarTy.numBits]
  exact Nat.mod_eq_of_lt h

private theorem u8OfNat_val' (n : Nat) (h : n < 256) : (u8OfNat n).val = n := by
  simp only [u8OfNat, UScalar.ofNatCore, UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

private theorem totalRecLen_succ (recLen : Nat → Nat) (start n : Nat) :
    ((List.range (n + 1)).map fun i => recLen (start + i)).sum =
      recLen start + ((List.range n).map fun i => recLen (start + 1 + i)).sum := by
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, Nat.add_zero]
  congr 1
  rw [List.map_map]
  congr 1
  congr 1
  funext i
  simp [Function.comp, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Whole `n`-row chain of `semanticScalarStepProgram` for `row.val + n ≤ 15`:
emits exact reads `(eval H (rowsCode3 x payload row.val n s)).1`, advances the transcript to
`(Semantic.rows x H payload row.val n s).state`, and appends the exact `framed4` wire bytes
for all `n` rows to `bytes`. -/
theorem stage6_scalar_rows_chain_eq (platform : I1.PlatformWord64) (H : Hash) (x : Public)
    (payloadSlice : Nat → Slice U8) (rec : Nat → alloc.vec.Vec U8)
    (pFn : Nat → Bytes) (commitments : prover.Backend Hash) :
    ∀ (n : Nat) (s : State) (row : U8) (bytes : alloc.vec.Vec U8),
      row.val + n ≤ 15 →
      (∀ i, i < n →
        let r := U8.wrapping_add row (u8OfNat i)
        r1_wire.record r (payloadSlice r.val) = ok (.Ok (rec r.val)) ∧
        (∃ parsed, r1_wire.parse_record r (alloc.vec.Vec.deref (rec r.val)) = ok (.Ok parsed)) ∧
        (payloadSlice r.val).val.map sourceByte = pFn r.val) →
      bytes.val.length + ((List.range n).map fun i => (rec (row.val + i)).val.length).sum ≤ Usize.max →
      let payload : Nat → Fin 256 × Bytes := fun r => (semanticRowTag r, pFn r)
      ∃ (bytesOut : alloc.vec.Vec U8),
        bytesOut.val.map sourceByte =
          bytes.val.map sourceByte ++
            ((List.range n).flatMap fun i =>
              framed4 (semanticRowTag (row.val + i)) (pFn (row.val + i))) ∧
        ∀ {A : Type}
          (cont : alloc.vec.Vec U8 → r1_wire.SemanticTranscript Hash → Program Bytes State (Result A))
          (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
            prover.Backend Hash → Program Bytes State (Result A)),
          let trOut : r1_wire.SemanticTranscript Hash :=
            { state := sourceState (Semantic.rows x H payload row.val n s).state,
              hash := H,
              next_row := U8.wrapping_add row (u8OfNat n) }
          (eval H (semanticScalarChainProgram payloadSlice commitments n bytes
            { state := sourceState s, hash := H, next_row := row } row cont next)).1 =
            (eval H (rowsCode3 x payload row.val n s)).1 ++ (eval H (cont bytesOut trOut)).1 ∧
          (eval H (semanticScalarChainProgram payloadSlice commitments n bytes
            { state := sourceState s, hash := H, next_row := row } row cont next)).2 =
            (eval H (cont bytesOut trOut)).2 := by
  intro n
  induction n with
  | zero =>
    intro s row bytes hbound _ _
    have h0 : U8.wrapping_add row (u8OfNat 0) = row := by
      apply UScalar.eq_of_val_eq
      rw [u8_wrapping_add_val' row (u8OfNat 0) (by rw [u8OfNat_val' 0 (by omega)]; omega),
          u8OfNat_val' 0 (by omega)]
      omega
    refine ⟨bytes, by simp, ?_⟩
    intro A cont next
    simp [semanticScalarChainProgram, rowsCode3, Semantic.rows, eval, h0]
  | succ m ih =>
    intro s row bytes hbound hrecs hfit
    have hrow14 : row.val ≤ 14 := by omega
    have hr0_eq : U8.wrapping_add row (u8OfNat 0) = row := by
      apply UScalar.eq_of_val_eq
      rw [u8_wrapping_add_val' row (u8OfNat 0) (by rw [u8OfNat_val' 0 (by omega)]; omega),
          u8OfNat_val' 0 (by omega)]
      omega
    have hrec0 := hrecs 0 (by omega)
    rw [hr0_eq] at hrec0
    obtain ⟨hwire0, hparsed0, hpay0⟩ := hrec0
    have hsum_split := totalRecLen_succ (fun r => (rec r).val.length) row.val m
    have hfit0 : bytes.val.length + (rec row.val).val.length ≤ Usize.max := by
      rw [hsum_split] at hfit; omega
    obtain ⟨chal0, bytes1, _, hbytes1, hstep0⟩ :=
      stage6_scalar_step_eq platform H x s row hrow14 (pFn row.val) bytes
        (payloadSlice row.val) commitments (rec row.val) hwire0 hparsed0 hpay0 hfit0
    have hrec0_bytes : (rec row.val).val.map sourceByte =
        framed4 (semanticRowTag row.val) (pFn row.val) := by
      rw [r1_wire_record_ok_bytes platform row hrow14 (payloadSlice row.val) (rec row.val) hwire0,
          hpay0]
    let row1 := U8.wrapping_add row 1#u8
    have h1v : (1#u8).val = 1 := rfl
    have hrow1_val : row1.val = row.val + 1 := by
      have h := u8_wrapping_add_val' row 1#u8 (by omega)
      change (U8.wrapping_add row 1#u8).val = row.val + 1
      rw [h, h1v]
    let z0 := Semantic.step x H s row.val (semanticRowTag row.val) (pFn row.val)
    have hrecs1 : ∀ i, i < m →
        let r := U8.wrapping_add row1 (u8OfNat i)
        r1_wire.record r (payloadSlice r.val) = ok (.Ok (rec r.val)) ∧
        (∃ parsed, r1_wire.parse_record r (alloc.vec.Vec.deref (rec r.val)) = ok (.Ok parsed)) ∧
        (payloadSlice r.val).val.map sourceByte = pFn r.val := by
      intro i hi
      have heq : U8.wrapping_add row1 (u8OfNat i) = U8.wrapping_add row (u8OfNat (i + 1)) := by
        apply UScalar.eq_of_val_eq
        rw [u8_wrapping_add_val' row1 (u8OfNat i)
              (by rw [hrow1_val, u8OfNat_val' i (by omega)]; omega),
            u8_wrapping_add_val' row (u8OfNat (i + 1))
              (by rw [u8OfNat_val' (i + 1) (by omega)]; omega),
            hrow1_val, u8OfNat_val' i (by omega), u8OfNat_val' (i + 1) (by omega)]
        omega
      dsimp only
      rw [heq]
      exact hrecs (i + 1) (by omega)
    have hfit1 : bytes1.val.length +
        ((List.range m).map fun i => (rec (row1.val + i)).val.length).sum ≤ Usize.max := by
      rw [hbytes1, List.length_append, hrow1_val]
      rw [hsum_split] at hfit
      omega
    obtain ⟨bytesOut, hbytesOut, htail⟩ :=
      ih z0.state row1 bytes1 (by omega) hrecs1 hfit1
    refine ⟨bytesOut, ?_, ?_⟩
    · rw [hbytesOut, hbytes1, List.map_append, hrec0_bytes, hrow1_val, List.append_assoc,
          List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, Nat.add_zero]
      congr 2
      congr 1
      funext i
      simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · intro A cont next
      have hrowAdd : U8.wrapping_add row1 (u8OfNat m) = U8.wrapping_add row (u8OfNat (m + 1)) := by
        apply UScalar.eq_of_val_eq
        rw [u8_wrapping_add_val' row1 (u8OfNat m)
              (by rw [hrow1_val, u8OfNat_val' m (by omega)]; omega),
            u8_wrapping_add_val' row (u8OfNat (m + 1))
              (by rw [u8OfNat_val' (m + 1) (by omega)]; omega),
            hrow1_val, u8OfNat_val' m (by omega), u8OfNat_val' (m + 1) (by omega)]
        omega
      have h0 := hstep0
        (fun _ b1 t1 => semanticScalarChainProgram payloadSlice commitments m b1 t1 row1 cont next)
        next
      have h1 := htail cont next
      unfold semanticScalarChainProgram
      dsimp only at h0 h1 ⊢
      rw [h0.1, h1.1, h0.2, h1.2, hrowAdd, hrow1_val]
      simp only [rowsCode3, eval_bind, stepCode3_eval, Semantic.rows, eval, List.append_assoc,
        List.nil_append, z0, and_self]

/-! ## 2. Exact Wire-Tag Lemmas for Rows 0..14 -/

/-- `Semantic.payloads c2Root maskSum r` has tag equal to `semanticRowTag r` for every `2 ≤ r ≤ 14`. -/
theorem semantic_payloads_tag_eq (c2Root : State) (maskSum : Semantic.Q) (r : Nat)
    (hr1 : 2 ≤ r) (hr2 : r ≤ 14) :
    (Semantic.payloads c2Root maskSum r).1 = semanticRowTag r := by
  have : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨
         r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Semantic.payloads, semanticRowTag]

/-- Finding on partner `R2LS8Interface.wireFrame`: `r1_wire.record` prefixes each framed record
with `semanticRowTag r` (tag `0` for empty rows `0,1,3..13`, tag `1` for row `2`, tag `3` for row `14`),
NOT the row index `r % 256` (`1 ≠ 2`, `3 ≠ 14`). -/
theorem r1_wire_record_tag_ne_row_index :
    (semanticRowTag 2).val = 1 ∧ (semanticRowTag 14).val = 3 ∧
    (semanticRowTag 2).val ≠ 2 ∧ (semanticRowTag 14).val ≠ 14 := by
  decide

/-! ## 3. Full Stage 6 Accepted Theorem (Rows 0–1 + C2 All-Levels Tree + Rows 2–14) -/

/-- Full Stage 6 accepted equivalence for EVERY oracle `H`:
combines rows `0..1`, the C2 all-19-levels salted Merkle tree (`stage6_c2_tree_all_levels_cps_eq`),
and rows `2..14`, matching `R2LModelSemantic.semanticCode_accepted_reads` for BOTH `.1` (reads)
and `.2` (outcome), AND proving exact all-level C2 tree values, exact row-15 transcript state,
and exact `framed4` wire bytes in `bytes15`. -/
theorem stage6_accepted_full_eq (platform : I1.PlatformWord64) (H : Hash) (x : Public)
    (a : Nat) (c : Coins) (store : Store) (r : Ready) (semStart : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (raw hs : List Semantic.Q)
    (hhelp : let z0 := (eval H (stepCode3 x semStart 0 0 [])).2
             let z1 := (eval H (stepCode3 x z0.state 1 0 [])).2
             helper z0.value z1.value = .ok raw)
    (hpad : pad raw = .ok hs)
    (hlen : hs.length = 1024)
    (hsum : Semantic.sum hs = Semantic.zero)
    (lanes2 : Slice Usize) (words2 : Slice host_commitment.Word)
    (hlenLanes2 : lanes2.val.length = 2) (hwlen2 : 2 ≤ words2.val.length)
    (hsec_lane2 : ∀ j, j < 2 → 26 ≤ lanes2.val[j]!.val)
    (hsec_word2 : ∀ j, j < 2 → ∃ v : alloc.vec.Vec aspis_core.field.QM31,
      words2.val[j]! = .Secure v ∧ 2 ^ 20 ≤ v.val.length)
    (salts2 : host_commitment.PrivateSalts)
    (hmodel2 :
      let d2 := Semantic.c2Input a r hs (fun _ => enc (restrictReady r))
      ∀ u, u < 2 ^ 18 → fibreModelBytes words2 lanes2 u = d2.payload u)
    (hsalt2 :
      let d2 := Semantic.c2Input a r hs (fun _ => enc (restrictReady r))
      PrivateSaltsMatchesModel salts2 d2)
    (initLeaves2 : alloc.vec.Vec (Array U8 32#usize)) (hinitLen2 : initLeaves2.val.length = 2 ^ 18)
    (bytes0 : alloc.vec.Vec U8) (commitments1 commitments2 : prover.Backend Hash)
    (payloadSlice : Nat → Slice U8) (rec : Nat → alloc.vec.Vec U8)
    (hrecs01 : ∀ i, i < 2 →
      let row := U8.wrapping_add 0#u8 (u8OfNat i)
      r1_wire.record row (payloadSlice row.val) = ok (.Ok (rec row.val)) ∧
      (∃ parsed, r1_wire.parse_record row (alloc.vec.Vec.deref (rec row.val)) = ok (.Ok parsed)) ∧
      (payloadSlice row.val).val.map sourceByte = [])
    (hrecs214 :
      let d2 := Semantic.c2Input a r hs (fun _ => enc (restrictReady r))
      let c2Root := Semantic.root x H d2 18
      let maskSum := mask (restrictReady r) hs
      ∀ i, i < 13 →
        let row := U8.wrapping_add 2#u8 (u8OfNat i)
        r1_wire.record row (payloadSlice row.val) = ok (.Ok (rec row.val)) ∧
        (∃ parsed, r1_wire.parse_record row (alloc.vec.Vec.deref (rec row.val)) = ok (.Ok parsed)) ∧
        (payloadSlice row.val).val.map sourceByte = (Semantic.payloads c2Root maskSum row.val).2)
    (hfit_all :
      bytes0.val.length +
        ((List.range 2).map fun i => (rec i).val.length).sum +
        ((List.range 13).map fun i => (rec (2 + i)).val.length).sum ≤ Usize.max) :
    let d2 := Semantic.c2Input a r hs (fun _ => enc (restrictReady r))
    let c2Root := Semantic.root x H d2 18
    let maskSum := mask (restrictReady r) hs
    let z0 := Semantic.step x H semStart 0 0 []
    let z1 := Semantic.step x H z0.state 1 0 []
    let z14 := Semantic.rows x H (Semantic.payloads c2Root maskSum) 2 13 z1.state
    let dm2 := alloc.vec.Vec.deref_mut initLeaves2
    ∃ (tree2 : multiproof.BinaryTree) (bytes15 : alloc.vec.Vec U8),
      tree2.levels.val.length = 19 ∧
      (∀ lv, lv < 19 → (tree2.levels.val[lv]!).val.length = 2 ^ (18 - lv)) ∧
      (∀ lv, lv < 19 → ∀ j, j < 2 ^ (18 - lv) →
        (tree2.levels.val[lv]!).val[j]! =
          sourceState (iterNodeRow x H (PModel.leafWord x (Semantic.c2Hash H) d2) lv j)) ∧
      (tree2.levels.val[18]!).val = [sourceState c2Root] ∧
      bytes15.val.map sourceByte =
        bytes0.val.map sourceByte ++
        framed4 0 [] ++ framed4 0 [] ++
        ((List.range 13).flatMap fun i =>
          framed4 (semanticRowTag (2 + i)) (Semantic.payloads c2Root maskSum (2 + i)).2) ∧
      ∀ {A : Type}
        (cont : multiproof.BinaryTree → alloc.vec.Vec U8 → r1_wire.SemanticTranscript Hash →
          Program Bytes State (Result A))
        (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
          prover.Backend Hash → Program Bytes State (Result A)),
        let tr15 : r1_wire.SemanticTranscript Hash :=
          { state := sourceState z14.state, hash := H, next_row := 15#u8 }
        let prog :=
          semanticScalarChainProgram payloadSlice commitments1 2 bytes0
            { state := sourceState semStart, hash := H, next_row := 0#u8 } 0#u8
            (fun bytes2 tr2 =>
              saltedLeavesProgram 241#u8 lanes2 words2 salts2 dm2.1 fun leafSlice =>
                binaryTreeNewProgram (dm2.2 leafSlice) fun treeOpt =>
                  match treeOpt with
                  | none => next (.Err r1_wire.Error.Public, commitments1)
                  | some tr =>
                    semanticScalarChainProgram payloadSlice commitments2 13 bytes2 tr2 2#u8
                      (fun bytes15' tr15' => cont tr bytes15' tr15') next)
            next
        (eval H prog).1 =
          (eval H (semanticCode x a c store r semStart prior helper pad enc mask)).1 ++
            (eval H (cont tree2 bytes15 tr15)).1 ∧
        (eval H prog).2 = (eval H (cont tree2 bytes15 tr15)).2 := by
  dsimp only
  let d2 := Semantic.c2Input a r hs (fun _ => enc (restrictReady r))
  let c2Root := Semantic.root x H d2 18
  let maskSum := mask (restrictReady r) hs
  let z0 := Semantic.step x H semStart 0 0 []
  let z1 := Semantic.step x H z0.state 1 0 []
  let dm2 := alloc.vec.Vec.deref_mut initLeaves2
  have hsemAcc := semanticCode_accepted_reads x H a c store r semStart prior helper pad enc mask
    raw hs hhelp hpad hlen hsum
  have h01fit : bytes0.val.length + ((List.range 2).map fun i => (rec ((0#u8).val + i)).val.length).sum ≤ Usize.max := by
    change bytes0.val.length + ((List.range 2).map fun i => (rec (0 + i)).val.length).sum ≤ Usize.max
    simp only [Nat.zero_add]; omega
  obtain ⟨bytes2, hbytes2, hchain01⟩ :=
    stage6_scalar_rows_chain_eq platform H x payloadSlice rec (fun _ => []) commitments1
      2 semStart 0#u8 bytes0 (by decide) hrecs01 h01fit
  obtain ⟨tree2, hlen2, hallLen2, hallRow2, hroot2, hc2_cps⟩ :=
    stage6_c2_tree_all_levels_cps_eq platform H x lanes2 words2 hlenLanes2 hwlen2 hsec_lane2
      hsec_word2 salts2 d2 hmodel2 hsalt2 initLeaves2 hinitLen2
  have hbytes2_len : bytes2.val.length =
      bytes0.val.length + ((List.range 2).map fun i => (rec i).val.length).sum := by
    have hmap := congrArg List.length hbytes2
    simp only [List.length_map, List.length_append] at hmap
    have h0v : (0#u8).val = 0 := rfl
    have h1v : (1#u8).val = 1 := rfl
    have hlen_r0 : (rec 0).val.length = (framed4 (semanticRowTag 0) []).length := by
      have h0 := (hrecs01 0 (by omega))
      have hr0 : U8.wrapping_add 0#u8 (u8OfNat 0) = 0#u8 := by decide
      rw [hr0] at h0
      simp only [h0v] at h0
      have hb := r1_wire_record_ok_bytes platform 0#u8 (by decide) (payloadSlice 0) (rec 0) h0.1
      simp only [h0v, h0.2.2] at hb
      have hl := congrArg List.length hb
      simpa using hl
    have hlen_r1 : (rec 1).val.length = (framed4 (semanticRowTag 1) []).length := by
      have h1 := (hrecs01 1 (by omega))
      have hr1 : U8.wrapping_add 0#u8 (u8OfNat 1) = 1#u8 := by decide
      rw [hr1] at h1
      simp only [h1v] at h1
      have hb := r1_wire_record_ok_bytes platform 1#u8 (by decide) (payloadSlice 1) (rec 1) h1.1
      simp only [h1v, h1.2.2] at hb
      have hl := congrArg List.length hb
      simpa using hl
    rw [hmap]
    simp only [List.range_succ, List.range_zero, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, List.length_append, List.length_nil, h0v,
      Nat.zero_add, Nat.add_zero, hlen_r0, hlen_r1]
  have h214fit : bytes2.val.length +
      ((List.range 13).map fun i => (rec ((2#u8).val + i)).val.length).sum ≤ Usize.max := by
    rw [hbytes2_len]
    exact hfit_all
  obtain ⟨bytes15, hbytes15, hchain214⟩ :=
    stage6_scalar_rows_chain_eq platform H x payloadSlice rec
      (fun r' => (Semantic.payloads c2Root maskSum r').2) commitments2
      13 z1.state 2#u8 bytes2 (by decide) hrecs214 h214fit
  have hrows214_eq : ∀ (n' : Nat) (st : State) (start : Nat),
      2 ≤ start → start + n' ≤ 15 →
      rowsCode3 x (fun r' => (semanticRowTag r', (Semantic.payloads c2Root maskSum r').2)) start n' st =
        rowsCode3 x (Semantic.payloads c2Root maskSum) start n' st ∧
      (Semantic.rows x H (fun r' => (semanticRowTag r', (Semantic.payloads c2Root maskSum r').2)) start n' st).state =
        (Semantic.rows x H (Semantic.payloads c2Root maskSum) start n' st).state := by
    intro n'
    induction n' with
    | zero => intro _ _ _ _; exact ⟨rfl, rfl⟩
    | succ m' ih' =>
      intro st start hs1 hs2
      have htag := semantic_payloads_tag_eq c2Root maskSum start hs1 (by omega)
      have hstep_eq : Semantic.step x H st start (semanticRowTag start)
            (Semantic.payloads c2Root maskSum start).2 =
          Semantic.step x H st start (Semantic.payloads c2Root maskSum start).1
            (Semantic.payloads c2Root maskSum start).2 := by
        rw [htag]
      have hcode_eq : stepCode3 x st start (semanticRowTag start)
            (Semantic.payloads c2Root maskSum start).2 =
          stepCode3 x st start (Semantic.payloads c2Root maskSum start).1
            (Semantic.payloads c2Root maskSum start).2 := by
        rw [htag]
      have hrec := ih' (Semantic.step x H st start (Semantic.payloads c2Root maskSum start).1
          (Semantic.payloads c2Root maskSum start).2).state (start + 1) (by omega) (by omega)
      constructor
      · unfold rowsCode3
        rw [hcode_eq]
        congr 1
        funext u
        rw [(ih' u.state (start + 1) (by omega) (by omega)).1]
      · simp only [Semantic.rows, hstep_eq]
        exact hrec.2
  have h214_both := hrows214_eq 13 z1.state 2 (by omega) (by omega)
  have htag0 : semanticRowTag 0 = 0 := by decide
  have htag1 : semanticRowTag 1 = 0 := by decide
  have h01_state : (Semantic.rows x H (fun r' => (semanticRowTag r', ([] : Bytes))) 0 2 semStart).state =
      z1.state := by
    simp [Semantic.rows, htag0, htag1, z0, z1]
  have h01_reads :
      (eval H (rowsCode3 x (fun r' => (semanticRowTag r', ([] : Bytes))) 0 2 semStart)).1 =
        (eval H (stepCode3 x semStart 0 0 [])).1 ++
        (eval H (stepCode3 x z0.state 1 0 [])).1 := by
    simp [rowsCode3, eval_bind, stepCode3_eval, htag0, htag1, eval, z0]
  have hc2root_eval : (eval H (c2Code3 x d2 18)).2.1 = c2Root := by
    rw [c2Code3_eval]
  have htr2_row : U8.wrapping_add 0#u8 (u8OfNat 2) = 2#u8 := by decide
  have htr15_row : U8.wrapping_add 2#u8 (u8OfNat 13) = 15#u8 := by decide
  refine ⟨tree2, bytes15, hlen2, hallLen2, hallRow2, hroot2, ?_, ?_⟩
  · rw [hbytes15, hbytes2]
    simp only [List.range_succ, List.range_zero, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Nat.zero_add, htag0, htag1, List.append_assoc]
    rfl
  · intro A cont next
    have h01 := hchain01
      (fun b2 t2 =>
        saltedLeavesProgram 241#u8 lanes2 words2 salts2 dm2.1 fun leafSlice =>
          binaryTreeNewProgram (dm2.2 leafSlice) fun treeOpt =>
            match treeOpt with
            | none => next (.Err r1_wire.Error.Public, commitments1)
            | some tr =>
              semanticScalarChainProgram payloadSlice commitments2 13 b2 t2 2#u8
                (fun b15 t15 => cont tr b15 t15) next)
      next
    have hc2 := hc2_cps (fun treeOpt =>
      match treeOpt with
      | none => next (.Err r1_wire.Error.Public, commitments1)
      | some tr =>
        semanticScalarChainProgram payloadSlice commitments2 13 bytes2
          { state := sourceState z1.state, hash := H, next_row := 2#u8 } 2#u8
          (fun b15 t15 => cont tr b15 t15) next)
    have h214 := hchain214 (fun b15 t15 => cont tree2 b15 t15) next
    dsimp only at h01 hc2 h214 ⊢
    rw [show (0#u8).val = 0 from rfl, h01_state, htr2_row] at h01
    rw [show (2#u8).val = 2 from rfl, h214_both.2, htr15_row] at h214
    constructor
    · have hz0 : (eval H (stepCode3 x semStart 0 0 [])).2 = z0 :=
        congrArg Prod.snd (stepCode3_eval x H semStart 0 0 [])
      have hz1 : (eval H (stepCode3 x z0.state 1 0 [])).2 = z1 :=
        congrArg Prod.snd (stepCode3_eval x H z0.state 1 0 [])
      rw [h01.1, hc2.1, h214.1, h01_reads, h214_both.1, hsemAcc.1, hc2root_eval, hz0, hz1]
      simp only [List.append_assoc]
      rfl
    · rw [h01.2, hc2.2, h214.2]

#print axioms stage6_scalar_rows_chain_eq
#print axioms semantic_payloads_tag_eq
#print axioms r1_wire_record_tag_ne_row_index
#print axioms stage6_accepted_full_eq

end PTOP.R2L.S57
end
