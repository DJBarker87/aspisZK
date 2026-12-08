import AspisRRIdxFinalCompiled
import AspisRRAuxFastDec

/-! Step (3) of job ix3: Final averaged-public compiled-schedule redirect-resistance theorem
with arbitrary public side data `aux : I → Aux`, the attempt index (`WireI`), functional
model call `Fmodel`, uniform wallet nonces (`walletMu`, `walletNu`), gate-free `OwnCampaign`,
real Rust verifier (`rustVerdict`), and concrete fast randomised decoder `extFast`.

The permutation `s : Equiv.Perm State` is independent of the drawn instance `i ~ Phi`
(`permMean` stands outside `tableLawExp Phi`); `camp`, `own`, `rest`, and the witness
adversary `A` depend on `(public list, aux)` and `s` only. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRIdxFinal

open Classical V1Close
open scoped BigOperators
open CompPoly CompPoly.GuruswamiSudan
open AspisWideTower
open PTOP.R2L PTOP.Satisfier
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.OracleResampling (mean)
open HonestCall HonestCall.Rev2
open ManySpend ManySpend.FiniteLaw ManySpend.PublicProvider ManySpend.PublicCampaign ManySpend.PublicSampler
open ManySpend.AdaptivePublic ManySpend.OnePayment ManySpend.OnePayment.AllPay
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl
open ManySpend.RrFinalM2 ManySpend.RrFix
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealCoupling
open AspisRR.RealKSBridge AspisRR.BlitzEvent AspisRR.BlitzBoundary
open AspisRR.TableEnv AspisRREnv
open AspisRR.RustGame AspisRRRustCtx AspisRR.RustJoin AspisRROwnFree AspisWX AspisRRRustMass
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)
open AspisBlitzRustConvW5 (rustVerdict)
open AspisRRAvgDom AspisRRFastDec AspisRRAux
open AspisRRIdxGame AspisRRIdxLaw

attribute [local irreducible] Finset.univ Fintype.card

private abbrev RplWire := ManySpend2.AspisPublication.Publication

section TableLawExpLemmas

theorem permMean_mul {α : Type} [Fintype α] (w : ℚ) (f : Equiv.Perm α → ℚ) :
    permMean (fun s => w * f s) = w * permMean f := by
  unfold permMean
  rw [← Finset.mul_sum, mul_div_assoc]

private theorem list_sum_map_le_weighted {T : Type} :
    ∀ (l : List (T × ℚ)) (f g : T → ℚ),
      (∀ z ∈ l, 0 ≤ z.2) →
      (∀ x ∈ l.map Prod.fst, f x ≤ g x) →
      (l.map (fun p => p.2 * f p.1)).sum ≤ (l.map (fun p => p.2 * g p.1)).sum
  | [], _, _, _, _ => le_refl 0
  | (a, w) :: tl, f, g, hnn, hle => by
      simp only [List.map_cons, List.sum_cons]
      have hw : 0 ≤ w := hnn (a, w) (List.mem_cons_self ..)
      have ha : f a ≤ g a := hle a (by simp)
      exact add_le_add (mul_le_mul_of_nonneg_left ha hw)
        (list_sum_map_le_weighted tl f g
          (fun z hz => hnn z (List.mem_cons_of_mem _ hz))
          (fun x hx => hle x (by simp [hx])))

theorem tableLawExp_mono {T : Type} (Phi : HonestCall.Law T) {f g : T → ℚ}
    (h : ∀ i ∈ Phi.weights.map Prod.fst, f i ≤ g i) :
    tableLawExp Phi f ≤ tableLawExp Phi g :=
  list_sum_map_le_weighted Phi.weights f g Phi.nonnegative h

private theorem list_sum_map_add_const {T : Type} :
    ∀ (l : List (T × ℚ)) (f : T → ℚ) (c : ℚ),
      (l.map (fun p => p.2 * (f p.1 + c))).sum =
      (l.map (fun p => p.2 * f p.1)).sum + (l.map Prod.snd).sum * c
  | [], _, _ => by simp
  | (a, w) :: tl, f, c => by
      simp only [List.map_cons, List.sum_cons]
      rw [list_sum_map_add_const tl f c]
      ring

theorem tableLawExp_add_const {T : Type} (Phi : HonestCall.Law T) (f : T → ℚ) (c : ℚ) :
    tableLawExp Phi (fun i => f i + c) = tableLawExp Phi f + c := by
  unfold tableLawExp
  rw [list_sum_map_add_const, Phi.normalized, one_mul]

private theorem list_sum_map_permMean {T α : Type} [Fintype α] :
    ∀ (l : List (T × ℚ)) (F : T → Equiv.Perm α → ℚ),
      (l.map (fun p => p.2 * permMean (F p.1))).sum =
      permMean (fun s => (l.map (fun p => p.2 * F p.1 s)).sum)
  | [], _ => by
      simp only [List.map_nil, List.sum_nil]
      exact (permMean_const 0).symm
  | (a, w) :: tl, F => by
      simp only [List.map_cons, List.sum_cons]
      rw [list_sum_map_permMean tl F, ← permMean_mul, ← permMean_add]

theorem tableLawExp_permMean_comm {T α : Type} [Fintype α]
    (Phi : HonestCall.Law T) (F : T → Equiv.Perm α → ℚ) :
    tableLawExp Phi (fun i => permMean (F i)) =
    permMean (fun s => tableLawExp Phi (fun i => F i s)) :=
  list_sum_map_permMean Phi.weights F

end TableLawExpLemmas

section RetagPublicData

theorem publicSchedule_retagSchedule (s : Equiv.Perm State) (schedule : List CompiledPayment) :
    publicSchedule (retagSchedule s schedule) = publicSchedule schedule := by
  unfold publicSchedule retagSchedule
  rw [List.map_map]
  rfl

private theorem pdOfCompiled_retag {I : Type}
    (s : Equiv.Perm State) (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length) :
    let sched_s : I → List CompiledPayment := fun i => retagSchedule s (sched i)
    let hnonempty_s : ∀ i : I, 0 < (sched_s i).length := fun i => by
      simpa [sched_s, retagSchedule_length] using hnonempty i
    pdOfCompiled sched_s hnonempty_s = pdOfCompiled sched hnonempty := by
  funext i
  apply Subtype.ext
  exact publicSchedule_retagSchedule s (sched i)

private theorem witOfCompiled_retag_heq {I : Type}
    (s : Equiv.Perm State) (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length) :
    let sched_s : I → List CompiledPayment := fun i => retagSchedule s (sched i)
    let hnonempty_s : ∀ i : I, 0 < (sched_s i).length := fun i => by
      simpa [sched_s, retagSchedule_length] using hnonempty i
    HEq (witOfCompiled sched_s hnonempty_s) (witOfCompiled sched hnonempty) := by
  dsimp only
  have hpd := pdOfCompiled_retag s sched hnonempty
  refine Function.hfunext rfl (fun i1 i2 hi => ?_)
  subst hi
  refine Function.hfunext (congrArg (fun p => Fin (p i1).1.length) hpd) (fun j1 j2 hj => ?_)
  have hval : j1.val = j2.val := by
    have h1 : ∀ {n m : Nat} (h : n = m) (a : Fin n) (b : Fin m), HEq a b → a.val = b.val := by
      intro n m h a b hab
      subst h
      cases hab
      rfl
    exact h1 (congrArg (fun p => (p i1).1.length) hpd) j1 j2 hj
  apply heq_of_eq
  unfold witOfCompiled
  have hj2 : j2.val < (sched i1).length := by
    simpa [pdOfCompiled, publicSchedule_length] using j2.isLt
  have hrow := compiledRows_retagSchedule s (sched i1) ⟨j2.val, hj2⟩
  have hfin : (⟨j1.val, by simpa [pdOfCompiled, publicSchedule_length] using j1.isLt⟩ :
      Fin (retagSchedule s (sched i1)).length) =
      ⟨j2.val, by rw [retagSchedule_length]; exact hj2⟩ :=
    Fin.ext hval
  rw [hfin, hrow]

private theorem walOfCompiled_retag_heq {I : Type}
    (s : Equiv.Perm State) (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length) :
    let sched_s : I → List CompiledPayment := fun i => retagSchedule s (sched i)
    let hnonempty_s : ∀ i : I, 0 < (sched_s i).length := fun i => by
      simpa [sched_s, retagSchedule_length] using hnonempty i
    HEq (walOfCompiled sched_s hnonempty_s) (walOfCompiled sched hnonempty) := by
  dsimp only
  have hpd := pdOfCompiled_retag s sched hnonempty
  refine Function.hfunext rfl (fun i1 i2 hi => ?_)
  subst hi
  refine Function.hfunext (congrArg (fun p => Fin (p i1).1.length) hpd) (fun j1 j2 hj => ?_)
  have hval : j1.val = j2.val := by
    have h1 : ∀ {n m : Nat} (h : n = m) (a : Fin n) (b : Fin m), HEq a b → a.val = b.val := by
      intro n m h a b hab
      subst h
      cases hab
      rfl
    exact h1 (congrArg (fun p => (p i1).1.length) hpd) j1 j2 hj
  apply heq_of_eq
  unfold walOfCompiled
  have hj2 : j2.val < (sched i1).length := by
    simpa [pdOfCompiled, publicSchedule_length] using j2.isLt
  have hrow := compiledRows_retagSchedule s (sched i1) ⟨j2.val, hj2⟩
  have hfin : (⟨j1.val, by simpa [pdOfCompiled, publicSchedule_length] using j1.isLt⟩ :
      Fin (retagSchedule s (sched i1)).length) =
      ⟨j2.val, by rw [retagSchedule_length]; exact hj2⟩ :=
    Fin.ext hval
  rw [hfin, hrow]

private theorem transport_pd_wit_wal_prop
    {I : Type}
    (P : ∀ (pd : I → NonemptyPublicSchedule),
         (∀ i, Fin (pd i).1.length → ManySpend.Witness F) →
         (∀ i, Fin (pd i).1.length → WalletStore) → Prop)
    (G : ∀ (pd : I → NonemptyPublicSchedule)
         (wit : ∀ i, Fin (pd i).1.length → ManySpend.Witness F)
         (wal : ∀ i, Fin (pd i).1.length → WalletStore),
         P pd wit wal → Prop)
    (pd1 pd2 : I → NonemptyPublicSchedule)
    (wit1 : ∀ i, Fin (pd1 i).1.length → ManySpend.Witness F)
    (wit2 : ∀ i, Fin (pd2 i).1.length → ManySpend.Witness F)
    (wal1 : ∀ i, Fin (pd1 i).1.length → WalletStore)
    (wal2 : ∀ i, Fin (pd2 i).1.length → WalletStore)
    (p1 : P pd1 wit1 wal1) (p2 : P pd2 wit2 wal2)
    (hpd : pd1 = pd2)
    (hwit : HEq wit1 wit2)
    (hwal : HEq wal1 wal2)
    (hG : G pd1 wit1 wal1 p1) :
    G pd2 wit2 wal2 p2 := by
  subst hpd
  cases hwit
  cases hwal
  exact hG

private theorem retagSchedule_distinct (s : Equiv.Perm State) (schedule : List CompiledPayment)
    (hdistinct : Function.Injective (fun j => (compiledRows schedule j).publicInput)) :
    Function.Injective (fun j => (compiledRows (retagSchedule s schedule) j).publicInput) := by
  intro j1 j2 hj
  have h1 : j1.val < schedule.length := by rw [← retagSchedule_length s schedule]; exact j1.isLt
  have h2 : j2.val < schedule.length := by rw [← retagSchedule_length s schedule]; exact j2.isLt
  have hr1 := compiledRows_retagSchedule s schedule ⟨j1.val, h1⟩
  have hr2 := compiledRows_retagSchedule s schedule ⟨j2.val, h2⟩
  have hpub : (compiledRows schedule ⟨j1.val, h1⟩).publicInput =
      (compiledRows schedule ⟨j2.val, h2⟩).publicInput := by
    rw [← hr1, ← hr2]; exact hj
  exact Fin.ext (congrArg (fun x : Fin schedule.length => x.val) (hdistinct hpub))

private theorem retagSchedule_returned (s : Equiv.Perm State) (schedule : List CompiledPayment)
    (hret : ∀ j : Fin schedule.length, I3.CompileReturn32 schedule[j].payment schedule[j].compiled)
    (j : Fin (retagSchedule s schedule).length) :
    I3.CompileReturn32 (retagSchedule s schedule)[j].payment (retagSchedule s schedule)[j].compiled := by
  have hj : j.val < schedule.length := by rw [← retagSchedule_length s schedule]; exact j.isLt
  have hget : (retagSchedule s schedule)[j] = retagPayment s schedule[j.val] :=
    List.getElem_map (f := retagPayment s) (l := schedule) (i := j.val) (h := j.isLt)
  rw [hget]
  exact hret ⟨j.val, hj⟩

private theorem retagSchedule_wt (s : Equiv.Perm State) (schedule : List CompiledPayment)
    (hwt : ∀ (j : Fin schedule.length) material key, schedule[j].effects.allocateWeights material key = true)
    (j : Fin (retagSchedule s schedule).length) (material : OpeningMaterial21) (key : E5) :
    (retagSchedule s schedule)[j].effects.allocateWeights material key = true := by
  have hj : j.val < schedule.length := by rw [← retagSchedule_length s schedule]; exact j.isLt
  have hget : (retagSchedule s schedule)[j] = retagPayment s schedule[j.val] :=
    List.getElem_map (f := retagPayment s) (l := schedule) (i := j.val) (h := j.isLt)
  rw [hget]
  exact hwt ⟨j.val, hj⟩ material key

private theorem retagSchedule_et (s : Equiv.Perm State) (schedule : List CompiledPayment)
    (het : ∀ (j : Fin schedule.length) query, schedule[j].effects.allocateEvaluation query = true)
    (j : Fin (retagSchedule s schedule).length) (query : Vector5 256) :
    (retagSchedule s schedule)[j].effects.allocateEvaluation query = true := by
  have hj : j.val < schedule.length := by rw [← retagSchedule_length s schedule]; exact j.isLt
  have hget : (retagSchedule s schedule)[j] = retagPayment s schedule[j.val] :=
    List.getElem_map (f := retagPayment s) (l := schedule) (i := j.val) (h := j.isLt)
  rw [hget]
  exact het ⟨j.val, hj⟩ query

private theorem retagSchedule_mu (s : Equiv.Perm State) (schedule : List CompiledPayment)
    (j : Fin (retagSchedule s schedule).length) :
    (retagSchedule s schedule)[j].effects.mu = muTag s walletNu := by
  have hj : j.val < schedule.length := by rw [← retagSchedule_length s schedule]; exact j.isLt
  have hget : (retagSchedule s schedule)[j] = retagPayment s schedule[j.val] :=
    List.getElem_map (f := retagPayment s) (l := schedule) (i := j.val) (h := j.isLt)
  rw [hget]; rfl

private theorem retagSchedule_nu (s : Equiv.Perm State) (schedule : List CompiledPayment)
    (j : Fin (retagSchedule s schedule).length) :
    (retagSchedule s schedule)[j].effects.nu = nuTag s walletNu := by
  have hj : j.val < schedule.length := by rw [← retagSchedule_length s schedule]; exact j.isLt
  have hget : (retagSchedule s schedule)[j] = retagPayment s schedule[j.val] :=
    List.getElem_map (f := retagPayment s) (l := schedule) (i := j.val) (h := j.isLt)
  rw [hget]; rfl

private theorem retagSchedule_guards (s : Equiv.Perm State) (schedule : List CompiledPayment)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (hguards : ∀ j : Fin schedule.length,
      schedule[j].effects.earlyGuard = earlyGuard ∧
      schedule[j].effects.traceGuard = traceGuard ∧
      schedule[j].effects.guard4 = guard4)
    (j : Fin (retagSchedule s schedule).length) :
    (retagSchedule s schedule)[j].effects.earlyGuard = earlyGuard ∧
    (retagSchedule s schedule)[j].effects.traceGuard = traceGuard ∧
    (retagSchedule s schedule)[j].effects.guard4 = guard4 := by
  have hj : j.val < schedule.length := by rw [← retagSchedule_length s schedule]; exact j.isLt
  have hget : (retagSchedule s schedule)[j] = retagPayment s schedule[j.val] :=
    List.getElem_map (f := retagPayment s) (l := schedule) (i := j.val) (h := j.isLt)
  rw [hget]
  exact hguards ⟨j.val, hj⟩

private theorem retagSchedule_ready (s : Equiv.Perm State) (schedule : List CompiledPayment)
    (readyFn : Nat → Fin 16 → Bool)
    (hready : ∀ (j : Fin schedule.length) (t : Nat), (schedule[j].effects.data t).available = readyFn t)
    (j : Fin (retagSchedule s schedule).length) (t : Nat) :
    ((retagSchedule s schedule)[j].effects.data t).available = readyFn t := by
  have hj : j.val < schedule.length := by rw [← retagSchedule_length s schedule]; exact j.isLt
  have hget : (retagSchedule s schedule)[j] = retagPayment s schedule[j.val] :=
    List.getElem_map (f := retagPayment s) (l := schedule) (i := j.val) (h := j.isLt)
  rw [hget]
  exact hready ⟨j.val, hj⟩ t

end RetagPublicData

section AvgIdxFinal

private abbrev avgRowsAux {I Aux : Type}
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (readyFn : Nat → Fin 16 → Bool) (aux : I → Aux)
    (pd : I → NonemptyPublicSchedule)
    (wit : ∀ i, Fin (pd i).1.length → ManySpend.Witness F)
    (wal : ∀ i, Fin (pd i).1.length → WalletStore)
    (i : I) :=
  avgRows (fun _ : NonemptyPublicSchedule × Aux => Compile.maskPivot)
    (fun p => p.1.1.length)
    (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1.1)
    (fun p => pubInOfSchedule p.1.1)
    (fun _ _ _ => readyFn)
    (fun _ _ => true) (fun _ => true)
    (fun k => (pd k, aux k)) wit wal i

/-- Single oracle carrier containing the `tableUnionCarrier` of `untag (tag s) camp` for every
permutation `s : Equiv.Perm State`. -/
def idxAvgCarrier
    {I W Aux : Type}
    (Phi : HonestCall.Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (aux : I → Aux)
    (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (readyFn : Nat → Fin 16 → Bool)
    (platform : I1.PlatformWord64) (reserve : I2.StdVecTryReserveExactContents)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (rest : ∀ xs : List TypedPublic, Aux →
      MultiCampaign.Rest (protOfSchedule earlyGuard traceGuard guard4 xs))
    (own : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      Program Bytes State (Reply WireI))
    (b : HonestCall.Budget)
    (camp : List TypedPublic → Aux →
      OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst,
      Function.Injective (fun j => (compiledRows (sched i) j).publicInput))
    (hreturned : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      I3.CompileReturn32 (sched i)[j].payment (sched i)[j].compiled)
    (hwt : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) material key,
      (sched i)[j].effects.allocateWeights material key = true)
    (het : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) query,
      (sched i)[j].effects.allocateEvaluation query = true)
    (hmu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.mu = walletMu)
    (hnu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.nu = walletNu)
    (hguards : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.earlyGuard = earlyGuard ∧
      (sched i)[j].effects.traceGuard = traceGuard ∧
      (sched i)[j].effects.guard4 = guard4)
    (hready : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) (t : Nat),
      ((sched i)[j].effects.data t).available = readyFn t) :
    Finset Bytes :=
  Finset.univ.biUnion (fun s : Equiv.Perm State =>
    tableUnionCarrier (Phi.weights.map Prod.fst) (fun i' =>
      if hi' : i' ∈ Phi.weights.map Prod.fst then
        let pd := pdOfCompiled sched hnonempty
        let rows := avgRowsAux earlyGuard traceGuard guard4 readyFn aux pd
          (witOfCompiled sched hnonempty) (walOfCompiled sched hnonempty) i'
        let side0 := compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
          platform reserve trailing walletMu walletNu wallet_product i'
          (hdistinct i' hi') (hreturned i' hi') (hwt i' hi') (het i' hi')
          (hmu i' hi') (hnu i' hi') (hguards i' hi') (hready i' hi')
        let side_s := sideTag side0 s
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
          (own (pd i').1 (aux i')) () (camp (pd i').1 (aux i'))
        rrTableCarrier rows
          (fixedFallback (pd i').1.length (pd i').2)
          (fixedEntry (pd i').1.length (pd i').2)
          side_s initial simInitial cost charges serialize exposed D rustParser pad
          (rest (pd i').1 (aux i')) b
          (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
            (inlineFree (fun _ _ => ()) ownTriv A_s () 0))
      else ∅))

private theorem avg_idx_pointwise_tag
    {I W Aux : Type}
    (Phi : HonestCall.Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (aux : I → Aux)
    (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (readyFn : Nat → Fin 16 → Bool)
    (platform : I1.PlatformWord64) (reserve : I2.StdVecTryReserveExactContents)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (d0 : Input)
    (rest : ∀ xs : List TypedPublic, Aux →
      MultiCampaign.Rest (protOfSchedule earlyGuard traceGuard guard4 xs))
    (own : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (camp : List TypedPublic → Aux →
      OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst,
      Function.Injective (fun j => (compiledRows (sched i) j).publicInput))
    (hreturned : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      I3.CompileReturn32 (sched i)[j].payment (sched i)[j].compiled)
    (hwt : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) material key,
      (sched i)[j].effects.allocateWeights material key = true)
    (het : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) query,
      (sched i)[j].effects.allocateEvaluation query = true)
    (hmu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.mu = walletMu)
    (hnu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.nu = walletNu)
    (hguards : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.earlyGuard = earlyGuard ∧
      (sched i)[j].effects.traceGuard = traceGuard ∧
      (sched i)[j].effects.guard4 = guard4)
    (hready : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) (t : Nat),
      ((sched i)[j].effects.data t).available = readyFn t)
    (hC : ∀ i ∈ Phi.weights.map Prod.fst,
      OwnInClass (own (publicSchedule (sched i)) (aux i)) b
        (camp (publicSchedule (sched i)) (aux i)))
    (i : I) (hi : i ∈ Phi.weights.map Prod.fst) :
    let pd := pdOfCompiled sched hnonempty
    let rows := avgRowsAux earlyGuard traceGuard guard4 readyFn aux pd
      (witOfCompiled sched hnonempty) (walOfCompiled sched hnonempty) i
    let fb := fixedFallback (pd i).1.length (pd i).2
    let en := fixedEntry (pd i).1.length (pd i).2
    let side0 := compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
      platform reserve trailing walletMu walletNu wallet_product i
      (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
      (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)
    let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
    let wallet := PublicCampaign.walletLaw walletMu walletNu wallet_product
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest (pd i).1 (aux i)) wallet
    lawB.mass (fun d => IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fmodel rows fb en serialize)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict
        (own (pd i).1 (aux i)) initial.nonces ()
        (camp (pd i).1 (aux i)) d)) ≤
    permMean (fun s : Equiv.Perm State =>
      let side_s := sideTag side0 s
      let RP_s := MultiTable.provider rows fb en side_s initial simInitial cost charges serialize exposed
      let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
      let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls
        (rest (pd i).1 (aux i)) wallet_s
      let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
        (own (pd i).1 (aux i)) () (camp (pd i).1 (aux i))
      lawB_s.mass (fun d => RedirectContract RP_s.base realSourceParser
        (ownRealLog RP_s.base (fun _ _ => ()) (pubOf d0) rustVerdict ownTriv () A_s d))) +
    errIdx b.calls := by
  dsimp only
  let pd := pdOfCompiled sched hnonempty
  let rows := avgRowsAux earlyGuard traceGuard guard4 readyFn aux pd
    (witOfCompiled sched hnonempty) (walOfCompiled sched hnonempty) i
  let fb := fixedFallback (pd i).1.length (pd i).2
  let en := fixedEntry (pd i).1.length (pd i).2
  let side0 := compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
    platform reserve trailing walletMu walletNu wallet_product i
    (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
    (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)
  let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
  let Ev : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows) → Prop :=
    fun d => IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fmodel rows fb en serialize)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict
        (own (pd i).1 (aux i)) initial.nonces ()
        (camp (pd i).1 (aux i)) d)
  have hCi : OwnInClass (own (pd i).1 (aux i)) b (camp (pd i).1 (aux i)) := hC i hi
  have hEv : ∀ d1 d2 : HonestCall.Draw Unit Bytes State (MultiRpl.Seed (MultiTable.protocols rows)),
      d1.oracle = d2.oracle →
      d1.ownCoins = d2.ownCoins →
      (∀ t : Fin b.calls, (d1.samplerCoins t.val).realCoins = (d2.samplerCoins t.val).realCoins) →
      (∀ t : Fin b.calls, (d1.codeCoins t.val).realCoins = (d2.codeCoins t.val).realCoins) →
      (Ev d1 ↔ Ev d2) :=
    fun d1 d2 hor _ hrc _ =>
      fnLog_idxRedirectContract_iff_of_realCoins RP.base.publicOf RP.base.allowed
        RP.base.allowedDecidable (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fmodel rows fb en serialize) (fun _ _ => ()) (pubOfIdx d0) rustVerdict
        (own (pd i).1 (aux i)) realSourceParser initial.nonces () b
        (camp (pd i).1 (aux i)) hCi d1 d2 hor hrc
  have hstep1 := lawInd_mass_wallet_le_permMean_tag (MultiTable.protocols rows) dom b.calls
    (rest (pd i).1 (aux i)) Ev hEv
  have htagEq : ∀ s : Equiv.Perm State,
      (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest (pd i).1 (aux i))
        (PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (wallet_keysTag s))).mass Ev =
      (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest (pd i).1 (aux i))
        (PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (sideTag side0 s).keys)).mass
        (fun d => RedirectContract
          (MultiTable.provider rows fb en (sideTag side0 s) initial simInitial cost charges serialize exposed).base
          realSourceParser
          (ownRealLog
            (MultiTable.provider rows fb en (sideTag side0 s) initial simInitial cost charges serialize exposed).base
            (fun _ _ => ()) (pubOf d0) rustVerdict ownTriv ()
            (untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
              (own (pd i).1 (aux i)) () (camp (pd i).1 (aux i))) d)) := fun s =>
    lawInd_mass_eq_of_tagged (MultiTable.protocols rows) dom b.calls (rest (pd i).1 (aux i)) s
      wallet_product Ev _ (fun d htag =>
        fnGame_redirectContract_iff_ownRealLog_untag rows fb en (sideTag side0 s) initial simInitial
          cost charges serialize exposed realSourceParser (fun x => (tag s x).val) (fun _ _ => ())
          (pubOfIdx d0) rustVerdict (own (pd i).1 (aux i)) ownTriv b (camp (pd i).1 (aux i)) hCi d htag)
  simpa only [htagEq] using hstep1

private theorem avg_idx_hdom_retag
    {I W Aux : Type}
    (Phi : HonestCall.Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (aux : I → Aux)
    (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (readyFn : Nat → Fin 16 → Bool)
    (platform : I1.PlatformWord64) (reserve : I2.StdVecTryReserveExactContents)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (rest : ∀ xs : List TypedPublic, Aux →
      MultiCampaign.Rest (protOfSchedule earlyGuard traceGuard guard4 xs))
    (own : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (camp : List TypedPublic → Aux →
      OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst,
      Function.Injective (fun j => (compiledRows (sched i) j).publicInput))
    (hreturned : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      I3.CompileReturn32 (sched i)[j].payment (sched i)[j].compiled)
    (hwt : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) material key,
      (sched i)[j].effects.allocateWeights material key = true)
    (het : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) query,
      (sched i)[j].effects.allocateEvaluation query = true)
    (hmu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.mu = walletMu)
    (hnu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.nu = walletNu)
    (hguards : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.earlyGuard = earlyGuard ∧
      (sched i)[j].effects.traceGuard = traceGuard ∧
      (sched i)[j].effects.guard4 = guard4)
    (hready : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) (t : Nat),
      ((sched i)[j].effects.data t).available = readyFn t)
    (hdom : idxAvgCarrier Phi sched hnonempty aux earlyGuard traceGuard guard4 readyFn
      platform reserve trailing initial simInitial cost charges
      serialize exposed D d0 pad rest own b camp hdistinct hreturned hwt het hmu hnu hguards hready
      ⊆ dom)
    (s : Equiv.Perm State)
    (hnonempty_s : ∀ i : I, 0 < (retagSchedule s (sched i)).length) :
    tableUnionCarrier (Phi.weights.map Prod.fst) (fun i' =>
      if hi' : i' ∈ Phi.weights.map Prod.fst then
        let pd : I → NonemptyPublicSchedule × Aux :=
          fun k => (pdOfCompiled (fun i => retagSchedule s (sched i)) hnonempty_s k, aux k)
        let rows := avgRows (fun _ : NonemptyPublicSchedule × Aux => Compile.maskPivot)
          (fun p => p.1.1.length)
          (fun p => protOfSchedule earlyGuard traceGuard guard4 p.1.1)
          (fun p => pubInOfSchedule p.1.1)
          (fun _ _ _ => readyFn)
          (fun _ _ => true) (fun _ => true)
          pd (witOfCompiled (fun i => retagSchedule s (sched i)) hnonempty_s)
          (walOfCompiled (fun i => retagSchedule s (sched i)) hnonempty_s) i'
        let side' := compiledAvgRows_side earlyGuard traceGuard guard4 readyFn
          (fun i => retagSchedule s (sched i)) hnonempty_s
          platform reserve trailing
          (muTag s walletNu) (nuTag s walletNu) (wallet_keysTag s) i'
          (retagSchedule_distinct s (sched i') (hdistinct i' hi'))
          (retagSchedule_returned s (sched i') (hreturned i' hi'))
          (retagSchedule_wt s (sched i') (hwt i' hi'))
          (retagSchedule_et s (sched i') (het i' hi'))
          (retagSchedule_mu s (sched i'))
          (retagSchedule_nu s (sched i'))
          (retagSchedule_guards s (sched i') earlyGuard traceGuard guard4 (hguards i' hi'))
          (retagSchedule_ready s (sched i') readyFn (hready i' hi'))
        rrTableCarrier rows
          (fixedFallback (pd i').1.1.length (pd i').1.2)
          (fixedEntry (pd i').1.1.length (pd i').1.2)
          side' initial simInitial cost charges serialize exposed D rustParser pad
          (rest (pd i').1.1 (pd i').2) b
          (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
            (inlineFree (fun _ _ => ()) ownTriv
              (untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
                (own (pd i').1.1 (pd i').2) () (camp (pd i').1.1 (pd i').2)) () 0))
      else ∅) ⊆ dom := by
  let SideP : ∀ (pd : I → NonemptyPublicSchedule),
      (∀ i, Fin (pd i).1.length → ManySpend.Witness F) →
      (∀ i, Fin (pd i).1.length → WalletStore) → Prop :=
    fun pd wit wal =>
      ∀ i, i ∈ Phi.weights.map Prod.fst →
        Multi.ScheduleSide
          (avgRowsAux earlyGuard traceGuard guard4 readyFn aux pd wit wal i)
          (fixedFallback (pd i).1.length (pd i).2)
          (fixedEntry (pd i).1.length (pd i).2)
          (muTag s walletNu) (nuTag s walletNu) 0
  have hside1 : SideP (pdOfCompiled (fun i => retagSchedule s (sched i)) hnonempty_s)
      (witOfCompiled (fun i => retagSchedule s (sched i)) hnonempty_s)
      (walOfCompiled (fun i => retagSchedule s (sched i)) hnonempty_s) := fun i hi =>
    compiledAvgRows_side earlyGuard traceGuard guard4 readyFn (fun i => retagSchedule s (sched i)) hnonempty_s
      platform reserve trailing
      (muTag s walletNu) (nuTag s walletNu) (wallet_keysTag s) i
      (retagSchedule_distinct s (sched i) (hdistinct i hi))
      (retagSchedule_returned s (sched i) (hreturned i hi))
      (retagSchedule_wt s (sched i) (hwt i hi))
      (retagSchedule_et s (sched i) (het i hi))
      (retagSchedule_mu s (sched i))
      (retagSchedule_nu s (sched i))
      (retagSchedule_guards s (sched i) earlyGuard traceGuard guard4 (hguards i hi))
      (retagSchedule_ready s (sched i) readyFn (hready i hi))
  have hside2 : SideP (pdOfCompiled sched hnonempty) (witOfCompiled sched hnonempty)
      (walOfCompiled sched hnonempty) := fun i hi =>
    sideTag (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
      platform reserve trailing
      walletMu walletNu wallet_product i
      (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
      (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)) s
  have hdom_s2 :
      tableUnionCarrier (Phi.weights.map Prod.fst) (fun i' =>
        if hi' : i' ∈ Phi.weights.map Prod.fst then
          let pd := pdOfCompiled sched hnonempty
          let rows := avgRowsAux earlyGuard traceGuard guard4 readyFn aux pd
            (witOfCompiled sched hnonempty) (walOfCompiled sched hnonempty) i'
          rrTableCarrier rows
            (fixedFallback (pd i').1.length (pd i').2)
            (fixedEntry (pd i').1.length (pd i').2)
            (hside2 i' hi') initial simInitial cost charges serialize exposed D rustParser pad
            (rest (pd i').1 (aux i')) b
            (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
              (inlineFree (fun _ _ => ()) ownTriv
                (untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
                  (own (pd i').1 (aux i')) () (camp (pd i').1 (aux i'))) () 0))
        else ∅) ⊆ dom := fun x hx =>
    hdom (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hx⟩)
  exact transport_pd_wit_wal_prop SideP
    (fun pd wit wal hside =>
      tableUnionCarrier (Phi.weights.map Prod.fst) (fun i' =>
        if hi' : i' ∈ Phi.weights.map Prod.fst then
          let rows := avgRowsAux earlyGuard traceGuard guard4 readyFn aux pd wit wal i'
          rrTableCarrier rows
            (fixedFallback (pd i').1.length (pd i').2)
            (fixedEntry (pd i').1.length (pd i').2)
            (hside i' hi') initial simInitial cost charges serialize exposed D rustParser pad
            (rest (pd i').1 (aux i')) b
            (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
              (inlineFree (fun _ _ => ()) ownTriv
                (untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
                  (own (pd i').1 (aux i')) () (camp (pd i').1 (aux i'))) () 0))
        else ∅) ⊆ dom)
    (pdOfCompiled sched hnonempty) (pdOfCompiled (fun i => retagSchedule s (sched i)) hnonempty_s)
    (witOfCompiled sched hnonempty) (witOfCompiled (fun i => retagSchedule s (sched i)) hnonempty_s)
    (walOfCompiled sched hnonempty) (walOfCompiled (fun i => retagSchedule s (sched i)) hnonempty_s)
    hside2 hside1
    (pdOfCompiled_retag s sched hnonempty).symm
    (witOfCompiled_retag_heq s sched hnonempty).symm
    (walOfCompiled_retag_heq s sched hnonempty).symm
    hdom_s2

private def avgIdxPerPermGoal
    {I W Aux : Type}
    (Phi : HonestCall.Law I)
    (aux : I → Aux)
    (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (readyFn : Nat → Fin 16 → Bool)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 : Input)
    (x0 : AspisRR.Public)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : ∀ xs : List TypedPublic, Aux →
      MultiCampaign.Rest (protOfSchedule earlyGuard traceGuard guard4 xs))
    (own : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (camp : List TypedPublic → Aux →
      OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (s : Equiv.Perm State)
    (pd : I → NonemptyPublicSchedule)
    (wit : ∀ i, Fin (pd i).1.length → ManySpend.Witness F)
    (wal : ∀ i, Fin (pd i).1.length → WalletStore)
    (hside : ∀ i, i ∈ Phi.weights.map Prod.fst →
      Multi.ScheduleSide
        (avgRowsAux earlyGuard traceGuard guard4 readyFn aux pd wit wal i)
        (fixedFallback (pd i).1.length (pd i).2)
        (fixedEntry (pd i).1.length (pd i).2)
        (muTag s walletNu) (nuTag s walletNu) 0) : Prop :=
  let camp' : List TypedPublic → Aux →
      Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit :=
    fun xs a => toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
      (inlineFree (fun _ _ => ()) ownTriv
        (untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) (own xs a) () (camp xs a)) () 0)
  let A : Bank.Coins → ∀ (p : NonemptyPublicSchedule × Aux),
      WAdversary Unit ManySpend.Request AspisRR.Public _ Bytes State
        (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4 p.1.1)) :=
    fun c' p =>
      if h : ∃ j : I, j ∈ Phi.weights.map Prod.fst ∧ (pd j, aux j) = p then
        let j := h.choose
        let hj : j ∈ Phi.weights.map Prod.fst := h.choose_spec.1
        let hpd : (pd j, aux j) = p := h.choose_spec.2
        (congrArg Prod.fst hpd) ▸ witnessAdversaryFirst
          (MultiRpl.provider
            (avgRowsAux earlyGuard traceGuard guard4 readyFn aux pd wit wal j)
            (fixedFallback (pd j).1.length (pd j).2)
            (fixedEntry (pd j).1.length (pd j).2)
            (hside j hj) initial simInitial cost charges serialize exposed)
          (modelEnvT (F := F)
            (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4 (pd j).1)) D rustParser)
          realSourceParser () x0 (camp' (pd j).1 (aux j))
          (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')
      else fun _ => .done []
  tableLawExp Phi (fun i =>
    if hi : i ∈ Phi.weights.map Prod.fst then
      let rows := avgRowsAux earlyGuard traceGuard guard4 readyFn aux pd wit wal i
      let RP := MultiTable.provider rows
        (fixedFallback (pd i).1.length (pd i).2)
        (fixedEntry (pd i).1.length (pd i).2)
        (hside i hi) initial simInitial cost charges serialize exposed
      let wallet := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (hside i hi).keys
      let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls
        (rest (pd i).1 (aux i)) wallet
      lawB.mass (fun d => RedirectContract RP.base realSourceParser
        (ownRealLog RP.base (fun _ _ => ()) (pubOf d0) rustVerdict ownTriv ()
          (untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
            (own (pd i).1 (aux i)) () (camp (pd i).1 (aux i))) d))
    else 0) ≤
  ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 + 1 / (2 : ℚ)^126 +
  mean (fun c' : Bank.Coins =>
    tableLawExp Phi (fun i =>
      if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := avgRowsAux earlyGuard traceGuard guard4 readyFn aux pd wit wal i
        let RPL := MultiRpl.provider rows
          (fixedFallback (pd i).1.length (pd i).2)
          (fixedEntry (pd i).1.length (pd i).2)
          (hside i hi) initial simInitial cost charges serialize exposed
        let wallet := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (hside i hi).keys
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls
          (rest (pd i).1 (aux i)) wallet
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (A c' (pd i, aux i))
      else 0))

private theorem avg_idx_per_perm_bound
    {I W Aux : Type}
    (Phi : HonestCall.Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (aux : I → Aux)
    (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (readyFn : Nat → Fin 16 → Bool)
    (platform : I1.PlatformWord64) (reserve : I2.StdVecTryReserveExactContents)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : ∀ xs : List TypedPublic, Aux →
      MultiCampaign.Rest (protOfSchedule earlyGuard traceGuard guard4 xs))
    (own : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (camp : List TypedPublic → Aux →
      OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hm : ∀ i ∈ Phi.weights.map Prod.fst, (sched i).length ≤ 2^20)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst,
      Function.Injective (fun j => (compiledRows (sched i) j).publicInput))
    (hreturned : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      I3.CompileReturn32 (sched i)[j].payment (sched i)[j].compiled)
    (hwt : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) material key,
      (sched i)[j].effects.allocateWeights material key = true)
    (het : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) query,
      (sched i)[j].effects.allocateEvaluation query = true)
    (hmu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.mu = walletMu)
    (hnu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.nu = walletNu)
    (hguards : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.earlyGuard = earlyGuard ∧
      (sched i)[j].effects.traceGuard = traceGuard ∧
      (sched i)[j].effects.guard4 = guard4)
    (hready : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) (t : Nat),
      ((sched i)[j].effects.data t).available = readyFn t)
    (hC : ∀ i ∈ Phi.weights.map Prod.fst,
      OwnInClass (own (publicSchedule (sched i)) (aux i)) b
        (camp (publicSchedule (sched i)) (aux i)))
    (hdom : idxAvgCarrier Phi sched hnonempty aux earlyGuard traceGuard guard4 readyFn
      platform reserve trailing initial simInitial cost charges
      serialize exposed D d0 pad rest own b camp hdistinct hreturned hwt het hmu hnu hguards hready
      ⊆ dom)
    (s : Equiv.Perm State) :
    avgIdxPerPermGoal Phi aux earlyGuard traceGuard guard4 readyFn
      initial simInitial cost charges serialize exposed D d0 x0 interp hok rest own b dom camp s
      (pdOfCompiled sched hnonempty) (witOfCompiled sched hnonempty) (walOfCompiled sched hnonempty)
      (fun i hi =>
        sideTag (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
          platform reserve trailing
          walletMu walletNu wallet_product i
          (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
          (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)) s) := by
  have hnonempty_s : ∀ i : I, 0 < (retagSchedule s (sched i)).length := fun i => by
    rw [retagSchedule_length]; exact hnonempty i
  have hm_s : ∀ i ∈ Phi.weights.map Prod.fst, (retagSchedule s (sched i)).length ≤ 2^20 := fun i hi => by
    rw [retagSchedule_length]; exact hm i hi
  let own_s : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → Unit →
      Program Bytes State (Reply RplWire) := fun _ _ => ownTriv
  let camp_s : List TypedPublic → Aux →
      OwnCampaign AspisRR.Public Unit ManySpend.Request RplWire EntryContext Bytes State Unit :=
    fun xs a => untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) (own xs a) () (camp xs a)
  have hC_s : ∀ i ∈ Phi.weights.map Prod.fst,
      OwnInClass (own_s (publicSchedule (retagSchedule s (sched i))) (aux i)) b
        (camp_s (publicSchedule (retagSchedule s (sched i))) (aux i)) := by
    intro i hi
    rw [publicSchedule_retagSchedule s (sched i)]
    exact untag_inClass (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
      (own (publicSchedule (sched i)) (aux i)) ownTriv b () (camp (publicSchedule (sched i)) (aux i))
      (hC i hi)
  have hdom_s1 := avg_idx_hdom_retag Phi sched hnonempty aux earlyGuard traceGuard guard4 readyFn
    platform reserve trailing initial simInitial cost charges
    serialize exposed D d0 pad rest own b dom camp hdistinct hreturned hwt het hmu hnu hguards hready
    hdom s hnonempty_s
  have hmain_s :
      avgIdxPerPermGoal Phi aux earlyGuard traceGuard guard4 readyFn
        initial simInitial cost charges serialize exposed D d0 x0 interp hok rest own b dom camp s
        (pdOfCompiled (fun i => retagSchedule s (sched i)) hnonempty_s)
        (witOfCompiled (fun i => retagSchedule s (sched i)) hnonempty_s)
        (walOfCompiled (fun i => retagSchedule s (sched i)) hnonempty_s)
        (fun i hi =>
          compiledAvgRows_side earlyGuard traceGuard guard4 readyFn (fun i => retagSchedule s (sched i)) hnonempty_s
            platform reserve trailing
            (muTag s walletNu) (nuTag s walletNu) (wallet_keysTag s) i
            (retagSchedule_distinct s (sched i) (hdistinct i hi))
            (retagSchedule_returned s (sched i) (hreturned i hi))
            (retagSchedule_wt s (sched i) (hwt i hi))
            (retagSchedule_et s (sched i) (het i hi))
            (retagSchedule_mu s (sched i))
            (retagSchedule_nu s (sched i))
            (retagSchedule_guards s (sched i) earlyGuard traceGuard guard4 (hguards i hi))
            (retagSchedule_ready s (sched i) readyFn (hready i hi))) :=
    redirect_resistance_final_averaged_public_aux_of_dom_fastDec
      Phi (fun i => retagSchedule s (sched i)) hnonempty_s aux earlyGuard traceGuard guard4 readyFn
      platform reserve trailing
      (muTag s walletNu) (nuTag s walletNu) (wallet_keysTag s)
      initial simInitial cost charges serialize exposed D d0 pad x0 interp hok
      rest own_s b dom camp_s
      ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
      hpos hw hs hc hinit hm_s
      (fun i hi => retagSchedule_distinct s (sched i) (hdistinct i hi))
      (fun i hi => retagSchedule_returned s (sched i) (hreturned i hi))
      (fun i hi => retagSchedule_wt s (sched i) (hwt i hi))
      (fun i hi => retagSchedule_et s (sched i) (het i hi))
      (fun i _ => retagSchedule_mu s (sched i))
      (fun i _ => retagSchedule_nu s (sched i))
      (fun i hi => retagSchedule_guards s (sched i) earlyGuard traceGuard guard4 (hguards i hi))
      (fun i hi => retagSchedule_ready s (sched i) readyFn (hready i hi))
      hC_s hdom_s1
  exact transport_pd_wit_wal_prop
    (fun pd wit wal =>
      ∀ i, i ∈ Phi.weights.map Prod.fst →
        Multi.ScheduleSide
          (avgRowsAux earlyGuard traceGuard guard4 readyFn aux pd wit wal i)
          (fixedFallback (pd i).1.length (pd i).2)
          (fixedEntry (pd i).1.length (pd i).2)
          (muTag s walletNu) (nuTag s walletNu) 0)
    (avgIdxPerPermGoal Phi aux earlyGuard traceGuard guard4 readyFn
      initial simInitial cost charges serialize exposed D d0 x0 interp hok rest own b dom camp s)
    (pdOfCompiled (fun i => retagSchedule s (sched i)) hnonempty_s) (pdOfCompiled sched hnonempty)
    (witOfCompiled (fun i => retagSchedule s (sched i)) hnonempty_s) (witOfCompiled sched hnonempty)
    (walOfCompiled (fun i => retagSchedule s (sched i)) hnonempty_s) (walOfCompiled sched hnonempty)
    _ _
    (pdOfCompiled_retag s sched hnonempty)
    (witOfCompiled_retag_heq s sched hnonempty)
    (walOfCompiled_retag_heq s sched hnonempty)
    hmain_s

/-- Step (3): Final averaged-public compiled-schedule redirect-resistance theorem with
arbitrary public side data `aux : I → Aux`, the attempt index (`WireI`), functional model
call `Fmodel`, uniform wallet nonces (`walletMu`, `walletNu`), gate-free `OwnCampaign`,
real Rust verifier (`rustVerdict`), and concrete fast randomised decoder `extFast`,
at any single carrier `dom` containing `idxAvgCarrier`.

The permutation `s` is independent of the drawn instance `i ~ Phi`; `camp`, `own`, `rest`,
and the witness adversary `A` depend on `(public list, aux)` and `s` only. -/
theorem redirect_resistance_idx_final_averaged_public_aux_of_dom
    {I W Aux : Type}
    (Phi : HonestCall.Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (aux : I → Aux)
    (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (readyFn : Nat → Fin 16 → Bool)
    (platform : I1.PlatformWord64) (reserve : I2.StdVecTryReserveExactContents)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : ∀ xs : List TypedPublic, Aux →
      MultiCampaign.Rest (protOfSchedule earlyGuard traceGuard guard4 xs))
    (own : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (camp : List TypedPublic → Aux →
      OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hm : ∀ i ∈ Phi.weights.map Prod.fst, (sched i).length ≤ 2^20)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst,
      Function.Injective (fun j => (compiledRows (sched i) j).publicInput))
    (hreturned : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      I3.CompileReturn32 (sched i)[j].payment (sched i)[j].compiled)
    (hwt : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) material key,
      (sched i)[j].effects.allocateWeights material key = true)
    (het : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) query,
      (sched i)[j].effects.allocateEvaluation query = true)
    (hmu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.mu = walletMu)
    (hnu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.nu = walletNu)
    (hguards : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.earlyGuard = earlyGuard ∧
      (sched i)[j].effects.traceGuard = traceGuard ∧
      (sched i)[j].effects.guard4 = guard4)
    (hready : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) (t : Nat),
      ((sched i)[j].effects.data t).available = readyFn t)
    (hC : ∀ i ∈ Phi.weights.map Prod.fst,
      OwnInClass (own (publicSchedule (sched i)) (aux i)) b
        (camp (publicSchedule (sched i)) (aux i)))
    (hdom : idxAvgCarrier Phi sched hnonempty aux earlyGuard traceGuard guard4 readyFn
      platform reserve trailing initial simInitial cost charges
      serialize exposed D d0 pad rest own b camp hdistinct hreturned hwt het hmu hnu hguards hready
      ⊆ dom) :
    let pd := pdOfCompiled sched hnonempty
    let camp' : Equiv.Perm State → List TypedPublic → Aux →
        Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit :=
      fun s xs a => toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
        (inlineFree (fun _ _ => ()) ownTriv
          (untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) (own xs a) () (camp xs a)) () 0)
    let A : Equiv.Perm State → Bank.Coins → ∀ (p : NonemptyPublicSchedule × Aux),
        WAdversary Unit ManySpend.Request AspisRR.Public _ Bytes State
          (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4 p.1.1)) :=
      fun s c' p =>
        if h : ∃ j : I, j ∈ Phi.weights.map Prod.fst ∧ (pd j, aux j) = p then
          let j := h.choose
          let hj : j ∈ Phi.weights.map Prod.fst := h.choose_spec.1
          let hpd : (pd j, aux j) = p := h.choose_spec.2
          (congrArg Prod.fst hpd) ▸ witnessAdversaryFirst
            (MultiRpl.provider
              (avgRowsAux earlyGuard traceGuard guard4 readyFn aux pd
                (witOfCompiled sched hnonempty) (walOfCompiled sched hnonempty) j)
              (fixedFallback (pd j).1.length (pd j).2)
              (fixedEntry (pd j).1.length (pd j).2)
              (sideTag (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
                platform reserve trailing walletMu walletNu wallet_product j
                (hdistinct j hj) (hreturned j hj) (hwt j hj) (het j hj)
                (hmu j hj) (hnu j hj) (hguards j hj) (hready j hj)) s)
              initial simInitial cost charges serialize exposed)
            (modelEnvT (F := F)
              (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4 (pd j).1)) D rustParser)
            realSourceParser () x0 (camp' s (pd j).1 (aux j))
            (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')
        else fun _ => .done []
    tableLawExp Phi (fun i =>
      if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := avgRowsAux earlyGuard traceGuard guard4 readyFn aux pd
          (witOfCompiled sched hnonempty) (walOfCompiled sched hnonempty) i
        let fb := fixedFallback (pd i).1.length (pd i).2
        let en := fixedEntry (pd i).1.length (pd i).2
        let side0 := compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
          platform reserve trailing walletMu walletNu wallet_product i
          (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
          (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)
        let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
        let wallet := PublicCampaign.walletLaw walletMu walletNu wallet_product
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest (pd i).1 (aux i)) wallet
        lawB.mass (fun d => IdxRedirectContract realSourceParser
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fmodel rows fb en serialize)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict
            (own (pd i).1 (aux i)) initial.nonces ()
            (camp (pd i).1 (aux i)) d))
      else 0) ≤
    ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 +
    1 / (2 : ℚ)^126 + errIdx b.calls +
    permMean (fun s : Equiv.Perm State =>
      mean (fun c' : Bank.Coins =>
        tableLawExp Phi (fun i =>
          if hi : i ∈ Phi.weights.map Prod.fst then
            let rows := avgRowsAux earlyGuard traceGuard guard4 readyFn aux pd
              (witOfCompiled sched hnonempty) (walOfCompiled sched hnonempty) i
            let side_s := sideTag (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
              platform reserve trailing walletMu walletNu wallet_product i
              (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
              (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)) s
            let RPL_s := MultiRpl.provider rows
              (fixedFallback (pd i).1.length (pd i).2) (fixedEntry (pd i).1.length (pd i).2)
              side_s initial simInitial cost charges serialize exposed
            let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
            let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls
              (rest (pd i).1 (aux i)) wallet_s
            witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s (A s c' (pd i, aux i))
          else 0))) := by
  dsimp only
  have hpt : ∀ i ∈ Phi.weights.map Prod.fst,
      (if hi : i ∈ Phi.weights.map Prod.fst then
        let pd := pdOfCompiled sched hnonempty
        let rows := avgRowsAux earlyGuard traceGuard guard4 readyFn aux pd
          (witOfCompiled sched hnonempty) (walOfCompiled sched hnonempty) i
        let fb := fixedFallback (pd i).1.length (pd i).2
        let en := fixedEntry (pd i).1.length (pd i).2
        let side0 := compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
          platform reserve trailing walletMu walletNu wallet_product i
          (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
          (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)
        let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
        let wallet := PublicCampaign.walletLaw walletMu walletNu wallet_product
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest (pd i).1 (aux i)) wallet
        lawB.mass (fun d => IdxRedirectContract realSourceParser
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fmodel rows fb en serialize)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict
            (own (pd i).1 (aux i)) initial.nonces ()
            (camp (pd i).1 (aux i)) d))
      else 0) ≤
      permMean (fun s : Equiv.Perm State =>
        if hi : i ∈ Phi.weights.map Prod.fst then
          let pd := pdOfCompiled sched hnonempty
          let rows := avgRowsAux earlyGuard traceGuard guard4 readyFn aux pd
            (witOfCompiled sched hnonempty) (walOfCompiled sched hnonempty) i
          let side_s := sideTag (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
            platform reserve trailing walletMu walletNu wallet_product i
            (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
            (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)) s
          let RP_s := MultiTable.provider rows
            (fixedFallback (pd i).1.length (pd i).2) (fixedEntry (pd i).1.length (pd i).2)
            side_s initial simInitial cost charges serialize exposed
          let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
          let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest (pd i).1 (aux i)) wallet_s
          let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
            (own (pd i).1 (aux i)) () (camp (pd i).1 (aux i))
          lawB_s.mass (fun d => RedirectContract RP_s.base realSourceParser
            (ownRealLog RP_s.base (fun _ _ => ()) (pubOf d0) rustVerdict ownTriv () A_s d))
        else 0) + errIdx b.calls := by
    intro i hi
    simp only [dite_eq_left hi]
    exact avg_idx_pointwise_tag Phi sched hnonempty aux earlyGuard traceGuard guard4 readyFn
      platform reserve trailing initial simInitial cost charges
      serialize exposed d0 rest own b dom camp hdistinct hreturned hwt het hmu hnu hguards hready
      hC i hi
  have h1 := tableLawExp_mono Phi hpt
  rw [tableLawExp_add_const, tableLawExp_permMean_comm] at h1
  have h2 := permMean_mono (fun s =>
    avg_idx_per_perm_bound Phi sched hnonempty aux earlyGuard traceGuard guard4 readyFn
      platform reserve trailing initial simInitial cost charges
      serialize exposed D d0 pad x0 interp hok rest own b dom camp
      ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
      hpos hw hs hc hinit hm hdistinct hreturned hwt het hmu hnu hguards hready hC hdom s)
  rw [permMean_add, permMean_const] at h2
  linarith

/-- Step (3) at the canonical single union carrier `idxAvgCarrier`. -/
theorem redirect_resistance_idx_final_averaged_public_aux
    {I W Aux : Type}
    (Phi : HonestCall.Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (aux : I → Aux)
    (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (readyFn : Nat → Fin 16 → Bool)
    (platform : I1.PlatformWord64) (reserve : I2.StdVecTryReserveExactContents)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : ∀ xs : List TypedPublic, Aux →
      MultiCampaign.Rest (protOfSchedule earlyGuard traceGuard guard4 xs))
    (own : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      Program Bytes State (Reply WireI))
    (b : HonestCall.Budget)
    (camp : List TypedPublic → Aux →
      OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hm : ∀ i ∈ Phi.weights.map Prod.fst, (sched i).length ≤ 2^20)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst,
      Function.Injective (fun j => (compiledRows (sched i) j).publicInput))
    (hreturned : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      I3.CompileReturn32 (sched i)[j].payment (sched i)[j].compiled)
    (hwt : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) material key,
      (sched i)[j].effects.allocateWeights material key = true)
    (het : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) query,
      (sched i)[j].effects.allocateEvaluation query = true)
    (hmu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.mu = walletMu)
    (hnu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.nu = walletNu)
    (hguards : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      (sched i)[j].effects.earlyGuard = earlyGuard ∧
      (sched i)[j].effects.traceGuard = traceGuard ∧
      (sched i)[j].effects.guard4 = guard4)
    (hready : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) (t : Nat),
      ((sched i)[j].effects.data t).available = readyFn t)
    (hC : ∀ i ∈ Phi.weights.map Prod.fst,
      OwnInClass (own (publicSchedule (sched i)) (aux i)) b
        (camp (publicSchedule (sched i)) (aux i))) :
    let dom := idxAvgCarrier Phi sched hnonempty aux earlyGuard traceGuard guard4 readyFn
      platform reserve trailing initial simInitial cost charges
      serialize exposed D d0 pad rest own b camp hdistinct hreturned hwt het hmu hnu hguards hready
    let pd := pdOfCompiled sched hnonempty
    let camp' : Equiv.Perm State → List TypedPublic → Aux →
        Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit :=
      fun s xs a => toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
        (inlineFree (fun _ _ => ()) ownTriv
          (untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) (own xs a) () (camp xs a)) () 0)
    let A : Equiv.Perm State → Bank.Coins → ∀ (p : NonemptyPublicSchedule × Aux),
        WAdversary Unit ManySpend.Request AspisRR.Public _ Bytes State
          (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4 p.1.1)) :=
      fun s c' p =>
        if h : ∃ j : I, j ∈ Phi.weights.map Prod.fst ∧ (pd j, aux j) = p then
          let j := h.choose
          let hj : j ∈ Phi.weights.map Prod.fst := h.choose_spec.1
          let hpd : (pd j, aux j) = p := h.choose_spec.2
          (congrArg Prod.fst hpd) ▸ witnessAdversaryFirst
            (MultiRpl.provider
              (avgRowsAux earlyGuard traceGuard guard4 readyFn aux pd
                (witOfCompiled sched hnonempty) (walOfCompiled sched hnonempty) j)
              (fixedFallback (pd j).1.length (pd j).2)
              (fixedEntry (pd j).1.length (pd j).2)
              (sideTag (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
                platform reserve trailing walletMu walletNu wallet_product j
                (hdistinct j hj) (hreturned j hj) (hwt j hj) (het j hj)
                (hmu j hj) (hnu j hj) (hguards j hj) (hready j hj)) s)
              initial simInitial cost charges serialize exposed)
            (modelEnvT (F := F)
              (Multi.TableSeed (protOfSchedule earlyGuard traceGuard guard4 (pd j).1)) D rustParser)
            realSourceParser () x0 (camp' s (pd j).1 (aux j))
            (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')
        else fun _ => .done []
    tableLawExp Phi (fun i =>
      if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := avgRowsAux earlyGuard traceGuard guard4 readyFn aux pd
          (witOfCompiled sched hnonempty) (walOfCompiled sched hnonempty) i
        let fb := fixedFallback (pd i).1.length (pd i).2
        let en := fixedEntry (pd i).1.length (pd i).2
        let side0 := compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
          platform reserve trailing walletMu walletNu wallet_product i
          (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
          (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)
        let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
        let wallet := PublicCampaign.walletLaw walletMu walletNu wallet_product
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest (pd i).1 (aux i)) wallet
        lawB.mass (fun d => IdxRedirectContract realSourceParser
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fmodel rows fb en serialize)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict
            (own (pd i).1 (aux i)) initial.nonces ()
            (camp (pd i).1 (aux i)) d))
      else 0) ≤
    ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 +
    1 / (2 : ℚ)^126 + errIdx b.calls +
    permMean (fun s : Equiv.Perm State =>
      mean (fun c' : Bank.Coins =>
        tableLawExp Phi (fun i =>
          if hi : i ∈ Phi.weights.map Prod.fst then
            let rows := avgRowsAux earlyGuard traceGuard guard4 readyFn aux pd
              (witOfCompiled sched hnonempty) (walOfCompiled sched hnonempty) i
            let side_s := sideTag (compiledAvgRows_side earlyGuard traceGuard guard4 readyFn sched hnonempty
              platform reserve trailing walletMu walletNu wallet_product i
              (hdistinct i hi) (hreturned i hi) (hwt i hi) (het i hi)
              (hmu i hi) (hnu i hi) (hguards i hi) (hready i hi)) s
            let RPL_s := MultiRpl.provider rows
              (fixedFallback (pd i).1.length (pd i).2) (fixedEntry (pd i).1.length (pd i).2)
              side_s initial simInitial cost charges serialize exposed
            let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
            let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls
              (rest (pd i).1 (aux i)) wallet_s
            witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s (A s c' (pd i, aux i))
          else 0))) :=
  redirect_resistance_idx_final_averaged_public_aux_of_dom Phi sched hnonempty aux
    earlyGuard traceGuard guard4 readyFn platform reserve trailing
    initial simInitial cost charges serialize exposed D d0 pad x0 interp hok rest own b
    (idxAvgCarrier Phi sched hnonempty aux earlyGuard traceGuard guard4 readyFn
      platform reserve trailing initial simInitial cost charges
      serialize exposed D d0 pad rest own b camp hdistinct hreturned hwt het hmu hnu hguards hready)
    camp ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    hpos hw hs hc hinit hm hdistinct hreturned hwt het hmu hnu hguards hready hC (Finset.Subset.refl _)

end AvgIdxFinal

#check @publicSchedule_retagSchedule
#check @tableLawExp_permMean_comm
#check @redirect_resistance_idx_final_averaged_public_aux_of_dom
#check @redirect_resistance_idx_final_averaged_public_aux
#print axioms publicSchedule_retagSchedule
#print axioms tableLawExp_permMean_comm
#print axioms redirect_resistance_idx_final_averaged_public_aux_of_dom
#print axioms redirect_resistance_idx_final_averaged_public_aux

end AspisRRIdxFinal
