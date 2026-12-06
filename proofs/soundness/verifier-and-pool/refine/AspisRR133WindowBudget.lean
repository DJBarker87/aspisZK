import AspisRR133VerifierBudget

/-! Exact widened trace accounting. C_V is proved from the model verifier,
not supplied as a premise. Campaign ledger attachment is stated explicitly. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round133
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable

def W (reads : List (VisitTrace.Origin × Bytes)) : Nat :=
  ((reads.filter (fun r => QueryOrigin r.1)).map (fun r => r.2.length - 31)).sum

def verifierCompressions (reads : List (VisitTrace.Origin × Bytes)) : Nat :=
  ((reads.filter (fun r => r.1 = .verifier)).map
    (fun r => Round132.compressionCalls r.2.length)).sum

theorem W_le_compressions (reads : List (VisitTrace.Origin × Bytes)) :
    W reads ≤ 64 * (Round132.C_H reads + verifierCompressions reads) := by
  induction reads with
  | nil => simp [W,Round132.C_H,verifierCompressions]
  | cons r reads ih =>
    have h := Round132.windows_le_compressions r.2.length
    cases r with | mk origin input =>
      cases origin <;>
        simp [W,Round132.C_H,verifierCompressions,QueryOrigin,Round80.NonHonest] at h ih ⊢ <;>
        omega

/-- Named work bounds, with C_H still counting adversary/sampler compressions. -/
theorem window_budget (reads : List (VisitTrace.Origin × Bytes)) (C_H k : Nat)
    (paid : Round132.C_H reads ≤ C_H)
    (verifier : verifierCompressions reads ≤ k * C_V) :
    W reads ≤ 64 * (C_H + k * C_V) := by
  exact (W_le_compressions reads).trans (by omega)

/-- Each member is an actual evaluated model-verifier log; no assumed
compression bound on individual verification logs. Oracles may differ. -/
theorem campaign_verifier_compressions (D : LiteralByteProtocol.Decoder)
    (logs : List (List (Bytes × State))) (k : Nat) (count : logs.length ≤ k)
    (issued : ∀ log ∈ logs, ∃ s H pub pf,
      log = (eval H (AspisR33.Decision.verifier D s (AspisR33.dV_aspisR33 s) pub pf)).1) :
    verifierCompressions (logs.flatten.map (fun av => (.verifier,av.1))) ≤ k * C_V := by
  have total : (logs.map (fun log =>
      (log.map (fun av => Round132.compressionCalls av.1.length)).sum)).sum ≤ logs.length * C_V := by
    induction logs with
    | nil => simp
    | cons log logs ih =>
      obtain ⟨s,H,pub,pf,rfl⟩ := issued log (by simp)
      have head := verifier_compressions D s H pub pf
      have tail := ih (by simp only [List.length_cons] at count; omega)
        (fun log hl => issued log (by simp [hl]))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      nlinarith
  have eq : verifierCompressions (logs.flatten.map (fun av => (.verifier,av.1))) =
      (logs.map (fun log => (log.map (fun av => Round132.compressionCalls av.1.length)).sum)).sum := by
    have filtered (log : List (Bytes × State)) :
        ((log.map (fun av => (VisitTrace.Origin.verifier,av.1))).filter
          (fun r => r.1 = .verifier)) = log.map (fun av => (.verifier,av.1)) := by
      apply List.filter_eq_self.mpr
      intro r hr
      obtain ⟨av,_,rfl⟩ := List.mem_map.mp hr
      simp
    simp [verifierCompressions,List.map_flatten,List.sum_flatten,List.map_map,
      Function.comp_def,filtered]
  rw [eq]
  exact total.trans (Nat.mul_le_mul_right C_V count)

/-- The window enumerator retains every offset, overlap and repeated read. -/
def queryWindows (reads : List (VisitTrace.Origin × Bytes)) : List Bytes :=
  (reads.filter (fun r => QueryOrigin r.1)).flatMap (fun r => Round125.windows r.2)

theorem queryWindows_length (reads : List (VisitTrace.Origin × Bytes)) :
    (queryWindows reads).length = W reads := by
  induction reads with
  | nil => simp [queryWindows,W]
  | cons r reads ih =>
    by_cases origin : QueryOrigin r.1
    · simp [queryWindows,W,origin,Round125.windows_length] at ih ⊢
    · simpa [queryWindows,W,origin] using ih

/-- Fixed-trace kernel. Honest/shown inventory restrictions can only reduce
this event; adaptive attachment still requires stopped-history transport. -/
theorem fixed_windows (B : Nat) (reads : List (VisitTrace.Origin × Bytes)) :
    mean (fun labels : Fin B → State =>
      if ∃ i input origin, (origin,input) ∈ reads ∧ QueryOrigin origin ∧
        Round56.SuppliedLabel input (labels i) then (1:ℚ) else 0) ≤
      (W reads : ℚ)*B/(2:ℚ)^256 := by
  have equivalence (labels : Fin B → State) :
      (∃ i input origin, (origin,input) ∈ reads ∧ QueryOrigin origin ∧
        Round56.SuppliedLabel input (labels i)) ↔
      (∃ i q, q ∈ queryWindows reads ∧ bytes (labels i) = Round123.seedSuffix q) := by
    constructor
    · rintro ⟨i,input,origin,mem,nh,hit⟩
      refine ⟨i,bytes (labels i),List.mem_flatMap.mpr
        ⟨(origin,input),List.mem_filter.mpr ⟨mem,by simpa using nh⟩,
          (Round125.supplied_iff input (labels i)).mp hit⟩,?_⟩
      simp [Round123.seedSuffix,bytes_length]
    · rintro ⟨i,q,mem,eq⟩
      obtain ⟨⟨origin,input⟩,hr,hw⟩ := List.mem_flatMap.mp mem
      obtain ⟨mem,nh⟩ := List.mem_filter.mp hr
      have len := Round125.window_width input q hw
      have suffix : Round123.seedSuffix q = q := by simp [Round123.seedSuffix,len]
      rw [suffix] at eq
      refine ⟨i,input,origin,mem,by simpa using nh,
        (Round125.supplied_iff input (labels i)).mpr ?_⟩
      rw [eq]; exact hw
  have same : (fun labels : Fin B → State =>
      if ∃ i input origin, (origin,input) ∈ reads ∧ QueryOrigin origin ∧
        Round56.SuppliedLabel input (labels i) then (1:ℚ) else 0) =
      (fun labels : Fin B → State =>
      if ∃ i q, q ∈ queryWindows reads ∧ bytes (labels i) = Round123.seedSuffix q
        then (1:ℚ) else 0) := by
    funext labels; simp only [equivalence]
  rw [same]
  simpa only [queryWindows_length] using Round123.campaign_seed_guess (a := B) (queryWindows reads)

#print axioms bound_done
#print axioms bound_bind
#print axioms bound_ask
#print axioms W_le_compressions
#print axioms window_budget
#print axioms campaign_verifier_compressions
#print axioms queryWindows_length
#print axioms fixed_windows
end AspisRR.Round133
