import F2MorningRowLawTransport
import AspisRRTablePrefixIndep
import F2MorningPreSplit
import AspisRRTableB4Call

/-! The actual programmed table-provider run observes only the reached
row's projected seed at each owner. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning

open HonestCall HonestCall.Rev2 ManySpend ManySpend.PublicSampler ManySpend.FiniteLaw
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RealSwap AspisRR.Table AspisRR.TableB4 AspisRR.TablePrefix
open AspisRR.Seam.Generic

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat} (prm : Fin m → RowParams pivot F E)
variable {TSeed Sample TSim : Type}
variable (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
  Unit WalletStore WalletStore TSeed Sample TSim)
variable (rd : RowDispatch prm T)

theorem simPhaseCall_row_projection (i : Nat) (r : ManySpend.Request) (x : AspisRR.Public) (ss : WalletStore)
    (sc₁ sc₂ cc₁ cc₂ : TSeed)
    (hSamp : rd.proj (rd.lookup x) sc₁ = rd.proj (rd.lookup x) sc₂)
    (hCode : rd.proj (rd.lookup x) cc₁ = rd.proj (rd.lookup x) cc₂) :
    simPhaseCall T i () r x ss sc₁ cc₁ = simPhaseCall T i () r x ss sc₂ cc₂ := by
  simp only [simPhaseCall, rd.sampler_eq, plift, lift, embed, PTrace.bind,
    rd.code_eq, rd.simProj_simOf, hSamp, hCode]

theorem tableExecutionWithCalls_usesOneRow
    (Env : EnvP F TSeed) (C : CampP F) (fallback : Fin m) {D : Finset Bytes} {n : Nat}
    (td : TableDraw D n TSeed) (table : ↥D → State) (real : Fin n → TSeed) :
    UsesOneRow (fun row => RowSeed (prm row)) rd.proj
      (fun sim =>
        let d := td.draw table real sim
        (pexecution T Env .simulated () C d, fun owner addr => tableCallS prm T rd Env C d d.oracle owner addr)) := by
  intro rest k
  let d := td.draw table real rest
  let preRun := callPrefixRun T Env () C k.val d
  let row := match preRun.result with
    | .inl _ => fallback
    | .inr h => rd.lookup (T.base.publicOf d.family h.c h.r)
  refine ⟨row, ?_⟩
  intro a b hproj
  let da := td.draw table real (replaceSeed rest k a)
  let db := td.draw table real (replaceSeed rest k b)
  have ha : callPrefixRun T Env () C k.val da = preRun :=
    (callPrefixRun_tableDraw_replaceSeed T Env C td k table real rest a).1
  have hb : callPrefixRun T Env () C k.val db = preRun :=
    (callPrefixRun_tableDraw_replaceSeed T Env C td k table real rest b).1
  have hOracle : da.oracle = db.oracle := funext fun q => by
    simp only [da, db, td.oracle_eq]
  have hFamily : da.family = d.family := (td.family_eq ..).trans (td.family_eq ..).symm
  have hFamily' : db.family = d.family := (td.family_eq ..).trans (td.family_eq ..).symm
  have hSamplerA : da.simSamplerCoins k.val = a := by
    simp only [da, td.simSamplerCoins_eq, dite_eq_left k.isLt, Fin.eta, replaceSeed_at]
  have hSamplerB : db.simSamplerCoins k.val = b := by
    simp only [db, td.simSamplerCoins_eq, dite_eq_left k.isLt, Fin.eta, replaceSeed_at]
  have hCodeA : da.simCodeCoins k.val = a := by
    simp only [da, td.simCodeCoins_eq, dite_eq_left k.isLt, Fin.eta, replaceSeed_at]
  have hCodeB : db.simCodeCoins k.val = b := by
    simp only [db, td.simCodeCoins_eq, dite_eq_left k.isLt, Fin.eta, replaceSeed_at]
  have hRest : ∀ i, i ≠ k.val →
      da.simSamplerCoins i = db.simSamplerCoins i ∧ da.simCodeCoins i = db.simCodeCoins i := by
    intro i hi
    simp only [da, db, td.simSamplerCoins_eq, td.simCodeCoins_eq]
    by_cases h : i < n
    · have ne : (⟨i,h⟩ : Fin n) ≠ k := fun he => by
        have hv : i = k.val := congrArg Fin.val he
        exact hi hv
      simp only [dite_eq_left h, replaceSeed_other _ _ _ _ ne, and_self]
    · simp only [dite_eq_right h, and_self]

  have hLocal (h : Halt AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit WalletStore WalletStore)
      (hResult : preRun.result = .inr h) :
      pcheckedCall T .simulated da k.val h.c h.r h.st h.ss =
        pcheckedCall T .simulated db k.val h.c h.r h.st h.ss := by
    have hRow : row = rd.lookup (T.base.publicOf d.family h.c h.r) := by simp only [row, hResult]
    rw [hRow] at hproj
    cases hCtx : h.c
    simp only [pcheckedCall, hFamily, hFamily', hSamplerA, hSamplerB, hCodeA, hCodeB, hCtx,
      simPhaseCall_row_projection prm T rd _ _ _ _ _ _ _ _ hproj hproj]
  have hOwn : da.ownCoins = db.ownCoins := td.ownCoins_indep ..
  have hFam : da.family = db.family := hFamily.trans hFamily'.symm
  have hPrefixes (last : Nat) : callPrefixRun T Env () C last da = callPrefixRun T Env () C last db := by
    by_cases hBefore : last ≤ k.val
    · unfold callPrefixRun
      rw [hOracle, pre_congr_interval T Env da db hFam hOwn 0 last
        (fun i _ hi => hRest i (by omega)) C () T.base.initial T.base.simInitial 0 0 0 (by omega) (by omega)]
    · have hK : k.val < last := by omega
      unfold callPrefixRun
      rw [pre_split T Env da k.val last hK.le C _ _ _ _ _ _ (Nat.zero_le _),
        pre_split T Env db k.val last hK.le C _ _ _ _ _ _ (Nat.zero_le _)]
      simp only [runFrom_bind]
      have hFold (d' : Draw Unit Bytes State TSeed) :
          (pre T Env d' k.val C () T.base.initial T.base.simInitial 0 0 0).runFrom d'.oracle
            OracleState.empty = callPrefixRun T Env () C k.val d' := rfl
      rw [hFold da, hFold db, ha, hb, hOracle]
      have hAfter : preCont T Env da k.val last preRun.result =
          preCont T Env db k.val last preRun.result := by
        cases hResult : preRun.result with
        | inl z => rfl
        | inr h =>
          simp only [preCont, pre, ite_eq_right (Nat.ne_of_lt hK), hLocal h hResult]
          congr 1
          funext z
          congr 1
          exact pre_congr_interval T Env da db hFam hOwn (k.val + 1) last
            (fun i hi _ => hRest i (by omega)) _ _ _ _ _ _ _ (by omega) (by omega)
      rw [hAfter]
  have hExecution : pexecution T Env .simulated () C da = pexecution T Env .simulated () C db := by
    let rebuild := fun (d' : Draw Unit Bytes State TSeed)
        (z : PRun AspisRR.Public ManySpend.Request RplWire Bytes State Unit
          ((Bool × WalletStore × WalletStore) ⊕
            Halt AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit WalletStore WalletStore)) =>
      let later := (cont T Env d' k.val z.result).runFrom d'.oracle z.final
      (⟨later.result, z.journal ++ later.journal, later.final⟩ :
        PRun AspisRR.Public ManySpend.Request RplWire Bytes State Unit (Bool × WalletStore × WalletStore))
    have hSplit (d' : Draw Unit Bytes State TSeed) :
        pexecution T Env .simulated () C d' = rebuild d' (callPrefixRun T Env () C k.val d') :=
      exec_split T Env () C d' k.val
    rw [hSplit da, hSplit db, ha, hb]
    simp only [rebuild, hOracle]
    have hCont : cont T Env da k.val preRun.result = cont T Env db k.val preRun.result := by
      cases hResult : preRun.result with
      | inl z => rfl
      | inr h =>
        simp only [cont, pscheduled, hLocal h hResult]
        congr 1
        funext z
        congr 1
        apply psched_congr T T rfl Env da db (hFamily.trans hFamily'.symm)
          (td.ownCoins_indep ..) (fun i => k.val + 1 ≤ i)
        · intro i hi
          exact ⟨rfl, rfl, hRest i (by omega)⟩
        · exact callsOK_all _ _ _ (fun _ hi => hi)
    rw [hCont]

  refine Prod.ext hExecution (funext fun owner => funext fun addr => ?_)
  change tableCallS prm T rd Env C da da.oracle owner addr =
    tableCallS prm T rd Env C db db.oracle owner addr
  unfold tableCallS tableCall
  dsimp only

  rw [hPrefixes owner]
  generalize hFrozen : callPrefixRun T Env () C owner db = frozen
  rw [hOracle, hFamily, hFamily']
  cases hResult : frozen.result with
  | inl z => rfl
  | inr h =>
    by_cases he : owner = k.val
    · subst owner
      have hAt : preRun.result = .inr h := by
        rw [← hb, hFrozen, hResult]
      have hRow : row = rd.lookup (T.base.publicOf d.family h.c h.r) := by simp only [row, hAt]
      rw [hRow] at hproj
      dsimp only
      rw [hSamplerA, hSamplerB, hproj]
    · rw [(hRest owner he).1]

theorem tableExecution_usesOneRow
    (Env : EnvP F TSeed) (C : CampP F) (fallback : Fin m) {D : Finset Bytes} {n : Nat}
    (td : TableDraw D n TSeed) (table : ↥D → State) (real : Fin n → TSeed) :
    UsesOneRow (fun row => RowSeed (prm row)) rd.proj
      (fun sim => pexecution T Env .simulated () C (td.draw table real sim)) := by
  intro tape k
  obtain ⟨row, hRow⟩ := tableExecutionWithCalls_usesOneRow prm T rd Env C fallback td table real tape k
  exact ⟨row, fun a b h => congrArg Prod.fst (hRow a b h)⟩

theorem tableExecution_sameRowLaw
    (Env : EnvP F TSeed) (C : CampP F) (fallback : Fin m) {D : Finset Bytes} {n : Nat}
    (td : TableDraw D n TSeed) (table : ↥D → State) (real : Fin n → TSeed)
    (L M : Law TSeed) (h : ∀ row (test : RowSeed (prm row) → ℚ),
      expectation L (fun seed => test (rd.proj row seed)) =
      expectation M (fun seed => test (rd.proj row seed))) :
    ∀ test : _ → ℚ,
      expectation (tapeLaw L n) (fun sim => test (pexecution T Env .simulated () C (td.draw table real sim))) =
      expectation (tapeLaw M n) (fun sim => test (pexecution T Env .simulated () C (td.draw table real sim))) :=
  expectation_of_usesOneRow (fun row => RowSeed (prm row)) rd.proj L M h n
    (fun sim => pexecution T Env .simulated () C (td.draw table real sim))
    (tableExecution_usesOneRow prm T rd Env C fallback td table real)

#print axioms tableExecutionWithCalls_usesOneRow
#print axioms tableExecution_usesOneRow
#print axioms tableExecution_sameRowLaw
end AspisE2E.F2Morning
