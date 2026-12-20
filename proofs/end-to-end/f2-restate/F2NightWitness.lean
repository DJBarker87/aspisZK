import F2NightPerm

/-! Attach the width-16 checked scan to the explicit campaign. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.F2Night

open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit
open AspisRR.RealAssemble AspisRR.BlitzEvent AspisRR.Indep AspisWX
open AspisE2E.IdealKeyRecovery AspisE2E.F2WitnessIdeal AspisE2E.F2Reduction
open AspisE2E.F2Count AspisE2E.F2CountExt
open AspisV8R15.ExactTowerBase (M31Exact)
open AspisR1.SpendRelation (Wspend)

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable {Statement Nullifier W' : Type}

abbrev PermExtract (Q A Publication W' : Type) :=
  List (Q × A) → Publication → PermQ M31Exact (Option W')

section Scan
variable (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (V : PublicParser Public Statement Nullifier)

def permScan (ext : PermExtract Q A Publication W')
    (L : List (Entry Public Request Publication Q A Ctx)) (tbl : Nat → List (Q × A)) :
    PermQ M31Exact (List (Public × W')) :=
  match firstContactPos P V L with
  | none => .ret []
  | some pos =>
    match L[pos]? with
    | some (.event (.submitted _ pub true)) =>
      (ext (tbl (pos + 1)) pub).map fun result =>
        match result with
        | some w => [(P.publicationStatement pub, w)]
        | none => []
    | _ => .ret []

theorem permScan_run (F : PState → PState) (ext : PermExtract Q A Publication W')
    (L : List (Entry Public Request Publication Q A Ctx)) (tbl : Nat → List (Q × A)) :
    run F (permScan P V ext L tbl) =
      candidatesFirst P V (fun table pub => run F (ext table pub)) L tbl := by
  unfold permScan candidatesFirst
  cases h : firstContactPos P V L with
  | none => rfl
  | some pos =>
    obtain ⟨j, pub, _, hx, _⟩ := firstContactPos_spec P V L pos h
    simp only [hx, run_map]
    cases run F (ext (tbl (pos + 1)) pub) <;> rfl

theorem permScan_queries (F : PState → PState) (ext : PermExtract Q A Publication W')
    (L : List (Entry Public Request Publication Q A Ctx)) (tbl : Nat → List (Q × A)) :
    qs F (permScan P V ext L tbl) =
      match firstContactPos P V L with
      | none => []
      | some pos =>
        match L[pos]? with
        | some (.event (.submitted _ pub true)) => qs F (ext (tbl (pos + 1)) pub)
        | _ => [] := by
  unfold permScan
  split
  · rfl
  · split
    · exact qs_map _ _ _
    · rfl

theorem permScan_count_le (F : PState → PState) (ext : PermExtract Q A Publication W')
    (L : List (Entry Public Request Publication Q A Ctx)) (tbl : Nat → List (Q × A))
    (n : Nat) (hext : ∀ t p, (qs F (ext t p)).length ≤ n) :
    (qs F (permScan P V ext L tbl)).length ≤ n := by
  rw [permScan_queries]
  split
  · exact Nat.zero_le _
  · split
    · exact hext _ _
    · exact Nat.zero_le _
end Scan

variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable [DecidableEq Q]
variable (E : Environment Public Witness Publication Q A Ctx Seed)
variable (V : PublicParser Public Statement Nullifier) (ctx : Ctx) (x0 : Public)

def campaignPhase (O : Ctx → Request → Option Public) (v : WView Q A Seed)
    (p : Explicit Public Witness Request Publication Q A Ctx) :
    PermQ M31Exact (Journal Public Request Publication Q A Ctx Store SimStore × List Public) :=
  expand ((advTree RP E ctx x0 v p).toKQ (Function.uncurry O))

def scanPhase (ext : PermExtract Q A Publication W')
    (z : Journal Public Request Publication Q A Ctx Store SimStore × List Public) :
    PermQ M31Exact (List (Public × W')) :=
  permScan RP.base V ext (entries z.1.journal) (cTbl z.1.journal)

def witnessPerm (O : Ctx → Request → Option Public) (v : WView Q A Seed)
    (p : Explicit Public Witness Request Publication Q A Ctx)
    (ext : PermExtract Q A Publication W') :
    PermQ M31Exact (List (Public × W') × List Public) :=
  (campaignPhase RP E ctx x0 O v p).bind fun z =>
    (scanPhase RP V ext z).map fun cs => (cs, z.2)

theorem witnessPerm_run (O : Ctx → Request → Option Public) (F : PState → PState)
    (v : WView Q A Seed) (p : Explicit Public Witness Request Publication Q A Ctx)
    (ext : PermExtract Q A Publication W') :
    run F (witnessPerm RP E V ctx x0 O v p ext) =
      qeval O (witnessAdversaryFirst RP E V ctx x0 (forget (inducedKDF F) p)
        (fun t pub => run F (ext t pub)) v) := by
  unfold witnessPerm campaignPhase witnessAdversaryFirst
  rw [F2WitnessIdeal.run_bind, run_map, expand_run, Inter.run_toKQ, qeval_bind_done]
  unfold scanPhase
  rw [permScan_run, ← qeval_erase, advTree, erase_compileJ]

theorem witnessPerm_queries (O : Ctx → Request → Option Public) (F : PState → PState)
    (v : WView Q A Seed) (p : Explicit Public Witness Request Publication Q A Ctx)
    (ext : PermExtract Q A Publication W') :
    qs F (witnessPerm RP E V ctx x0 O v p ext) =
      let a := advTree RP E ctx x0 v p
      let O' := Function.uncurry O
      (a.kdfQs O' (inducedKDF F)).flatMap (fun x => qs F (derive x)) ++
        qs F (scanPhase RP V ext (a.eval O' (inducedKDF F))) := by
  rw [witnessPerm, qs_bind, qs_map, campaignPhase, expand_queries, Inter.qs_toKQ,
    expand_run, Inter.run_toKQ]

theorem campaignPhase_count_le (O : Ctx → Request → Option Public) (F : PState → PState)
    (v : WView Q A Seed) (p : Explicit Public Witness Request Publication Q A Ctx)
    (qa : Nat) (ha : Within p qa) :
    (qs F (campaignPhase RP E ctx x0 O v p)).length ≤ 2 * qa := by
  unfold campaignPhase
  refine (expand_count_le _ _).trans (Nat.mul_le_mul_left 2 ?_)
  rw [Inter.qs_toKQ]
  exact queries_compileJ_le RP E v x0 (inducedKDF F) (Function.uncurry O) p ctx
    RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty qa ha

theorem witnessPerm_count_le (O : Ctx → Request → Option Public) (F : PState → PState)
    (v : WView Q A Seed) (p : Explicit Public Witness Request Publication Q A Ctx)
    (ext : PermExtract Q A Publication W') (qa qe : Nat) (ha : Within p qa)
    (he : ∀ t pub, (qs F (ext t pub)).length ≤ qe) :
    (qs F (witnessPerm RP E V ctx x0 O v p ext)).length ≤ 2 * qa + qe := by
  rw [witnessPerm, qs_bind, qs_map, List.length_append]
  exact Nat.add_le_add (campaignPhase_count_le RP E ctx x0 O F v p qa ha)
    (permScan_count_le RP.base V F ext _ _ qe he)

#print axioms permScan_run
#print axioms permScan_queries
#print axioms permScan_count_le
#print axioms witnessPerm_run
#print axioms witnessPerm_queries
#print axioms campaignPhase_count_le
#print axioms witnessPerm_count_le

end AspisE2E.F2Night
