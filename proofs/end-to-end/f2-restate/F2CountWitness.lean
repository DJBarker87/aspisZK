import F2CountCampaign

/-! Interpret the first-contact witness adversary through the explicit campaign and
a query program for the extractor. Only explicit query nodes contribute to this count. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Count

open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit
open AspisRR.RealAssemble AspisRR.BlitzEvent AspisRR.Indep AspisWX
open AspisE2E.WitnessHardnessN1 AspisE2E.IdealKeyRecovery
open AspisE2E.F2WitnessIdeal AspisE2E.F2Reduction

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable {Statement Nullifier W' : Type}

abbrev ExtractQ (Q A Publication W' : Type) := List (Q × A) → Publication → KQ (Option W')

section Scan
variable (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (V : PublicParser Public Statement Nullifier)

/-- Same position and lookup as candidatesFirst, invoking the extractor at most once. -/
def scan (ext : ExtractQ Q A Publication W')
    (L : List (Entry Public Request Publication Q A Ctx)) (tbl : Nat → List (Q × A)) :
    KQ (List (Public × W')) :=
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

theorem run_scan (F : Point → Key) (ext : ExtractQ Q A Publication W')
    (L : List (Entry Public Request Publication Q A Ctx)) (tbl : Nat → List (Q × A)) :
    run F (scan P V ext L tbl) =
      candidatesFirst P V (fun table pub => run F (ext table pub)) L tbl := by
  unfold scan candidatesFirst
  cases h : firstContactPos P V L with
  | none => rfl
  | some pos =>
    obtain ⟨j, pub, _, hx, _⟩ := firstContactPos_spec P V L pos h
    simp only [hx, run_map]
    cases run F (ext (tbl (pos + 1)) pub) <;> rfl

theorem qs_scan (F : Point → Key) (ext : ExtractQ Q A Publication W')
    (L : List (Entry Public Request Publication Q A Ctx)) (tbl : Nat → List (Q × A)) :
    qs F (scan P V ext L tbl) =
      match firstContactPos P V L with
      | none => []
      | some pos =>
        match L[pos]? with
        | some (.event (.submitted _ pub true)) => qs F (ext (tbl (pos + 1)) pub)
        | _ => [] := by
  unfold scan
  split
  · rfl
  · split
    · exact qs_map _ _ _
    · rfl

theorem qs_scan_le (F : Point → Key) (ext : ExtractQ Q A Publication W')
    (L : List (Entry Public Request Publication Q A Ctx)) (tbl : Nat → List (Q × A))
    (n : Nat) (hext : ∀ t p, (qs F (ext t p)).length ≤ n) :
    (qs F (scan P V ext L tbl)).length ≤ n := by
  rw [qs_scan]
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

abbrev Journal (Public Request Publication Q A Ctx Store SimStore : Type) :=
  PRun Public Request Publication Q A Ctx (Bool × Store × SimStore)

/-- First phase of the witness adversary, up to extraction. -/
def advTree (v : WView Q A Seed) (p : Explicit Public Witness Request Publication Q A Ctx) :
    Tree Ctx Request Public (Journal Public Request Publication Q A Ctx Store SimStore) :=
  compileJ RP E v x0 p ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty

def extTree (ext : ExtractQ Q A Publication W')
    (z : Journal Public Request Publication Q A Ctx Store SimStore × List Public) :
    KQ (List (Public × W')) :=
  scan RP.base V ext (entries z.1.journal) (cTbl z.1.journal)

/-- Exact public evaluation, including ordered handed statements.
Neither the public nor the key-derivation oracle is fixed in this theorem. -/
theorem witness_eval (O : Ctx → Request → Option Public) (F : Point → Key)
    (v : WView Q A Seed) (p : Explicit Public Witness Request Publication Q A Ctx)
    (ext : ExtractQ Q A Publication W') :
    qeval O (witnessAdversaryFirst RP E V ctx x0 (forget F p)
      (fun table pub => run F (ext table pub)) v) =
      let z := (advTree RP E ctx x0 v p).eval (Function.uncurry O) F
      (run F (extTree RP V ext z), z.2) := by
  unfold witnessAdversaryFirst
  rw [qeval_bind_done]
  dsimp only [advTree]
  rw [← qeval_erase, erase_compileJ]
  unfold extTree
  rw [run_scan]

/-- Compile the explicit campaign and the scan together, preserving the handed list. -/
def witnessProg (O : Ctx → Request → Option Public)
    (v : WView Q A Seed) (p : Explicit Public Witness Request Publication Q A Ctx)
    (ext : ExtractQ Q A Publication W') : KQ (List (Public × W') × List Public) :=
  ((advTree RP E ctx x0 v p).toKQ (Function.uncurry O)).bind fun z =>
    (extTree RP V ext z).map fun cs => (cs, z.2)

theorem witness_run (O : Ctx → Request → Option Public) (F : Point → Key)
    (v : WView Q A Seed) (p : Explicit Public Witness Request Publication Q A Ctx)
    (ext : ExtractQ Q A Publication W') :
    run F (witnessProg RP E V ctx x0 O v p ext) =
      qeval O (witnessAdversaryFirst RP E V ctx x0 (forget F p)
        (fun table pub => run F (ext table pub)) v) := by
  rw [witnessProg, F2WitnessIdeal.run_bind, run_map, Inter.run_toKQ, witness_eval]

theorem witness_queries (O : Ctx → Request → Option Public) (F : Point → Key)
    (v : WView Q A Seed) (p : Explicit Public Witness Request Publication Q A Ctx)
    (ext : ExtractQ Q A Publication W') :
    qs F (witnessProg RP E V ctx x0 O v p ext) =
      let a := advTree RP E ctx x0 v p
      a.kdfQs (Function.uncurry O) F ++ qs F (extTree RP V ext (a.eval (Function.uncurry O) F)) := by
  rw [witnessProg, qs_bind, qs_map, Inter.qs_toKQ, Inter.run_toKQ]

theorem witness_count_le (O : Ctx → Request → Option Public) (F : Point → Key)
    (v : WView Q A Seed) (p : Explicit Public Witness Request Publication Q A Ctx)
    (ext : ExtractQ Q A Publication W') (qa qe : Nat) (ha : Within p qa)
    (he : ∀ t pub, (qs F (ext t pub)).length ≤ qe) :
    (qs F (witnessProg RP E V ctx x0 O v p ext)).length ≤ qa + qe := by
  simp only [witness_queries, List.length_append]
  exact Nat.add_le_add
    (queries_compileJ_le RP E v x0 F (Function.uncurry O) p ctx RP.base.initial
      RP.base.simInitial 0 0 0 OracleState.empty qa ha)
    (qs_scan_le RP.base V F ext _ _ qe he)

#print axioms run_scan
#print axioms qs_scan
#print axioms qs_scan_le
#print axioms witness_eval
#print axioms witness_run
#print axioms witness_queries
#print axioms witness_count_le
end AspisE2E.F2Count
