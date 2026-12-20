import F2NightWrappedWitness
import F2NightScanOccurrence

/-! The actual metered witness uses the chosen accepted submission and the
first parsed handed occurrence with the same compiler nullifier. -/
set_option autoImplicit false
noncomputable section

namespace AspisE2E.F2Night

open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealWitnessGame AspisRR.RealSimSplit AspisWX
open AspisE2E.F2Count AspisE2E.F2CountExt AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisE2E.F2Fac (answer routed typed Matches)
open AspisRREnv (RealStatementTy realSourceParser)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisWideTower (WideExact)
open CompPoly (CBivariate)
open ManySpend.Multi ManySpend.RrFix PTOP.R2L
open ManySpend (Request)
open AspisRR.RealAssemble (cTbl)

variable {Secrets Witness Publication Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets AspisRR.Public Witness Request Publication Bytes State Unit Store SimStore Seed Sample SimSample)
variable (E : Environment AspisRR.Public Witness Publication Bytes State Unit Seed)
variable (x0 : AspisRR.Public) (C : Campaign AspisRR.Public Witness Request Publication Bytes State Unit)
variable (d : Draw Secrets Bytes State Seed)
variable (toIn : Publication → Input) (D : AspisR1.LiteralByteProtocol.Decoder)
variable (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
variable (hok : AspisRRFastDec.InterpOK interp) (coins : AspisRRFastDec.Bank.Coins)
variable (F : PState → PState)
variable (cs : List CompiledPayment) (hn : 0 < cs.length)

set_option hygiene false in
local notation "Width" => widthWitness RP E realSourceParser () x0 C d toIn D interp hok coins
set_option hygiene false in
local notation "J" => (run F Width).2.1.journal
set_option hygiene false in
local notation "O" => pubOracle RP.base d.family
set_option hygiene false in
local notation "Original" => witnessAdversaryFirst RP E realSourceParser () x0 C
  (AspisRRFastDec.extFast toIn D interp hok coins) (wview d)

omit F cs hn in
theorem widthWitness_handed :
    (run R0P.poseidonPermutation Width).1.2 = (qeval O Original).2 :=
  congrArg Prod.snd (widthWitness_observation RP E realSourceParser () x0 C d toIn D interp hok coins).1

theorem widthWitness_contact_source (pos : Nat)
    (hp : firstContactPos RP.base realSourceParser (entries J) = some pos)
    (hO : Function.uncurry O = answer (routed cs hn))
    (hreturned : ∀ i : Fin cs.length, I3.CompileReturn32 cs[i].payment cs[i].compiled) :
    ∃ (j : Nat) (pub : Publication) (s u : RealStatementTy), ∃ h : FirstSharedHanded (sharedWith s) O Original u,
      let row := fixedEntry cs.length hn h.request.note
      (entries J)[pos]? = some (.event (.submitted j pub true)) ∧
      realSourceParser.parse (RP.base.publicationStatement pub) = some s ∧
      h.publicInput = routed cs hn h.request.note ∧
      s.nullifier = R0P.nullifierHash (traceInputKey cs[row].compiled) (traceInputSalt cs[row].compiled) ∧
      qs F Width = qs F (extFastQ toIn D interp hok coins (cTbl J (pos + 1)) pub) := by
  let p := explicitModel C
  have hm : J = (run F (campaignPhaseDirect RP E () x0 O (wview d) p)).1.1.journal := by
    simp only [widthWitness, F2WitnessIdeal.run_bind, run_map, p]
  have hc := campaignPhase_contact_projections RP E x0 p F d
  have hphase := congrArg (fun z => z.1.journal) (campaignPhaseDirect_run RP E () x0 O (wview d) p F)
  dsimp only at hphase
  have hpSim : firstContactPos RP.base realSourceParser (simLog RP E () C d) = some pos := by
    rwa [hm, hphase, hc.1, forget_explicitModel] at hp
  obtain ⟨j, pub, s, u, h, _, _, hsub, hs, _, _⟩ :=
    firstObservation_contact_occurrence RP E x0 C (AspisRRFastDec.extFast toIn D interp hok coins) d pos hpSim
  have hsub' : (entries J)[pos]? = some (.event (.submitted j pub true)) := by
    rw [hm, hphase, hc.2.2 pos j pub true, forget_explicitModel]
    exact hsub
  have ho : O = Function.curry (answer (routed cs hn)) := by
    funext c r
    exact congrFun hO (c, r)
  have hhanded : (h.request, h.publicInput) ∈ handedRequests O Original := by
    rw [← requestReplies_handed]
    exact List.mem_filterMap.mpr ⟨(h.request, some h.publicInput),
      List.mem_of_getElem? h.getReply, rfl⟩
  have hroute := (answer_handed_routed cs hn Original h.request h.publicInput
    (by simpa only [← ho] using hhanded)).2
  let row := fixedEntry cs.length hn h.request.note
  let nk := traceInputKey cs[row].compiled
  let salt := traceInputSalt cs[row].compiled
  have hmatch := trace_matches cs[row] (hreturned row) nk [salt] 0 rfl rfl
  obtain ⟨z, hz, hnul⟩ :=
    routed_parse_selected_salt cs hn h.request.note nk [salt] 0 u hmatch (hroute ▸ h.parsed)
  have heq : z = salt := Option.some.inj hz.symm
  rw [heq] at hnul
  have hsame : s.nullifier = u.nullifier := decide_eq_true_eq.mp h.testPassed
  refine ⟨j, pub, s, u, h, hsub', hs, hroute, hsame.trans hnul, ?_⟩
  rw [widthWitness_orderedQueries]
  unfold scanPhase
  rw [permScan_queries, ← hm, hp]
  dsimp only
  rw [hsub']

omit cs hn in
theorem widthWitness_noContact_queries
    (hp : firstContactPos RP.base realSourceParser (entries J) = none) :
    qs F Width = [] := by
  have hm : J = (run F (campaignPhaseDirect RP E () x0 O (wview d) (explicitModel C))).1.1.journal := by
    simp only [widthWitness, F2WitnessIdeal.run_bind, run_map]
  rw [widthWitness_orderedQueries]
  unfold scanPhase
  rw [permScan_queries, ← hm, hp]

#print axioms widthWitness_handed
#print axioms widthWitness_contact_source
#print axioms widthWitness_noContact_queries
end AspisE2E.F2Night
