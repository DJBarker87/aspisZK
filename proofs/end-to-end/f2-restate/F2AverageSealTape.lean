import F2AverageSealWidths

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Average.Checked
open Aeneas Aeneas.Std ProverAspis PTOP.R2L
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.payment_relation
open AspisRefine AspisRefine.G37 AspisRefine.PublicWitnessW14
open AspisR1 SpendRelation
open F2Night F2Morning Live Provider
open ManySpend.Multi (CompiledPayment)
open AspisV8R15.ExactTowerBase (M31Exact)
open F2CountExt
open WitnessHardnessN1 (Key)
open R0P (poseidonPermutation nullifierHash)
attribute [local irreducible] R0P.poseidonPermutation buildTypedDelivery finishForestSnapshot
open Classical
open F2Fac (Words)

def consumed (es : List Event) := es.flatMap fun e => e.result.2.map Prod.snd

theorem recover (fuel : Nat) (p : Program) (raw : List RawFillCell) :
    let z := runEntropyCursor fuel p raw
    z.1.2.map Prod.snd ++ z.2 = raw := by
  induction fuel generalizing p raw with
  | zero => cases p <;> rfl
  | succ n ih =>
    cases p with
    | done => rfl
    | ask w next =>
      cases raw with
      | nil => rfl
      | cons x xs =>
        exact congrArg (x :: ·) (ih (next x) xs)

def accounted (e : Event) :=
  ∃ out, e.result.1 = some out ∧ e.result.2.map Prod.fst = widths e.job out

theorem conservation (index : Index) (choose : Policy)
    (n : Nat) (hist : List Receipt) (raw : List RawFillCell)
    (hl : entropyCampaignHorizon 2 n ≤ raw.length) :
    let z := walk index choose n hist raw
    consumed z.1 ++ z.2 = raw ∧ ∀ e ∈ z.1, accounted e := by
  induction n generalizing hist raw with
  | zero => simp [walk,consumed]
  | succ n ih =>
    cases hc : choose hist with
    | none => simp [walk,hc,consumed]
    | some j =>
      let p := program j (index j)
      let now := runEntropyCursor 2 p raw
      rw [entropyCampaignHorizon] at hl
      have hn : entropyCampaignHorizon 2 n ≤ now.2.length := by
        simp only [now,runEntropyCursor_suffix,List.length_drop]
        have bound := runEntropyCursor_attempts_le 2 p raw
        omega
      obtain ⟨he,ha⟩ := ih (now.1 :: hist) now.2 hn
      simp only [walk,hc,List.mem_cons]
      constructor
      · unfold consumed at he ⊢
        rw [List.flatMap_cons,List.append_assoc]
        exact (congrArg (now.1.2.map Prod.snd ++ ·) he).trans (recover 2 p raw)
      · rintro e (rfl|hm)
        · exact complete j (index j) raw (by omega)
        · exact ha e hm

variable {n : Nat}

theorem full (index : Index) (x : Sample n) :
    let raw := List.ofFn x.raw
    let z := runEntropyCampaign 2 (controller index x.select) n x.hist raw
    (events index x).map Event.result = z.1 ∧
      consumed (events index x) ++ z.2 = raw ∧
      ∀ e ∈ events index x, accounted e := by
  intro raw z
  have he := projection index x.select n x.hist raw
  obtain ⟨hs,ha⟩ := conservation index x.select n x.hist raw (by simp [raw])
  exact ⟨congrArg Prod.fst he,
    (congrArg (consumed (events index x) ++ ·) (congrArg Prod.snd he).symm).trans hs,ha⟩

open HonestCall ManySpend.FiniteLaw ManySpend.PublicSampler

theorem history_mass (index : Index) (raw : Law (Sample n))
    (test : List Receipt → List RawFillCell → Prop) :
    (push raw (fun x => ((events index x).map Event.result,
        (List.ofFn x.raw).drop (consumed (events index x)).length))).mass
      (fun z => test z.1 z.2) =
    raw.mass (fun x =>
      let z := runEntropyCampaign 2 (controller index x.select) n x.hist (List.ofFn x.raw)
      test z.1 z.2) := by
  rw [mass_expectation,expectation_push,mass_expectation]
  apply congrArg (expectation raw)
  funext x
  obtain ⟨he,hs,_⟩ := full index x
  have hd := congrArg (List.drop (consumed (events index x)).length) hs.symm
  rw [List.drop_left] at hd
  simp only [he,hd]

#print axioms recover
#print axioms conservation
#print axioms full
#print axioms history_mass
end AspisE2E.F2Average.Checked
