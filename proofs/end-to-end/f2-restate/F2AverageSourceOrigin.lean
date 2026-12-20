import F2AverageSourceCut

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Average.Source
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

open Native (Receipt controller)

variable (avail : Nat → Fin 16 → Bool) {n : Nat}

def atTime (x : Sample n) (j : Nat) (q : Input) (c : CompiledPayment) (r : Receipt) :=
  let s := x.setup
  let raw := List.ofFn x.raw
  ∃ pre e post,
    (walk s.ctrl (proposal avail s) n s.hist raw).1 = pre ++ e :: post ∧
    (issued s.H pre).length = j ∧ pre.length < n ∧
    let prior := runEntropyCampaign 2 (controller s.ctrl) pre.length s.hist raw
    let h := prior.1.reverse ++ s.hist
    prior.1 = pre.map Entry.result ∧ s.ctrl h = some e.action ∧ s.next h = some q ∧
    r = (runEntropyCursor 2 e.action.program prior.2).1 ∧
    ∃ p, compile avail q = some p ∧ emit s.H p r = some c

private theorem project_row (v : List Issued) (j : Fin (rows v).length)
    (h : j.val < v.length) : (rows v)[j] = v[j.val].1 := by
  rcases j with ⟨i,hi⟩
  unfold rows at hi
  change ((v.map Prod.fst)[i]'hi) = (v[i]'h).1
  rw [List.getElem_map]

theorem timed (x : Sample n) (j : Fin (schedule avail x).length) :
    ∃ q, atTime avail x j.val q (schedule avail x)[j] (tag (log avail x) j) := by
  let s := x.setup
  let es := (walk s.ctrl (proposal avail s) n s.hist (List.ofFn x.raw)).1
  have hj : j.val < (issued s.H es).length := by
    change j.val < (log avail x).length
    simpa only [schedule,rows,List.length_map] using j.isLt
  obtain ⟨pre,e,post,he,hl,hp,hr⟩ := position s.H es j.val hj
  obtain ⟨hlt,hist,ha,hq,ho⟩ := cut s avail n s.hist (List.ofFn x.raw) pre e post he
  obtain ⟨p,hprop,hem⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨q,hnext,hc⟩ := Option.bind_eq_some_iff.mp (hq.trans hprop)
  refine ⟨q,pre,e,post,he,hl,hlt,hist,ha,hnext,hr.symm.trans ho,p,hc,?_⟩
  rw [hr] at hem
  exact hem.trans (congrArg some (project_row (log avail x) j hj).symm)

theorem recorded (x : Sample n) (j : Fin (schedule avail x).length) :
    let c := (schedule avail x)[j]
    let r := tag (log avail x) j
    Native.framed r ∧ WalletBuilt c.payment ∧
      ∃ q, atTime avail x j.val q c r ∧ c.effects = effects avail q ∧
        c.compiled.public_statement.live_snapshot = q.snapshot ∧
        ∃ call : Invocation c.payment c.compiled, sameCall q call := by
  intro c r
  obtain ⟨q,hq⟩ := timed avail x j
  have hz : atTime avail x j.val q c r := hq
  obtain ⟨_,e,_,_,_,_,_,_,_,hr,p,hc,he⟩ := hz
  have hf : Native.framed r := by rw [hr]; exact Native.action_framed _ _
  obtain ⟨hw,hcall⟩ := issued_call avail _ _ _ hc _ _ he
  obtain ⟨heff,hs,_⟩ := bound_return avail _ _ _ hc _ _ he
  exact ⟨hf,hw,q,hq,heff,hs,hcall⟩

#print axioms timed
#print axioms recorded
end AspisE2E.F2Average.Source
