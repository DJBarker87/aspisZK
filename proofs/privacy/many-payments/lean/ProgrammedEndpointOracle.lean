import ProgrammedOracleTransport
import ProgrammedSelectedCall
import ProgrammedCanonicalSuffix
set_option autoImplicit false
namespace ManySpend.OracleRelation
open HonestCall HonestCall.Rev2 HonestCall.RevPublic ManySpend.CampaignSplice
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q] [DecidableEq A]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

/-- Actual adjacent-endpoint oracle transport. The selected call's installed
patches become the second-phase base oracle, and its private reader metadata is
removed. The existing endpoint ProgrammingBad is the only bad-event premise.
The suffix's actual stores are retained for the separate store coupling. -/
theorem endpoint_oracle_transport (mode : Nat → World) (k : Nat)
    (before : ∀ i, i < k → mode i = .real)
    (after : ∀ i, k < i → mode i = .simulated) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c c' : Ctx)
    (r : Request) (deliver : Bool)
    (next : Option (Reply Publication) → Campaign Public Witness Request Publication Q A Ctx)
    (st : Store) (ss : SimStore) (j o : Nat)
    (reached : ((seek RP E (fun _ => .real) k d C c RP.base.initial RP.base.simInitial
      0 0 0).runFrom d.oracle OracleState.empty).result = .selected c' r deliver next st ss k j o)
    (good : ¬ ProgrammingBad k (auxOf (canonicalExecution RP E mode c C d).journal)) :
    let front := (seek RP E (fun _ => .real) k d C c RP.base.initial RP.base.simInitial
      0 0 0).runFrom d.oracle OracleState.empty
    let call := (pcheckedCall RP (mode k) d k c' r st ss).runFrom d.oracle front.final
    let tail := pscheduled RP E (fun _ => .simulated) d
      (next (if deliver then some call.result.1 else none)) c' call.result.2.1 call.result.2.2 (k+1) j o
    let programmed := effective call.final.patches d.oracle
    (tail.runFrom d.oracle call.final).result = (tail.runFrom programmed front.final).result ∧
      entries (tail.runFrom d.oracle call.final).journal = entries (tail.runFrom programmed front.final).journal := by
  let front := (seek RP E (fun _ => .real) k d C c RP.base.initial RP.base.simInitial
    0 0 0).runFrom d.oracle OracleState.empty
  let call := (pcheckedCall RP (mode k) d k c' r st ss).runFrom d.oracle front.final
  let tail := pscheduled RP E (fun _ => .simulated) d
    (next (if deliver then some call.result.1 else none)) c' call.result.2.1 call.result.2.2 (k+1) j o
  have metadata := checked_metadata RP (mode k) d k c' r st ss d.oracle front.final
  have empty : front.final.patches = [] := seek_patches RP E d k d.oracle C c
    RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty
  have rel := represent_selected k d.oracle call.final front.final metadata empty
  have safe : ¬ ProgrammingBad k (auxOf ((coalesce tail).runFrom d.oracle call.final).journal) := by
    intro bad
    apply good
    exact CanonicalLocalization.programming_mono k _ _
      (suffix_aux_in_canonical RP E mode k before after d C c c' r deliver next st ss j o reached) bad
  have core := canonical_transport k d.oracle (effective call.final.patches d.oracle) tail call.final front.final rel safe
  exact ⟨core.1,core.2.1⟩
end ManySpend.OracleRelation
#print axioms ManySpend.OracleRelation.endpoint_oracle_transport
