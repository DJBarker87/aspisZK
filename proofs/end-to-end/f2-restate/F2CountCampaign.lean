import F2CountTree

/-! A campaign with explicit key-derivation instructions, compiled to Inter.
The six original actions follow HonestCallInterface.Campaign and AspisRRRealSimSplit.qrunJ.
No hidden work in continuations, submitted programs or providers is counted. -/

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

inductive Explicit (Public Witness Request Publication Q A Ctx : Type) where
  | stop : Bool → Explicit Public Witness Request Publication Q A Ctx
  | ask : Q → (A → Explicit Public Witness Request Publication Q A Ctx) →
    Explicit Public Witness Request Publication Q A Ctx
  | call : Request → (deliver : Bool) →
    (Option (Reply Publication) → Explicit Public Witness Request Publication Q A Ctx) →
    Explicit Public Witness Request Publication Q A Ctx
  | prove : Public → Witness → (Reply Publication → Explicit Public Witness Request Publication Q A Ctx) →
    Explicit Public Witness Request Publication Q A Ctx
  | submit : Program Q A Publication → (Bool → Explicit Public Witness Request Publication Q A Ctx) →
    Explicit Public Witness Request Publication Q A Ctx
  | advance : Ctx → Explicit Public Witness Request Publication Q A Ctx →
    Explicit Public Witness Request Publication Q A Ctx
  | kdf : Point → (Key → Explicit Public Witness Request Publication Q A Ctx) →
    Explicit Public Witness Request Publication Q A Ctx

def forget (F : Point → Key) : Explicit Public Witness Request Publication Q A Ctx →
    Campaign Public Witness Request Publication Q A Ctx
  | .stop b => .stop b
  | .ask q k => .ask q (fun a => forget F (k a))
  | .call r d k => .call r d (fun a => forget F (k a))
  | .prove x w k => .prove x w (fun a => forget F (k a))
  | .submit code k => .submit code (fun a => forget F (k a))
  | .advance c p => .advance c (forget F p)
  | .kdf x k => forget F (k (F x))

/-- A uniform budget over every branch, including responses from an arbitrary KDF. -/
def Within : Explicit Public Witness Request Publication Q A Ctx → Nat → Prop
  | .stop _, _ => True
  | .ask _ k, n => ∀ a, Within (k a) n
  | .call _ _ k, n => ∀ a, Within (k a) n
  | .prove _ _ k, n => ∀ a, Within (k a) n
  | .submit _ k, n => ∀ a, Within (k a) n
  | .advance _ p, n => Within p n
  | .kdf _ k, n => 0 < n ∧ ∀ y, Within (k y) (n-1)

variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable [DecidableEq Q]
variable (E : Environment Public Witness Publication Q A Ctx Seed)

def compileJ (v : WView Q A Seed) (x0 : Public) :
    Explicit Public Witness Request Publication Q A Ctx → Ctx → Store → SimStore → Nat → Nat → Nat →
      OracleState Q A →
      Tree Ctx Request Public (PRun Public Request Publication Q A Ctx (Bool × Store × SimStore))
  | .stop b, _, st, ss, _, _, _, s => .done ⟨(b, st, ss), [], s⟩
  | .ask q next, c, st, ss, i, j, o, s =>
    push (compileJ v x0 (next (effective s.patches v.oracle q)) c
      (RP.base.observeRead q (effective s.patches v.oracle q) st)
      (RP.base.simObserveRead q (effective s.patches v.oracle q) ss) i j o
      { s with reads := (q, .requester) :: s.reads }) fun z =>
      ⟨z.result, .inl (.read .requester q (effective s.patches v.oracle q)) ::
        (hitList s.patches .requester q ++ z.journal), z.final⟩
  | .call r deliver next, c, st, ss, i, j, o, s =>
    if @decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) then
      .pub (c, r) fun ans =>
        let x := ans.getD x0
        let t := (simPhaseCall RP i c r x ss (v.simSamplerCoins i) (v.simCodeCoins i)).runFrom v.oracle s
        push (compileJ v x0 (next (if deliver then some t.result.1 else none)) c st t.result.2 (i+1) j o t.final)
          fun z => ⟨z.result, .inl (.event (.request i r x)) :: .inl (.event (.checked i x true)) ::
            (t.journal ++ (.inl (.event (.replyReturned i t.result.1 deliver)) :: z.journal)), z.final⟩
    else
      push (compileJ v x0 (next (if deliver then some none else none)) c st ss (i+1) j o s) fun z =>
        ⟨z.result, .inl (.event (.request i r x0)) :: .inl (.event (.checked i x0 false)) ::
          .inl (.event (.replyReturned i none deliver)) :: z.journal, z.final⟩
  | .prove x w next, c, st, ss, i, j, o, s =>
    let t := (embed (external RP.base (.ownProver o)
      (if @decide (RP.base.relation x w) (RP.base.relationDecidable x w)
        then E.ownProve c x w (v.ownCoins o) else .done none) st ss)).runFrom v.oracle s
    push (compileJ v x0 (next t.result.1) c t.result.2.1 t.result.2.2 i j (o+1) t.final) fun z =>
      ⟨z.result, t.journal ++ (.inl (.event (.ownReply x t.result.1)) :: z.journal), z.final⟩
  | .submit code next, c, st, ss, i, j, o, s =>
    let t := (embed (external RP.base .requester code st ss)).runFrom v.oracle s
    let u := (embed (external RP.base (.verifier j) (E.verify t.result.1) t.result.2.1 t.result.2.2)).runFrom
      v.oracle t.final
    push (compileJ v x0 (next u.result.1) c u.result.2.1 u.result.2.2 i (j+1) o u.final) fun z =>
      ⟨z.result, t.journal ++ (u.journal ++
        (.inl (.event (.submitted j t.result.1 u.result.1)) :: z.journal)), z.final⟩
  | .advance proposed next, c, st, ss, i, j, o, s =>
    push (compileJ v x0 next (E.contextStep c proposed) st ss i j o s) fun z =>
      ⟨z.result, .inl (.event (.contextChanged (E.contextStep c proposed))) :: z.journal, z.final⟩
  | .kdf x next, c, st, ss, i, j, o, s =>
    .kdf x (fun y => compileJ v x0 (next y) c st ss i j o s)

/-- Equality at the public tree level, before choosing a public oracle. -/
theorem erase_compileJ (v : WView Q A Seed) (x0 : Public) (F : Point → Key)
    (p : Explicit Public Witness Request Publication Q A Ctx)
    (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (s : OracleState Q A) :
    erase F (compileJ RP E v x0 p c st ss i j o s) =
      qrunJ RP E v x0 (forget F p) c st ss i j o s := by
  induction p generalizing c st ss i j o s with
  | stop => rfl
  | call r d k ih =>
    simp only [compileJ, forget, qrunJ]
    split <;> simp only [erase_push, erase, ih]
  | ask _ _ ih | prove _ _ _ ih | submit _ _ ih | advance _ _ ih =>
    simp only [compileJ, forget, qrunJ, erase_push, ih]
  | kdf x k ih => exact ih (F x) _ _ _ _ _ _ _

theorem queries_compileJ_le (v : WView Q A Seed) (x0 : Public) (F : Point → Key)
    (O : Ctx × Request → Option Public)
    (p : Explicit Public Witness Request Publication Q A Ctx)
    (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (s : OracleState Q A)
    (n : Nat) (h : Within p n) :
    ((compileJ RP E v x0 p c st ss i j o s).kdfQs O F).length ≤ n := by
  induction p generalizing c st ss i j o s n with
  | stop => exact Nat.zero_le _
  | call r d k ih =>
    rw [compileJ]
    split <;> simp only [Inter.kdfQs, push_queries] <;> exact ih _ _ _ _ _ _ _ _ n (h _)
  | ask _ _ ih | prove _ _ _ ih | submit _ _ ih =>
    rw [compileJ, push_queries]
    exact ih _ _ _ _ _ _ _ _ n (h _)
  | advance _ _ ih =>
    rw [compileJ, push_queries]
    exact ih _ _ _ _ _ _ _ n h
  | kdf x k ih =>
    rw [compileJ, Inter.kdfQs, List.length_cons]
    rw [Within] at h
    have ht := ih (F x) c st ss i j o s (n-1) (h.2 _)
    omega

#print axioms erase_compileJ
#print axioms queries_compileJ_le
end AspisE2E.F2Count
