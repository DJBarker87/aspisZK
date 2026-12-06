import CausalSalt

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude PVSim.PreludeJoin PVSim.ConsumerBridge

/-- Keep concrete finite storage behind a symbolic lookup boundary. -/
@[irreducible] def finiteSalts (f : Nat → State) (n : Nat) : Nat → State :=
  answerAt ((List.range n).map f)

theorem finiteSalts_lookup (f : Nat → State) (n i : Nat) (hi : i < n) :
    finiteSalts f n i = f i := by
  simp only [finiteSalts,answerAt,List.getElem?_map,List.getElem?_range hi,
    Option.map_some,Option.getD_some]

/-- Only the bounded salt interface is consumed by the C1 tree. -/
def finiteReady (r : Ready) (n : Nat := 2^18) : Ready :=
  {r with c1Salt := finiteSalts r.c1Salt n,
          c2Salt := finiteSalts r.c2Salt n}
def finiteOutcome : Outcome → Outcome
  | .Rejected e => .Rejected e
  | .Accepted r => .Accepted (finiteReady r)
def finiteResult (p : Prelude.Result) : Prelude.Result := {p with outcome := finiteOutcome p.outcome}

theorem materialCode_eval (H : Hash) (enc : Encoder480) (w : Witness) (c : Context)
    (s : Secrets) (store : Store) :
    eval H (materialCode enc w c s store) =
      let p := material H (eraseEncoder enc) w c s store
      (reads H p.trace,finiteResult p) := by
  cases hm : (stream H false (answer H (maskFrame c s.root)) 21375 initial).value <;>
    cases hd : (stream H true (answer H (.dSeed (answer H (bindingFrame c))
      (answer H (sourceFrame c s.root)))) 4096 initial).value <;>
    simp only [answer] at hm hd <;>
    simp [materialCode,material,askAll_eval,eval_bind,streamCode_eval,saltsCode_eval,
      eval,answerAt,answer,hm,hd,reads,saltTrace,finiteResult,finiteOutcome,finiteReady,finiteSalts,
      List.map_append,List.append_assoc]

theorem preludeCode_eval (H : Hash) (st : Statement) (w : Witness) (coins : Coins)
    (enc : Encoder480) (available : Fin 16 → Bool) (store : Store) :
    eval H (preludeCode st w coins enc available store) =
      let p := prelude st w coins H (eraseEncoder enc) available store
      (reads H p.trace,finiteResult p) := by
  unfold preludeCode prelude
  cases hs : getSecrets coins available with
  | error os => simp [eval,finiteResult,finiteOutcome,reads]
  | ok s =>
    simp only [askAll_eval,answerAt,List.map_cons,List.map_nil,List.getElem?_cons_zero,Option.getD_some]
    simp only [answer]
    split <;> simp_all [eval_bind,materialCode_eval,eval,finiteResult,finiteOutcome,reads,answer,List.map_append]

#print axioms materialCode_eval
#print axioms preludeCode_eval
end PVSim.Causal
end
