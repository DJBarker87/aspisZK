import CausalPathReadback8

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin
attribute [local instance] Classical.propDecidable

/-- The original prefix, retaining its return value before CallRecord erasure. -/
def prefixExecution9 (d : AttemptData) (x : Public)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) : Program Bytes State (Prelude.Result × Option Semantic.Run) :=
  bind (preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store) fun p =>
  match p.outcome with
  | .Rejected _ => .done (p,none)
  | .Accepted r =>
    bind (treeCode x (input (nonceId d.coins.1) r) 18) fun tree =>
    let prior := p.trace.map EEvent.read ++ tree.events.map
      (fun e => .structured (relocate p.trace.length e))
    bind (semanticCode x (nonceId d.coins.1) d.coins p.store r (lastState3 tree)
      prior helper (Semantic.applyPadding padding) enc mask) fun v => .done (p,some v)

/-- A subprogram can be replayed from any containing actual trace. -/
theorem received_subprogram9 {A B : Type} (H : Hash)
    (p : Program Bytes State A) (q : Program Bytes State B)
    (sub : ∀ av ∈ (eval H p).1, av ∈ (eval H q).1) :
    eval (received (eval H q).1) p = eval H p := by
  apply eval_agree8
  intro av hav
  rw [received_answer8 H q av (sub av hav),eval_answers8 H p av hav]

theorem prefixExecution9_trace (d : AttemptData) (x : Public) (h : History) (H : Hash)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) :
    (eval H (prefixExecution9 d x helper padding enc mask)).1 =
      (eval H (honestCode3 (fun _ : Unit => d) () x h helper padding enc mask)).1 := by
  simp only [prefixExecution9,honestCode3,eval_bind,record_eval]
  split <;> simp_all [eval_bind,eval]

theorem prefixRun7_as_execution9 (d : AttemptData) (x : Public) (rs : List (Bytes × State))
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) :
    prefixRun7 d x rs helper padding enc mask =
      (eval (received rs) (prefixExecution9 d x helper padding enc mask)).2 := by
  simp only [prefixRun7,prefixExecution9,eval_bind]
  split <;> simp_all [eval_bind,eval]

theorem prefix_trace_in_six9 {C D : Type} (d : AttemptData) (x : Public) (h : History)
    (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D) :
    ∀ av ∈ (eval H (prefixExecution9 d x helper padding enc mask)).1,
      av ∈ (eval H (honestCode6 (fun _ : Unit => d) () x h helper padding enc mask a4 a5)).1 := by
  rw [prefixExecution9_trace d x h H helper padding enc mask]
  simp only [honestCode6,eval_bind,record_eval,honestCode4]
  intro av hav
  exact List.mem_append_left _ (List.mem_append_left _ hav)

/-- Outcome AND store identification, for every oracle/history and every cut.
No distinct-address premise: repeated answers are consistent by eval_answers8. -/
theorem prefixRun7_identification9 {C D : Type} (d : AttemptData) (x : Public) (h : History)
    (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D) :
    prefixRun7 d x
      (eval H (honestCode6 (fun _ : Unit => d) () x h helper padding enc mask a4 a5)).1
      helper padding enc mask = (eval H (prefixExecution9 d x helper padding enc mask)).2 := by
  rw [prefixRun7_as_execution9]
  exact congrArg Prod.snd (received_subprogram9 H _ _
    (prefix_trace_in_six9 d x h H helper padding enc mask a4 a5))

/-- Every recovery read is present, with its exact received answer. -/
theorem prefixRun7_no_unreceived9 {C D : Type} (d : AttemptData) (x : Public) (h : History)
    (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D) :
    let rs := (eval H (honestCode6 (fun _ : Unit => d) () x h helper padding enc mask a4 a5)).1
    ∀ av ∈ (eval (received rs) (prefixExecution9 d x helper padding enc mask)).1,
      av ∈ rs ∧ received rs av.1 = av.2 := by
  dsimp only
  rw [received_subprogram9 H _ _
    (prefix_trace_in_six9 d x h H helper padding enc mask a4 a5)]
  intro av hav
  have hm := prefix_trace_in_six9 d x h H helper padding enc mask a4 a5 av hav
  exact ⟨hm,received_answer8 H _ av hm⟩

/-- The accepted/none recovery alternative is unreachable even for malformed
answer maps; other missingData branches require later result-shape facts. -/
theorem prefixRun7_accepted_some9 (d : AttemptData) (x : Public) (rs : List (Bytes × State))
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (r : Ready)
    (hr : (prefixRun7 d x rs helper padding enc mask).1.outcome = .Accepted r) :
    ∃ v, (prefixRun7 d x rs helper padding enc mask).2 = some v := by
  unfold prefixRun7 at hr ⊢
  simp only at hr ⊢
  rw [hr]
  exact ⟨_,rfl⟩

#print axioms prefixRun7_accepted_some9
#print axioms prefixRun7_identification9
#print axioms prefixRun7_no_unreceived9
end PVSim.Causal
end
