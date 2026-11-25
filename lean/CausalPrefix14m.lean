import ComposeTransfer14m
import CausalClassified

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Prelude PVSim.PreludeJoin PVSim.Round23.Provenance PVSim.ConsumerBridge
attribute [local instance] Classical.propDecidable

/-- Literal program run before the repaired selector is evaluated. -/
theorem prelude_program_equal14m (d : AttemptData) (x : Public) :
    preludeProgram14m d x =
      preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store := rfl

theorem eval_done14m {A : Type} (H : Hash) (a : A) :
    eval H (.done a : Program Bytes State A) = ([],a) := rfl

/-- Syntactic common prefix before the first padding selection. Both
continuations bind the SAME prelude program, not an output-only surrogate. -/
theorem prefix_before_selector14m {C D : Type} (s : CallInputs7 C D)
    (padding : Padding14m) (k : Nat) (store : Store) :
    ∃ (f : List (Bytes × State) × Prelude.Result → Program Bytes State (JointCall SRun))
      (g : List (Bytes × State) × Prelude.Result → Program Bytes State AttemptResult7),
      honestCode (fun _ : Unit => attemptData7 s.data k store) () s.publicInput s.history =
        bind (record (preludeProgram14m (attemptData7 s.data k store) s.publicInput)) f ∧
      attemptCode14m s padding k store =
        bind (record (preludeProgram14m (attemptData7 s.data k store) s.publicInput)) g := by
  let d := attemptData7 s.data k store
  let f : List (Bytes × State) × Prelude.Result → Program Bytes State (JointCall SRun) := fun r =>
    let p := r.2
    match p.outcome with
    | .Rejected _ => .done (toCall s.publicInput s.history (received r.1) p.trace.length
        ⟨d.coins,p.store,p.trace.map EEvent.read,p.outcome⟩)
    | .Accepted ready => bind (treeCode s.publicInput (input (nonceId d.coins.1) ready) 18) fun tree =>
        .done (toCall s.publicInput s.history (received r.1) p.trace.length
          ⟨d.coins,p.store,p.trace.map EEvent.read ++ tree.events.map
            (fun e => .structured (relocate p.trace.length e)),p.outcome⟩)
  let g : List (Bytes × State) × Prelude.Result → Program Bytes State AttemptResult7 := fun r =>
    afterPreludeAttempt14m s d (selectPadding14m s.padding padding r.2) r
  exact ⟨f,g,rfl,rfl⟩

#check prefix_before_selector14m

/-- Recording and then continuing preserves the complete ordered prefix. -/
theorem bind_record_reads14m {A B : Type} (H : Hash) (p : Program Bytes State A)
    (f : List (Bytes × State) × A → Program Bytes State B) :
    (eval H p).1.IsPrefix (eval H (bind (record p) f)).1 := by
  simp only [eval_bind,record_eval]
  exact ⟨_,rfl⟩

/-- Compositional prefix rule over abstract programs: the kernel never
reduces a concrete prelude/tree interpreter to check this lemma. -/
theorem bind_prefix_reads14m {A B E : Type} (H : Hash) (p : Program Bytes State A)
    (f : A → Program Bytes State B) (g : A → Program Bytes State E)
    (hp : ∀ a, (eval H (f a)).1.IsPrefix (eval H (g a)).1) :
    (eval H (bind p f)).1.IsPrefix (eval H (bind p g)).1 := by
  simp only [eval_bind]
  obtain ⟨tail,eqn⟩ := hp (eval H p).2
  exact ⟨tail,by rw [List.append_assoc,eqn]⟩

/-- Exact slice-1/2 prefix, via abstract bind composition. -/
theorem prefix_reads_old14m (H : Hash) (d : AttemptData) (x : Public) (h : History)
    (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    (eval H (honestCode (fun _ : Unit => d) () x h)).1.IsPrefix
      (eval H (honestCode3 (fun _ : Unit => d) () x h helper padding enc mask)).1 := by
  unfold honestCode honestCode3
  apply bind_prefix_reads14m
  intro r
  cases hr : r.2.outcome with
  | Rejected why =>
    simp only [hr,eval_done14m]
    exact ⟨[],rfl⟩
  | Accepted ready =>
    simp only [hr]
    apply bind_prefix_reads14m
    intro tree
    simp only [eval_done14m]
    exact ⟨_,rfl⟩

#check prefix_reads_old14m

/-- Full trace-prefix transport uses attempt_transfer14m; no claim that the
longer program itself satisfies the slice-1/2 classification predicate. -/
theorem prefix_reads14m {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (padding : Padding14m) (k : Nat) (store : Store) :
    (eval H (honestCode (fun _ : Unit => attemptData7 s.data k store) ()
      s.publicInput s.history)).1.IsPrefix
      (eval H (attemptCode14m s padding k store)).1 := by
  apply attempt_transfer14m H s padding k store
    (fun r => (eval H (honestCode (fun _ : Unit => attemptData7 s.data k store) ()
      s.publicInput s.history)).1.IsPrefix r.1)
  intro p
  exact (prefix_reads_old14m H _ _ _ _ p _ _).trans
    ((bind_record_reads14m H _ _).trans
      ((bind_record_reads14m H _ _).trans (bind_record_reads14m H _ _)))


/-- Equality of the entire slice-1/2 read/answer prefix, not just a
membership or output equality. In particular there is no first differing read. -/
theorem prefix_reads_equal14m {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (padding : Padding14m) (k : Nat) (store : Store) :
    (eval H (attemptCode14m s padding k store)).1.take
      (eval H (honestCode (fun _ : Unit => attemptData7 s.data k store) ()
        s.publicInput s.history)).1.length =
      (eval H (honestCode (fun _ : Unit => attemptData7 s.data k store) ()
        s.publicInput s.history)).1 := by
  obtain ⟨tail,eqn⟩ := prefix_reads14m H s padding k store
  rw [← eqn]
  simp only [List.take_append,List.take_length,Nat.sub_self,List.take_zero,List.append_nil]

/-- The same guarded prefix term, with the actual attempt's threaded store. -/
def prefixProgram14m {C D : Type} (s : CallInputs7 C D) (k : Nat) (store : Store) :=
  honestCodeGuarded (fun _ : Unit => attemptData7 s.data k store) () s.publicInput s.history

theorem prefix_program_equal14m {C D : Type} (s : CallInputs7 C D) (k : Nat) (store : Store) :
    prefixProgram14m s k store =
      honestCodeGuarded (fun _ : Unit => attemptData7 s.data k store) () s.publicInput s.history := rfl

theorem prefix_classified14m {C D : Type} (s : CallInputs7 C D) (k : Nat)
    (store : Store) (H : Hash) :
    AspisRR.Round95.HonestRunsClassified
      (honestCodeGuarded (fun _ : Unit => attemptData7 s.data k store))
      [⟨s.publicInput,s.history,
        (eval (complete s.history.table H) (prefixProgram14m s k store)).2,[]⟩] :=
  guarded_classified _ () _ _ H

theorem guarded_prefix_reads14m {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (padding : Padding14m) (k : Nat) (store : Store)
    (admitted : sourcePublicCheck s.publicInput = true) :
    (eval H (prefixProgram14m s k store)).1.IsPrefix
      (eval H (attemptCode14m s padding k store)).1 := by
  simpa only [prefixProgram14m,honestCodeGuarded,admitted,ite_true] using
    prefix_reads14m H s padding k store

#print axioms prefix_before_selector14m
#print axioms prefix_reads_old14m
#print axioms guarded_prefix_reads14m
#print axioms prefix_reads_equal14m
#print axioms prefix_reads14m
#print axioms prefix_classified14m
end PVSim.Causal
end
