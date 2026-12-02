import AspisPrivacyCertificate62m1

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeFactor38P PTOP.ComposeMemo29P PTOP.ComposeWidths35P
open PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open PrivacyGame.Chain AspisV8R19.MemoizedProgramLaw
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Recording and pure output selection preserve position-tape executions.
ADDED named premise `run_added` is the original execution. -/
theorem pos_outputProgram62 {Addr O P : Type} [Fintype Addr] (S : Finset Addr)
    (ad : Bytes → Addr) (sigma : ↥S → State) (n : Nat) (p : Code33 O)
    (c : Cache Addr State) (u : Fin n → State) (r : Res38 Addr O)
    (emit : List ((Occurrence33 × Bytes) × State) × O → P)
    (run_added : posRun38 S ad sigma n p c u = some r) :
    posRun38 S ad sigma n (outputProgram62 p emit) c u =
      some ⟨emit (r.evs.map (fun e => (e.ra,e.val)),r.out),r.cache,r.evs⟩ := by
  let U : Nat → State := fun i => if hi : i < n then u ⟨i,hi⟩ else zero
  have tape : (fun j : Fin n => U (0+j)) = u := by funext j; simp [U]
  have original := pos_run38 S ad sigma U n 0 p c
  rw [tape,run_added] at original
  have extended := run_outputProgram62 S ad (fun i _ => U i) sigma n 0 p c r emit original.symm
  rw [← pos_run38 S ad sigma U n 0 (outputProgram62 p emit) c,tape] at extended
  exact extended

/-- Every original logged pair is cached by the position execution.
ADDED named premise `run_added` is the original execution. -/
theorem pos_cache_events62 {Addr O : Type} [Fintype Addr] (S : Finset Addr)
    (ad : Bytes → Addr) (sigma : ↥S → State) (n : Nat) (p : Code33 O)
    (u : Fin n → State) (r : Res38 Addr O)
    (run_added : posRun38 S ad sigma n p (fun _ => none) u = some r)
    (e : Ev38 Addr) (member : e ∈ r.evs) : r.cache (ad e.ra.2) = some e.val := by
  let U : Nat → State := fun i => if hi : i < n then u ⟨i,hi⟩ else zero
  have tape : (fun j : Fin n => U (0+j)) = u := by funext j; simp [U]
  have original := pos_run38 S ad sigma U n 0 p (fun _ => none)
  rw [tape,run_added] at original
  have hc := cache_events38 S ad (fun i _ => U i) sigma n 0 p (fun _ => none) r
    (by intro a ha b hb; cases hb) original.symm e member
  have ha := evs_addr38 S ad (fun i _ => U i) sigma n 0 p (fun _ => none) r original.symm e member
  rw [ha] at hc
  exact hc

/-- The guarded call terminates on any finite address carrier. -/
theorem pos_guarded_total62 {Addr C D : Type} [Fintype Addr] (S : Finset Addr)
    (ad : Bytes → Addr) (sigma : ↥S → State) (s : CallInputs21 C D) (store : Store)
    (u : Fin 28423216 → State) :
    ∃ r, posRun38 S ad sigma 28423216 (guarded33 s store) (fun _ => none) u = some r := by
  let U : Nat → State := fun i => if hi : i < 28423216 then u ⟨i,hi⟩ else zero
  have bound (H : Addr → State) : (eval (fun x => H (ad x.2)) (guarded33 s store)).1.length ≤ 28423216 := by
    have e := erase_eval36s (fun b => H (ad b)) (guarded33 s store)
    rw [erase_honest38] at e
    have lengths := congrArg (fun z => z.1.length) e
    simp only [List.length_map] at lengths
    exact lengths ▸ honestCallGuarded_slots21 (fun b => H (ad b)) s store
  obtain ⟨r,hr⟩ := run_total38 S ad (fun i _ => U i) sigma 28423216 0 (guarded33 s store)
    (fun _ => none) (by intro a ha b hb; cases hb) bound
  refine ⟨r,?_⟩
  have h := pos_run38 S ad sigma U 28423216 0 (guarded33 s store) (fun _ => none)
  have tape : (fun j : Fin 28423216 => U (0+j)) = u := by funext j; simp [U]
  rw [tape,hr] at h
  exact h

#print axioms pos_outputProgram62
#print axioms pos_cache_events62
#print axioms pos_guarded_total62
end PTOP.AspisPrivacyCertificate62
