import ComposeFactor38P

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeFactor38P PTOP.ComposeArithmetic25P
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Pure empty-cache projection, isolated before the provenance retry. -/
theorem done_cache_absent64 {Addr O : Type} (c : Cache Addr State)
    (o : O) (a : Addr) (v : State) (empty_added : c a = none) :
    (⟨o,c,[]⟩ : Res38 Addr O).cache a ≠ some v := by
  change c a ≠ some v
  rw [empty_added]
  simp

/-- Strengthened cache provenance: the first consumed event, its exact physical
position and its draw are retained, including on collision runs. ADDED local
inputs are the shared-cache invariant, execution, non-sharedness, empty initial
entry and final entry. No library row or independence premise is introduced. -/
theorem cache_first_origin64 {Addr O : Type} [Fintype Addr]
    (S : Finset Addr) (ad : Bytes → Addr) (draw : Nat → Occurrence33 → State)
    (sigma : ↥S → State) :
    ∀ (n i : Nat) (p : Code33 O) (c : Cache Addr State) (r : Res38 Addr O),
      SharedCache25 S sigma c → run38 S ad draw sigma n i p c = some r →
      ∀ (a : Addr) (v : State), a ∉ S → c a = none → r.cache a = some v →
      ∃ k : Nat, ∃ e : Ev38 Addr, r.evs[k]? = some e ∧ e.first = true ∧
        e.addr = a ∧ e.val = v ∧ draw (i+k) e.ra.1 = v := by
  intro n
  induction n with
  | zero =>
    intro i p c r shared_added run_added a v nonshared_added empty_added final_added
    cases p with
    | done o =>
      rw [run_done_some38 S ad draw sigma run_added] at final_added
      exact False.elim (done_cache_absent64 c o a v empty_added final_added)
    | ask ra next => simp [run38] at run_added
  | succ n ih =>
    intro i p c r shared_added run_added a v nonshared_added empty_added final_added
    cases p with
    | done o =>
      rw [run_done_some38 S ad draw sigma run_added] at final_added
      exact False.elim (done_cache_absent64 c o a v empty_added final_added)
    | ask ra next =>
      obtain ⟨r', tail_added, rfl⟩ := run_ask_some38 S ad draw sigma run_added
      have shared' : SharedCache25 S sigma (cAt38 S ad draw sigma i c ra) :=
        shared_cache_update25 S sigma c shared_added _ _ (by intro ha; simp [bAt38,read33,ha])
      by_cases same : a = ad ra.2
      · have value : bAt38 S ad draw sigma i c ra = draw i ra.1 := by
          simp [bAt38,read33, ← same, nonshared_added, empty_added]
        have kept := cache_mono38 S ad draw sigma n (i+1)
          (next (bAt38 S ad draw sigma i c ra)) (cAt38 S ad draw sigma i c ra) r'
          shared' tail_added a (draw i ra.1) (by simp [cAt38, same, value])
        have eq : draw i ra.1 = v := Option.some.inj (kept.symm.trans final_added)
        refine ⟨0, evAt38 S ad draw sigma i c ra, ?_, ?_, same.symm, ?_, ?_⟩
        · simp [cons38]
        · simp [evAt38, ← same, nonshared_added, empty_added]
        · simpa only [evAt38, value] using eq
        · simpa only [evAt38, Nat.add_zero] using eq
      · have empty' : cAt38 S ad draw sigma i c ra a = none := by
          simpa only [cAt38, Function.update_of_ne same] using empty_added
        obtain ⟨k, e, pos, first, addr, val, drawn⟩ := ih (i+1) _ _ r' shared' tail_added
          a v nonshared_added empty' final_added
        refine ⟨k+1, e, ?_, first, addr, val, ?_⟩
        · simpa only [cons38, List.getElem?_cons_succ] using pos
        · simpa only [Nat.add_assoc, Nat.add_comm 1 k] using drawn

#print axioms done_cache_absent64
#print axioms cache_first_origin64
end PTOP.AspisPrivacyCertificate62
