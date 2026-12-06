import ComposeCheckZeroCache

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open PrivacyGame PrivacyGame.Chain
open ComposeFactor33P ComposeFactor38P ComposeCollision30P ComposeArithmetic25P
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Construct a finite tape by actual cache reads. Every classified first
touch chooses outside the prior finite answers; every excluded read uses z.
The implication permits fuel exhaustion; a caller supplies its existing totality theorem. -/
theorem exists_safe_position_tape {Addr O : Type} [Fintype Addr]
    (S : Finset Addr) (ad : Bytes → Addr) (sigma : ↥S → State)
    (key : Addr → Option WholeKind30) (z : State)
    (hs : ∀ a (ha : a ∈ S), key a = none ∧ sigma ⟨a,ha⟩ = z) :
    ∀ (n : Nat) (p : Code33 O) (used : Finset State) (c : Cache Addr State),
      used.card + n < Fintype.card State → SafeCheckCache S sigma key z used c →
      ∃ u : Fin n → State, ∀ r, posRun38 S ad sigma n p c u = some r →
        ∃ used', used'.card ≤ used.card + n ∧ SafeCheckCache S sigma key z used' r.cache := by
  intro n
  induction n with
  | zero =>
    intro p used c room hc
    refine ⟨Fin.elim0,?_⟩
    intro r hr
    cases p with
    | done o =>
      have he : r = ⟨o,c,[]⟩ := (Option.some.inj hr).symm
      subst r
      exact ⟨used,by omega,hc⟩
    | ask ra k => simp only [posRun38] at hr; cases hr
  | succ n ih =>
    intro p used c room hc
    cases p with
    | done o =>
      refine ⟨fun _ => z,?_⟩
      intro r hr
      have he : r = ⟨o,c,[]⟩ := (Option.some.inj hr).symm
      subst r
      exact ⟨used,by omega,hc⟩
    | ask ra k =>
      obtain ⟨b,hread,hnew⟩ := safeCheckCache_step S sigma key z used c hs hc (by omega) (ad ra.2)
      have hcard := Finset.card_insert_le b used
      obtain ⟨u,hu⟩ := ih (k b) (insert b used) (Function.update c (ad ra.2) (some b)) (by omega) hnew
      refine ⟨Fin.cons b u,?_⟩
      intro r hr
      simp only [posRun38,Fin.cons_zero,Fin.tail_cons,hread] at hr
      cases ht : posRun38 S ad sigma n (k b) (Function.update c (ad ra.2) (some b)) u with
      | none => rw [ht] at hr; cases hr
      | some tail =>
        rw [ht] at hr
        have he := (Option.some.inj hr).symm
        subst r
        obtain ⟨used',hcount,hinv⟩ := hu tail ht
        exact ⟨used',by omega,hinv⟩

/-- An admitted result of the constructed tape satisfies the exact model
collision predicate. No theorem about prelude success is hidden here. -/
theorem position_no_collision {Addr O : Type} [Fintype Addr]
    (S : Finset Addr) (ad : Bytes → Addr) (sigma : ↥S → State)
    (key : Addr → Option WholeKind30) (z : State)
    (n : Nat) (p : Code33 O) (c : Cache Addr State) (u : Fin n → State) (r : Res38 Addr O)
    (hr : posRun38 S ad sigma n p c u = some r)
    (hshared : SharedCache25 S sigma c)
    (used : Finset State) (hc : SafeCheckCache S sigma key z used r.cache) : ¬ CollEv38 key r.evs := by
  let U : Nat → State := fun j => if h : j < n then u ⟨j,h⟩ else z
  have hu : (fun j : Fin n => U (0+j)) = u := by funext j; simp only [U,zero_add,dif_pos j.isLt]
  have hx := pos_run38 S ad sigma U n 0 p c
  rw [hu] at hx
  have hrun : run38 S ad (fun i _ => U i) sigma n 0 p c = some r := hx.symm.trans hr
  exact no_collision_of_safe_cache S sigma key z used r hc
    (cache_events38 S ad (fun i _ => U i) sigma n 0 p c r hshared hrun)

#print axioms exists_safe_position_tape
#print axioms position_no_collision
end PTOP.ComposeCheckZero
end
