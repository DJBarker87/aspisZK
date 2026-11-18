# Round 142 — complete source statements and definitions

Fresh-tape programmed first touch and structural carrier bounds; obligation 12 remains open. All results are model theorems. Read the record for retained hypotheses and limitations.

## AspisRR142Compatibility.lean

SHA256: bdfc71d70e0efc5737dcb91a50866a4430f60fc5db1a2ef91540e388aaf37256

```lean
   1: import AspisRR142Modes
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round142
   6: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   7: open AspisV8PairedCommitment
   8: attribute [local instance] Classical.propDecidable
   9: variable {I A O : Type} [DecidableEq I]
  10:
  11: private theorem overlay_put (own D : Table I A) (i : I) (a : A) :
  12:     (fun x => (put own i a x).or (D x)) =
  13:       put (fun x => (own x).or (D x)) i a := by
  14:   funext x
  15:   by_cases h : x = i <;> simp [put,h]
  16:
  17: /-- The new consistent interpreter specializes to round139.cached exactly,
  18: including full logs, shared precedence and every repeated renew cache hit. -/
  19: theorem cached_renew_only (S : I → Prop) (H : I → A) (D own : Table I A)
  20:     (u : Nat → A) (p : Program I A O) (j : Nat) :
  21:     cached (fun _ => .renew) S H D u p own j =
  22:       ((Round139.cached S H u p (fun i => (own i).or (D i)) j).1,
  23:        some (Round139.cached S H u p (fun i => (own i).or (D i)) j).2) := by
  24:   induction p generalizing own j with
  25:   | done o => rfl
  26:   | ask i k ih =>
  27:     simp only [cached] at ih
  28:     simp only [cached,run,Round139.cached,ite_true]
  29:     rw [ih,overlay_put]
  30:
  31: /-- Renew-only programs have exactly the accepted finite causal law; this is
  32: an ALL-TESTS identity, so every round141 Hit score and bound transports. -/
  33: theorem renew_sampling [Fintype A] [Nonempty A]
  34:     (S : I → Prop) (H : I → A) (D : Table I A) (default : A)
  35:     (n : Nat) (p : Program I A O) (bounded : Round141.Bounded n p)
  36:     (test : View I A (Option O) → ℚ) :
  37:     mean (fun v : Fin n → A => test
  38:       (fresh (fun _ => .renew) S H D (Round141.extend default v) p (fun _ => none) 0)) =
  39:     Round139.freshMean S H p (fun r => test (r.1,some r.2)) := by
  40:   simp only [renew_only]
  41:   exact Round141.finite_tape_law S H default n p bounded (fun r => test (r.1,some r.2))
  42:
  43: /-- The literal round140 colliding tape, with its original Fin4 alphabet. -/
  44: theorem round140_collision :
  45:     Alias (fun _ => .renew) Round140.shared Round140.H (Round140.tape 0)
  46:       Round140.honest (fun _ => none) 0 := by
  47:   norm_num [Alias,event,Round140.honest,Round140.shared,Round140.tape,put]
  48:
  49: #print axioms round140_collision
  50: #print axioms cached_renew_only
  51: #print axioms renew_sampling
  52: end AspisRR.Round142
```

## AspisRR142Events.lean

SHA256: 03da13029bf8e4e679f2128c22a02d8fd294abbe7a445398cbf2331d6e60f916

```lean
   1: import AspisRR142Modes
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round142
   6: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   7: open AspisV8PairedCommitment
   8: attribute [local instance] Classical.propDecidable
   9: variable {I A O : Type} [DecidableEq I]
  10:
  11: /-- The ordered RENEW-address subsequence of the fresh execution. Errors stop
  12: it at exactly the same point as the retained full log. -/
  13: def renews (m : Nat → Mode) (S : I → Prop) (H : I → A) (u : Nat → A) :
  14:     Program I A O → Table I A → Nat → List I
  15:   | .done _, _, _ => []
  16:   | .ask i k, own, j => match m j with
  17:     | .cache => match own i with
  18:       | none => []
  19:       | some a => renews m S H u (k a) own (j+1)
  20:     | .renew => i :: renews m S H u (k (if S i then H i else u j))
  21:         (put own i (if S i then H i else u j)) (j+1)
  22:
  23: private theorem put_domain (own : Table I A) (x i : I) (a : A) :
  24:     put own x a i ≠ none ↔ i = x ∨ own i ≠ none := by
  25:   by_cases h : i = x <;> simp [put,h]
  26:
  27: theorem alias_characterization (m : Nat → Mode) (S : I → Prop) (H : I → A)
  28:     (u : Nat → A) (p : Program I A O) (own : Table I A) (j : Nat) :
  29:     Alias m S H u p own j ↔
  30:       (∃ i, i ∈ renews m S H u p own j ∧ own i ≠ none) ∨
  31:         ¬(renews m S H u p own j).Nodup := by
  32:   induction p generalizing own j with
  33:   | done o => simp [Alias,event,renews]
  34:   | ask x k ih =>
  35:     cases hm : m j with
  36:     | cache =>
  37:       cases hc : own x with
  38:       | none => simp [Alias,event,renews,hm,hc]
  39:       | some a => simpa [Alias,event,renews,hm,hc] using ih a own (j+1)
  40:     | renew =>
  41:       simp only [Alias,event,renews,hm]
  42:       rw [show event (fun own i => own i ≠ none) m S H u
  43:         (k (if S x then H x else u j))
  44:         (put own x (if S x then H x else u j)) (j+1) ↔ _ from ih _ _ (j+1)]
  45:       generalize renews m S H u (k (if S x then H x else u j))
  46:         (put own x (if S x then H x else u j)) (j+1) = ls
  47:       simp only [List.mem_cons,List.nodup_cons,not_and_or,not_not,put_domain]
  48:       aesop
  49:
  50: theorem alias_pairs (m : Nat → Mode) (S : I → Prop) (H : I → A)
  51:     (u : Nat → A) (p : Program I A O) :
  52:     Alias m S H u p (fun _ => none) 0 ↔
  53:       ¬(renews m S H u p (fun _ => none) 0).Nodup := by
  54:   simp [alias_characterization]
  55:
  56: theorem preany_characterization (D : Table I A) (m : Nat → Mode)
  57:     (S : I → Prop) (H : I → A) (u : Nat → A) (p : Program I A O)
  58:     (own : Table I A) (j : Nat) :
  59:     PreAny D m S H u p own j ↔
  60:       ∃ i, i ∈ renews m S H u p own j ∧ D i ≠ none := by
  61:   induction p generalizing own j with
  62:   | done o => simp [PreAny,event,renews]
  63:   | ask x k ih =>
  64:     cases hm : m j with
  65:     | cache =>
  66:       cases hc : own x with
  67:       | none => simp [PreAny,event,renews,hm,hc]
  68:       | some a => simpa [PreAny,event,renews,hm,hc] using ih a own (j+1)
  69:     | renew =>
  70:       simp only [PreAny,event,renews,hm]
  71:       rw [show event (fun _ i => D i ≠ none) m S H u
  72:         (k (if S x then H x else u j))
  73:         (put own x (if S x then H x else u j)) (j+1) ↔ _ from ih _ _ (j+1)]
  74:       simp only [List.mem_cons]
  75:       aesop
  76:
  77: #print axioms alias_characterization
  78: #print axioms alias_pairs
  79: #print axioms preany_characterization
  80: end AspisRR.Round142
```

## AspisRR142Evidence.lean

SHA256: b38689b4291ea02c3061a7dc2b24d6b7e722e9c45b20d45eb88799f9834cc905

```lean
   1: import AspisRR142Suffix
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round142.Evidence
   6: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   7: open AspisV8PairedCommitment
   8: open AspisRR.Round141.Seeded
   9: attribute [local instance] Classical.propDecidable
  10:
  11: def modes (j : Nat) : Mode := if j = 4 then .cache else .renew
  12:
  13: def honest (seed : A) : Program I A Pi :=
  14:   .ask (source 0 seed) (fun l0 => .ask (source 1 seed) (fun l1 =>
  15:     .ask (leaf l0) (fun a => .ask (leaf l1) (fun b =>
  16:       .ask (leaf l0) (fun _ =>
  17:         .ask (parent a b) (fun root => .done (l0,a,root)))))))
  18:
  19: def tape (j : Nat) : A := if j = 1 then 1 else if j = 2 then 2 else
  20:   if j = 3 then 3 else if j = 5 then 4 else 0
  21:
  22: def D : Table I A := put (fun _ => none) (source 0 7) 6
  23: def badD : Table I A := put D (source 0 0) 5
  24:
  25: /-- The CACHE is always valid, even on the colliding tapes. -/
  26: theorem never_error (s : A) (u : Nat → A) :
  27:     (fresh modes shared H D u (honest s) (fun _ => none) 0).2 =
  28:       some (u 0,u 2,u 5) := by
  29:   by_cases h : u 0 = u 1 <;>
  30:     simp [fresh,run,modes,shared,honest,put,source,leaf,parent,h]
  31:
  32: /-- One witness of the WHOLE conjunction: nonempty retained prefix, valid
  33: CACHE, no Alias, no PreAny, full-log equality, output and suffix equality. -/
  34: theorem joint_satisfier :
  35:     D (source 0 7) = some 6 ∧
  36:     ¬Alias modes shared H tape (honest 0) (fun _ => none) 0 ∧
  37:     ¬PreAny D modes shared H tape (honest 0) (fun _ => none) 0 ∧
  38:     (fresh modes shared H D tape (honest 0) (fun _ => none) 0).2 = some (0,2,4) ∧
  39:     cached modes shared H D tape (honest 0) (fun _ => none) 0 =
  40:       fresh modes shared H D tape (honest 0) (fun _ => none) 0 ∧
  41:     (∀ i, complete (replay D (cached modes shared H D tape (honest 0) (fun _ => none) 0).1) H i =
  42:       if D i = none then complete (Round139.freshCache shared
  43:         (fresh modes shared H D tape (honest 0) (fun _ => none) 0).1) H i
  44:       else (D i).getD (H i)) := by
  45:   have na : ¬Alias modes shared H tape (honest 0) (fun _ => none) 0 := by
  46:     norm_num [Alias,event,modes,shared,honest,tape,put,source,leaf,parent]
  47:   have np : ¬PreAny D modes shared H tape (honest 0) (fun _ => none) 0 := by
  48:     norm_num [PreAny,event,modes,shared,honest,tape,D,put,source,leaf,parent]
  49:   exact ⟨by simp [D,put],na,np,by simpa [tape] using never_error 0 tape,
  50:     hop12_point modes shared H D tape (honest 0) na np,
  51:     suffix_oracle modes shared H D tape (honest 0) na np⟩
  52:
  53: /-- Same program/tape; only D1 changes. The first source's answer differs.
  54: There is still no Alias, so PreAny is necessary. -/
  55: theorem prefix_violator :
  56:     PreAny badD modes shared H tape (honest 0) (fun _ => none) 0 ∧
  57:     ¬Alias modes shared H tape (honest 0) (fun _ => none) 0 ∧
  58:     cached modes shared H badD tape (honest 0) (fun _ => none) 0 ≠
  59:       fresh modes shared H badD tape (honest 0) (fun _ => none) 0 := by
  60:   refine ⟨?_,joint_satisfier.2.1,?_⟩
  61:   · norm_num [PreAny,event,modes,shared,honest,tape,badD,D,put,source,leaf,parent]
  62:   · intro h
  63:     have first := congrArg (fun r : View I A (Option Pi) => r.1.head?) h
  64:     norm_num [cached,fresh,run,modes,shared,honest,tape,badD,D,put,source,leaf,parent] at first
  65:
  66: /-- A deliberate reread marked RENEW is Alias on EVERY tape. -/
  67: def reread : Program Nat A Unit := .ask 9 (fun _ => .ask 9 (fun _ => .done ()))
  68:
  69: theorem reread_alias (u : Nat → A) :
  70:     Alias (fun _ => .renew) (fun _ : Nat => False) (fun _ => (0:A)) u reread (fun _ => none) 0 := by
  71:   simp [Alias,event,reread,put]
  72:
  73: theorem reread_mass :
  74:     mean (fun u : Fin 2 → A => if Alias (fun _ => .renew)
  75:       (fun _ : Nat => False) (fun _ => (0:A))
  76:       (Round141.extend 0 u) reread (fun _ => none) 0 then (1:ℚ) else 0) = 1 := by
  77:   simp [reread_alias,mean_const]
  78:
  79: /-- A D1-only CACHE entry is a program error in BOTH interpreters. -/
  80: theorem invalid_cache :
  81:     cached (fun _ => .cache) shared H badD tape
  82:       (.ask (source 0 0) (fun a => .done a)) (fun _ => none) 0 = ([],none) ∧
  83:     fresh (fun _ => .cache) shared H badD tape
  84:       (.ask (source 0 0) (fun a => .done a)) (fun _ => none) 0 = ([],none) := by
  85:   constructor <;> rfl
  86:
  87: /-- No single fixed schedule can choose slot1's mode from slot0's answer.
  88: Such an answer-dependent mode proposal is rejected by this interface. -/
  89: theorem adaptive_mode_rejected :
  90:     ¬∃ m : Nat → Mode, ∀ a : Bool, m 1 = if a then .cache else .renew := by
  91:   rintro ⟨m,hm⟩
  92:   have h0 := hm false
  93:   have h1 := hm true
  94:   simp only [Bool.false_eq_true,ite_false,ite_true] at h0 h1
  95:   rw [h0] at h1
  96:   cases h1
  97:
  98: /-- Round140's colliding leaf shape remains two RENEWs and Alias; CACHE
  99: rereading that leaf later does not remove the renewal collision. -/
 100: theorem collision_is_alias (s : A) :
 101:     Alias modes shared H (Round141.Seeded.collisionTape 0)
 102:       (honest s) (fun _ => none) 0 := by
 103:   simp [Alias,event,modes,shared,honest,Round141.Seeded.collisionTape,put,source,leaf,parent]
 104:
 105: /-- All old renew-only views are preserved, not just a fixture output. This
 106: rewrites any round141 view predicate/test, including its Hit theorem. -/
 107: theorem renew_predicate {J B Z : Type} [DecidableEq J]
 108:     (S : J → Prop) (base : J → B) (D1 : Table J B) (u : Nat → B)
 109:     (p : Program J B Z) (j : Nat) (test : View J B (Option Z) → Prop) :
 110:     test (fresh (fun _ => .renew) S base D1 u p (fun _ => none) j) ↔
 111:     test ((Round139.fresh S base u p j).1,some (Round139.fresh S base u p j).2) := by
 112:   rw [renew_only]
 113:
 114: /-- Reuse by application of the accepted round141 whole-premise theorem;
 115: renew_only/renew_predicate transport every run occurring in it. -/
 116: theorem round141_preserved :
 117:     Round141.AddressOnly coins slots shared H Round141.Seeded.honest ∧
 118:     (∀ s, Round141.Coverage shared det (Round141.Seeded.honest (fun _ => s)) H) ∧
 119:     (mean (fun s : A => Round139.freshMean shared H
 120:       (Round141.Seeded.honest (fun _ => s)) Round141.Seeded.hitScore) ≤ 3/7) :=
 121:   ⟨Round141.Seeded.address_only,Round141.Seeded.coverage,Round141.Seeded.seeded_bound⟩
 122:
 123: #print axioms never_error
 124: #print axioms joint_satisfier
 125: #print axioms prefix_violator
 126: #print axioms reread_alias
 127: #print axioms reread_mass
 128: #print axioms invalid_cache
 129: #print axioms adaptive_mode_rejected
 130: #print axioms collision_is_alias
 131: #print axioms renew_predicate
 132: #print axioms round141_preserved
 133: end AspisRR.Round142.Evidence
```

## AspisRR142Modes.lean

SHA256: af8894a31d7bb0e76396b27ab3dc428bf345690234ba6c2a4c3accc4fac654a1

```lean
   1: import AspisRR141JointEvidence
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round142
   6: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   7: open AspisV8PairedCommitment
   8: attribute [local instance] Classical.propDecidable
   9: variable {I A O : Type}
  10: inductive Mode | renew | cache deriving DecidableEq
  11:
  12: /-- The schedule belongs to the code and is fixed before execution. Neither
  13: answer continuations nor the tape can change it. CACHE discards its slot.
  14: A missing honest-cache entry aborts, retaining the preceding complete log. -/
  15: def run [DecidableEq I] (memo : Bool) (m : Nat → Mode)
  16:     (shared : I → Prop) (H : I → A) (D : Table I A) (u : Nat → A) :
  17:     Program I A O → Table I A → Nat → View I A (Option O)
  18:   | .done o, _, _ => ([],some o)
  19:   | .ask i k, own, j =>
  20:     match m j with
  21:     | .cache => match own i with
  22:       | none => ([],none)
  23:       | some a => let r := run memo m shared H D u (k a) own (j+1)
  24:                   ((i,a)::r.1,r.2)
  25:     | .renew =>
  26:       let a := if shared i then H i else
  27:         if memo then ((own i).or (D i)).getD (u j) else u j
  28:       let r := run memo m shared H D u (k a) (put own i a) (j+1)
  29:       ((i,a)::r.1,r.2)
  30:
  31: abbrev fresh [DecidableEq I] := @run I A O _ false
  32: abbrev cached [DecidableEq I] := @run I A O _ true
  33:
  34: /-- Events are evaluated along the FRESH execution, including aborts.
  35: The own table contains precisely earlier RENEW answers; CACHE never inserts.
  36: Thus test=own.isSome detects exactly a pair of RENEW asks at one address;
  37: test=D.isSome detects exactly a RENEW ask in the retained prefix domain.
  38: Shared asks are included in these events (a conservative charge). -/
  39: def event [DecidableEq I] (test : Table I A → I → Prop) (m : Nat → Mode)
  40:     (shared : I → Prop) (H : I → A) (u : Nat → A) :
  41:     Program I A O → Table I A → Nat → Prop
  42:   | .done _, _, _ => False
  43:   | .ask i k, own, j =>
  44:     match m j with
  45:     | .cache => match own i with
  46:       | none => False
  47:       | some a => event test m shared H u (k a) own (j+1)
  48:     | .renew => test own i ∨ event test m shared H u
  49:         (k (if shared i then H i else u j))
  50:         (put own i (if shared i then H i else u j)) (j+1)
  51:
  52: def Alias [DecidableEq I] := @event I A O _ (fun own i => own i ≠ none)
  53: def PreAny [DecidableEq I] (D : Table I A) :=
  54:   @event I A O _ (fun _ i => D i ≠ none)
  55:
  56: /-- Generalized common-space induction; the two premises are exactly the
  57: no-Alias and no-PreAny branches, with an arbitrary prior honest cache. -/
  58: theorem cached_fresh_safe [DecidableEq I] (m : Nat → Mode)
  59:     (shared : I → Prop) (H : I → A) (D : Table I A) (u : Nat → A)
  60:     (p : Program I A O) (own : Table I A) (j : Nat)
  61:     (na : ¬Alias m shared H u p own j)
  62:     (np : ¬PreAny D m shared H u p own j) :
  63:     cached m shared H D u p own j = fresh m shared H D u p own j := by
  64:   induction p generalizing own j with
  65:   | done o => rfl
  66:   | ask i k ih =>
  67:     cases hm : m j with
  68:     | cache =>
  69:       cases hc : own i with
  70:       | none => simp [cached,fresh,run,hm,hc]
  71:       | some a =>
  72:         have ha : ¬Alias m shared H u (k a) own (j+1) := by
  73:           simpa [Alias,event,hm,hc] using na
  74:         have hp : ¬PreAny D m shared H u (k a) own (j+1) := by
  75:           simpa [PreAny,event,hm,hc] using np
  76:         simp only [cached,fresh,run,hm,hc]
  77:         exact congrArg (fun r : View I A (Option O) => ((i,a)::r.1,r.2))
  78:           (ih a own (j+1) ha hp)
  79:     | renew =>
  80:       have ho : own i = none := by
  81:         by_contra h; exact na (by simp [Alias,event,hm,h])
  82:       have hd : D i = none := by
  83:         by_contra h; exact np (by simp [PreAny,event,hm,h])
  84:       have ha : ¬Alias m shared H u
  85:           (k (if shared i then H i else u j))
  86:           (put own i (if shared i then H i else u j)) (j+1) := by
  87:         simpa [Alias,event,hm,ho] using na
  88:       have hp : ¬PreAny D m shared H u
  89:           (k (if shared i then H i else u j))
  90:           (put own i (if shared i then H i else u j)) (j+1) := by
  91:         simpa [PreAny,event,hm,hd] using np
  92:       simpa [cached,fresh,run,hm,ho,hd] using
  93:         congrArg (fun r : View I A (Option O) =>
  94:           ((i,if shared i then H i else u j)::r.1,r.2))
  95:           (ih _ _ (j+1) ha hp)
  96:
  97: theorem hop12_point [DecidableEq I] (m : Nat → Mode)
  98:     (shared : I → Prop) (H : I → A) (D : Table I A) (u : Nat → A)
  99:     (p : Program I A O)
 100:     (na : ¬Alias m shared H u p (fun _ => none) 0)
 101:     (np : ¬PreAny D m shared H u p (fun _ => none) 0) :
 102:     cached m shared H D u p (fun _ => none) 0 =
 103:       fresh m shared H D u p (fun _ => none) 0 :=
 104:   cached_fresh_safe m shared H D u p _ 0 na np
 105:
 106: /-- Renew-only transport: full old logs/output, with explicit success tag.
 107: All round141 theorems about these views therefore retain their statements. -/
 108: theorem renew_only [DecidableEq I] (shared : I → Prop) (H : I → A)
 109:     (D own : Table I A) (u : Nat → A) (p : Program I A O) (j : Nat) :
 110:     fresh (fun _ => .renew) shared H D u p own j =
 111:       ((Round139.fresh shared H u p j).1,some (Round139.fresh shared H u p j).2) := by
 112:   induction p generalizing own j with
 113:   | done o => rfl
 114:   | ask i k ih => simp [fresh,run,Round139.fresh,ih]
 115:
 116: #print axioms cached_fresh_safe
 117: #print axioms hop12_point
 118: #print axioms renew_only
 119: end AspisRR.Round142
```

## AspisRR142Suffix.lean

SHA256: 45ed18496ab83ab4f05ce96b86296c2713ec58a0a7820bb14f6d7d1d25575be0

```lean
   1: import AspisRR142Modes
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round142
   6: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   7: open AspisV8PairedCommitment
   8: attribute [local instance] Classical.propDecidable
   9: variable {I A O : Type} [DecidableEq I]
  10:
  11: def replay (D : Table I A) (log : List (I × A)) : Table I A :=
  12:   log.foldl (fun t r => put t r.1 r.2) D
  13:
  14: theorem replay_overlay (D : Table I A) (log : List (I × A)) (i : I) :
  15:     replay D log i = (Round139.cache log i).or (D i) := by
  16:   induction log generalizing D with
  17:   | nil => rfl
  18:   | cons r log ih =>
  19:     simp only [replay,List.foldl_cons]
  20:     change replay (put D r.1 r.2) log i = _
  21:     rw [ih]
  22:     have hn := ih (put (fun _ => none) r.1 r.2)
  23:     change replay (put (fun _ => none) r.1 r.2) log i = _ at hn
  24:     change _ = (replay (put (fun _ => none) r.1 r.2) log i).or (D i)
  25:     rw [hn]
  26:     cases h : Round139.cache log i <;> by_cases hi : i = r.1 <;>
  27:       simp [h,put,hi]
  28:
  29: /-- Any shared answer in the full fresh log is H, including CACHE reads.
  30: The invariant says only that earlier shared honest answers were H. -/
  31: theorem shared_answers (m : Nat → Mode) (S : I → Prop) (H : I → A)
  32:     (D : Table I A) (u : Nat → A) (p : Program I A O)
  33:     (own : Table I A) (j : Nat)
  34:     (inv : ∀ i a, S i → own i = some a → a = H i) :
  35:     ∀ i a, (i,a) ∈ (fresh m S H D u p own j).1 → S i → a = H i := by
  36:   induction p generalizing own j with
  37:   | done o => simp [fresh,run]
  38:   | ask x k ih =>
  39:     cases hm : m j with
  40:     | cache =>
  41:       cases hc : own x with
  42:       | none => simp [fresh,run,hm,hc]
  43:       | some b =>
  44:         intro i a hr hs
  45:         simp only [fresh,run,hm,hc,List.mem_cons,Prod.mk.injEq] at hr
  46:         rcases hr with ⟨rfl,rfl⟩ | hr
  47:         · exact inv i a hs hc
  48:         · exact ih b own (j+1) inv i a hr hs
  49:     | renew =>
  50:       let b := if S x then H x else u j
  51:       have inv' : ∀ i a, S i → put own x b i = some a → a = H i := by
  52:         intro i a hs he
  53:         by_cases hi : i = x
  54:         · subst i; simpa [put,b,hs] using he.symm
  55:         · exact inv i a hs (by simpa [put,hi] using he)
  56:       intro i a hr hs
  57:       simp only [fresh,run,hm,Bool.false_eq_true,ite_false,List.mem_cons,Prod.mk.injEq] at hr
  58:       rcases hr with ⟨rfl,rfl⟩ | hr
  59:       · simp [hs]
  60:       · exact ih b _ (j+1) inv' i a hr hs
  61:
  62: private theorem replay_constant (log : List (I × A)) (D : Table I A)
  63:     (i : I) (a : A) (init : D i = none ∨ D i = some a)
  64:     (same : ∀ b, (i,b) ∈ log → b = a) :
  65:     replay D log i = none ∨ replay D log i = some a := by
  66:   induction log generalizing D with
  67:   | nil => exact init
  68:   | cons r log ih =>
  69:     apply ih (put D r.1 r.2)
  70:     · by_cases h : i = r.1
  71:       · right
  72:         have hv := same r.2 (by simp [h])
  73:         simp [put,h,hv]
  74:       · simpa [put,h] using init
  75:     · intro b hb; exact same b (by simp [hb])
  76:
  77: /-- STOP5: replaying the FULL fresh log and the non-shared-only overlay
  78: complete to the same H. No no-Alias or no-PreAny premise is needed. -/
  79: theorem full_log_completion (m : Nat → Mode) (S : I → Prop) (H : I → A)
  80:     (D : Table I A) (u : Nat → A) (p : Program I A O) :
  81:     complete (Round139.cache (fresh m S H D u p (fun _ => none) 0).1) H =
  82:       complete (Round139.freshCache S (fresh m S H D u p (fun _ => none) 0).1) H := by
  83:   funext i
  84:   by_cases hs : S i
  85:   · have same := shared_answers m S H D u p (fun _ => none) 0 (by simp) i
  86:     have hc := replay_constant (fresh m S H D u p (fun _ => none) 0).1
  87:       (fun _ => none) i (H i) (Or.inl rfl) (fun a h => same a h hs)
  88:     change Round139.cache _ i = none ∨ Round139.cache _ i = some (H i) at hc
  89:     rcases hc with hc | hc <;> simp [complete,Round139.freshCache,hs,hc]
  90:   · simp [complete,Round139.freshCache,hs]
  91:
  92: /-- No-PreAny also protects shared prefix entries: events conservatively
  93: include shared RENEWs. CACHE can only refer to an earlier honest RENEW. -/
  94: theorem prefix_untouched (m : Nat → Mode) (S : I → Prop) (H : I → A)
  95:     (D : Table I A) (u : Nat → A) (p : Program I A O) (own : Table I A) (j : Nat)
  96:     (inv : ∀ i, own i ≠ none → D i = none)
  97:     (np : ¬PreAny D m S H u p own j) :
  98:     ∀ i a, (i,a) ∈ (fresh m S H D u p own j).1 → D i = none := by
  99:   induction p generalizing own j with
 100:   | done o => simp [fresh,run]
 101:   | ask x k ih =>
 102:     cases hm : m j with
 103:     | cache =>
 104:       cases hc : own x with
 105:       | none => simp [fresh,run,hm,hc]
 106:       | some b =>
 107:         have np' : ¬PreAny D m S H u (k b) own (j+1) := by
 108:           simpa [PreAny,event,hm,hc] using np
 109:         intro i a hr
 110:         simp only [fresh,run,hm,hc,List.mem_cons,Prod.mk.injEq] at hr
 111:         rcases hr with ⟨rfl,rfl⟩ | hr
 112:         · exact inv i (by simp [hc])
 113:         · exact ih b own (j+1) inv np' i a hr
 114:     | renew =>
 115:       have hd : D x = none := by
 116:         by_contra h; exact np (by simp [PreAny,event,hm,h])
 117:       let b := if S x then H x else u j
 118:       have np' : ¬PreAny D m S H u (k b) (put own x b) (j+1) := by
 119:         simpa [PreAny,event,hm,hd,b] using np
 120:       have inv' : ∀ i, put own x b i ≠ none → D i = none := by
 121:         intro i hi
 122:         by_cases hx : i = x
 123:         · simpa [hx] using hd
 124:         · apply inv i; simpa [put,hx] using hi
 125:       intro i a hr
 126:       simp only [fresh,run,hm,Bool.false_eq_true,ite_false,List.mem_cons,Prod.mk.injEq] at hr
 127:       rcases hr with ⟨rfl,rfl⟩ | hr
 128:       · exact hd
 129:       · exact ih b _ (j+1) inv' np' i a hr
 130:
 131: private theorem replay_absent (log : List (I × A)) (D : Table I A)
 132:     (i : I) (absent : ∀ a, (i,a) ∉ log) : replay D log i = D i := by
 133:   induction log generalizing D with
 134:   | nil => rfl
 135:   | cons r log ih =>
 136:     have hn : i ≠ r.1 := by intro h; exact absent r.2 (by simp [h])
 137:     simpa [replay,List.foldl_cons,put,hn] using
 138:       ih (put D r.1 r.2) (fun a h => absent a (by simp [h]))
 139:
 140: /-- Exact suffix oracle: outside D1 it is complete freshCache H; inside D1
 141: it retains D1's value. D1 need not be consistent with H. -/
 142: theorem suffix_oracle (m : Nat → Mode) (S : I → Prop) (H : I → A)
 143:     (D : Table I A) (u : Nat → A) (p : Program I A O)
 144:     (na : ¬Alias m S H u p (fun _ => none) 0)
 145:     (np : ¬PreAny D m S H u p (fun _ => none) 0) (i : I) :
 146:     complete (replay D (cached m S H D u p (fun _ => none) 0).1) H i =
 147:       if D i = none then
 148:         complete (Round139.freshCache S (fresh m S H D u p (fun _ => none) 0).1) H i
 149:       else (D i).getD (H i) := by
 150:   rw [hop12_point m S H D u p na np]
 151:   by_cases hd : D i = none
 152:   · simp only [hd,ite_true,complete,replay_overlay,Option.or_none]
 153:     exact congrFun (full_log_completion m S H D u p) i
 154:   · have untouched := prefix_untouched m S H D u p (fun _ => none) 0 (by simp) np
 155:     have absent : ∀ a, (i,a) ∉ (fresh m S H D u p (fun _ => none) 0).1 :=
 156:       fun a h => hd (untouched i a h)
 157:     simp only [hd,ite_false,complete,replay_absent _ D i absent]
 158:
 159: #print axioms replay_overlay
 160: #print axioms shared_answers
 161: #print axioms full_log_completion
 162: #print axioms prefix_untouched
 163: #print axioms suffix_oracle
 164: end AspisRR.Round142
```
