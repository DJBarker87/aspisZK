# Round 117 complete line-numbered sources

All results are conditional authored operational-model mathematics.

## AspisRR117AcceptedSum.lean

```lean
   1: import AspisRR117Sum
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round117
   6: open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
   7: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   8: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
   9: open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
  10: open PVSim.Round23 PVSim.Round23.Provenance
  11: open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
  12: attribute [local instance] Classical.propDecidable
  13:
  14: /-- Exactly the accepted reused event off the five unchanged charged events,
  15: on the same materialized observation. No budget or gate is added to it. -/
  16: def acceptedResidual (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
  17:     (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
  18:     (z : List (Bytes × State) × ((Outcome × Bool) × List VisitTrace.Origin × List (Invocation SRun))) : Prop :=
  19:   RootSplit.ReusedAccept (Round47.own T) (z.1,z.2.1) coins ∧
  20:   ¬ Round64.MissingLabelSHA2 D z ∧ ¬ Round56.Collision iv Q z ∧
  21:   ¬ Round67.DuplicateHonestLeaf z ∧ ¬ Round80.Outside2 D z ∧ ¬ Round56.Reuse D z
  22:
  23: /-- Same-event accepted sum, with the precise expectation still present.
  24: The missing numerical pointwise verifier bound is NOT a hypothesis here.
  25: Consequently this does not assert the requested Q_H + Q_S + 1 result. -/
  26: theorem accepted_residual_sum (x0 : Public) (iv : State) (n c Q K : Nat)
  27:     (sample : Nat → Fin n → Program Bytes State Public)
  28:     (runs : Public → History → Law SRun)
  29:     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
  30:     (provider : ChronologicalProviderFixed n c code)
  31:     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
  32:     (sourceBudget : Round71.SourceOpeningBudget code)
  33:     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
  34:     (coins : HonestIdeal.Coins) :
  35:     let T := VisitTrace.experiment D AspisR33.dV_aspisR33
  36:       (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
  37:     (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
  38:     (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
  39:     (∀ (H : Bytes → State) (j : Nat) (f : Round72.QueryCut) (s : Round105.Selection),
  40:       (Round72.cuts H T [] [])[j]? = some f →
  41:       Round110.selector (Round105.prefixOfCut f) = some s →
  42:       Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 ≤ K) →
  43:     lazyMean (Round104.materialize T) emptyTable
  44:       (fun r => if acceptedResidual D iv Q T coins r.2 then (1 : ℚ) else 0) ≤
  45:     lazyMean (Round104.materialize T) emptyTable
  46:       (fun r => (gateCount (Round72.cuts (Round56.oracle r.2) T [] []) : ℚ)) *
  47:         ((Nat.choose (264*K) 22 : ℚ) / Nat.choose 262144 22) := by
  48:   intro T honest budget ownerBound
  49:   apply le_trans _ (chronological_sum iv Q K T
  50:     (fun H => Round71.operational_budgets H sample code sourceBudget nc pc adv D) ownerBound)
  51:   apply OracleProgramLawExt.lazyMean_le_of_eval
  52:   intro H
  53:   rw [Round104.materialize_eval]
  54:   by_cases event : acceptedResidual D iv Q T coins (run H T)
  55:   · obtain ⟨accepted,noMissing,noCollision,noDuplicate,noOutside,noReuse⟩ := event
  56:     let J := Round56.oracle (run H T)
  57:     have agree : ∀ av ∈ (run H T).1, J av.1 = av.2 := by
  58:       intro av mem
  59:       have consistent : ∀ q ∈ (run H T).1, q.2 = H q.1 := by
  60:         rw [congrArg Prod.fst (run_projection H T)]
  61:         exact FS.eval_consistent H _
  62:       exact (OracleProgramReplay.oracleOf_eq H _ consistent av.1
  63:         (List.mem_map.mpr ⟨av,mem,rfl⟩)).trans (consistent av mem).symm
  64:     have replay : run J T = run H T := Round37.run_agrees T H J agree
  65:     have projection : eval J (erase T) = ((run H T).1,(run H T).2.1) := by
  66:       rw [← run_projection J T,replay]
  67:     have hit : ∃ j, Round116.E_j iv Q J T j :=
  68:       Round116.accepted_E_inclusion J x0 iv n c Q
  69:         (eval J (erase T)).2.1.hashCalls (Round75.samplerReads J T)
  70:         sample runs code provider law sourceBudget nc pc adv D coins (honest J) budget
  71:         (by rw [projection]; exact accepted)
  72:         (by change ¬ Round64.MissingLabelSHA2 D (run J T); rw [replay]; exact noMissing)
  73:         (by change ¬ Round56.Collision iv Q (run J T); rw [replay]; exact noCollision)
  74:         (by change ¬ Round67.DuplicateHonestLeaf (run J T); rw [replay]; exact noDuplicate)
  75:         (by change ¬ Round80.Outside2 D (run J T); rw [replay]; exact noOutside)
  76:         (by change ¬ Round56.Reuse D (run J T); rw [replay]; exact noReuse) (le_refl _) rfl
  77:     change ∃ j, Round116.E_j iv Q (Round56.oracle (run H T)) T j at hit
  78:     have event : acceptedResidual D iv Q T coins (run H T) :=
  79:       ⟨accepted,noMissing,noCollision,noDuplicate,noOutside,noReuse⟩
  80:     simp only [ite_eq_left event,ite_eq_left hit,le_refl]
  81:   · simp only [ite_eq_right event]
  82:     split <;> norm_num
  83:
  84: set_option pp.proofs false in
  85: #print accepted_residual_sum
  86: #print axioms accepted_residual_sum
  87: end AspisRR.Round117
  88: end
```

## AspisRR117Count.lean

```lean
   1: import AspisRR116ChainUniqueness
   2: import AspisRR116OperationalBound
   3:
   4: set_option autoImplicit false
   5: noncomputable section
   6: namespace AspisRR.Round117
   7: open FS FS2 AspisV8PairedCommitment AspisR1
   8: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   9: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  10: open AspisRR.Repaired AspisRR.VisitTrace
  11: open PVSim.Round23 PVSim.Round23.Provenance
  12: attribute [local instance] Classical.propDecidable
  13:
  14: /-- Count actual chronological occurrences, including cache hits. -/
  15: def gateCount (xs : List Round72.QueryCut) : Nat :=
  16:   (xs.filter (fun f => Round116.Gate (Round105.prefixOfCut f))).length
  17:
  18: /-- The verifier contribution is kept explicit until its operational bound
  19: is proved. It is not replaced by the number of submitted proofs. -/
  20: def verifierCount (xs : List Round72.QueryCut) : Nat :=
  21:   (xs.filter (fun f => Round116.Gate (Round105.prefixOfCut f) ∧
  22:     f.origin = .verifier)).length
  23:
  24: /-- Paid-origin accounting needs no chain agreement or collision premise.
  25: This is a decomposition, not the requested bound with ONE verifier slot. -/
  26: theorem origin_accounting (xs : List Round72.QueryCut) :
  27:     gateCount xs ≤
  28:       (xs.filter (fun f => f.origin = .adversary)).length +
  29:       (xs.filter (fun f => f.origin = .sampler)).length + verifierCount xs := by
  30:   induction xs with
  31:   | nil => exact Nat.le_refl 0
  32:   | cons f xs ih =>
  33:     by_cases gate : Round116.Gate (Round105.prefixOfCut f)
  34:     · have origin := gate
  35:       obtain ⟨s,selected,earliest,origin⟩ := origin
  36:       change Round115.OriginGate f.origin at origin
  37:       cases ho : f.origin <;>
  38:         simp_all [gateCount,verifierCount,List.filter,Round115.OriginGate] <;> omega
  39:     · cases ho : f.origin <;>
  40:         simp_all [gateCount,verifierCount,List.filter] <;> omega
  41:
  42: /-- Exact operational adversary and sampler accounting. No verifier count
  43: hypothesis, independence law, or modified prefix gate is introduced. -/
  44: theorem operational_paid_accounting {Seed : Type} (H : Bytes → State)
  45:     (sample : Nat → Seed → Program Bytes State Public)
  46:     (code : Seed → Public → History → Program Bytes State (JointCall SRun))
  47:     (nc pc : Nat → Seed) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
  48:     (Q_H Q_S : Nat) :
  49:     let T := VisitTrace.experiment D AspisR33.dV_aspisR33
  50:       (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
  51:     (eval H (erase T)).2.1.hashCalls ≤ Q_H →
  52:     Round75.samplerReads H T = Q_S →
  53:     gateCount (Round72.cuts H T [] []) ≤
  54:       Q_H + Q_S + verifierCount (Round72.cuts H T [] []) := by
  55:   intro T hashBudget samplerTotal
  56:   have paid : (Round72.family H T).card = (eval H (erase T)).2.1.hashCalls + 1 :=
  57:     Round72.operational_count H sample code nc pc adv D AspisR33.dV_aspisR33
  58:   simp only [Round72.family,Finset.card_range] at paid
  59:   have advEq : ((Round72.cuts H T [] []).filter
  60:       (fun f => f.origin = .adversary)).length = (eval H (erase T)).2.1.hashCalls := by
  61:     change (Round72.paid H T).length = _
  62:     omega
  63:   have split := origin_accounting (Round72.cuts H T [] [])
  64:   rw [advEq] at split
  65:   change _ + Round75.samplerReads H T + _ ≥ _ at split
  66:   omega
  67:
  68: #print operational_paid_accounting
  69: #print axioms origin_accounting
  70: #print axioms operational_paid_accounting
  71: end AspisRR.Round117
  72: end
```

## AspisRR117Sum.lean

```lean
   1: import AspisRR117Count
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round117
   6: open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
   7: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   8: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
   9: open AspisV8R19.OracleResampling
  10: open AspisRR.VisitTrace PVSim.Round23 PVSim.Round23.Provenance
  11: attribute [local instance] Classical.propDecidable
  12: local instance : DecidableEq State := Classical.decEq State
  13:
  14: private theorem le_univ_sup {A : Type} [Fintype A] (f : A → Nat) (a : A) :
  15:     f a ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ a)
  16:
  17: /-- Deterministic finite horizon, from the finite branching of the existing
  18: trace. It is not a bound on adversary work or on first reads. -/
  19: def horizon {O : Type} : Trace SRun O → Nat
  20:   | .done _ => 0
  21:   | .visit _ _ _ next => horizon next
  22:   | .ask _ _ next => (Finset.univ.sup (fun v => horizon (next v))) + 1
  23:
  24: attribute [local irreducible] horizon
  25:
  26: theorem length_le_horizon {O : Type} (H : Bytes → State) (T : Trace SRun O) :
  27:     (Round72.cuts H T [] []).length ≤ horizon T := by
  28:   have bound : ∀ log calls, (Round72.cuts H T log calls).length ≤ horizon T := by
  29:     induction T with
  30:     | done o => intro log calls; simp only [Round72.cuts,List.length_nil,horizon,le_refl]
  31:     | visit x h c next ih =>
  32:       intro log calls
  33:       simpa only [Round72.cuts,horizon] using ih log (calls ++ [⟨x,h,c,(run H next).1⟩])
  34:     | ask origin a next ih =>
  35:       intro log calls
  36:       have mx : horizon (next (H a)) ≤ Finset.univ.sup (fun v => horizon (next v)) :=
  37:         le_univ_sup (fun v => horizon (next v)) (H a)
  38:       simp only [Round72.cuts,List.length_cons,horizon]
  39:       exact Nat.add_le_add_right ((ih (H a) _ _).trans mx) 1
  40:   exact bound [] []
  41:
  42: private theorem mean_sum {O I : Type} (p : Program Bytes State O)
  43:     (t : Table Bytes State) (indices : Finset I) (score : I → View Bytes State O → ℚ) :
  44:     lazyMean p t (fun r => ∑ j ∈ indices, score j r) =
  45:       ∑ j ∈ indices, lazyMean p t (score j) := by
  46:   induction p generalizing t score with
  47:   | done o => rfl
  48:   | ask a next ih =>
  49:     simp only [lazyMean]
  50:     cases hit : t a with
  51:     | some v => exact ih v t (fun j r => score j ((a,v)::r.1,r.2))
  52:     | none =>
  53:       simp only [ih]
  54:       unfold mean
  55:       rw [Finset.sum_comm]
  56:       rw [Finset.sum_div]
  57:
  58: /-- Replay preserves the entire chronological cut ledger, including origins,
  59: strict prefixes and invocation data. -/
  60: theorem cuts_agree {O : Type} (H J : Bytes → State) (T : Trace SRun O)
  61:     (agree : ∀ av ∈ (run H T).1, J av.1 = av.2)
  62:     (log : List (Bytes × State)) (calls : List (Invocation SRun)) :
  63:     Round72.cuts J T log calls = Round72.cuts H T log calls := by
  64:   induction T generalizing log calls with
  65:   | done o => rfl
  66:   | ask origin a next ih =>
  67:     have head : J a = H a := agree _ List.mem_cons_self
  68:     simp only [Round72.cuts,head]
  69:     rw [ih (H a) (fun av mem => agree av (List.mem_cons_of_mem _ mem))]
  70:   | visit x h c next ih =>
  71:     have same := Round37.run_agrees next H J agree
  72:     simp only [Round72.cuts,same]
  73:     exact ih agree log _
  74:
  75: private theorem replay_agrees (H : Bytes → State) (T : Trace SRun (Outcome × Bool)) :
  76:     ∀ av ∈ (run H T).1, Round56.oracle (run H T) av.1 = av.2 := by
  77:   intro av mem
  78:   have consistent : ∀ q ∈ (run H T).1, q.2 = H q.1 := by
  79:     rw [congrArg Prod.fst (run_projection H T)]
  80:     exact FS.eval_consistent H _
  81:   exact (OracleProgramReplay.oracleOf_eq H _ consistent av.1
  82:     (List.mem_map.mpr ⟨av,mem,rfl⟩)).trans (consistent av mem).symm
  83:
  84: /-- Exact mass transport for the SAME stopped gate used in round116. -/
  85: theorem gate_mass (T : Trace SRun (Outcome × Bool)) (j : Nat) :
  86:     lazyMean (Round105.prefixProgram j T [] []) emptyTable
  87:       (fun r => if ∃ f, r.2 = some f ∧ Round116.Gate f then (1 : ℚ) else 0) =
  88:     lazyMean (Round104.materialize T) emptyTable
  89:       (fun r => if ∃ f, (Round72.cuts (Round56.oracle r.2) T [] [])[j]? = some f ∧
  90:         Round116.Gate (Round105.prefixOfCut f) then (1 : ℚ) else 0) := by
  91:   apply OracleProgramLawExt.lazyMean_eq_of_eval
  92:   intro H
  93:   rw [Round104.materialize_eval,cuts_agree H _ T (replay_agrees H T)]
  94:   rw [show (eval H (Round105.prefixProgram j T [] [])).2 =
  95:       ((Round72.cuts H T [] [])[j]?).map Round105.prefixOfCut from
  96:         Round105.prefixProgram_eval H T j [] []]
  97:   cases hc : (Round72.cuts H T [] [])[j]? <;> simp
  98:
  99: private theorem indexed_count (xs : List Round72.QueryCut) (n : Nat)
 100:     (bound : xs.length ≤ n) :
 101:     (∑ j ∈ Finset.range n, if ∃ f, xs[j]? = some f ∧
 102:       Round116.Gate (Round105.prefixOfCut f) then (1 : ℚ) else 0) = gateCount xs := by
 103:   induction n generalizing xs with
 104:   | zero =>
 105:     have eq : xs = [] := List.length_eq_zero_iff.mp (by omega)
 106:     subst xs
 107:     simp [gateCount]
 108:   | succ n ih =>
 109:     cases xs with
 110:     | nil => simp [gateCount]
 111:     | cons f xs =>
 112:       rw [Finset.sum_range_succ']
 113:       simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq]
 114:       have ex : (∃ g, f = g ∧ Round116.Gate (Round105.prefixOfCut g)) ↔
 115:           Round116.Gate (Round105.prefixOfCut f) := by simp
 116:       rw [ex,ih xs (by simpa using Nat.le_of_succ_le_succ bound)]
 117:       by_cases gate : Round116.Gate (Round105.prefixOfCut f) <;>
 118:         simp [gateCount,List.filter,gate,Nat.cast_add,Nat.cast_one,add_comm]
 119:
 120: /-- The actual finite union is bounded by the exact expected number of
 121: stopped selecting cuts times the fixed-envelope kernel. There is no count
 122: hypothesis in this theorem. The unresolved operational verifier contribution
 123: is therefore visible, rather than hidden in a premise claiming ≤ 1. -/
 124: theorem chronological_sum (iv : State) (Q K : Nat)
 125:     (T : Trace SRun (Outcome × Bool))
 126:     (openingBudget : ∀ H, ∀ v ∈ (run H T).2.2.2, Round71.OpeningBudget v.call.privateRun)
 127:     (ownerBound : ∀ (H : Bytes → State) (j : Nat) (f : Round72.QueryCut) (s : Round105.Selection), (Round72.cuts H T [] [])[j]? = some f →
 128:       Round110.selector (Round105.prefixOfCut f) = some s →
 129:       Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 ≤ K) :
 130:     lazyMean (Round104.materialize T) emptyTable
 131:       (fun r => if ∃ j, Round116.E_j iv Q (Round56.oracle r.2) T j then (1 : ℚ) else 0) ≤
 132:     lazyMean (Round104.materialize T) emptyTable
 133:       (fun r => (gateCount (Round72.cuts (Round56.oracle r.2) T [] []) : ℚ)) *
 134:         Round44.coverage K := by
 135:   let indices := Finset.range (horizon T)
 136:   calc
 137:     _ ≤ lazyMean (Round104.materialize T) emptyTable
 138:         (fun r => ∑ j ∈ indices,
 139:           if Round116.E_j iv Q (Round56.oracle r.2) T j then (1 : ℚ) else 0) := by
 140:       apply OracleProgramLawExt.lazyMean_le_of_eval
 141:       intro H
 142:       by_cases event : ∃ j, Round116.E_j iv Q
 143:           (Round56.oracle (eval H (Round104.materialize T)).2) T j
 144:       · have someEvent := event
 145:         obtain ⟨j,hit⟩ := event
 146:         have atCut := hit
 147:         obtain ⟨f,s,atCut,rest⟩ := atCut
 148:         have ji := (List.getElem?_eq_some_iff.mp atCut).1
 149:         have mem : j ∈ indices := Finset.mem_range.mpr
 150:           (lt_of_lt_of_le ji (length_le_horizon _ T))
 151:         have one := Finset.single_le_sum
 152:           (fun i (_ : i ∈ indices) => show (0 : ℚ) ≤
 153:             (if Round116.E_j iv Q (Round56.oracle (eval H (Round104.materialize T)).2) T i
 154:             then 1 else 0) by split <;> norm_num) mem
 155:         simpa only [ite_eq_left someEvent,ite_eq_left hit] using one
 156:       · simp only [if_neg event]
 157:         exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
 158:     _ = ∑ j ∈ indices, lazyMean (Round104.materialize T) emptyTable
 159:         (fun r => if Round116.E_j iv Q (Round56.oracle r.2) T j then (1 : ℚ) else 0) :=
 160:       mean_sum _ _ _ _
 161:     _ ≤ ∑ j ∈ indices,
 162:         lazyMean (Round105.prefixProgram j T [] []) emptyTable
 163:           (fun r => if ∃ f, r.2 = some f ∧ Round116.Gate f then (1 : ℚ) else 0) *
 164:             Round44.coverage K := Finset.sum_le_sum (fun j _ =>
 165:       Round116.per_index_product iv Q K T j openingBudget (ownerBound · j))
 166:     _ = _ := by
 167:       rw [← Finset.sum_mul]
 168:       congr 1
 169:       simp_rw [gate_mass]
 170:       rw [← mean_sum]
 171:       apply OracleProgramLawExt.lazyMean_eq_of_eval
 172:       intro H
 173:       exact indexed_count _ (horizon T) (length_le_horizon _ T)
 174:
 175: set_option pp.proofs false in
 176: #print chronological_sum
 177: #print axioms length_le_horizon
 178: #print axioms cuts_agree
 179: #print axioms gate_mass
 180: #print axioms chronological_sum
 181: end AspisRR.Round117
 182: end
```
