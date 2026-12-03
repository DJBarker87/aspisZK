import AspisRRBlitzB2aAccepted
import AspisRR222Verifier
import AspisRR223Bind
import AspisRR221Domain

/-! Corrected statement binding: accepted inputs, actual row reads, an actual
joint-log budget, and the explicit fixed domain-prefix target event. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2a
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortStoredExperimentC4
open AspisRR.Round77 AspisRR.Round222 AspisRR.Round223 AspisRR.Round220

theorem shared_rowread_binding {O : Type} (iv : State) (Q : Nat) (H : Bytes → State)
    (v : View Bytes State O) (consistent : ∀ a ∈ v.1, a.2 = H a.1)
    (budget : firstReads (fun _ => none) v.1 ≤ Q)
    (x y : AspisRR.Public) (r r' : State) (p p' : Nat → Bytes)
    (i k : Nat) (q : Bytes) (u w : State)
    (hi : v.1[i]? = some (q,u)) (hk : v.1[k]? = some (q,w))
    (left : RowRead x v.1 r p i q u) (right : RowRead y v.1 r' p' k q w) :
    x.pubBytes = y.pubBytes ∨ BinCombinedMerkleCollision.Coll iv Q v ∨ DomainPrefixAnswer v.1 := by
  rcases left with ⟨n, _, cl⟩ | ⟨s, n, j, eq, _, _, cl⟩
  · rcases right with ⟨m, _, cr⟩ | ⟨t, m, j', eq', _, _, cr⟩
    · rcases chain_last_binding88 iv Q H v consistent budget x y r r' p p' n m i k u w cl cr q hi hk with h | h
      · exact Or.inl h.2.1
      · exact Or.inr h
    · obtain ⟨s0, hread⟩ := chain_read cl
      have he := congrArg Prod.fst (Option.some.inj (hread.symm.trans hi))
      exact (producing_ne_challenge x r s0 t p n (he.trans eq')).elim
  · rcases right with ⟨m, _, cr⟩ | ⟨t, m, j', eq', _, _, cr⟩
    · obtain ⟨t0, hread⟩ := chain_read cr
      have he := congrArg Prod.fst (Option.some.inj (hread.symm.trans hk))
      exact (producing_ne_challenge y r' t0 s p' m (he.trans eq)).elim
    · have es : s = t := List.ofFn_injective
        (List.append_cancel_right (show bytes s ++ [1] = bytes t ++ [1] from eq.symm.trans eq'))
      rcases chain_binding_cross88 iv Q H v consistent budget x y r r' p p' n m j j' s t cl cr es with h | h
      · exact Or.inl h.2.1
      · exact Or.inr h

theorem accepted_rowShape_sep (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Input)
    (accepted : (eval H (AspisR33.HitMass.verifier D AspisRR.RealKSBridge.dsep i)).2 = true) :
    RowShape D i.stored H i.statement i.proof := by
  have valid := accepted_valid_rows D H i accepted
  constructor
  · have hv := valid 0 (by omega)
    cases hm : modelMessage D H i 0 with
    | initial root => exact ⟨root, hm⟩
    | payload b => rw [hm] at hv; exact hv.elim
  · intro n hlo hhi
    have hv := valid n hhi
    cases hm : modelMessage D H i n with
    | initial root =>
      cases n with
      | zero => omega
      | succ n => rw [hm] at hv; exact hv.elim
    | payload b => exact ⟨b, hm⟩

abbrev rowsLog (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Input) :=
  (eval H (AspisR33.rowsR33 (AspisR33.pr D) i.stored i.proof 40 0 ⟨i.statement, []⟩)).1

theorem verifier_rows_split (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Input) :
    ∃ tail, verifierLog D H i = rowsLog D H i ++ tail := by
  unfold verifierLog AspisR33.HitMass.verifier AspisR33.Decision.verifier
  rw [eval_bind]
  exact ⟨_, rfl⟩

/-- Shared addresses of two accepted sampler-row logs bind their public bytes,
outside the existing collision event and the domain-prefix answer event. -/
theorem accepted_statement_rows_bound (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (H : Bytes → State) (i i' : Input)
    (accepted : (eval H (AspisR33.HitMass.verifier D AspisRR.RealKSBridge.dsep i)).2 = true)
    (accepted' : (eval H (AspisR33.HitMass.verifier D AspisRR.RealKSBridge.dsep i')).2 = true)
    (different : i.statement.pubBytes ≠ i'.statement.pubBytes)
    (budget : firstReads (fun _ => none) (verifierLog D H i ++ verifierLog D H i') ≤ Q)
    (q : Bytes) (left : q ∈ (rowsLog D H i).map Prod.fst) (right : q ∈ (rowsLog D H i').map Prod.fst) :
    BinCombinedMerkleCollision.Coll iv Q (verifierLog D H i ++ verifierLog D H i', ()) ∨
      DomainPrefixAnswer (verifierLog D H i ++ verifierLog D H i') := by
  obtain ⟨r, _, _, cl, _⟩ := verifier_rows_chained D i.stored H i.statement i.proof
    (accepted_rowShape_sep D H i accepted)
  obtain ⟨r', _, _, cr, _⟩ := verifier_rows_chained D i'.stored H i'.statement i'.proof
    (accepted_rowShape_sep D H i' accepted')
  obtain ⟨tl, el⟩ := verifier_rows_split D H i
  obtain ⟨tr, er⟩ := verifier_rows_split D H i'
  obtain ⟨av, hav, he⟩ := List.mem_map.mp left
  obtain ⟨bv, hbv, hf⟩ := List.mem_map.mp right
  obtain ⟨a, ha⟩ := List.getElem?_of_mem hav
  obtain ⟨b, hb⟩ := List.getElem?_of_mem hbv
  have ha' : (rowsLog D H i)[a]? = some (q, av.2) := by rw [← he]; exact ha
  have hb' : (rowsLog D H i')[b]? = some (q, bv.2) := by rw [← hf]; exact hb
  have al := (List.getElem?_eq_some_iff.mp ha').1
  have bl := (List.getElem?_eq_some_iff.mp hb').1
  let log := verifierLog D H i ++ verifierLog D H i'
  have aRead : log[a]? = some (q,av.2) := by
    dsimp only [log]
    rw [el, List.append_assoc, List.getElem?_append_left al]
    exact ha'
  have bRead : log[(verifierLog D H i).length + b]? = some (q,bv.2) := by
    dsimp only [log]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      er, List.getElem?_append_left bl]
    exact hb'
  have aChain : RowRead i.statement log r (PL D i.stored H i.statement i.proof) a q av.2 := by
    dsimp only [log]
    rw [el, List.append_assoc]
    exact (cl a q av.2 ha').append (tl ++ verifierLog D H i')
  have bChain : RowRead i'.statement log r' (PL D i'.stored H i'.statement i'.proof)
      ((verifierLog D H i).length + b) q bv.2 := by
    dsimp only [log]
    rw [er]
    exact RowRead.prepend (verifierLog D H i) ((cr b q bv.2 hb').append tr)
  have cons : ∀ av ∈ log, av.2 = H av.1 := by
    intro av hav
    rcases List.mem_append.mp hav with h | h
    · exact FS.eval_consistent H _ av h
    · exact FS.eval_consistent H _ av h
  exact (shared_rowread_binding iv Q H (log, ()) cons budget i.statement i'.statement
    r r' _ _ a _ q av.2 bv.2 aRead bRead aChain bChain).resolve_left different

open Classical in
def domainTargets : List State := (Finset.univ.filter DomainState).toList

theorem domain_targets_length : domainTargets.length ≤ 256 ^ 5 := by
  classical
  simpa only [domainTargets, Finset.length_toList] using AspisRR.Round221.domain_card

theorem domain_answer_target {O : Type} (v : View Bytes State O) (h : DomainPrefixAnswer v.1) :
    AspisRR.RealReuseKS.TargetHit domainTargets v := by
  classical
  obtain ⟨i, q, s, read, dom⟩ := h
  refine ⟨(q,s), List.mem_of_getElem? read, ?_⟩
  simpa only [domainTargets, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] using dom

theorem accepted_statement_rows_target (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (H : Bytes → State) (i i' : Input)
    (accepted : (eval H (AspisR33.HitMass.verifier D AspisRR.RealKSBridge.dsep i)).2 = true)
    (accepted' : (eval H (AspisR33.HitMass.verifier D AspisRR.RealKSBridge.dsep i')).2 = true)
    (different : i.statement.pubBytes ≠ i'.statement.pubBytes)
    (budget : firstReads (fun _ => none) (verifierLog D H i ++ verifierLog D H i') ≤ Q)
    (q : Bytes) (left : q ∈ (rowsLog D H i).map Prod.fst) (right : q ∈ (rowsLog D H i').map Prod.fst) :
    BinCombinedMerkleCollision.Coll iv Q (verifierLog D H i ++ verifierLog D H i', ()) ∨
      AspisRR.RealReuseKS.TargetHit domainTargets (verifierLog D H i ++ verifierLog D H i', ()) := by
  rcases accepted_statement_rows_bound D iv Q H i i' accepted accepted' different budget q left right with h | h
  · exact Or.inl h
  · exact Or.inr (domain_answer_target _ h)

end AspisRR.BlitzB2a
#check AspisRR.BlitzB2a.shared_rowread_binding
#check AspisRR.BlitzB2a.accepted_rowShape_sep
#check AspisRR.BlitzB2a.verifier_rows_split
#check AspisRR.BlitzB2a.domain_targets_length
#check AspisRR.BlitzB2a.domain_answer_target
#check AspisRR.BlitzB2a.accepted_statement_rows_bound
#check AspisRR.BlitzB2a.accepted_statement_rows_target
#print axioms AspisRR.BlitzB2a.shared_rowread_binding
#print axioms AspisRR.BlitzB2a.accepted_rowShape_sep
#print axioms AspisRR.BlitzB2a.verifier_rows_split
#print axioms AspisRR.BlitzB2a.accepted_statement_rows_bound
#print axioms AspisRR.BlitzB2a.domain_targets_length
#print axioms AspisRR.BlitzB2a.domain_answer_target
#print axioms AspisRR.BlitzB2a.accepted_statement_rows_target
