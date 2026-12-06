import AspisRR220Bytes

/-! Round 220, item 1 (chains): cross-phase binding.

Round 219's `chain_binding_root` compares two chains of the SAME phase.  `chain_binding_cross`
compares chains at any phases `n, m <= 64` whose states are equal: either the phases and the
public data agree (as in round 219), or the all-address collision `Coll` holds, or some oracle
answer in the log is a domain-prefixed state (`DomainPrefixAnswer`).  The last event is about
answers only; it is not covered by `Coll` (a reseed or initial frame read EARLIER than the state
it contains is `Coll`; read LATER it is not). -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round220
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 AspisRR.Round77

/-- The init frame determines the first root (as round 219's `start_root`). -/
theorem start_root (x y : Public) (a b : State)
    (eq : Fixed.semanticStartAddress x a = Fixed.semanticStartAddress y b) : a = b := by
  have hp := start_public x y a b eq
  simp only [Fixed.semanticStartAddress, RawTranscriptFrameBytes.publicInit] at eq
  rw [hp] at eq
  have e := List.append_cancel_left eq
  exact List.ofFn_injective e

/-- The state of a chain is the answer of a read of the log. -/
theorem chain_state_read (x : Public) (log : List (Bytes × State)) (c1 : State)
    (payload : Nat → Bytes) (n j : Nat) (s : State)
    (chain : ChainAt x log c1 payload n j s) : ∃ a, log[j]? = some (a, s) := by
  cases chain with
  | start _ _ read => exact ⟨_, read⟩
  | step _ _ _ _ _ _ _ _ read => exact ⟨_, read⟩
  | resume32 _ _ _ _ _ _ _ _ read => exact ⟨_, read⟩

theorem chain_state_domain (x : Public) (log : List (Bytes × State)) (c1 : State)
    (payload : Nat → Bytes) (n j : Nat) (s : State)
    (chain : ChainAt x log c1 payload n j s) (h : DomainState s) : DomainPrefixAnswer log := by
  obtain ⟨a, read⟩ := chain_state_read x log c1 payload n j s chain
  exact ⟨j, a, s, read, h⟩

theorem chain_binding_cross {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : FS.firstReads (fun _ => none) v.1 ≤ Q)
    (x y : Public) (L R : List (Bytes × State))
    (leftMem : ∀ a ∈ L, a ∈ v.1) (rightMem : ∀ a ∈ R, a ∈ v.1)
    (hL : L = v.1) (hR : R = v.1)
    (c1 c2 : State) (p q : Nat → Bytes) (n m j k : Nat) (s t : State)
    (hn : n ≤ 64) (hm : m ≤ 64) (leftChain : ChainAt x L c1 p n j s)
    (rightChain : ChainAt y R c2 q m k t) (same : s = t) :
    (n = m ∧ x.pubBytes = y.pubBytes ∧ c1 = c2 ∧ (55 ≤ n → x.tag = y.tag)) ∨
      BinCombinedMerkleCollision.Coll iv Q v ∨ DomainPrefixAnswer v.1 := by
  by_cases coll : BinCombinedMerkleCollision.Coll iv Q v
  · exact Or.inr (Or.inl coll)
  by_cases dp : DomainPrefixAnswer v.1
  · exact Or.inr (Or.inr dp)
  left
  have inject (a b : Bytes) (u w : State)
      (ha : (a,u) ∈ L) (hb : (b,w) ∈ R) (eq : u = w) : a = b := by
    have va : u = H a := consistent (a,u) (leftMem _ ha)
    have vb : w = H b := consistent (b,w) (rightMem _ hb)
    have ea : (a,H a) ∈ v.1 := by simpa [va] using leftMem _ ha
    have eb : (b,H b) ∈ v.1 := by simpa [vb] using rightMem _ hb
    exact (Round50.recorded_equal_or_collision iv Q H v consistent budget
      a b ea eb (va.symm.trans (eq.trans vb))).resolve_right coll
  have domainAns (n' j' : Nat) (u : State) (ch : ChainAt x L c1 p n' j' u) (h : DomainState u) :
      False := by
    apply dp
    have := chain_state_domain x L c1 p n' j' u ch h
    rwa [hL] at this
  have domainAnsR (n' j' : Nat) (u : State) (ch : ChainAt y R c2 q n' j' u) (h : DomainState u) :
      False := by
    apply dp
    have := chain_state_domain y R c2 q n' j' u ch h
    rwa [hR] at this
  induction leftChain generalizing m k t with
  | start j s read =>
    cases rightChain with
    | start k t other =>
      have eq := inject _ _ _ _ (List.mem_of_getElem? read) (List.mem_of_getElem? other) same
      exact ⟨rfl, start_public x y c1 c2 eq, start_root x y c1 c2 eq, by omega⟩
    | step m k' k sr ur prior' earlier bound readR =>
      have eq := inject _ _ _ _ (List.mem_of_getElem? read) (List.mem_of_getElem? readR) same
      exact (domainAnsR m k' sr prior'
        (start_cross x y c1 c2 sr q (m+1) (by omega) (by omega) eq)).elim
    | resume32 m k' k sr ur prior' sel earlier readR => omega
  | step n j k s tl prior earlier bound read ih =>
    cases rightChain with
    | start k t other =>
      have eq := inject _ _ _ _ (List.mem_of_getElem? read) (List.mem_of_getElem? other) same
      exact (domainAns n j s prior
        (start_cross y x c2 c1 s p (n+1) (by omega) (by omega) eq.symm)).elim
    | step m k' k sr ur prior' earlierR boundR readR =>
      have eq := inject _ _ _ _ (List.mem_of_getElem? read) (List.mem_of_getElem? readR) same
      have fin (pastN : n = m ∧ x.pubBytes = y.pubBytes ∧ c1 = c2 ∧ (55 ≤ n → x.tag = y.tag))
          (no55 : n + 1 ≠ 55) :
          n + 1 = m + 1 ∧ x.pubBytes = y.pubBytes ∧ c1 = c2 ∧ (55 ≤ n + 1 → x.tag = y.tag) := by
        refine ⟨by omega, pastN.2.1, pastN.2.2.1, ?_⟩
        intro h; exact pastN.2.2.2 (by omega)
      rcases producing_cross x y c1 c2 s sr p q (n+1) (m+1) (by omega) (by omega) (by omega)
        (by omega) eq with eqph | ⟨hA, hA', ss⟩ | ⟨h55, habs, ex⟩ | ⟨h55, habs, ex⟩
      · have nm : n = m := by omega
        subst nm
        have prev := producing_predecessor x y c1 c2 s sr p q (n+1) (by omega) eq
        have past := ih n k' sr (by omega) (by omega) prior' prev
        refine ⟨rfl, past.2.1, past.2.2.1, ?_⟩
        intro hn55
        by_cases atTag : n+1 = 55
        · rw [atTag] at eq
          exact reseed_tag x y c1 c2 s sr p q eq
        · exact past.2.2.2 (by omega)
      · have past := ih m k' sr (by omega) (by omega) prior' ss
        have := fin past (by unfold IsAdv at hA; omega)
        exact this
      · exact (domainAnsR m k' sr prior' (reseed_domain _ _ _ (by
          rw [producing_reseed] at ex; exact ex))).elim
      · exact (domainAns n j s prior (reseed_domain _ _ _ (by
          rw [producing_reseed] at ex; exact ex))).elim
    | resume32 m k' k sr ur prior' sel earlierR readR => omega
  | resume32 n j k s tl prior selected earlier read ih => omega

/-- The form used for first reads: two chains read the SAME address as their frames of phases
`n+1` and `m+1`.  The answers are equal because the log is consistent, so the extended chains
have equal states and `chain_binding_cross` applies. -/
theorem frame_binding {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : FS.firstReads (fun _ => none) v.1 ≤ Q)
    (x y : Public) (c1 c2 : State) (p q : Nat → Bytes) (n m j k kL kR : Nat) (s s' t t' : State)
    (hn : n + 1 ≤ 64) (hm : m + 1 ≤ 64)
    (leftChain : ChainAt x v.1 c1 p n j s) (rightChain : ChainAt y v.1 c2 q m k s')
    (eL : j < kL) (eR : k < kR)
    (readL : v.1[kL]? = some (producingInput x c1 p (n+1) s, t))
    (readR : v.1[kR]? = some (producingInput y c2 q (m+1) s', t'))
    (sameAddr : producingInput x c1 p (n+1) s = producingInput y c2 q (m+1) s') :
    (n + 1 = m + 1 ∧ x.pubBytes = y.pubBytes ∧ c1 = c2 ∧ (55 ≤ n + 1 → x.tag = y.tag)) ∨
      BinCombinedMerkleCollision.Coll iv Q v ∨ DomainPrefixAnswer v.1 := by
  have vt : t = H (producingInput x c1 p (n+1) s) :=
    consistent _ (List.mem_of_getElem? readL)
  have vt' : t' = H (producingInput y c2 q (m+1) s') :=
    consistent _ (List.mem_of_getElem? readR)
  have same : t = t' := by rw [vt, vt', sameAddr]
  exact chain_binding_cross iv Q H v consistent budget x y v.1 v.1 (fun a h => h) (fun a h => h)
    rfl rfl c1 c2 p q (n+1) (m+1) kL kR t t' hn hm
    (ChainAt.step n j kL s t leftChain eL (by omega) readL)
    (ChainAt.step m k kR s' t' rightChain eR (by omega) readR) same

#print axioms chain_state_read
#print axioms chain_binding_cross
#print axioms frame_binding
end AspisRR.Round220
end
