import AspisRR220Cross

/-! Round 223, item 1: the cross-phase binding for the whole chain, phases up to 88.

Round 220's `chain_binding_cross` carries the premises `n, m <= 64`.  A `ChainAt` chain has phase
at most 88 by construction (`chain_phase_le`), so no phase premise is needed here.  The chains of
the forged rows 32 to 39 (phases 73 to 88) are covered, including the `resume32` constructor: a
chain at phase 73 whose predecessor sits at a phase in 65 to 71 (the Q22 advances) rather than at
phase 72.

`step_merge` is the non-inductive core.  Two chains whose last steps (a `step` from phase `a` or a
`resume32` from phase `a` in 65 to 71, reaching phase `N`, and the same for `b` and `M`) read
equal addresses have equal predecessors' states or a domain-prefixed predecessor state; in the
first case the induction hypothesis on the predecessors gives `a = b`, and `N = M` follows:
for a `resume32` against a `step` from 72 the induction hypothesis gives `72 = b` with
`b <= 71`, which is impossible, so that shape cannot reach the first disjunct and is closed by the
induction hypothesis itself (it is never an exit through `Coll`).  No new excluded event is
introduced: the excluded events are `Coll` and `DomainPrefixAnswer` of round 220/221. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round223
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 AspisRR.Round77 AspisRR.Round220

/-- Every chain has phase at most 88. -/
theorem chain_phase_le (x : Public) (log : List (Bytes × State)) (c1 : State)
    (payload : Nat → Bytes) (n j : Nat) (s : State)
    (chain : ChainAt x log c1 payload n j s) : n ≤ 88 := by
  induction chain with
  | start _ _ _ => omega
  | step n j k s t prior earlier bound read ih => omega
  | resume32 n j k s t prior selected earlier read ih => omega

/-- The shape of the last step of a chain: phase `N` reached from a predecessor at phase `a`. -/
def PredShape (a N : Nat) : Prop := N = a + 1 ∨ (N = 73 ∧ 65 ≤ a ∧ a ≤ 71)

/-- Non-inductive core.  Equal addresses at last steps `a -> N` and `b -> M`: either the phases,
public data, first roots and tags agree (given the induction hypothesis on the predecessors), or
a predecessor's state is a domain-prefixed answer state. -/
theorem step_merge (x y : Public) (c1 c2 s sr : State) (p q : Nat → Bytes) (a b N M : Nat)
    (hN : PredShape a N) (hM : PredShape b M) (hN1 : 1 ≤ N) (hN8 : N ≤ 88)
    (hM1 : 1 ≤ M) (hM8 : M ≤ 88)
    (eq : producingInput x c1 p N s = producingInput y c2 q M sr)
    (ih : s = sr → (a = b ∧ x.pubBytes = y.pubBytes ∧ c1 = c2 ∧ (55 ≤ a → x.tag = y.tag))) :
    (N = M ∧ x.pubBytes = y.pubBytes ∧ c1 = c2 ∧ (55 ≤ N → x.tag = y.tag)) ∨
      DomainState sr ∨ DomainState s := by
  unfold PredShape at hN hM
  rcases producing_cross x y c1 c2 s sr p q N M hN1 hN8 hM1 hM8 eq with
    eqph | ⟨hA, hA', ss⟩ | ⟨h55, habs, ex⟩ | ⟨h55, habs, ex⟩
  · subst eqph
    have hs := producing_predecessor x y c1 c2 s sr p q N (by omega) eq
    have past := ih hs
    left
    refine ⟨rfl, past.2.1, past.2.2.1, ?_⟩
    intro h55
    by_cases atTag : N = 55
    · subst atTag
      exact reseed_tag x y c1 c2 s sr p q eq
    · exact past.2.2.2 (by omega)
  · have past := ih ss
    left
    have a73 : N ≠ 73 := by
      intro h; subst h; unfold IsAdv at hA; omega
    have b73 : M ≠ 73 := by
      intro h; subst h; unfold IsAdv at hA'; omega
    have n55 : N ≠ 55 := by unfold IsAdv at hA; omega
    refine ⟨by omega, past.2.1, past.2.2.1, ?_⟩
    intro h
    exact past.2.2.2 (by omega)
  · right; left
    exact reseed_domain _ _ _ (by rw [producing_reseed] at ex; exact ex)
  · right; right
    exact reseed_domain _ _ _ (by rw [producing_reseed] at ex; exact ex)

/-- Round 220's `chain_binding_cross` without a phase bound: two chains of one consistent log with
equal states have equal phases, public data, first roots and (from phase 55) tags, or `Coll`, or
`DomainPrefixAnswer`. -/
theorem chain_binding_cross88 {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : FS.firstReads (fun _ => none) v.1 ≤ Q)
    (x y : Public) (c1 c2 : State) (p q : Nat → Bytes) (n m j k : Nat) (s t : State)
    (leftChain : ChainAt x v.1 c1 p n j s)
    (rightChain : ChainAt y v.1 c2 q m k t) (same : s = t) :
    (n = m ∧ x.pubBytes = y.pubBytes ∧ c1 = c2 ∧ (55 ≤ n → x.tag = y.tag)) ∨
      BinCombinedMerkleCollision.Coll iv Q v ∨ DomainPrefixAnswer v.1 := by
  by_cases coll : BinCombinedMerkleCollision.Coll iv Q v
  · exact Or.inr (Or.inl coll)
  by_cases dp : DomainPrefixAnswer v.1
  · exact Or.inr (Or.inr dp)
  left
  have inject (a b : Bytes) (u w : State)
      (ha : (a,u) ∈ v.1) (hb : (b,w) ∈ v.1) (eq : u = w) : a = b := by
    have va : u = H a := consistent (a,u) ha
    have vb : w = H b := consistent (b,w) hb
    have ea : (a,H a) ∈ v.1 := by simpa [va] using ha
    have eb : (b,H b) ∈ v.1 := by simpa [vb] using hb
    exact (Round50.recorded_equal_or_collision iv Q H v consistent budget
      a b ea eb (va.symm.trans (eq.trans vb))).resolve_right coll
  have domainAns (c : Public) (cc : State) (pp : Nat → Bytes) (n' j' : Nat) (u : State)
      (ch : ChainAt c v.1 cc pp n' j' u) (h : DomainState u) : False :=
    dp (chain_state_domain c v.1 cc pp n' j' u ch h)
  induction leftChain generalizing m k t with
  | start j s read =>
    cases rightChain with
    | start k t other =>
      have eq := inject _ _ _ _ (List.mem_of_getElem? read) (List.mem_of_getElem? other) same
      exact ⟨rfl, start_public x y c1 c2 eq, start_root x y c1 c2 eq, by omega⟩
    | step m k' k sr ur prior' earlier bound readR =>
      have eq := inject _ _ _ _ (List.mem_of_getElem? read) (List.mem_of_getElem? readR) same
      exact (domainAns y c2 q m k' sr prior'
        (start_cross x y c1 c2 sr q (m+1) (by omega) (by omega) eq)).elim
    | resume32 m k' k sr ur prior' sel earlier readR =>
      have eq := inject _ _ _ _ (List.mem_of_getElem? read) (List.mem_of_getElem? readR) same
      exact (domainAns y c2 q m k' sr prior'
        (start_cross x y c1 c2 sr q 73 (by omega) (by omega) eq)).elim
  | step n j k s tl prior earlier bound read ih =>
    cases rightChain with
    | start k t other =>
      have eq := inject _ _ _ _ (List.mem_of_getElem? read) (List.mem_of_getElem? other) same
      exact (domainAns x c1 p n j s prior
        (start_cross y x c2 c1 s p (n+1) (by omega) (by omega) eq.symm)).elim
    | step m k' k sr ur prior' earlierR boundR readR =>
      have eq := inject _ _ _ _ (List.mem_of_getElem? read) (List.mem_of_getElem? readR) same
      rcases step_merge x y c1 c2 s sr p q n m (n+1) (m+1) (Or.inl rfl) (Or.inl rfl)
        (by omega) (by omega) (by omega) (by omega) eq
        (fun ss => ih m k' sr prior' ss) with h | h | h
      · exact h
      · exact (domainAns y c2 q m k' sr prior' h).elim
      · exact (domainAns x c1 p n j s prior h).elim
    | resume32 m k' k sr ur prior' sel earlierR readR =>
      have eq := inject _ _ _ _ (List.mem_of_getElem? read) (List.mem_of_getElem? readR) same
      rcases step_merge x y c1 c2 s sr p q n m (n+1) 73 (Or.inl rfl) (Or.inr ⟨rfl, sel⟩)
        (by omega) (by omega) (by omega) (by omega) eq
        (fun ss => ih m k' sr prior' ss) with h | h | h
      · exact h
      · exact (domainAns y c2 q m k' sr prior' h).elim
      · exact (domainAns x c1 p n j s prior h).elim
  | resume32 n j k s tl prior selected earlier read ih =>
    cases rightChain with
    | start k t other =>
      have eq := inject _ _ _ _ (List.mem_of_getElem? read) (List.mem_of_getElem? other) same
      exact (domainAns x c1 p n j s prior
        (start_cross y x c2 c1 s p 73 (by omega) (by omega) eq.symm)).elim
    | step m k' k sr ur prior' earlierR boundR readR =>
      have eq := inject _ _ _ _ (List.mem_of_getElem? read) (List.mem_of_getElem? readR) same
      rcases step_merge x y c1 c2 s sr p q n m 73 (m+1) (Or.inr ⟨rfl, selected⟩) (Or.inl rfl)
        (by omega) (by omega) (by omega) (by omega) eq
        (fun ss => ih m k' sr prior' ss) with h | h | h
      · exact h
      · exact (domainAns y c2 q m k' sr prior' h).elim
      · exact (domainAns x c1 p n j s prior h).elim
    | resume32 m k' k sr ur prior' sel earlierR readR =>
      have eq := inject _ _ _ _ (List.mem_of_getElem? read) (List.mem_of_getElem? readR) same
      rcases step_merge x y c1 c2 s sr p q n m 73 73 (Or.inr ⟨rfl, selected⟩) (Or.inr ⟨rfl, sel⟩)
        (by omega) (by omega) (by omega) (by omega) eq
        (fun ss => ih m k' sr prior' ss) with h | h | h
      · exact h
      · exact (domainAns y c2 q m k' sr prior' h).elim
      · exact (domainAns x c1 p n j s prior h).elim

/-- Equal last addresses (the last step of both chains reads the same address). -/
theorem chain_last_binding88 {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : FS.firstReads (fun _ => none) v.1 ≤ Q)
    (x y : Public) (c1 c2 : State) (p q : Nat → Bytes) (n m i k : Nat) (s t : State)
    (cl : ChainAt x v.1 c1 p n i s) (cr : ChainAt y v.1 c2 q m k t)
    (a : Bytes) (hi : v.1[i]? = some (a, s)) (hk : v.1[k]? = some (a, t)) :
    (n = m ∧ x.pubBytes = y.pubBytes ∧ c1 = c2 ∧ (55 ≤ n → x.tag = y.tag)) ∨
      BinCombinedMerkleCollision.Coll iv Q v ∨ DomainPrefixAnswer v.1 := by
  have hs : s = H a := consistent (a, s) (List.mem_of_getElem? hi)
  have ht : t = H a := consistent (a, t) (List.mem_of_getElem? hk)
  exact chain_binding_cross88 iv Q H v consistent budget x y c1 c2 p q n m i k s t cl cr
    (hs.trans ht.symm)

/-- The form for first reads: both chains extended by a read of the same address as their frame of
phase `N` (a `step` from `a`, or a `resume32` from `a` in 65 to 71) at later indices. -/
theorem frame_binding88 {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : FS.firstReads (fun _ => none) v.1 ≤ Q)
    (x y : Public) (c1 c2 : State) (p q : Nat → Bytes) (n m j k kL kR : Nat) (s s' t t' : State)
    (hn : n + 1 ≤ 88) (hm : m + 1 ≤ 88)
    (leftChain : ChainAt x v.1 c1 p n j s) (rightChain : ChainAt y v.1 c2 q m k s')
    (eL : j < kL) (eR : k < kR)
    (readL : v.1[kL]? = some (producingInput x c1 p (n+1) s, t))
    (readR : v.1[kR]? = some (producingInput y c2 q (m+1) s', t'))
    (sameAddr : producingInput x c1 p (n+1) s = producingInput y c2 q (m+1) s') :
    (n + 1 = m + 1 ∧ x.pubBytes = y.pubBytes ∧ c1 = c2 ∧ (55 ≤ n + 1 → x.tag = y.tag)) ∨
      BinCombinedMerkleCollision.Coll iv Q v ∨ DomainPrefixAnswer v.1 :=
  chain_last_binding88 iv Q H v consistent budget x y c1 c2 p q (n+1) (m+1) kL kR t t'
    (ChainAt.step n j kL s t leftChain eL (by omega) readL)
    (ChainAt.step m k kR s' t' rightChain eR (by omega) readR) _ readL
    (by rw [sameAddr]; exact readR)

#print axioms chain_phase_le
#print axioms step_merge
#print axioms chain_binding_cross88
#print axioms chain_last_binding88
#print axioms frame_binding88
end AspisRR.Round223
end
