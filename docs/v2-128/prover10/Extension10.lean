import Bridge10
import WireSalt10

namespace V2.Prover10
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO.Exchange V2.Sound.IOP
open V2.Prover9 V2.Prover7 V2.Prover7.Withdrawal V2.Prover8.Witness
open V2.ProverRefine2 V2.ProverRefine4 V2.Compose
open V2.ZK3.Campaign.Seeded.Online hiding body
open aspis_core.field.decic f5w24_prover
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
attribute [local irreducible] log proofVec body cert Events.combined

def Selected (k : Bytes) := Initial k ∨ ∃ d, some (k,d) ∈ Events.events

theorem selected_exact (P : Oracle) :
    (Answers P ∧ Events.Contains P) ↔ Agrees Selected Events.combined P := by
  constructor
  · rintro ⟨a,e⟩ k (hi|⟨d,hd⟩)
    · exact (initial_iff Events.initial).mp a k hi
    · obtain ⟨_,_,eq,h⟩ := Events.contains _ hd
      obtain ⟨_,_,eq',h'⟩ := e _ hd
      cases eq
      cases eq'
      exact h.trans h'.symm
  · intro h
    refine ⟨(initial_iff Events.initial).mpr fun k hk => h k (.inl hk),?_⟩
    intro e he
    obtain ⟨k,d,rfl,ok⟩ := Events.contains _ he
    exact ⟨k,d,rfl,(h k (.inr ⟨d,he⟩)).symm.trans ok⟩

/-- An exact-key lookup. Outside the domain use the hash specification. -/
def extendSHA (q : Bytes → Prop) (O : Oracle) : Oracle :=
  fun k => if q k then O k else sha256Real k

theorem extension_iff (q : Bytes → Prop) (O : Oracle) :
    extendSHA q O = sha256Real ↔ Agrees q O sha256Real := by
  constructor
  · intro h k hk
    exact (show extendSHA q O k = O k by rw [extendSHA,ite_eq_left hk]).symm.trans
      (congrFun h k)
  · intro h
    funext k
    unfold extendSHA
    split
    · exact h k ‹_›
    · rfl

theorem repaired :
    Answers (extendSHA Selected Events.combined) ∧ Events.Contains (extendSHA Selected Events.combined) :=
  (selected_exact _).mpr fun k hk => by rw [extendSHA,ite_eq_left hk]

abbrev extendTape (t : Tape) (q : Bytes → Prop) (covers : ∀ k, Initial k → q k) : Tape :=
  ⟨extendSHA q t.O,(initial_iff t.answers).mpr fun k h => by
    rw [extendSHA,ite_eq_left (covers k h)]⟩

theorem contracts (lib : Prover8.Pinned) {q : Bytes → Prop} {O : Oracle}
    (h : Agrees q O sha256Real) : PinnedAt (extendSHA q O) := by
  rw [(extension_iff q O).mpr h]
  exact Prover9.pinned_iff.mpr lib

/-- Transport a run at the exact-key extension. Only the lookup domain is
constrained. No hypothesis on the other values of the supplied function occurs. -/
theorem recorded_bridge (lib : Prover8.Pinned) (t : Tape)
    (q : Bytes → Prop) (covers : ∀ k, Initial k → q k)
    (agree : Agrees q t.O sha256Real) (counts : Fill.Counts)
    {r : ReplayIn} (reached :
      @Prover9.replayCall (extendTape t q covers) (contracts lib agree) = .ok (.Ok r))
    (pre : bytes r.buf.val = body) (ord : Ordered r.queries) (can : Canonical r)
    {rel query : Decic} (arith : @Arithmetic (extendTape t q covers) r rel query)
    (six : @rounds (extendTape t q covers) r rel query = cert)
    (rows : ∀ a, @Prover9.sumCall (extendTape t q covers) (contracts lib agree) = .ok (.Ok a) →
      ∀ i j, Payment.Pin3.rows statement (copyCoins (wideOf a)) (fromCols a.cols) i j = 0)
    (sums : ∀ a, @Prover9.sumCall (extendTape t q covers) (contracts lib agree) = .ok (.Ok a) →
      ∀ j, Payment.Pin3.sums (fromCols a.cols) j = 0) :
    ProverRefinesModel5 ∧ Fixture.Issued proofVec ∧ bytes proofVec.val = Wire.encode log 0 ∧
      ∃ ranks, @trial (extendTape t q covers) (contracts lib agree) = .ok (.Ok (proofVec,ranks)) ∧
        prove_f5w24_with_master_seed stmt (trace recovered) .S2 master =
          .ok (.Ok (proofVec,ranks,0#u8)) := by
  have real := (extension_iff q t.O).mpr agree
  have iss := @Prover9.issued (extendTape t q covers) (contracts lib agree) counts r reached
    pre ord can rel query arith six rows sums real
  obtain ⟨hp,enc,run⟩ := @Prover9.withdrawal (extendTape t q covers) (contracts lib agree)
    counts r reached pre ord can rel query arith six
  exact ⟨hp,iss,enc,run⟩

#print axioms selected_exact
#print axioms extension_iff
#print axioms repaired
#print axioms contracts
#print axioms recorded_bridge
end
end V2.Prover10
