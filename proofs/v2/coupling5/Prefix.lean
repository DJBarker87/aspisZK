import DuplicateGap

noncomputable section
namespace V2.Coupling.R3
open Aeneas Aeneas.Std AspisV2Prover f5w24_prover Sound.RO Sound.RO.Exchange
open MultiRho3 ZK3 ZK3.Hybrid.Lazy ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Wire Capacity Joint Attempted Helper3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

/-- Account for every call up to a refusal, including the retry hash at
the refusal itself. No later body is required. -/
theorem prefixCases (n : ℕ) (x : Fin n → Step) (z : Ledger) (cleanStart : z.Nodup) :
    (inserted (reached n x) z).Nodup ∨
    ∃ before a rest, reached n x = before ++ a :: rest ∧
      (inserted before z).Nodup ∧ a.key ∈ inserted before z ∧
      walk n x z = ⟨refused,inserted before z,ordered before ++ a.retry⟩ := by
  induction n generalizing z with
  | zero => exact Or.inl cleanStart
  | succ n ih =>
    by_cases dup : (x 0).key ∈ z
    · right
      rw [reached,walk,reserve,ite_eq_left dup]
      exact ⟨[],x 0,_,rfl,cleanStart,dup,rfl⟩
    have clean' := List.nodup_cons.mpr ⟨dup,cleanStart⟩
    rw [reached,walk,(fresh _ _).mpr dup]
    cases eq : Retry5.classify (item (x 0)) with
    | inr => exact Or.inl clean'
    | inl =>
      rcases ih (Fin.tail x) _ clean' with nd|⟨b,a,t,h,k,m,g⟩
      · left
        simpa only [inserted,List.map_cons,List.reverse_cons,List.append_assoc,
          List.singleton_append] using nd
      · right
        refine ⟨x 0 :: b,a,t,by rw [h]; rfl,?_⟩
        simp only [g]
        simp only [inserted,List.map_cons,List.reverse_cons,List.append_assoc,
          List.singleton_append,prepend,ordered,List.flatMap_cons] at k m ⊢
        exact ⟨k,m,trivial⟩

variable (H : Hash) (s : Digest) (u : InputPair) (lo hi : SharedLoPoints)
    (body : Fin 8 → List Bytes) (z : Ledger) (x : PublicPayment)
    (v : alloc.vec.Vec U8)

theorem reservationKey
    (encoded : u.pub.encode_public_bytes = .ok (.Ok v))
    (bytes : ProverRefine2.bytes (alloc.vec.Vec.deref v).val =
      Exchange.Strict.Run.publicBytes x.data x.envelope) (i : Fin 8) :
    ∃ b : Bytes, (∃ out, u.pub.encode_public_bytes = .ok (.Ok out) ∧
      ProverRefine2.bytes (alloc.vec.Vec.deref out).val = b) ∧ b.length = 2037 ∧
      (schedule H s (H b) u lo hi body i).key =
        (H (List.ofFn (statement x).bytes.bytes),MultiRho3.attemptSeed H s i) := by
  refine ⟨_,⟨v,encoded,bytes.trans (statementBytes x).symm⟩,?_,?_⟩
  · rw [List.length_ofFn]
  · suffices h : ((retry s i).map H).headD s = MultiRho3.attemptSeed H s i from
      congrArg (Prod.mk (H (List.ofFn (statement x).bytes.bytes))) h
    by_cases h : i = 0 <;> simp [schedule,retry,MultiRho3.attemptSeed,h,retryKey]

theorem traceObstruction {I : Type} (j : I) (e : Fin orderF ≃ Sound.F)
    (family : I → PublicPayment) (w : ∀ j, Online.Witness (statement (family j)))
    (mask : ∀ i, IsRealMasked e (statement (family i)) (coeffWitness (w i).2.1.1)
      (rustActOf (statement (family i)).statement (coeffWitness (w i).2.1.1)) (w i).2.2.2)
    (input : I → InputPair) (digest : I → Digest) (other : Retry5.Output → Wire.Result)
    (refusal : other refused = .failedSeed) :
    ¬ RefinesUntilFailure e family (probe j 2 false) w
      (wallet input digest lo hi other traceOrder e family w (probe j 2 false) z) :=
  obstruction j traceOrder e family w mask input digest lo hi other refusal z

#print axioms prefixCases
#print axioms reservationKey
#print axioms traceObstruction
end V2.Coupling.R3
