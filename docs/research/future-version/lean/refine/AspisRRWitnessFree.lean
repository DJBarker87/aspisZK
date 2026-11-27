import AspisRROperational

/-! Honest witnesses can be erased from the simulated algorithm, under the
named honest-sampler validity precondition. This preserves the entire Program,
including its own log. It says nothing about hardness of the sampler's law. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Operational
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortStoredExperimentC4

/-- Every leaf of the honest sampler is a valid statement/witness pair.
This is a precondition on the honest note generator, not on adversary output. -/
def ValidSample : Program Bytes State (Public × Witness) → Prop
  | .done xw => LiteralProtocol.relation xw.1 xw.2
  | .ask _ next => ∀ v, ValidSample (next v)

/-- The public sampler's code retains hash queries but outputs no witness. -/
def publicOnly : Program Bytes State (Public × Witness) → Program Bytes State Public
  | .done xw => .done xw.1
  | .ask a next => .ask a (fun v => publicOnly (next v))

/-- On valid honest samples, S never uses the witness: the relation gate is
true, and the remaining call is exactly the witness-free S program. -/
theorem sample_witness_erase {Seed O : Type}
    (P : Program Bytes State (Public × Witness)) (valid : ValidSample P)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (seed : Seed) (h : History) (k : Public → Reply → History → Program Bytes State O) :
    bind (track P h) (fun xh =>
      bind (track (Prove (fun x _ s => sim s x xh.2) seed xh.1.1 xh.1.2) xh.2)
        (fun rh => k xh.1.1 rh.1 rh.2)) =
    bind (track (publicOnly P) h) (fun xh =>
      bind (track (sim seed xh.1 xh.2) xh.2) (fun rh => k xh.1 rh.1 rh.2)) := by
  classical
  induction P generalizing h with
  | done xw =>
    simp only [ValidSample] at valid
    simp only [track, publicOnly, AspisV8R19.OracleProgramOps.bind, Prove, if_pos valid]
  | ask a next ih =>
    simp only [track, publicOnly, AspisV8R19.OracleProgramOps.bind]
    congr 1
    funext v
    exact ih v (valid v) _

/-- A and S on one table. Honest calls use public data only; `.prove` retains
only the witness already supplied by A, hence adversary-known owner keys.
Honest secret inputs are absent from this algorithm's interface. This is a
syntactic interface claim: publicSample must still be shown to use only the
allowed public challenge data; publicOnly does not erase sampler queries. -/
def witnessFreeGame {Seed : Type}
    (publicSample : Nat → Seed → Program Bytes State Public)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Nat → Seed) :
    Adversary → Nat → List Public → List Public → Nat → History →
      Program Bytes State Outcome
  | .output f, j, xs, hs, q, _ => .done ⟨f,xs,hs,q,j⟩
  | .hash a k, j, xs, hs, q, h => .ask a fun v =>
      witnessFreeGame publicSample sim nc pc (k v) j xs hs (q+1)
        ⟨AspisV8PairedCommitment.put h.table a v,h.log ++ [(a,v)],h.replies⟩
  | .prove x w k, j, xs, hs, q, h =>
      bind (track (Prove (fun x _ seed => sim seed x h) (pc j) x w) h) fun rh =>
        witnessFreeGame publicSample sim nc pc (k rh.1) (j+1) (x::xs) hs q
          ⟨rh.2.table,rh.2.log,rh.2.replies ++ [rh.1]⟩
  | .prove_h i k, j, xs, hs, q, h =>
      bind (track (publicSample i (nc j)) h) fun xh =>
        bind (track (sim (pc j) xh.1 xh.2) xh.2) fun rh =>
          witnessFreeGame publicSample sim nc pc (k rh.1) (j+1) (xh.1::xs) (xh.1::hs) q
            ⟨rh.2.table,rh.2.log,rh.2.replies ++ [rh.1]⟩

/-- Exact Program equality, not merely public marginal equality: the soundness
extractor may therefore use the witness-free ideal algorithm's own log. The
public sampler still needs its honest distribution and secret-independence
argument before applying the named εWH assumption. -/
theorem allSim_witness_free {Seed : Type}
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (valid : ∀ i seed, ValidSample (sample i seed))
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Nat → Seed) (adv : Adversary) (j : Nat)
    (xs hs : List Public) (q : Nat) (h : History) :
    allSimGame sample sim nc pc adv j xs hs q h =
      witnessFreeGame (fun i seed => publicOnly (sample i seed)) sim nc pc adv j xs hs q h := by
  induction adv generalizing j xs hs q h with
  | output f => rfl
  | hash a k ih =>
    simp only [allSimGame,witnessFreeGame]
    congr 1
    funext v
    exact ih v _ _ _ _ _
  | prove x w k ih =>
    simp only [allSimGame,witnessFreeGame]
    congr 1
    funext rh
    exact ih rh.1 _ _ _ _ _
  | prove_h i k ih =>
    simp only [allSimGame,witnessFreeGame]
    simp only [ih]
    exact sample_witness_erase (sample i (nc j)) (valid i (nc j)) sim (pc j) h
      (fun x reply hh => witnessFreeGame (fun i seed => publicOnly (sample i seed))
        sim nc pc (k reply) (j+1) (x::xs) (x::hs) q
        ⟨hh.table,hh.log,hh.replies ++ [reply]⟩)

#check @sample_witness_erase
#print axioms sample_witness_erase
#check @allSim_witness_free
#print axioms allSim_witness_free
end AspisRR.Operational
end
