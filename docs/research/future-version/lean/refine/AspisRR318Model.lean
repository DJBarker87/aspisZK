import AspisRR226Model

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round318
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

open AspisRR.Round226
def gameNKAt {Seed Tape : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) :
    {n k : Nat} → CampNK n k → Nat → List Public → List Public → Nat → History →
      List (Input × Bool) → Trace Tape OutcomeK
  | _, _, .stop, j, xs, hs, q, _, acc => .done ⟨acc, xs, hs, q, j⟩
  | _, _, .ask a f, j, xs, hs, q, h, acc => .ask .adversary a fun v =>
      gameNKAt sample code nc pc D d (f v) j xs hs (q+1)
        ⟨put h.table a v, h.log ++ [(a,v)], h.replies⟩ acc
  | _, _, .call f, j, xs, hs, q, h, acc =>
      seq (lift .sampler (track (sample j (nc j)) h)) fun xh =>
        invoke (code (pc j)) xh.1 xh.2 fun reply hh =>
          gameNKAt sample code nc pc D d (f reply) (j+1) (xh.1::xs) (xh.1::hs) q
            ⟨hh.table,hh.log,hh.replies ++ [reply]⟩ acc
  | _, _, .submit P f, j, xs, hs, q, h, acc =>
      seq (subRun P h q) fun ihq =>
        seq (lift .verifier (track (AspisR33.HitMass.verifier D d ihq.1) ihq.2.1))
          fun okh => gameNKAt sample code nc pc D d (f okh.1) j xs hs ihq.2.2 okh.2
            (acc ++ [(ihq.1, okh.1)])

/-- The campaign experiment on round 196's honest code. -/
def genNKAt {n k : Nat} (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) :=
  gameNKAt (Round196.sampleN tape) (Round196.callCodeN tape) Round155.tape Round155.tape D d
    C 0 [] [] 0 Round168.Fixed.initial []


/-- The old execution is precisely the old-decision instance. -/
theorem gameNKAt_old {Seed Tape : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat)
    (h : History) (acc : List (Input × Bool)) :
    gameNKAt sample code nc pc D AspisR33.dV_aspisR33 C j xs hs q h acc =
      gameNK sample code nc pc D C j xs hs q h acc := by
  induction C generalizing j xs hs q h acc with
  | stop => rfl
  | ask a f ih =>
      simp only [gameNKAt, gameNK]
      congr 1; funext v; exact ih v _ _ _ _ _ _
  | call f ih =>
      simp only [gameNKAt, gameNK]
      congr 1; funext xh
      congr 1; funext rh hh
      exact ih _ _ _ _ _ _ _
  | submit P f ih =>
      simp only [gameNKAt, gameNK]
      congr 1; funext ihq
      congr 1; funext okh
      exact ih _ _ _ _ _ _ _

theorem genNKAt_old {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) :
    genNKAt tape C D AspisR33.dV_aspisR33 = genNK tape C D :=
  gameNKAt_old _ _ _ _ _ _ _ _ _ _ _ _

#print axioms gameNKAt_old
#print axioms genNKAt_old
end AspisRR.Round318
end
