import AspisRR338Prestart

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round338
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round318 AspisRR.Round320 AspisRR.Round323 AspisRR.Round324 AspisRR.Round331
attribute [local instance] Classical.propDecidable

/-- The actual interleaved oracle program, retaining the block boundaries as
output data. Reads, answers, sampler, code and decision are unchanged. -/
def blockProgram {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) :
    {n k : Nat} → CampNK n k → Nat → History → Program Bytes State (List KBlk)
  | _, _, .stop, _, _ => .done []
  | _, _, .ask a f, j, h => .ask a fun value =>
      bind (blockProgram sample code nc pc D d (f value) j
        ⟨put h.table a value,h.log ++ [(a,value)],h.replies⟩)
        fun bs => .done (.adv [(a,value)] :: bs)
  | _, _, .call f, j, h =>
      bind (Round87.capture (sample j (nc j))) fun P =>
        let hx : History := ⟨P.1.foldl (fun tab av => put tab av.1 av.2) h.table,h.log ++ P.1,h.replies⟩
        bind (Round87.capture (code (pc j) P.2 hx)) fun c =>
          let h' : History := ⟨c.1.foldl (fun tab av => put tab av.1 av.2) hx.table,hx.log ++ c.1,
            hx.replies ++ [c.2.reply]⟩
          bind (blockProgram sample code nc pc D d (f c.2.reply) (j+1) h')
            fun bs => .done (.call P.1 c.1 ⟨P.2,hx,c.2,bs.flatMap KBlk.log⟩ :: bs)
  | _, _, .submit P f, j, h =>
      bind (Round87.capture P) fun p =>
        let h1 : History := ⟨p.1.foldl (fun tab av => put tab av.1 av.2) h.table,h.log ++ p.1,h.replies⟩
        bind (Round87.capture (AspisR33.HitMass.verifier D d p.2)) fun v =>
          let h2 : History := ⟨v.1.foldl (fun tab av => put tab av.1 av.2) h1.table,
            h1.log ++ v.1,h1.replies⟩
          bind (blockProgram sample code nc pc D d (f v.2) j h2)
            fun bs => .done (.sub p.1 p.2 v.2 v.1 :: bs)

/-- Every complete evaluation retains exactly the source blocks and their
ordered read log. No sampler law or source-provider premise is required. -/
theorem blockProgram_eval {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    {n k : Nat} (C : CampNK n k) (j : Nat) (h : History) (H : Bytes → State) :
    let bs := blocksAt sample code nc pc D d H C j h
    eval H (blockProgram sample code nc pc D d C j h) = (bs.flatMap KBlk.log,bs) := by
  induction C generalizing j h with
  | stop => rfl
  | ask a f ih =>
    simp only [blockProgram,eval,eval_bind,ih,blocksAt,List.flatMap_cons,KBlk.log,
      List.singleton_append,List.append_nil]
  | call f ih =>
    simp only [blockProgram,eval_bind,Round87.capture_eval,ih,eval,blocksAt,
      List.flatMap_cons,KBlk.log,List.append_nil,List.append_assoc]
  | submit P f ih =>
    simp only [blockProgram,eval_bind,Round87.capture_eval,ih,eval,blocksAt,
      List.flatMap_cons,KBlk.log,List.append_nil,List.append_assoc]

theorem blockProgram_campaign_log {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    {n k : Nat} (C : CampNK n k) (H : Bytes → State) :
    (eval H (blockProgram sample code nc pc D d C 0 Round168.Fixed.initial)).1 =
      (run H (gameNKAt sample code nc pc D d C 0 [] [] 0 Round168.Fixed.initial [])).1 := by
  rw [blockProgram_eval]
  exact (blocksAt_run sample code nc pc D d H C 0 Round168.Fixed.initial [] [] 0 []).1.symm

/-- Actual lazy law of the corrected event, using observable block data.
The complete-evaluation equation above attaches it to the same campaign. -/
def prestartMass {Seed : Type} {n k : Nat} (node : NodeAddress) (N : Nat)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) (C : CampNK n k) : ℚ :=
  lazyMean (blockProgram sample code nc pc D d C 0 Round168.Fixed.initial) emptyTable
    (fun r => if PrestartLeafRead node N r.2 then 1 else 0)

/-- Fixture specialization last; no mass bound is asserted here. -/
def item29PrestartMass {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) : ℚ :=
  prestartMass item29Node 262144 (Round196.sampleN tape) (callCodeN item29Node tape)
    Round155.tape Round155.tape D (RoundKS14.decision RoundKS14.separatedNode) C

#print axioms blockProgram_eval
#print axioms blockProgram_campaign_log
end AspisRR.Round338
end
