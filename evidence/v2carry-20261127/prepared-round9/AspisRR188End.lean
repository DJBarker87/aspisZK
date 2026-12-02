import AspisRR188Terminal

/-! Round 188, item 2: the averaged END theorem for the honest two-call
campaign with an ARBITRARY continuation. Round 170's collision-partition
consumer is applied with the adversary `genAdv post`; its structural premises
are discharged for every `post`, and the terminal term is round 188's
`threeTerm (64*(C_H + C_V)) Q`. `eps_outside` is the one epsilon left. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round188
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 Round154
open Round178 Round179 Round180
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163Core.indexedValue Round163Core.jointRun
  Round163Core.indexedLog Round163Core.indexedBuild
  Round168.Fixed.readAll Round168.Fixed.inputs Round168.Fixed.sample Round168.Fixed.callCode
  Round168.Fixed.campaign Round168.campaign

/-- The honest-run classification on the arbitrary campaign's ledger. -/
theorem honest_runs (tape : Nat → State) (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round95.HonestRunsClassified (Round168.Fixed.callCode tape)
      (run H (genFixed tape post D)).2.2.2 := by
  refine ⟨(Round168.Fixed.call_classified tape),?_⟩
  rw [(actual tape post D H).2.2]
  intro i j v w id other hv hw ca cb ne
  have ilt := (List.getElem?_eq_some_iff.mp hv).1
  have jlt := (List.getElem?_eq_some_iff.mp hw).1
  change i < 2 at ilt
  change j < 2 at jlt
  have casesI : i = 0 ∨ i = 1 := by omega
  have casesJ : j = 0 ∨ j = 1 := by omega
  rcases casesI with rfl | rfl <;> rcases casesJ with rfl | rfl
  · exact False.elim (ne rfl)
  · cases Option.some.inj hv; cases Option.some.inj hw
    have a := (Round168.Fixed.call_ids tape) H ((Round168.Fixed.firstHistory tape) H) id
      (by simpa only [Round168.Fixed.firstTrack,track_eval] using ca)
    have b := (Round168.Fixed.call_ids tape) H ((Round168.Fixed.nextHistory tape) H) other
      (by simpa only [Round168.Fixed.secondTrack,track_eval] using cb)
    rw [((Round168.Fixed.ledger_lengths tape) H).1] at a
    rw [((Round168.Fixed.ledger_lengths tape) H).2] at b
    rw [a,b]; omega
  · cases Option.some.inj hv; cases Option.some.inj hw
    have a := (Round168.Fixed.call_ids tape) H ((Round168.Fixed.nextHistory tape) H) id
      (by simpa only [Round168.Fixed.secondTrack,track_eval] using ca)
    have b := (Round168.Fixed.call_ids tape) H ((Round168.Fixed.firstHistory tape) H) other
      (by simpa only [Round168.Fixed.firstTrack,track_eval] using cb)
    rw [((Round168.Fixed.ledger_lengths tape) H).2] at a
    rw [((Round168.Fixed.ledger_lengths tape) H).1] at b
    rw [a,b]; omega
  · exact False.elim (ne rfl)

/-- The sampler-origin reads of a trace are the sampler entries of its origin list. -/
theorem samplerReads_origins {O : Type} (H : Bytes → State) (T : Trace SRun O) :
    ∀ (log : List (Bytes × State)) (calls : List (Invocation SRun)),
    ((Round72.cuts H T log calls).filter (fun f => f.origin = .sampler)).length =
      ((run H T).2.2.1.filter (fun o => o = VisitTrace.Origin.sampler)).length := by
  induction T with
  | done o => intro log calls; rfl
  | ask origin a next ih =>
    intro log calls
    have step := ih (H a) (log ++ [(a,H a)]) calls
    by_cases hs : origin = VisitTrace.Origin.sampler
    · simp [Round72.cuts,run,hs,step]
    · simp [Round72.cuts,run,hs,step]
  | visit x h c next ih =>
    intro log calls
    simp only [Round72.cuts,run]
    exact ih _ _

/-- Generic origin list of the two honest calls and the continuation. -/
theorem actual_origins_gen
    (sample : Nat → Fin 1 → Program Bytes State Public)
    (callCode : Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (initial : History) (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (X : Public)
    (sampleLog : Nat → List (Bytes × State)) (sampled : Nat → History → History)
    (sampled_eval : ∀ a h, eval H (track (sample a 0) h) = (sampleLog a,(X,sampled a h))) :
    let firstHistory := sampled 0 initial
    let firstTrack := eval H (track (callCode 0 X firstHistory) firstHistory)
    let afterFirst : History :=
      ⟨firstTrack.2.2.table,firstTrack.2.2.log,firstTrack.2.2.replies ++ [firstTrack.2.1.reply]⟩
    let nextHistory := sampled 1 afterFirst
    let secondTrack := eval H (track (callCode 0 X nextHistory) nextHistory)
    (run H (VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample callCode Round155.tape Round155.tape (genAdv post) 0 [] [] 0 initial))).2.2.1 =
      List.replicate (sampleLog 0).length VisitTrace.Origin.sampler ++
      List.replicate firstTrack.1.length VisitTrace.Origin.simulator ++
      List.replicate (sampleLog 1).length VisitTrace.Origin.sampler ++
      List.replicate secondTrack.1.length VisitTrace.Origin.simulator ++
      (List.replicate (eval H (post firstTrack.2.1.reply secondTrack.2.1.reply)).1.length
          VisitTrace.Origin.adversary ++
        List.replicate (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33
          (eval H (post firstTrack.2.1.reply secondTrack.2.1.reply)).2)).1.length
          VisitTrace.Origin.verifier) := by
  dsimp only
  rw [shape_gen]
  simp only [Round97.run_seq,Round155.run_lift,sampled_eval,run,
    run_experiment_advPart,List.map_nil,List.nil_append]
  simp only [track_eval,List.append_assoc]

/-- The origin list of the arbitrary campaign: two sampler segments, two
simulator segments, the continuation's reads and the verifier's reads. -/
theorem actual_origins (tape : Nat → State) (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H (genFixed tape post D)).2.2.1 =
      List.replicate ((Round168.Fixed.sampleLog tape H 0).length) VisitTrace.Origin.sampler ++
      List.replicate ((Round168.Fixed.firstTrack tape H).1.length) VisitTrace.Origin.simulator ++
      List.replicate ((Round168.Fixed.sampleLog tape H 1).length) VisitTrace.Origin.sampler ++
      List.replicate ((Round168.Fixed.secondTrack tape H).1.length) VisitTrace.Origin.simulator ++
      (List.replicate (eval H (post (Round168.Fixed.firstTrack tape H).2.1.reply
          (Round168.Fixed.secondTrack tape H).2.1.reply)).1.length VisitTrace.Origin.adversary ++
        List.replicate (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33
          (eval H (post (Round168.Fixed.firstTrack tape H).2.1.reply
            (Round168.Fixed.secondTrack tape H).2.1.reply)).2)).1.length VisitTrace.Origin.verifier) :=
  actual_origins_gen (Round168.Fixed.sample tape) (Round168.Fixed.callCode tape)
    Round168.Fixed.initial post D H Round155.fixedPublic (Round168.Fixed.sampleLog tape H)
    (Round168.Fixed.sampled tape H) (Round168.Fixed.sampled_eval tape H)

theorem sampler_total (tape : Nat → State) (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round75.samplerReads H (genFixed tape post D) = Round168.Fixed.Q_S := by
  unfold Round75.samplerReads
  rw [samplerReads_origins,actual_origins]
  simp [List.filter_append,(Round168.Fixed.sampleLog_length tape)]
  rfl

/-- Every read costs at least one compression call, so the hash-call count is
bounded by the compression budget. -/
theorem length_le_compSum (log : List (Bytes × State)) : log.length ≤ Round187.compSum log := by
  induction log with
  | nil => simp [Round187.compSum]
  | cons av log ih =>
    rw [Round187.compSum_cons]
    have := Round132.read_le_compressions av.1.length
    simp only [List.length_cons]
    omega

/-- Generic in the trace, so no campaign term is ever compared by the kernel. -/
theorem counter_le {Tape : Type} (H : Bytes → State) (P : Trace Tape (Outcome × Bool)) (n : Nat)
    (h : (run H P).2.1.1.hashCalls ≤ n) : (eval H (erase P)).2.1.hashCalls ≤ n := by
  have projected := congrArg (fun r : View Bytes State (Outcome × Bool) => r.2.1.hashCalls)
    (run_projection H P)
  exact projected.symm.le.trans h

theorem hash_calls_le (tape : Nat → State) (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (Q_H : Nat)
    (count : ∀ l r H, (eval H (post l r)).1.length ≤ Q_H) (H : Bytes → State) :
    (eval H (erase (genFixed tape post D))).2.1.hashCalls ≤ Q_H := by
  apply counter_le
  rw [(actual tape post D H).2.1]
  exact count _ _ H

/-- The continuation's hash-call count is bounded by its compression budget. -/
theorem count_le_of_hash (post : Reply → Reply → Program Bytes State Input) (C_H : Nat)
    (hash : ∀ l r H, Round187.compSum (eval H (post l r)).1 ≤ C_H) :
    ∀ l r H, (eval H (post l r)).1.length ≤ C_H :=
  fun l r H => (length_le_compSum _).trans (hash l r H)

theorem Q_S_value : Round168.Fixed.Q_S = 524290 := by
  have : 1+Round168.Fixed.Q_S+1111=525402 := rfl
  omega

/-- Round 170's collision-partition END on the arbitrary campaign, with the
terminal charge left as the exact terminal mass of each tape. -/
theorem arbitrary_END (coins : Fin Round168.coinCount)
    (post : Reply → Reply → Program Bytes State Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (Q_H Q : Nat)
    (count : ∀ l r H, (eval H (post l r)).1.length ≤ Q_H)
    (budget : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (Round187.advSuffix post D))).1 ≤ Q)
    (extractorCoins : HonestIdeal.Coins) (eps_outside : ℚ)
    (outside : OutsideTarget (gen coins post D) D eps_outside) :
    weakMass (erase (gen coins post D)) ≤
      lazyMean (erase (gen coins post D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (gen coins post D)))) +
      ((Q_H + 524290 + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ)/Nat.choose 262144 22) +
      mass (gen coins post D) (Round170.chargedTerminal D iv Q) +
      6*(Q:ℚ)^2/(256^32:ℚ) + eps_outside := by
  have eq := gen_eq coins post D
  have hh : ∀ H, Round95.HonestRunsClassified Round168.code (run H (gen coins post D)).2.2.2 := by
    intro H
    rw [eq]
    exact ⟨Round168.classified,(honest_runs _ post D H).2⟩
  have hb : ∀ H, firstReads emptyTable (eval H (erase (gen coins post D))).1 ≤ Q := by
    intro H; rw [eq]; exact erase_budget _ post D Q budget H
  have hq : ∀ H, (eval H (erase (gen coins post D))).2.1.hashCalls ≤ Q_H := by
    intro H; rw [eq]; exact hash_calls_le _ post D Q_H count H
  have hs : ∀ H, Round75.samplerReads H (gen coins post D) = Round168.Fixed.Q_S := by
    intro H; rw [eq]; exact sampler_total _ post D H
  have hi : Round160.FreshSaltInventory (gen coins post D) Round168.Fixed.N
      (Round168.address coins) Round168.Fixed.coord := by
    rw [eq]; exact fresh_inventory _ post D
  have hm : mass (gen coins post D) (Round170.chargedTerminal D iv Q) ≤
      mass (gen coins post D) (Round170.chargedTerminal D iv Q) := le_refl _
  have result := Round170.RR_end_collision_partition
    Round155.fixedPublic iv Round168.coinCount (Round89.cellCount 18+75)
    Q Q_H Round168.Fixed.Q_S Round168.Fixed.N
    Round168.sample Round168.runs Round168.code Round168.provider Round168.conditionalLaw
    Round168.sourceBudget (fun _ => coins) (fun _ => coins) (genAdv post) D extractorCoins
    (Round168.address coins) Round168.Fixed.coord
    (mass (gen coins post D) (Round170.chargedTerminal D iv Q)) eps_outside
    hh hb hq hs hi hm outside
  simpa only [gen,Round168.Fixed.initial,Round159.collisionEps_formula,Q_S_value] using result

/-- The collision-partition END bound for the arbitrary campaign, averaged
over the honest coins. The terminal term is `threeTerm (64*(C_H + C_V)) Q`, with
`C_H` the continuation's compression budget and `Q` the first-read budget of the
whole program; `Q_H` bounds the continuation's hash calls. The collision term is
`6 Q^2 / 256^32`, charged once. `eps_outside` is the one epsilon left. -/
theorem average_END_arbitrary (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (iv : State) (C_H Q_H Q : Nat)
    (hash : ∀ l r H, Round187.compSum (eval H (post l r)).1 ≤ C_H)
    (count : ∀ l r H, (eval H (post l r)).1.length ≤ Q_H)
    (budget : ∀ (coins : Fin Round168.coinCount) (H : Bytes → State),
      firstReads emptyTable (eval H (Round174.twoCallProgram
        (Round168.expand (Round168.decodeCoins coins)) (Round187.advSuffix post D))).1 ≤ Q)
    (extractorCoins : HonestIdeal.Coins) (eps_outside : ℚ)
    (outside : ∀ coins, OutsideTarget (gen coins post D) D eps_outside) :
    mean (fun coins => weakMass (erase (gen coins post D))) ≤
      mean (fun coins => lazyMean (erase (gen coins post D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (gen coins post D))))) +
      ((Q_H + 524290 + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ)/Nat.choose 262144 22) +
      Round179.threeTerm (64 * (C_H + Round133.C_V)) Q +
      6*(Q:ℚ)^2/(256^32:ℚ) + eps_outside := by
  have bound := mean_mono (fun coins =>
    arbitrary_END coins post D iv Q_H Q count (budget coins) extractorCoins eps_outside (outside coins))
  have term := terminal_mass_bound post D iv C_H Q hash budget
  simp only [HonestIdeal.mean_add,mean_const] at bound
  unfold averageMass at term
  linarith

/-- With only the compression budget: `Q_H = C_H`. -/
theorem average_END_arbitrary_compression (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (iv : State) (C_H Q : Nat)
    (hash : ∀ l r H, Round187.compSum (eval H (post l r)).1 ≤ C_H)
    (budget : ∀ (coins : Fin Round168.coinCount) (H : Bytes → State),
      firstReads emptyTable (eval H (Round174.twoCallProgram
        (Round168.expand (Round168.decodeCoins coins)) (Round187.advSuffix post D))).1 ≤ Q)
    (extractorCoins : HonestIdeal.Coins) (eps_outside : ℚ)
    (outside : ∀ coins, OutsideTarget (gen coins post D) D eps_outside) :
    mean (fun coins => weakMass (erase (gen coins post D))) ≤
      mean (fun coins => lazyMean (erase (gen coins post D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (gen coins post D))))) +
      ((C_H + 524290 + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ)/Nat.choose 262144 22) +
      Round179.threeTerm (64 * (C_H + Round133.C_V)) Q +
      6*(Q:ℚ)^2/(256^32:ℚ) + eps_outside :=
  average_END_arbitrary post D iv C_H C_H Q hash (count_le_of_hash post C_H hash) budget
    extractorCoins eps_outside outside

#print axioms honest_runs
#print axioms samplerReads_origins
#print axioms actual_origins
#print axioms sampler_total
#print axioms length_le_compSum
#print axioms counter_le
#print axioms hash_calls_le
#print axioms count_le_of_hash
#print axioms Q_S_value
#print axioms arbitrary_END
#print axioms average_END_arbitrary
#print axioms average_END_arbitrary_compression
end AspisRR.Round188
end
