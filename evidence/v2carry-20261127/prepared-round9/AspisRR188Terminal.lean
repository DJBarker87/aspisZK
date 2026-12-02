import AspisRR188Transport

/-! Round 188, item 2 (terminal arm): the mass-level terminal bound for the
honest two-call campaign with an ARBITRARY continuation. The continuation `post`
is universally quantified; its only constraints are the work budget `C_H`
(compression calls of its own reads) and the first-read budget `Q` of the whole
program. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round188
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open Round178 Round179 Round180
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163Core.indexedValue Round163Core.jointRun
  Round163Core.indexedLog Round163Core.indexedBuild
  Round168.Fixed.readAll Round168.Fixed.inputs Round168.Fixed.sample Round168.Fixed.callCode
  Round168.Fixed.campaign Round168.campaign genFixed gen Round102.install
  Round104.materialize Round174.twoCallProgram Round174.stagedTable
  AspisR33.HitMass.verifier

theorem terminal_eligible_window (tape : Nat → State)
    (post : Reply → Reply → Program Bytes State Input) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (arm : Round164.TerminalArm D (run H (genFixed tape post D))) :
    ∃ (a : Fin 2) (p : Fin Round168.Fixed.L) (input : Bytes) (answer : State),
      p ∈ Round173.eligible tape H a ∧
      (input,answer) ∈ (Round64.terminal D (run H (genFixed tape post D))).1 ∧
      Round56.SuppliedLabel input (Round173.leafAt tape H a p).label := by
  obtain ⟨ap,input,answer,hel,logged,window⟩ :=
    Round173TerminalS7Core.eligible_window D (run H (genFixed tape post D))
      (fun ap : Fin 2 × Fin Round168.Fixed.L => Round173.leafAt tape H ap.1 ap.2)
      (fun ap => ap.2 ∈ Round173.eligible tape H ap.1)
      (fun t l saved => by
        obtain ⟨a,p,eq⟩ := saved_exact tape post D H t l saved
        exact ⟨(a,p),eq⟩)
      (fun ap unknown => by
        simp only [Round173.eligible,Finset.mem_filter,Finset.mem_univ,true_and]
        intro known
        exact unknown ((known_cut tape post D H _ _).mpr known)) arm
  exact ⟨ap.1,ap.2,input,answer,hel,logged,window⟩

theorem eligible_iff_unopened (tape : Nat → State)
    (post : Reply → Reply → Program Bytes State Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (Q : Nat)
    (budget : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram tape (Round187.advSuffix post D))).1 ≤ Q)
    (H : Bytes → State)
    (clean : ¬ Round56.Collision iv Q (run H (genFixed tape post D))) (a : Fin 2)
    (p : Fin Round168.Fixed.L) :
    p ∈ Round173.eligible tape H a ↔ 2 ≤ p.val := by
  rw [Round173.eligible_exact tape H a (by
    intro p q eq
    have inj := labels_injective tape post D iv Q budget H clean
    have same : (a,p) = (a,q) := inj (a₁ := (a,p)) (a₂ := (a,q)) eq
    exact congrArg Prod.snd same)]
  simp only [Finset.mem_sdiff,Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,
    true_and,Fin.ext_iff]
  omega

/-- The charged terminal event of the arbitrary campaign reaches an
eligible-window input before its answer is given. -/
theorem charged_terminal_first_bad (coins : Fin Round168.coinCount)
    (post : Reply → Reply → Program Bytes State Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (Q : Nat)
    (budget : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (Round187.advSuffix post D))).1 ≤ Q)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (H : Bytes → State)
    (charged : Round170.chargedTerminal D iv Q
      (run (complete (Round174.stagedTable coins salt labels) H) (gen coins post D))) :
    Round174.terminalFirstBad labels D
      (run (complete (Round174.stagedTable coins salt labels) H) (gen coins post D)) := by
  let K := complete (Round174.stagedTable coins salt labels) H
  let t := Round168.expand (Round168.decodeCoins coins)
  have charge : Round170.chargedTerminal D iv Q (run K (genFixed t post D)) := by
    rw [← gen_eq]; exact charged
  obtain ⟨a,p,input,answer,eligible,read,window⟩ :=
    terminal_eligible_window t post D K charge.1
  have h := (eligible_iff_unopened t post D iv Q budget K charge.2 a p).mp eligible
  let j := Round174.hiddenIndex a p h
  have same := Round174.hiddenIndex_inverse a p h
  have label := Round174.actual_hidden_label coins salt labels good H j
  change (Round173.leafAt t K (Round174.hiddenCall j) (Round174.hiddenPosition j)).label = labels j
    at label
  rw [same.1,same.2] at label
  apply (Round174.terminal_first_bad_iff labels D _).mpr
  rw [gen_eq]
  exact ⟨input,answer,read,j,by simpa only [label] using window⟩

/-- Every sampled noninjective salt vector has a collision witness at the
derivation reads themselves (the arbitrary campaign's honest prefix). -/
theorem noninjective_salt_paid (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (H : Bytes → State)
    (bad : ¬ Function.Injective salt)
    (post : Reply → Reply → Program Bytes State Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (Q : Nat)
    (budget : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (Round187.advSuffix post D))).1 ≤ Q) :
    let K := complete (Round102.install (Round168.address coins) salt emptyTable) H
    Round56.Collision iv Q (run K (gen coins post D)) := by
  intro K
  have distinct : Function.Injective (Round168.address coins) :=
    Round168.Fixed.address_injective _
  have atSalt (i : Fin Round168.Fixed.N) : K (Round168.address coins i) = salt i :=
    complete_cached _ H _ _ (Round102.install_at _ distinct salt emptyTable i)
  have issued : ∀ i, (Round168.address coins i,K (Round168.address coins i)) ∈
      (run K (gen coins post D)).1 := by
    intro i
    have bound : i.val % Round168.Fixed.L < Round168.Fixed.L := Nat.mod_lt _ (by decide)
    have either : i.val / Round168.Fixed.L = 0 ∨ i.val / Round168.Fixed.L = 1 := by
      have := i.isLt
      dsimp [Round168.Fixed.L,Round168.Fixed.N] at *
      omega
    rw [gen_eq,(actual _ post D K).1]
    unfold Round174.pairLog
    rcases either with first | second
    · apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      simpa only [Round168.address,Round168.Fixed.address,first] using
        Round168.Fixed.sample_read (Round168.expand (Round168.decodeCoins coins)) K 0
          (i.val % Round168.Fixed.L) bound
    · apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_right
      simpa only [Round168.address,Round168.Fixed.address,second] using
        Round168.Fixed.sample_read (Round168.expand (Round168.decodeCoins coins)) K 1
          (i.val % Round168.Fixed.L) bound
  refine Round170.noninjective_answers_included (gen coins post D) iv Q
    Round168.Fixed.N K (Round168.address coins) distinct issued ?_
    (by simpa only [atSalt] using bad)
  rw [gen_eq]
  exact erase_budget _ post D Q budget K

/-- No additional birthday allowance: the noninjective salt branch already
has Collision and contributes zero to chargedTerminal, before normalization. -/
theorem charged_terminal_law (coins : Fin Round168.coinCount)
    (post : Reply → Reply → Program Bytes State Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (Q : Nat)
    (budget : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (Round187.advSuffix post D))).1 ≤ Q) :
    Round154.mass (gen coins post D) (Round170.chargedTerminal D iv Q) =
      mean (fun salt : Fin Round168.Fixed.N → State =>
        if Function.Injective salt then mean (fun labels : Fin Round174.B → State =>
          lazyMean (Round104.materialize (gen coins post D))
            (Round174.stagedTable coins salt labels)
            (fun r => if Round170.chargedTerminal D iv Q r.2 then (1:ℚ) else 0))
        else 0) := by
  unfold Round154.mass
  rw [Round174.eligible_presampling coins]
  apply mean_congr
  intro salt
  by_cases good : Function.Injective salt
  · simp only [if_pos good]
  · simp only [if_neg good]
    calc
      _ = lazyMean (Round104.materialize (gen coins post D))
          (Round102.install (Round168.address coins) salt emptyTable) (fun _ => (0:ℚ)) := by
        apply Round102.lazyMean_eval_congr
        intro H
        rw [Round104.materialize_eval]
        have paid := noninjective_salt_paid coins salt H good post D iv Q budget
        have absent : ¬ Round170.chargedTerminal D iv Q
            (run (complete (Round102.install (Round168.address coins) salt emptyTable) H)
              (gen coins post D)) := fun hit => hit.2 paid
        simp only [if_neg absent]
      _ = 0 := lazyMean_const _ _ _

/-- The two-call program's log is the campaign's log. -/
theorem program_log (tape : Nat → State) (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (eval H (Round174.twoCallProgram tape (Round187.advSuffix post D))).1 =
      (run H (genFixed tape post D)).1 := by
  exact (erase_log tape post D H).symm.trans (Round180.run_fst_erase H (genFixed tape post D)).symm

/-- Replay of the terminal verifier on the full log, with the continuation's
submitted input, retaining its complete read sequence even on rejection. -/
theorem terminal_replay (tape : Nat → State) (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (Round64.terminal D (run H (genFixed tape post D))).1 =
      (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33
        (eval H (post (Round168.Fixed.firstTrack tape H).2.1.reply
          (Round168.Fixed.secondTrack tape H).2.1.reply)).2)).1 := by
  let T := genFixed tape post D
  have projection : (run H T).1 = (eval H (erase T)).1 := Round180.run_fst_erase H T
  apply Round180.terminal_log_replay D H (run H T).1 (run H T).2.1.1
    (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33
      (eval H (post (Round168.Fixed.firstTrack tape H).2.1.reply
        (Round168.Fixed.secondTrack tape H).2.1.reply)).2)
  · rw [(actual tape post D H).2.1]
  · rw [projection]; exact FS.eval_consistent H _
  · intro input mem
    change input ∈ (run H (genFixed tape post D)).1.map Prod.fst
    rw [(actual tape post D H).1,sfx_eq]
    simp only [List.map_append,List.mem_append]
    exact Or.inr (Or.inr mem)

theorem terminal_suffix_window (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt)
    (post : Reply → Reply → Program Bytes State Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (Q : Nat)
    (budget : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (Round187.advSuffix post D))).1 ≤ Q)
    (H : Bytes → State)
    (hit : Round170.chargedTerminal D iv Q
      (run (complete (Round174.stagedTable coins salt labels) H) (gen coins post D))) :
    let K := complete (Round174.stagedTable coins salt labels) H
    let tape := Round168.expand (Round168.decodeCoins coins)
    suffixWindow labels (eval K (Round187.advSuffix post D (Round168.Fixed.firstTrack tape K).2.1.reply
      (Round168.Fixed.secondTrack tape K).2.1.reply)).1 := by
  intro K tape
  have bad := charged_terminal_first_bad coins post D iv Q budget salt labels good H hit
  obtain ⟨input,answer,mem,j,window⟩ := (Round174.terminal_first_bad_iff labels D _).mp bad
  rw [gen_eq,terminal_replay] at mem
  change suffixWindow labels (sfx post D tape K)
  rw [sfx_eq]
  exact ⟨j,input,answer,List.mem_append_right _ mem,window⟩

theorem captured_view_log (coins : Fin Round168.coinCount)
    (post : Reply → Reply → Program Bytes State Input) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) :
    (eval H (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
      (fun l r => Round87.capture (Round187.advSuffix post D l r)))).1 =
    (Round56.view (run H (gen coins post D))).1 := by
  have h1 := captured_suffix_log (Round168.expand (Round168.decodeCoins coins)) (Round187.advSuffix post D) H
  have h2 := program_log (Round168.expand (Round168.decodeCoins coins)) post D H
  have h3 : (run H (gen coins post D)).1 =
      (run H (genFixed (Round168.expand (Round168.decodeCoins coins)) post D)).1 :=
    congrArg (fun T => (run H T).1) (gen_eq coins post D)
  exact (h1.trans h2).trans (h3.symm.trans (Round180.view_fst _).symm)

/-- Pointwise consumer inclusion into the exact clean suffix score. -/
theorem terminal_clean_score (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt)
    (post : Reply → Reply → Program Bytes State Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (Q : Nat)
    (budget : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (Round187.advSuffix post D))).1 ≤ Q)
    (H : Bytes → State) :
    let K := complete (Round174.stagedTable coins salt labels) H
    (if Round170.chargedTerminal D iv Q (run K (gen coins post D)) then (1:ℚ) else 0) ≤
    cleanSuffixScore labels iv Q
      (eval K (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (Round187.advSuffix post D l r)))) := by
  intro K
  by_cases hit : Round170.chargedTerminal D iv Q (run K (gen coins post D))
  · rw [if_pos hit]
    have window := captured_window labels (Round168.expand (Round168.decodeCoins coins))
      (Round187.advSuffix post D) K
      (terminal_suffix_window coins salt labels good post D iv Q budget H hit)
    exact clean_score_one (v := eval K (Round174.twoCallProgram
        (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (Round187.advSuffix post D l r))))
      (w := Round56.view (run K (gen coins post D)))
      labels iv Q (Round180.charged_clean D iv Q _ hit) (captured_view_log coins post D K) window
  · rw [if_neg hit]
    exact clean_suffix_score_nonnegative labels iv _ _

/-- The arbitrary campaign's charged terminal mass is dominated by the clean
in-place product, with Collision and both partial-fresh markers retained. -/
theorem terminal_product_domination (coins : Fin Round168.coinCount)
    (post : Reply → Reply → Program Bytes State Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (Q : Nat)
    (budget : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (Round187.advSuffix post D))).1 ≤ Q) :
    Round154.mass (gen coins post D) (Round170.chargedTerminal D iv Q) ≤
      mean (fun salt : Fin Round168.Fixed.N → State =>
        if Function.Injective salt then mean (fun labels : Fin Round174.B → State =>
          productMean coins salt labels
            (fun l r => Round87.capture (Round187.advSuffix post D l r))
            (fun p l m r z => cleanSuffixScore labels iv Q (joinedSuffixView p l m r z)))
        else 0) := by
  rw [charged_terminal_law coins post D iv Q budget]
  apply mean_mono
  intro salt
  by_cases good : Function.Injective salt
  · simp only [if_pos good]
    apply mean_mono
    intro labels
    rw [← clean_original_product coins salt labels good iv Q (Round187.advSuffix post D) budget]
    apply cached_eval_domination
    intro H
    rw [Round104.materialize_eval]
    exact terminal_clean_score coins salt labels good post D iv Q budget H
  · simp only [if_neg good,le_refl]

/-- Mass-level terminal bound for an arbitrary adversary continuation: the mean
over the honest coins of the charged terminal mass of the two-call campaign
followed by ANY oracle program `post` and the terminal verifier is at most
`threeTerm (64*(C_H + C_V)) Q`. -/
theorem terminal_mass_bound (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (iv : State) (C_H Q : Nat)
    (hash : ∀ l r H, Round187.compSum (eval H (post l r)).1 ≤ C_H)
    (budget : ∀ (coins : Fin Round168.coinCount) (H : Bytes → State),
      firstReads emptyTable (eval H (Round174.twoCallProgram
        (Round168.expand (Round168.decodeCoins coins)) (Round187.advSuffix post D))).1 ≤ Q) :
    Round154.averageMass (fun coins : Fin Round168.coinCount => gen coins post D)
      (fun _ => Round170.chargedTerminal D iv Q) ≤
    Round179.threeTerm (64 * (C_H + Round133.C_V)) Q := by
  refine (mean_mono (fun coins =>
    terminal_product_domination coins post D iv Q (budget coins))).trans ?_
  rw [← clean_average_product iv Q (Round187.advSuffix post D) budget]
  exact Round187.arbitrary_suffix_window_mass post D iv C_H Q hash budget

#print axioms terminal_eligible_window
#print axioms eligible_iff_unopened
#print axioms charged_terminal_first_bad
#print axioms noninjective_salt_paid
#print axioms charged_terminal_law
#print axioms program_log
#print axioms terminal_replay
#print axioms terminal_suffix_window
#print axioms captured_view_log
#print axioms terminal_clean_score
#print axioms terminal_product_domination
#print axioms terminal_mass_bound
end AspisRR.Round188
end
