import AspisRR188Campaign

/-! Round 188, item 1b: the round 170/173/174/180 transports for the honest
two-call campaign with an ARBITRARY continuation `post`. Every statement
quantifies over `post` and over the oracle; the only budget premise is the
first-read budget `Q` of the whole program (honest prefix, continuation and
terminal verifier), the same `Q` the kernel uses. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round188
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163Core.indexedValue Round163Core.jointRun
  Round163Core.indexedLog Round163Core.indexedBuild
  Round168.Fixed.readAll Round168.Fixed.inputs Round168.Fixed.sample Round168.Fixed.callCode
  Round168.Fixed.campaign Round168.campaign genFixed gen

theorem sfx_eq (post : Reply → Reply → Program Bytes State Input) (D : LiteralByteProtocol.Decoder)
    (tape : Nat → State) (H : Bytes → State) :
    sfx post D tape H =
      (eval H (post (Round168.Fixed.firstTrack tape H).2.1.reply
        (Round168.Fixed.secondTrack tape H).2.1.reply)).1 ++
      (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33
        (eval H (post (Round168.Fixed.firstTrack tape H).2.1.reply
          (Round168.Fixed.secondTrack tape H).2.1.reply)).2)).1 := by
  simp only [sfx,Round187.advSuffix,eval_bind]

/-- Generic run projection, free of the concrete campaign. -/
theorem run_fst_erase' {O : Type} (H : Bytes → State) (T : Trace SRun O) :
    (run H T).1 = (eval H (erase T)).1 := congrArg Prod.fst (run_projection H T)

/-- The erased campaign's log is the log of the two-call program. -/
theorem erase_log (tape : Nat → State) (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (eval H (erase (genFixed tape post D))).1 =
      (eval H (Round174.twoCallProgram tape (Round187.advSuffix post D))).1 := by
  have h1 := (run_fst_erase' H (genFixed tape post D)).symm
  have h2 := (actual tape post D H).1
  have h3 := Round174.two_call_eval tape (Round187.advSuffix post D) H
  exact h1.trans (h2.trans (congrArg Prod.fst h3).symm)

theorem erase_budget (tape : Nat → State) (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (Q : Nat)
    (budget : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram tape (Round187.advSuffix post D))).1 ≤ Q) (H : Bytes → State) :
    firstReads emptyTable (eval H (erase (genFixed tape post D))).1 ≤ Q := by
  rw [erase_log]; exact budget H

/-- The ledger and log facts the fresh-salt inventory uses. -/
theorem actual_saved_meta (tape : Nat → State) (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (t : Tree) (l : Leaf)
    (saved : Round67.HonestSave (run H (genFixed tape post D)).2.2.2 t l) :
    ∃ a, a ≤ 1 ∧ t = .C1 ∧ l.instanceId = (Round156.base a).instanceId ∧
      l.salt = H ((Round168.Fixed.derive tape) a l.position) ∧ l.position < Round168.Fixed.L := by
  obtain ⟨v,mem,sv⟩ := saved
  rw [(actual tape post D H).2.2] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · have facts := (Round168.Fixed.call_saved_meta tape) H ((Round168.Fixed.firstHistory tape) H) t l
      (by simpa only [Round168.Fixed.firstTrack,track_eval] using sv)
    rw [((Round168.Fixed.ledger_lengths tape) H).1] at facts
    refine ⟨0,by omega,facts.1,facts.2.1,?_,facts.2.2.2⟩
    exact facts.2.2.1.trans ((Round168.Fixed.sampled_salt tape) H 0 l.position
      Round168.Fixed.initial facts.2.2.2)
  · have facts := (Round168.Fixed.call_saved_meta tape) H ((Round168.Fixed.nextHistory tape) H) t l
      (by simpa only [Round168.Fixed.secondTrack,track_eval] using sv)
    rw [((Round168.Fixed.ledger_lengths tape) H).2] at facts
    refine ⟨1,by omega,facts.1,facts.2.1,?_,facts.2.2.2⟩
    exact facts.2.2.1.trans ((Round168.Fixed.sampled_salt tape) H 1 l.position
      ((Round168.Fixed.afterFirst tape) H) facts.2.2.2)

theorem fresh_inventory (tape : Nat → State) (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) :
    Round160.FreshSaltInventory (genFixed tape post D) Round168.Fixed.N
      (Round168.Fixed.address tape) Round168.Fixed.coord := by
  refine ⟨(Round168.Fixed.address_injective tape),?_⟩
  intro H t l saved
  obtain ⟨a,ha,ht,hid,hs,hpos⟩ := actual_saved_meta tape post D H t l saved
  let i : Fin Round168.Fixed.N := ⟨a*Round168.Fixed.L+l.position,by
    dsimp [Round168.Fixed.L,Round168.Fixed.N] at *; omega⟩
  have bound : l.position < 262144 := hpos
  have div : i.val / Round168.Fixed.L = a := by
    change (a*262144+l.position)/262144=a; omega
  have mod : i.val % Round168.Fixed.L = l.position := by
    change (a*262144+l.position)%262144=l.position; omega
  have addr : (Round168.Fixed.address tape) i = (Round168.Fixed.derive tape) a l.position := by
    rw [Round168.Fixed.address,div,mod]
  refine ⟨i,?_,by rw [addr]; exact hs,?_⟩
  · simp only [Round67.coordinate,Round168.Fixed.coord,div,mod,ht,hid]
  · rw [addr,(actual tape post D H).1]
    have mem := (Round168.Fixed.sample_read tape) H a l.position hpos
    have cases : a = 0 ∨ a = 1 := by omega
    simp only [Round174.pairLog,List.mem_append]
    rcases cases with rfl | rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inl mem)))
    · exact Or.inl (Or.inl (Or.inr mem))

theorem known_cut (tape : Nat → State) (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (id : CommitmentId) (label : State) :
    Round59.KnownLabel (run H (genFixed tape post D)).2.2.2 id label ↔
      Round59.KnownLabel [Round173.callAt tape H 0,Round173.callAt tape H 1] id label := by
  rw [← Round173.known_cut_core]
  have eq : Round173.cutCore (run H (genFixed tape post D)).2.2.2 =
      [Round173.callAt tape H 0,Round173.callAt tape H 1] := by
    rw [(actual tape post D H).2.2]
    simp only [Round173.cutCore,List.map_cons,List.map_nil]
    rw [(Round168.Fixed.tracked_source tape H).2.2.1,
      (Round168.Fixed.tracked_source tape H).2.2.2]
    rfl
  rw [eq]

theorem saved_exact (tape : Nat → State) (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (t : Tree) (l : Leaf)
    (saved : Round67.HonestSave (run H (genFixed tape post D)).2.2.2 t l) :
    ∃ a : Fin 2, ∃ p : Fin Round168.Fixed.L, l = Round173.leafAt tape H a p := by
  obtain ⟨v,mem,sv⟩ := saved
  rw [(actual tape post D H).2.2] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · rw [(Round168.Fixed.tracked_source tape H).2.2.1] at sv
    have facts := Round163Core.joint_saved_meta _ _ H 18 _ t l sv
    refine ⟨0,⟨l.position,facts.2.2.2⟩,?_⟩
    exact Round173.joint_saved_exact _ _ H 18 _ t l sv
  · rw [(Round168.Fixed.tracked_source tape H).2.2.2] at sv
    have facts := Round163Core.joint_saved_meta _ _ H 18 _ t l sv
    refine ⟨1,⟨l.position,facts.2.2.2⟩,?_⟩
    exact Round173.joint_saved_exact _ _ H 18 _ t l sv

theorem coordinate_saved (tape : Nat → State) (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (a : Fin 2)
    (p : Fin Round168.Fixed.L) :
    Round67.HonestSave (run H (genFixed tape post D)).2.2.2 .C1 (Round173.leafAt tape H a p) := by
  rw [(actual tape post D H).2.2]
  have saved := Round173.callAt_saved tape H a p
  rcases (show a = 0 ∨ a = 1 by
    rcases (show a.val = 0 ∨ a.val = 1 by omega) with eq | eq
    · exact Or.inl (Fin.ext eq)
    · exact Or.inr (Fin.ext eq)) with rfl | rfl
  · refine ⟨_,List.mem_cons_self,?_⟩
    rw [(Round168.Fixed.tracked_source tape H).2.2.1]
    exact saved
  · refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
    rw [(Round168.Fixed.tracked_source tape H).2.2.2]
    exact saved

theorem coordinate_issued (tape : Nat → State) (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (a : Fin 2)
    (p : Fin Round168.Fixed.L) :
    ((Round173.leafAt tape H a p).address,(Round173.leafAt tape H a p).label) ∈
      (run H (genFixed tape post D)).1 := by
  rw [(actual tape post D H).1]
  have mem := Round170.indexed_leaf_issued
    (Round168.Fixed.salts tape (Round168.Fixed.historyFor tape H a.val))
    (Round156.base a.val) H 18 0 p.val p.isLt
  simp only [Nat.mul_zero,Nat.zero_add] at mem
  have inCall : ((Round173.leafAt tape H a p).address,(Round173.leafAt tape H a p).label) ∈
      Round168.Fixed.jointLog tape (Round156.base a.val) 18 H Round155.fixedPublic := by
    exact List.mem_append_left _ (List.mem_append_left _ mem)
  simp only [Round174.pairLog,List.mem_append]
  rcases (show a.val = 0 ∨ a.val = 1 by omega) with eq | eq
  · rw [eq,← (Round168.Fixed.tracked_source tape H).1] at inCall
    exact Or.inl (Or.inl (Or.inl (Or.inr inCall)))
  · rw [eq,← (Round168.Fixed.tracked_source tape H).2.1] at inCall
    exact Or.inl (Or.inr inCall)

/-- Collision exclusion at the budget `Q` gives distinct labels at every
campaign coordinate; no distinctness premise is added. -/
theorem labels_injective (tape : Nat → State) (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (budget : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram tape (Round187.advSuffix post D))).1 ≤ Q)
    (H : Bytes → State)
    (clean : ¬ Round56.Collision iv Q (run H (genFixed tape post D))) :
    Function.Injective (fun ap : Fin 2 × Fin Round168.Fixed.L =>
      (Round173.leafAt tape H ap.1 ap.2).label) := by
  intro ap bq same
  by_contra ne
  apply clean
  apply Round170.equal_saved_labels_included (genFixed tape post D) iv
    Q Round168.Fixed.N (Round168.Fixed.address tape) Round168.Fixed.coord
    (fresh_inventory tape post D) H .C1 .C1
    (Round173.leafAt tape H ap.1 ap.2) (Round173.leafAt tape H bq.1 bq.2)
    (coordinate_saved tape post D H ap.1 ap.2)
    (coordinate_saved tape post D H bq.1 bq.2) ?_
    (coordinate_issued tape post D H ap.1 ap.2)
    (coordinate_issued tape post D H bq.1 bq.2) same
    (erase_budget tape post D Q budget H)
  intro eq
  apply ne
  apply Prod.ext
  · apply Fin.ext
    exact congrArg (fun c : CommitmentId × Tree × Nat => c.1.attempt) eq
  · apply Fin.ext
    exact congrArg (fun c : CommitmentId × Tree × Nat => c.2.2) eq

#print axioms erase_log
#print axioms actual_saved_meta
#print axioms fresh_inventory
#print axioms known_cut
#print axioms saved_exact
#print axioms coordinate_saved
#print axioms coordinate_issued
#print axioms labels_injective
end AspisRR.Round188
end
