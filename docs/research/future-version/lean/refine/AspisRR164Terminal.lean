import AspisRR164Target

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round164
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.VisitTrace PVSim.Round23 PVSim.Round23.Provenance
open Round154
attribute [local instance] Classical.propDecidable

/-- Pre-sampling preserves EVERY observation event, including publication.
It supplies no independence from that publication. -/
theorem event_log_law (T : Trace SRun (Outcome × Bool)) (B : Nat)
    (address : Fin B → Bytes) (distinct : Function.Injective address)
    (E : Round56.Observation → Prop) :
    mass T E = mean (fun labels : Fin B → State =>
      lazyMean (Round104.materialize T) (Round102.install address labels emptyTable)
        (fun r => if E r.2 then (1:ℚ) else 0)) :=
  Round102.presample_distinct address distinct (Round104.materialize T)
    emptyTable (fun _ => rfl) _

/-- Round153's terminal arm on the exact observed terminal log and honest log.
This is a projection of an END observation, not a finite-table experiment. -/
def terminalView (D : LiteralByteProtocol.Decoder) (z : Round56.Observation) :
    Round146.CompleteView Bytes State Unit Unit Unit :=
  (([],()),(z.1,some ()),((Round64.terminal D z).1,()))

theorem terminal_producer (D : LiteralByteProtocol.Decoder) (z : Round56.Observation)
    (arm : TerminalArm D z) :
    ∃ id, Round153.HonestLabelWindow Round153.byteCandidates
      (fun _ _ => Round132.shownFor z.2.2.2 id) (terminalView D z) := by
  apply Round153.terminal_arm D z (terminalView D z)
    (fun id _ _ => Round132.shownFor z.2.2.2 id) _ _ (by intros; rfl) arm
  · simp [Round133.terminalReads,terminalView,List.map_map,Function.comp_def]
  · intro id label owned
    simp only [Round133.honestFor,List.mem_filter,Finset.mem_toList,
      Finset.mem_univ,true_and,decide_eq_true_eq] at owned
    obtain ⟨v,event,t,l,read,_,eq⟩ := owned
    obtain ⟨_,_,_,_,_,_,logged⟩ := read
    exact List.mem_map.mpr ⟨(l.address,l.label),List.mem_of_getElem? logged,eq⟩

/-- Supported-evaluation monotonicity, retaining the current table. -/
theorem table_score_mono {O : Type} (p : Program Bytes State O)
    (t : Table Bytes State) (f g : View Bytes State O → ℚ)
    (bound : ∀ H, f (eval (complete t H) p) ≤ g (eval (complete t H) p)) :
    lazyMean p t f ≤ lazyMean p t g := by
  induction p generalizing t f g with
  | done o => exact bound (fun _ => 0)
  | ask i next ih =>
    cases hit : t i with
    | some a =>
      simp only [lazyMean,hit]
      apply ih a
      intro H
      simpa only [eval,complete_cached t H i a hit] using bound H
    | none =>
      simp only [lazyMean,hit]
      apply mean_mono
      intro a
      apply ih a
      intro H
      have h := bound (Function.update H i a)
      rw [complete_resample t H i a hit] at h
      simpa only [eval,complete_put_at] using h

theorem bind_done_law {X Y : Type} (p : Program Bytes State X)
    (f : X → Y) (t : Table Bytes State) (score : Y → ℚ) :
    lazyMean (bind p (fun x => .done (f x))) t (fun r => score r.2) =
      lazyMean p t (fun r => score (f r.2)) := by
  induction p generalizing t with
  | done x => rfl
  | ask i next ih =>
    simp only [AspisV8R19.OracleProgramOps.bind,lazyMean]
    cases hit : t i with
    | some a => simpa only [hit] using ih a t
    | none => simpa only [hit] using mean_congr (fun a => ih a (put t i a))

/-- Terminal arm on END, conditional on the explicitly unconstructed
publication/cache certificate. No finite address carrier or session union. -/
theorem terminal_bound (T : Trace SRun (Outcome × Bool)) (D : LiteralByteProtocol.Decoder)
    (B C_H k : Nat) (address : Fin B → Bytes)
    (inventory : FreshLabelInventory T B address)
    (relation : Bytes → Bytes → (State ≃ State) → Prop)
    (q : Program Bytes State (Option (List (VisitTrace.Origin × Bytes))))
    (u : Table Bytes State)
    (transport : TerminalTransport T D B address relation q u)
    (paid : ∀ H reads, (eval (complete u H) q).2 = some reads → Round132.C_H reads ≤ C_H)
    (verifier : ∀ H reads, (eval (complete u H) q).2 = some reads →
      Round133.verifierCompressions reads ≤ k * Round133.C_V) :
    mass T (TerminalArm D) ≤ missingEps B C_H k := by
  rw [event_log_law T B address inventory.1]
  apply le_trans _ (Round133.stopped_compression_kernel B C_H k relation
    (fun _ => terminalProgram T D) q (fun labels => Round102.install address labels emptyTable)
    u transport paid verifier)
  apply mean_mono
  intro labels
  unfold terminalProgram
  rw [bind_done_law (Round104.materialize T)
    (fun z => some (Round133.terminalReads D z)) _
    (fun o => o.elim 0 (fun reads => if ∃ i input origin,
      (origin,input) ∈ reads ∧ Round133.QueryOrigin origin ∧
        Round56.SuppliedLabel input (labels i) then (1:ℚ) else 0))]
  apply table_score_mono
  intro H
  rw [Round104.materialize_eval]
  let K := complete (Round102.install address labels emptyTable) H
  change (if TerminalArm D (run K T) then (1:ℚ) else 0) ≤ _
  by_cases arm : TerminalArm D (run K T)
  · obtain ⟨id,hit⟩ := Round133.semantic_preimage_included D (run K T) arm
    obtain ⟨j,origin,input,label,read,eligible,owned,unseen,window⟩ := hit
    have unknown : ¬ Round59.KnownLabel (run K T).2.2.2 id label :=
      (Round153.consumer_visibility _ _ _).mp unseen
    obtain ⟨i,eq⟩ := inventory.2 K id label owned unknown
    have atLabel : K (address i) = labels i :=
      complete_cached _ H _ _ (Round102.install_at address inventory.1 labels emptyTable i)
    have event : ∃ i input origin, (origin,input) ∈ Round133.terminalReads D (run K T) ∧
        Round133.QueryOrigin origin ∧ Round56.SuppliedLabel input (labels i) :=
      ⟨i,input,origin,List.mem_of_getElem? read,eligible,by simpa only [eq,atLabel] using window⟩
    change (if TerminalArm D (run K T) then (1:ℚ) else 0) ≤
      if ∃ i input origin, (origin,input) ∈ Round133.terminalReads D (run K T) ∧
        Round133.QueryOrigin origin ∧ Round56.SuppliedLabel input (labels i) then 1 else 0
    rw [if_pos arm,if_pos event]
  · simp only [if_neg arm,Option.elim_some]; split <;> norm_num

#print axioms event_log_law
#print axioms terminal_producer
#print axioms table_score_mono
#print axioms bind_done_law
#print axioms terminal_bound
end AspisRR.Round164
end
