# Round 36 exact source statements

These sources contain every full statement and proof. This is model-level evidence; no source root association or FreshKS probability improvement is established.

## AspisRR36PrefixOrigins.lean

```lean
import AspisRR35RecordedObserver
import AspisRR35FallbackRegion

/-! Prefix sites keep their exact index, before-table, address and answer
when the completion suffix is extended. This is a deterministic join only;
it does not identify the source-produced roots with the drawn-root observer. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round36
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33
open AspisRR.KSSelectedScan AspisRR.VisitTrace
variable {X M C Y : Type}
attribute [local instance] Classical.propDecidable

/-- Only the later completion suffix changes. -/
def extendSite (s : Site Bytes State) (after : List (Bytes × State)) : Site Bytes State :=
  { s with rest := s.rest ++ after }

/-- Every prefix site survives at the SAME chronological position. -/
theorem scan_extend (dec : Dec X M C Bytes State Y)
    (pre after : List (Bytes × State)) (n : Nat) (t : Table Bytes State)
    (s : Site Bytes State) (member : s ∈ scan dec n t pre) :
    extendSite s after ∈ scan dec n t (pre ++ after) := by
  induction pre generalizing n t with
  | nil => cases member
  | cons av rest ih =>
      rcases av with ⟨a,v⟩
      simp only [scan, List.mem_append] at member
      simp only [List.cons_append, scan, List.mem_append]
      rcases member with head | tail
      · left
        split_ifs at head ⊢ with gate
        · have eq := List.mem_singleton.mp head
          subst s
          exact List.mem_singleton.mpr rfl
        · cases head
      · exact Or.inr (ih (n+1) (put t a v) tail)

/-- The SAME decoder completion succeeds after extension, by bfollow's
prefix stability. The final classifier may be chosen after execution. -/
theorem siteHit_extend (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (s : Site Bytes State) (after : List (Bytes × State))
    (hit : siteHit dec bad s) : siteHit dec bad (extendSite s after) := by
  obtain ⟨own,pend,g,p,m,c,decoded,follow,badHit⟩ := hit
  refine ⟨own,pend,g,p,m,c,decoded,?_,badHit⟩
  exact FollowAppend.bfollow_append_of_some g _ after own pend _ _ follow

/-- A selected site's origin is read at its actual index, without replacing
it by an existential hit elsewhere in the complete log. -/
theorem site_logged (origin : Origin) (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (log : List (Bytes × State)) (origins : List Origin)
    (n : Nat) (t : Table Bytes State) (s : Site Bytes State)
    (member : s ∈ scan dec n t log)
    (atOrigin : origins[s.index - n]? = some origin)
    (hit : siteHit dec bad s) : LoggedHit origin dec bad origins t log := by
  induction log generalizing origins n t with
  | nil => cases member
  | cons av rest ih =>
      rcases av with ⟨a,v⟩
      cases origins with
      | nil => simp at atOrigin
      | cons actual origins =>
          simp only [scan, List.mem_append] at member
          rcases member with head | tail
          · split_ifs at head with gate
            · have eq := List.mem_singleton.mp head
              subst s
              simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at atOrigin
              exact Or.inl ⟨atOrigin,gate.1,hit⟩
            · cases head
          · have lower := (scan_spec dec (n+1) (put t a v) rest s tail)
            obtain ⟨before,_,idx,_⟩ := lower
            have pos : s.index - n = (s.index - (n+1)) + 1 := by omega
            rw [pos, List.getElem?_cons_succ] at atOrigin
            exact Or.inr (ih origins (n+1) (put t a v) tail atOrigin)

/-- Prefix-to-full-log origin join, keeping the original site explicitly.
The result includes its index bound, not the larger full-log verifier event. -/
theorem prefix_site_origin (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (pre after : List (Bytes × State)) (origins : List Origin)
    (aligned : origins.length = (pre ++ after).length)
    (t : Table Bytes State) (s : Site Bytes State)
    (member : s ∈ scan dec 0 t pre) (hit : siteHit dec bad s) :
    ∃ origin, origins[s.index]? = some origin ∧
      extendSite s after ∈ scan dec 0 t (pre ++ after) ∧
      (extendSite s after).index = s.index ∧ s.index < pre.length ∧
      siteHit dec bad (extendSite s after) ∧
      LoggedHit origin dec bad origins t (pre ++ after) := by
  obtain ⟨before,eq,idx,_⟩ := scan_spec dec 0 t pre s member
  have bound : s.index < pre.length := by
    rw [eq, List.length_append, List.length_cons]
    omega
  have inOrigins : s.index < origins.length := by
    rw [aligned, List.length_append]
    omega
  let origin := origins[s.index]'inOrigins
  have atOrigin : origins[s.index]? = some origin := by simp [origin, inOrigins]
  have extended := scan_extend dec pre after 0 t s member
  have hitExtended := siteHit_extend dec bad s after hit
  refine ⟨origin,atOrigin,extended,rfl,bound,hitExtended,?_⟩
  apply site_logged origin dec bad (pre ++ after) origins 0 t (extendSite s after) extended
  · simpa only [extendSite, Nat.sub_zero] using atOrigin
  · exact hitExtended

/-- No origin observer is inferred from root freshness: the empty observer
makes the original FreshKS event exactly plain KSFailure. -/
theorem empty_produced_fresh_iff (r : AspisRR.Run) (coins : AspisRR.HonestIdeal.Coins) :
    AspisRR.RootSplit.FreshKS (fun _ => []) r coins ↔ AspisRR.HonestIdeal.KSFailure r coins := by
  have notReused : ¬ AspisRR.RootSplit.Reused (fun _ => []) r := by
    rintro ⟨p,parsed,k,small,member⟩
    cases member
  exact ⟨fun fresh => fresh.1, fun failed => ⟨failed,notReused⟩⟩

#print axioms scan_extend
#print axioms siteHit_extend
#print axioms site_logged
#print axioms prefix_site_origin
#print axioms empty_produced_fresh_iff
#check @prefix_site_origin
#check @empty_produced_fresh_iff
end AspisRR.Round36
end

```

## AspisRR36AttachedOrigins.lean

```lean
import AspisRR36PrefixOrigins

/-! Apply the index-preserving join to the actual recovered RR row prefix.
No root-observer association or verifier-score comparison is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round36
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33 AspisRR.KSSelectedScan AspisRR.FinalTranscriptClassifier
open AspisRR.VisitTrace
variable {Tape : Type}

/-- The witness remains a site of the recovered prefix. In each origin arm,
the full-log completion starts at that site's SAME index, table and address.
In particular the verifier arm does not quantify over suffix-only starts. -/
theorem attached_prefix_indexed (D : LiteralByteProtocol.Decoder)
    (P : Program Bytes State AspisRR.Outcome) (T : Trace Tape (AspisRR.Outcome × Bool))
    (same : erase T = AspisRR.experiment D dV_aspisR33 P) (H : Bytes → State)
    (hit : Round34.AttachedPrefixAt D (Round34.forgeryProver P) H) :
    let pre := (eval H (ChargePrefix.charged D (Round34.forgeryProver P))).1
    let cls := FinalClassifier
      (fun _ => Round35.exactWhole D (Round34.forgeryProver P) (snapshot H T)) (snapshot H T).output
    ∃ s ∈ scan AspisRows40.FinalStarts.decFinal 0 emptyTable pre,
      siteHit AspisRows40.FinalStarts.decFinal cls s ∧ s.index < pre.length ∧
      ∃ after, (run H T).1 = pre ++ after ∧
        extendSite s after ∈ scan AspisRows40.FinalStarts.decFinal 0 emptyTable (run H T).1 ∧
        siteHit AspisRows40.FinalStarts.decFinal cls (extendSite s after) ∧
        ((run H T).2.2.1[s.index]? = some .adversary ∧
          LoggedHit .adversary AspisRows40.FinalStarts.decFinal cls (run H T).2.2.1 emptyTable (run H T).1 ∨
         (run H T).2.2.1[s.index]? = some .sampler ∧
          LoggedHit .sampler AspisRows40.FinalStarts.decFinal cls (run H T).2.2.1 emptyTable (run H T).1 ∨
         (run H T).2.2.1[s.index]? = some .simulator ∧
          LoggedHit .simulator AspisRows40.FinalStarts.decFinal cls (run H T).2.2.1 emptyTable (run H T).1 ∨
         (run H T).2.2.1[s.index]? = some .verifier ∧
          LoggedHit .verifier AspisRows40.FinalStarts.decFinal cls (run H T).2.2.1 emptyTable (run H T).1) := by
  intro pre cls
  have classifier := Round35.classifier_at D P T same H
  obtain ⟨s,member,hitS⟩ := hit
  change siteHit AspisRows40.FinalStarts.decFinal
    (attached (AspisAcceptance.bad AspisOneTx.decodePairS)
      (eval H (ChargePrefix.charged D (Round34.forgeryProver P))).2.1.1
      (Round34.finalWholeAt D (Round34.forgeryProver P) H (run H T).2.1)) s at hitS
  rw [classifier] at hitS
  change siteHit AspisRows40.FinalStarts.decFinal cls s at hitS
  have logs := congrArg Prod.fst (Round34.original_view D dV_aspisR33 P H)
  change (eval H (AspisRR.experiment D dV_aspisR33 P)).1 =
    (eval H (HitMass.original D dV_aspisR33 (Round34.forgeryProver P))).1 at logs
  have trace := congrArg Prod.fst (run_projection H T)
  rw [same] at trace
  obtain ⟨after,eq⟩ := Round34.row_prefix_original D (Round34.forgeryProver P) H
  rw [Round32.rowCampaign_trace] at eq
  have full : (run H T).1 = pre ++ after := trace.trans (logs.trans eq)
  have aligned : (run H T).2.2.1.length = (pre ++ after).length := by
    rw [← full]; exact origins_length H T
  obtain ⟨origin,atOrigin,selected,idx,bound,extended,logged⟩ :=
    prefix_site_origin AspisRows40.FinalStarts.decFinal cls pre after (run H T).2.2.1
      aligned emptyTable s member hitS
  rw [← full] at selected logged
  refine ⟨s,member,hitS,bound,after,full,selected,extended,?_⟩
  cases origin with
  | adversary => exact Or.inl ⟨atOrigin,logged⟩
  | sampler => exact Or.inr (Or.inl ⟨atOrigin,logged⟩)
  | simulator => exact Or.inr (Or.inr (Or.inl ⟨atOrigin,logged⟩))
  | verifier => exact Or.inr (Or.inr (Or.inr ⟨atOrigin,logged⟩))

#print axioms attached_prefix_indexed
#check @attached_prefix_indexed
end AspisRR.Round36
end

```
