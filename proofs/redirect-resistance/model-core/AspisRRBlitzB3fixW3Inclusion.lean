import AspisRRBlitzB3fixW3Attempts

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option pp.maxSteps 8
namespace AspisRR.BlitzB3fix.W3Inclusion
open HonestCall HonestCall.Rev2 AspisRR.RealHidden AspisRR.RealSimSplit AspisRR.RealSwap AspisRR.RealCoupling
open AspisRR.BlitzB3fix.View AspisRR.BlitzB3fix.Quotient AspisRR.BlitzB3fix.Forward
open AspisRR.BlitzB3fix.W3History AspisRR.BlitzB3fix.W3Attempts AspisRR.BlitzB3fix.W3Trace
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample K : Type}
variable [DecidableEq Q]
attribute [local instance] Classical.propDecidable
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
variable (C : Campaign Public Witness Request Publication Q A Ctx)

theorem suffixObservation_coins (d : Draw Secrets Q A Seed) (zero : Seed × Seed) (k : Nat)
    (h : Halt Public Witness Request Publication Q A Ctx Store SimStore)
    (hz : (prefixRun RP E ctx C k d).result = .inr h) (v : Vis Publication SimStore Q A) :
    Scrubbed.suffixObservation RP E ctx C k (setCoins d k zero) v =
      ((pscheduled RP E (fun _ => .simulated) d (h.next v.1) h.c h.st v.2.1
        (k+1) h.j h.o).runFrom d.oracle v.2.2).journal := by
  unfold Scrubbed.suffixObservation
  rw [prefixRun_setCoins,hz]
  dsimp only
  rw [psched_setCoins RP E d k zero _ _ _ _ _ _ _ (Nat.lt_succ_self k)]
  rfl

theorem suffixList_coins (d : Draw Secrets Q A Seed) (zero : Seed × Seed) (k B : Nat)
    (h : Halt Public Witness Request Publication Q A Ctx Store SimStore)
    (hz : (prefixRun RP E ctx C k d).result = .inr h) (v : Vis Publication SimStore Q A) :
    suffixList RP E ctx C k B (setCoins d k zero) v =
      (rAddrs (entries ((pscheduled RP E (fun _ => .simulated) d (h.next v.1) h.c h.st v.2.1
        (k+1) h.j h.o).runFrom d.oracle v.2.2).journal)).take B := by
  unfold suffixList
  rw [prefixRun_setCoins,hz]
  dsimp only
  rw [psched_setCoins RP E d k zero _ _ _ _ _ _ _ (Nat.lt_succ_self k)]
  rfl

/-- The exact deterministic inclusion requested in the brief. No local
freshness, probability, or final hidden-read bound is assumed. -/
theorem hiddenReadScrubbedInclusion (scrub : Nat → K → SimStore → SimStore) (zero : Seed × Seed)
    (n B S : Nat) : Scrubbed.HiddenReadScrubbedInclusion RP E ctx C scrub zero n B S := by
  intro z hreq hreads hsim hhidden
  obtain ⟨o,q,k,hm,hns⟩ := hhidden
  have hkn := owner_lt RP E z.1 z.1.oracle C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty
    (fun q a k he => by simp [OracleState.empty,findPatch] at he) o q k hm
  change k < 0 + requestCount (entries (simJournal RP E ctx C z.1)) at hkn
  have hk : k < n := by omega
  let p := prefixRun RP E ctx C k z.1
  have hpre : NoProg k (pre RP E z.1 k C ctx RP.base.initial RP.base.simInitial 0 0 0) :=
    pre_noProg RP E z.1 k C ctx RP.base.initial RP.base.simInitial 0 0 0
  have hp := run_noProg k (fun _ => False) z.1.oracle _ hpre OracleState.empty
    (fun q a he => by simp [OracleState.empty,findPatch] at he)
  have hs : OwnInv k (fun _ => False) p.final := hp.1
  have hhit : HitK RP k B (simJournal RP E ctx C z.1) := ⟨⟨o,q,hm,hns⟩,hreads⟩
  change HitK RP k B (fullRun RP E ctx C z.1).journal at hhit
  rw [fullRun_split RP E ctx C z.1 k] at hhit
  have hrest := hitK_append RP k B p.journal
    ((cont RP E z.1 k p.result).runFrom z.1.oracle p.final).journal hp.2 hhit
  cases hz : (prefixRun RP E ctx C k z.1).result with
  | inl b =>
    have hf : p.result = .inl b := hz
    simp only [hf,cont,PTrace.runFrom,HitK,auxOf,List.not_mem_nil,false_and,exists_false] at hrest
  | inr h =>
    have hf : p.result = .inr h := hz
    rw [hf] at hrest
    by_cases hal : RP.base.allowed h.c h.r
    · rw [cont,call_trace_self RP E z.1 k h.r h.deliver h.next h.c h.st h.ss h.j h.o hal,
        mark_journal,mark_journal,runFrom_bind] at hrest
      let w := (preTrace RP k h.c h.r (RP.base.publicOf z.1.family h.c h.r) h.ss
        (z.1.simSamplerCoins k) (z.1.simCodeCoins k)).runFrom z.1.oracle p.final
      let P := w.result.1.2
      let g : Q → Bool := shownB RP h.deliver w.result.1.1
      let s2 := (install k (P.filter (fun qa => g qa.1)) w.final).1
      let v : Vis Publication SimStore Q A := (if h.deliver then some w.result.1.1 else none,w.result.2,s2)
      let T := pscheduled RP E (fun _ => .simulated) z.1 (h.next v.1) h.c h.st w.result.2 (k+1) h.j h.o
      let U := pscheduled RP E (fun _ => .simulated) z.1 (h.next v.1) h.c h.st
        (scrub k z.2 w.result.2) (k+1) h.j h.o
      have hdata : Scrubbed.callData RP E ctx C k z.1 = some (P.filter (fun qa => !g qa.1),v) := by
        simp only [Scrubbed.callData,hz,if_pos hal]
        rfl
      by_cases hc : Scrubbed.StoreScrubClash RP E ctx C scrub zero k z
      · exact Or.inr (Or.inr ⟨k,hk,hc⟩)
      · have hj : (T.runFrom z.1.oracle s2).journal = (U.runFrom z.1.oracle s2).journal := by
          by_contra he
          apply hc
          refine ⟨(P.filter (fun qa => !g qa.1),v),hdata,?_⟩
          rw [suffixObservation_coins RP E ctx C z.1 zero k h hz,
            suffixObservation_coins RP E ctx C z.1 zero k h hz]
          exact he
        change HitK RP k B (.inl _ :: .inl _ :: (w.journal ++
          ((PTrace.program k P (PTrace.mark (.replyReturned k w.result.1.1 h.deliver) T)).runFrom z.1.oracle w.final).journal)) at hrest
        have hwInv := run_noProg k (fun _ => False) z.1.oracle
          (preTrace RP k h.c h.r (RP.base.publicOf z.1.family h.c h.r) h.ss
            (z.1.simSamplerCoins k) (z.1.simCodeCoins k))
          (noProg_pre RP k k h.c h.r (RP.base.publicOf z.1.family h.c h.r) h.ss
            (z.1.simSamplerCoins k) (z.1.simCodeCoins k)) p.final hs
        obtain ⟨⟨o',q',hm',hns'⟩,hb⟩ := hrest
        have htail : Aux.patchedRead o' q' k ∈ auxOf (T.runFrom z.1.oracle (install k P w.final).1).journal := by
          simp only [auxOf,auxOf_append,PTrace.runFrom,auxOf_map_inr] at hm'
          rcases List.mem_append.mp hm' with hm' | hm'
          · exact False.elim (hwInv.2 o' q' hm')
          rcases List.mem_append.mp hm' with hm' | hm'
          · exact False.elim (install_noRead k P w.final o' q' k hm')
          · exact hm'
        have hrep : Entry.event (.replyReturned k w.result.1.1 h.deliver) ∈ entries
            (.inl (.event (.request k h.r (RP.base.publicOf z.1.family h.c h.r))) ::
            .inl (.event (.checked k (RP.base.publicOf z.1.family h.c h.r) true)) :: (w.journal ++
            ((PTrace.program k P (PTrace.mark (.replyReturned k w.result.1.1 h.deliver) T)).runFrom z.1.oracle w.final).journal)) := by
          simp [PTrace.runFrom,entries_append]
        have hg : g q' = false := by
          cases hh : g q' with
          | false => rfl
          | true => exact False.elim (hns' (shownB_shownBy RP _ k h.deliver w.result.1.1 q' hrep hh))
        have hB : nReads (entries (T.runFrom z.1.oracle (install k P w.final).1).journal) ≤ B := by
          simp only [PTrace.runFrom,entries_inl,entries_append,entries_map_inr,List.nil_append,nReads,nReads_append] at hb
          omega
        rcases postcall_first_divergence k B P w.final g z.1.oracle T U
          (noProg_psched RP E z.1 k _ _ _ _ _ _ _ (Nat.lt_succ_self k)) hwInv.1 hj hB o' q' htail hg with hcl | hqh
        · obtain ⟨j,qc,ac,out,hpat,hremoved⟩ := hcl
          have hkj : k < j := by
            by_contra hn
            exact noProg_patch j z.1.oracle T
              (noProg_psched RP E z.1 j _ _ _ _ _ _ _ (by omega)) _ qc ac out hpat
          have hglobal : Aux.patch j qc ac out ∈ auxOf (simJournal RP E ctx C z.1) := by
            change Aux.patch j qc ac out ∈ auxOf (fullRun RP E ctx C z.1).journal
            rw [fullRun_split RP E ctx C z.1 k]
            simp only [hz,cont,call_trace_self RP E z.1 k h.r h.deliver h.next h.c h.st h.ss h.j h.o hal,
              mark_journal,runFrom_bind,PTrace.runFrom,auxOf,auxOf_append,auxOf_map_inr]
            exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hpat))
          obtain ⟨oread,hr,hor⟩ := hremoved
          cases oread <;> simp only [ownRead,Bool.false_eq_true] at hor
          rename_i kr ph
          have he : kr = k := by simpa using hor
          subst kr
          have hrw : (qc,.simulator k ph) ∈ w.final.reads := by simpa only [install_reads] using hr
          have hrfinal : (qc,.simulator k ph) ∈ (fullRun RP E ctx C z.1).final.reads := by
            rw [fullRun_split RP E ctx C z.1 k]
            simp only [hz,cont,call_trace_self RP E z.1 k h.r h.deliver h.next h.c h.st h.ss h.j h.o hal,
              mark_journal,runFrom_bind,PTrace.runFrom]
            exact reads_mono z.1.oracle T (install k P w.final).1 qc (.simulator k ph) (by
              simpa only [install_reads] using hrw)
          have hjlt := attempt_owner_lt RP E z.1 z.1.oracle C ctx RP.base.initial RP.base.simInitial 0 0 0
            OracleState.empty j qc ac out hglobal
          change j < 0 + requestCount (entries (simJournal RP E ctx C z.1)) at hjlt
          have hjn : j < n := by omega
          exact Or.inr (Or.inl ⟨j,hjn,attempt_forward RP E ctx C z.1 zero j k S ph qc ac out hkj hglobal hrfinal hsim⟩)
        · apply Or.inl
          refine ⟨k,hk,?_⟩
          obtain ⟨qa,hqa,hgqa,hmqa⟩ := hqh
          simp only [Scrubbed.quotientHitAt,Scrubbed.hitAt,hdata]
          refine ⟨qa,List.mem_filter.mpr ⟨hqa,by simp [hgqa]⟩,?_⟩
          rw [suffixList_coins RP E ctx C z.1 zero k B h hz]
          exact hmqa
    · have hn : NoProg k (cont RP E z.1 k (.inr h)) := by
        simp only [cont,pscheduled,pcheckedCall]
        have hd : @decide (RP.base.allowed h.c h.r) (RP.base.allowedDecidable h.c h.r) = false := by simp [hal]
        simp only [hd,if_false,PTrace.bind,NoProg]
        exact noProg_psched RP E z.1 k _ _ _ _ _ _ _ (Nat.lt_succ_self k)
      obtain ⟨⟨o',q',hm',_⟩,_⟩ := hrest
      exact False.elim ((run_noProg k (fun _ => False) z.1.oracle _ hn p.final hs).2 o' q' hm')

#check @hiddenReadScrubbedInclusion
#print axioms hiddenReadScrubbedInclusion
end AspisRR.BlitzB3fix.W3Inclusion
