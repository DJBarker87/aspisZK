import AspisRRKSSelectedScan
import StartChargeHit

/-! Keep the actual final transcript in the classifier, rather than replacing
its first hit by a hit on any successfully decoded transcript in the log.
These are pointwise model facts, valid for arbitrary logs and oracle laws. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.FinalTranscriptClassifier
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.MemoizedProgramLaw
open AspisR1

variable {X M C I A Y : Type}

/-- Exact prefix, message AND challenge of the final transcript. -/
def OnTranscript (x : X) (whole : List (M × C))
    (p : Prefix X M C) (m : M) (c : C) : Prop :=
  ∃ pre rest, whole = pre ++ (m,c)::rest ∧ p = ⟨x,pre⟩

def attached (bad : Prefix X M C → M → C → Prop)
    (x : X) (whole : List (M × C))
    (p : Prefix X M C) (m : M) (_t : Table I A) (c : C) : Prop :=
  bad p m c ∧ OnTranscript x whole p m c

theorem attach_hit (bad : Prefix X M C → M → C → Prop)
    (x : X) (whole prev rs : List (M × C))
    (split : whole = prev ++ rs)
    (hit : GenericNoHit.hitFrom bad x prev rs) :
    GenericNoHit.hitFrom (fun p m c => bad p m c ∧ OnTranscript x whole p m c)
      x prev rs := by
  induction rs generalizing prev with
  | nil => exact hit
  | cons mc rest ih =>
    rcases mc with ⟨m,c⟩
    rcases hit with head | tail
    · exact Or.inl ⟨head,prev,rest,split,rfl⟩
    · apply Or.inr
      apply ih (prev ++ [(m,c)]) _ tail
      simpa only [List.append_assoc, List.singleton_append] using split

/-- The exact final-transcript hit reaches a site of the KS library's own
scan. The decoded completion at that SAME site is the final prefix, message
and challenge. No independently supplied final selector is used. -/
theorem hit_reaches_attached_scan [DecidableEq I] [Inhabited A] [Fintype A]
    {W Pf : Type} (pr : FS2.Protocol X M C W Pf I A)
    (bad : Prefix X M C → M → C → Prop) (dec : Dec X M C I A Y)
    (H : I → A) (v : View I A ((X × Pf) × Bool))
    (reads : ∀ n a, n < pr.r → firstCell (pr.chain H v.2.1.1 v.2.1.2 n) = some a →
      a ∈ v.1.map Prod.fst)
    (chains : FS2.ChainsRead pr)
    (decodes : ∀ n a, n < pr.r → firstCell (pr.chain H v.2.1.1 v.2.1.2 n) = some a →
      ∃ own pend g, dec a (tableBefore emptyTable v.1 a) = some (own,pend,g) ∧
        bfollow g (traceFrom v.1 a) own pend (tableBefore emptyTable v.1 a) =
          some (pr.transcript H v.2.1.1 v.2.1.2 n, pr.msg v.2.1.2 n,
            pr.chal H v.2.1.1 v.2.1.2 n))
    (hit : GenericNoHit.hitFrom bad v.2.1.1 []
      (pr.transcript H v.2.1.1 v.2.1.2 pr.r).rounds) :
    ∃ s ∈ KSSelectedScan.scan dec 0 emptyTable v.1,
      KSSelectedScan.siteHit dec
        (attached bad v.2.1.1 (pr.transcript H v.2.1.1 v.2.1.2 pr.r).rounds) s := by
  apply (KSSelectedScan.hit_iff _ _ 0 _ _).mp
  exact StartChargeHit.hit_implies_chain pr
    (fun p m c => bad p m c ∧ OnTranscript v.2.1.1
      (pr.transcript H v.2.1.1 v.2.1.2 pr.r).rounds p m c)
    dec H v reads chains decodes
    (attach_hit bad _ _ [] _ (List.nil_append _).symm hit)

#check @attach_hit
#print axioms attach_hit
#check @hit_reaches_attached_scan
#print axioms hit_reaches_attached_scan
end AspisRR.FinalTranscriptClassifier
end
