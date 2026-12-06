import AspisRRBlitzB2cW3Provider
import AspisRRBlitzB2cW3Reads

/-! Oracle roles: E is effective at provider construction; K (in consumers) is
 effective at verifier submission; H is raw. No global oracle equality is used.
 ProviderBelowReads and ProviderClosingPoint from W3 are oracle-parametric:
 their repaired instantiation is E, not H. -/
set_option autoImplicit false
namespace AspisRR.BlitzB2cW4
open AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

/-- Exactly the below-top agreement needed for address and trace transport.
It follows from effective receipts in a raw-consistent lane, not from grammar. -/
theorem below_agreement {n : Nat} (E H : Bytes → State)
    (lane : List (Bytes × State)) (p : Opening Bytes State (n+1))
    (consistent : ∀ av ∈ lane, av.2 = H av.1)
    (logged : ∀ a ∈ (p.reads node E).tail, (a,E a) ∈ lane) :
    ∀ a ∈ (p.reads node E).tail, H a = E a := by
  intro a ha
  exact (consistent _ (logged a ha)).symm

/-- Reuse of the old raw interface is justified only AFTER this transport.
The own-read log premise is still an execution/coupling obligation. -/
theorem own_paths_raw_transfer {n : Nat} (E H : Bytes → State)
    (own : List (Opening Bytes State n)) (aux lane : List (Bytes × State))
    (reads : Opening.ProviderReadsOwnPaths node E own (aux.map Prod.fst))
    (auxConsistent : ∀ av ∈ aux, av.2 = E av.1)
    (logged : ∀ p ∈ own, ∀ a ∈ p.reads node E, (a,E a) ∈ lane)
    (consistent : ∀ av ∈ lane, av.2 = H av.1) :
    Opening.ProviderReadsOwnPaths node H own (aux.map Prod.fst) ∧
    (∀ av ∈ aux, av.2 = H av.1) ∧
    (∀ p ∈ own, ∀ a ∈ p.reads node H, (a,H a) ∈ lane) := by
  have agree : ∀ p ∈ own, ∀ a ∈ p.reads node E, H a = E a :=
    fun p hp a ha => (consistent _ (logged p hp a ha)).symm
  have traces : ∀ p ∈ own, p.reads node H = p.reads node E :=
    fun p hp => (Opening.digest_reads_congr node E H p (agree p hp)).2
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨p,hp,read⟩ := reads a ha
    exact ⟨p,hp,(traces p hp).symm ▸ read⟩
  · intro av hav
    obtain ⟨p,hp,ha⟩ := reads av.1 (List.mem_map.mpr ⟨av,hav,rfl⟩)
    exact (auxConsistent av hav).trans (agree p hp av.1 ha).symm
  · intro p hp a ha
    rw [traces p hp] at ha
    rw [agree p hp a ha]
    exact logged p hp a ha

/-- Full provider statements under E imply their raw-interface versions when
all own BELOW-top receipts survive in the raw log. No equality at the top. -/
theorem provider_raw_transfer (E H : Bytes → State)
    (own : List (Opening Bytes State 18)) (aux lane : List (Bytes × State))
    (patch : Bytes × State) (root : State) (l r : PartialTree State 17)
    (reads : ProviderBelowReads E own aux)
    (closing : ProviderClosingPoint E patch root l r own)
    (auxConsistent : ∀ av ∈ aux, av.2 = E av.1)
    (logged : ∀ p ∈ own, ∀ a ∈ (p.reads node E).tail, (a,E a) ∈ lane)
    (consistent : ∀ av ∈ lane, av.2 = H av.1) :
    ProviderBelowReads H own aux ∧ ProviderClosingPoint H patch root l r own ∧
    (∀ av ∈ aux, av.2 = H av.1) ∧
    (∀ p ∈ own, ∀ a ∈ (p.reads node H).tail, (a,H a) ∈ lane) := by
  have agree := fun p hp => below_agreement E H lane p consistent (logged p hp)
  have transport := fun p hp => Opening.top_address_congr node E H p (agree p hp)
  refine ⟨?_, ⟨closing.1, ?_⟩, ?_, ?_⟩
  · intro av hav
    obtain ⟨p,hp,ha⟩ := reads av hav
    exact ⟨p,hp,(transport p hp).2.symm ▸ ha⟩
  · intro p hp
    exact (transport p hp).1.trans (closing.2 p hp)
  · intro av hav
    obtain ⟨p,hp,ha⟩ := reads av hav
    exact (auxConsistent av hav).trans (agree p hp av.1 ha).symm
  · intro p hp a ha
    rw [(transport p hp).2] at ha
    rw [agree p hp a ha]
    exact logged p hp a ha

/-- The actual coupling transports simulator entries too, provided their mark
is none. A patched entry alone does not satisfy this hypothesis. -/
theorem coupled_unpatched_read
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    [DecidableEq Q]
    (RP : HonestCall.Rev2.ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (Env : HonestCall.Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : HonestCall.Campaign Public Witness Request Publication Q A Ctx)
    (d : HonestCall.Draw Secrets Q A Seed) (o : HonestCall.Origin) (q : Q) (a : A)
    (read : (HonestCall.Entry.read o q a, none) ∈
      AspisRR.RealSimSplit.marked (AspisRR.RealSimSplit.simJournal RP Env ctx C d)) :
    (q,a) ∈ AspisRR.RealCoupling.ctable
      ((AspisRR.RealCoupling.coupledOf RP Env ctx C d).run Env.verify d.oracle) := by
  apply (coupled_raw_reads RP Env ctx C d (q,a)).mpr
  exact List.mem_filterMap.mpr ⟨_,read,rfl⟩

#check @below_agreement
#print axioms below_agreement
#check @own_paths_raw_transfer
#print axioms own_paths_raw_transfer
#check @provider_raw_transfer
#print axioms provider_raw_transfer
#check @coupled_unpatched_read
#print axioms coupled_unpatched_read
end AspisRR.BlitzB2cW4
