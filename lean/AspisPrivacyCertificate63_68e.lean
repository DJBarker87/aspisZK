import AspisPrivacyCertificate63_68d

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Universal symbolic prelude identity, independent of Good. -/
theorem prelude_same_site_frame68 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (store : Store) (p q : PreludePoint36s H s store)
    (site_equal_added : preludePointSite36s p = preludePointSite36s q) :
    preludePointFrame36s p = preludePointFrame36s q := by
  have attempt_equal_added := congrArg Prod.fst site_equal_added
  have kind_equal_added := congrArg Prod.snd site_equal_added
  cases p <;> cases q <;>
    simp only [preludePointSite36s,Prod.fst,Prod.snd,reduceCtorEq] at attempt_equal_added kind_equal_added
  case statement.statement a b => rfl
  case precommit.precommit a sa ra secA ha b sb rb secB hb =>
    have ha_added : getSecrets (s.data a).coins (s.data a).available = .ok secA := ha
    have hb_added : getSecrets (s.data b).coins (s.data b).available = .ok secB := hb
    have entropy_equal_added := congrArg (fun k => getSecrets (s.data k).coins (s.data k).available) attempt_equal_added
    rw [ha_added,hb_added] at entropy_equal_added
    have sec_added : secA = secB := Except.ok.inj entropy_equal_added
    simp only [preludePointFrame36s,sec_added]
  case maskSeed.maskSeed a b =>
    have ctx_added := source_entry_context68 H s store a b attempt_equal_added
    have sec_added := source_entry_secrets68 H s store a b attempt_equal_added
    simp only [preludePointFrame36s,ctx_added,sec_added]
  case sourceSeed.sourceSeed a b =>
    have ctx_added := source_entry_context68 H s store a b attempt_equal_added
    have sec_added := source_entry_secrets68 H s store a b attempt_equal_added
    simp only [preludePointFrame36s,ctx_added,sec_added]
  case poolBinding.poolBinding a b =>
    have ctx_added := source_entry_context68 H s store a b attempt_equal_added
    have sec_added := source_entry_secrets68 H s store a b attempt_equal_added
    simp only [preludePointFrame36s,ctx_added,sec_added]
  case maskBlock.maskBlock a i ib b j jb =>
    have sec_added := source_entry_secrets68 H s store a b attempt_equal_added
    have indices_added : i = j := Site33.maskBlock.inj kind_equal_added
    simp only [preludePointFrame36s,entryMask35,sourceEntryData36s,attemptData7,backbone21,sec_added,indices_added]
  case dSeed.dSeed a b =>
    have sec_added := source_entry_secrets68 H s store a.source b.source attempt_equal_added
    simp only [preludePointFrame36s,entryBinding35,entrySource35,entryContext35,sourceEntryData36s,attemptData7,backbone21,sec_added]
  case dBlock.dBlock a i ib b j jb =>
    have sec_added := source_entry_secrets68 H s store a.source b.source attempt_equal_added
    have indices_added : i = j := Site33.dBlock.inj kind_equal_added
    simp only [preludePointFrame36s,entryDSeed35,entryBinding35,entrySource35,entryContext35,sourceEntryData36s,attemptData7,backbone21,sec_added,indices_added]
  case salt.salt a tree i ib b other j jb =>
    have sec_added := source_entry_secrets68 H s store a b attempt_equal_added
    have trees_added : tree = other := by
      cases tree <;> cases other <;> simp_all [treeNumber36s]
    have indices_added : i = j := (Site33.salt.inj kind_equal_added).2
    simp only [preludePointFrame36s,entryBinding35,entryContext35,sourceEntryData36s,attemptData7,backbone21,sec_added,trees_added,indices_added]

#print axioms prelude_same_site_frame68
end PTOP.AspisPrivacyCertificate62
