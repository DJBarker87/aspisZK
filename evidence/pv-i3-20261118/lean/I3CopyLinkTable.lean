import I3PatternTableStep
import I3EndpointReadback
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

abbrev CopyLink := aspis_statement.pool_v1.pair_forest_copy_terminal.CompiledPoolV1PairForestLink
abbrev CopyEndpoint := aspis_statement.pool_v1.pair_forest_copy_terminal.CompiledPoolV1PairForestEndpoint
abbrev copyLinks := aspis_statement.pool_v1.pair_forest_copy_terminal.constants.COPY_LINKS
instance instInhabitedCopyEndpoint : Inhabited CopyEndpoint := ⟨⟨0#u16,0#u8,0#u8⟩⟩
instance instInhabitedCopyLink : Inhabited CopyLink := ⟨⟨0#u32,0#u8,0#u8,default,default⟩⟩

def CopyLinkShape (link : CopyLink) : Prop :=
  CanonM31 link.tag ∧ link.producer.slot.val<2 ∧ link.consumer.slot.val<2

theorem copy_links_shape : ∀ link ∈ copyLinks.val, CopyLinkShape link := by
  simp [copyLinks,aspis_statement.pool_v1.pair_forest_copy_terminal.constants.COPY_LINKS,
    Array.make_val,CopyLinkShape,CanonM31,AspisV8R15.ExactTowerBase.P]

#print axioms copy_links_shape
end I3
