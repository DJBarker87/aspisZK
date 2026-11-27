import AspisHonestRegistryPaths
import R0P.PositivityChain

/-! Compose the literal 136-entry registry from symbolic family lemmas.
Only finite registry dispatch is reduced here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestPlacedRegistry
open R0P AspisR1 HonestDigestPlacement
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition nodeCompress

theorem balance (d : HonestSpend.Data) :
    CopyLinkBalance (HonestSpend.statement d) (trace d) := by
  intro link hl hw
  simp only [copyLinks, List.mem_append] at hl
  rcases hl with (hl | hl) | hl
  · simp only [copyLinksBeforePositivity, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact HonestRegistryPrefix.link0 d _
    · exact HonestRegistryPrefix.link1 d _
    · exact HonestRegistryPrefix.link2 d _
    · simp [copyLinkWeight, HonestSpend.statement, HonestAppend.finish, HonestSpend.seed] at hw
    · simp [copyLinkWeight, HonestSpend.statement, HonestAppend.finish, HonestSpend.seed] at hw
    · exact HonestRegistryPrefix.link5 d _
    · exact HonestRegistryPrefix.link6 d _
    · exact HonestRegistryPrefix.link7 d _
    · exact HonestRegistryPrefix.link8 d _
    · exact HonestRegistryPrefix.link9 d _
    · exact HonestRegistryPrefix.link10 d _
    · exact HonestRegistryPrefix.link11 d _
    · simp [copyLinkWeight, HonestSpend.statement, HonestAppend.finish, HonestSpend.seed] at hw
    · exact HonestRegistryPrefix.link13 d _
  · simp only [copyPositivityLinks, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact HonestRegistryPrefix.link14 d _
    · exact HonestRegistryPrefix.link15 d _
    · exact HonestRegistryPrefix.link16 d _
    · exact HonestRegistryPrefix.link17 d _
  · simp only [copyLinksAfterPositivity, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact HonestRegistryPaths.empty_input d _
    · exact HonestRegistryPaths.empty_direction d _
    · simp [copyLinkWeight, HonestSpend.statement, HonestAppend.finish, HonestSpend.seed] at hw
    · simp [copyLinkWeight, HonestSpend.statement, HonestAppend.finish, HonestSpend.seed] at hw
    · exact HonestRegistryPaths.change_pair d _
    · exact HonestRegistryPaths.empty_output d _
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_copy d 1124073496 0
    · simp [copyLinkWeight, HonestSpend.statement, HonestAppend.finish, HonestSpend.seed] at hw
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_copy d 1124073498 1
    · simp [copyLinkWeight, HonestSpend.statement, HonestAppend.finish, HonestSpend.seed] at hw
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_copy d 1124073500 2
    · simp [copyLinkWeight, HonestSpend.statement, HonestAppend.finish, HonestSpend.seed] at hw
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_copy d 1124073502 3
    · simp [copyLinkWeight, HonestSpend.statement, HonestAppend.finish, HonestSpend.seed] at hw
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_copy d 1124073504 4
    · simp [copyLinkWeight, HonestSpend.statement, HonestAppend.finish, HonestSpend.seed] at hw
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_copy d 1124073506 5
    · simp [copyLinkWeight, HonestSpend.statement, HonestAppend.finish, HonestSpend.seed] at hw
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_copy d 1124073508 6
    · simp [copyLinkWeight, HonestSpend.statement, HonestAppend.finish, HonestSpend.seed] at hw
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_copy d 1124073510 7
    · simp [copyLinkWeight, HonestSpend.statement, HonestAppend.finish, HonestSpend.seed] at hw
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_copy d 1124073512 8
    · simp [copyLinkWeight, HonestSpend.statement, HonestAppend.finish, HonestSpend.seed] at hw
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_copy d 1124073514 9
    · simp [copyLinkWeight, HonestSpend.statement, HonestAppend.finish, HonestSpend.seed] at hw
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_copy d 1124073516 10
    · simp [copyLinkWeight, HonestSpend.statement, HonestAppend.finish, HonestSpend.seed] at hw
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_copy d 1124073518 11
    · simp [copyLinkWeight, HonestSpend.statement, HonestAppend.finish, HonestSpend.seed] at hw
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_copy d 1124073520 12
    · simp [copyLinkWeight, HonestSpend.statement, HonestAppend.finish, HonestSpend.seed] at hw
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_copy d 1124073522 13
    · simp [copyLinkWeight, HonestSpend.statement, HonestAppend.finish, HonestSpend.seed] at hw
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_copy d 1124073524 14
    · simp [copyLinkWeight, HonestSpend.statement, HonestAppend.finish, HonestSpend.seed] at hw
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_copy d 1124073526 15
    · simp [copyLinkWeight, HonestSpend.statement, HonestAppend.finish, HonestSpend.seed] at hw
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_copy d 1124073528 16
    · simp [copyLinkWeight, HonestSpend.statement, HonestAppend.finish, HonestSpend.seed] at hw
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_copy d 1124073530 17
    · simp [copyLinkWeight, HonestSpend.statement, HonestAppend.finish, HonestSpend.seed] at hw
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_copy d 1124073532 18
    · simp [copyLinkWeight, HonestSpend.statement, HonestAppend.finish, HonestSpend.seed] at hw
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_copy d 1124073534 19
    · simp [copyLinkWeight, HonestSpend.statement, HonestAppend.finish, HonestSpend.seed] at hw
    · exact HonestRegistryPaths.input_leaf d _
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_left d 1124073537 0
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_right d 1124073538 0
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_output d 1124073539 0
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_left d 1124073540 1
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_right d 1124073541 1
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_output d 1124073542 1
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_left d 1124073543 2
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_right d 1124073544 2
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_output d 1124073545 2
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_left d 1124073546 3
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_right d 1124073547 3
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_output d 1124073548 3
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_left d 1124073549 4
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_right d 1124073550 4
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_output d 1124073551 4
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_left d 1124073552 5
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_right d 1124073553 5
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_output d 1124073554 5
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_left d 1124073555 6
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_right d 1124073556 6
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_output d 1124073557 6
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_left d 1124073558 7
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_right d 1124073559 7
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_output d 1124073560 7
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_left d 1124073561 8
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_right d 1124073562 8
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_output d 1124073563 8
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_left d 1124073564 9
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_right d 1124073565 9
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_output d 1124073566 9
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_left d 1124073567 10
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_right d 1124073568 10
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_output d 1124073569 10
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_left d 1124073570 11
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_right d 1124073571 11
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_output d 1124073572 11
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_left d 1124073573 12
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_right d 1124073574 12
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_output d 1124073575 12
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_left d 1124073576 13
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_right d 1124073577 13
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_output d 1124073578 13
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_left d 1124073579 14
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_right d 1124073580 14
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_output d 1124073581 14
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_left d 1124073582 15
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_right d 1124073583 15
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_output d 1124073584 15
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_left d 1124073585 16
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_right d 1124073586 16
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_output d 1124073587 16
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_left d 1124073588 17
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_right d 1124073589 17
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_output d 1124073590 17
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_left d 1124073591 18
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_right d 1124073592 18
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_output d 1124073593 18
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_left d 1124073594 19
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_right d 1124073595 19
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_output d 1124073596 19
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_left d 1124073597 20
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_right d 1124073598 20
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_output d 1124073599 20
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_left d 1124073600 21
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_right d 1124073601 21
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_output d 1124073602 21
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_left d 1124073603 22
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_right d 1124073604 22
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_output d 1124073605 22
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_left d 1124073606 23
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_right d 1124073607 23

#print axioms balance
end AspisRefine.HonestPlacedRegistry
