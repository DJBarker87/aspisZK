import AspisHonestRegistryPathsT
import AspisHonestPlacedRegistryG
import R0P.PositivityChain

/-! W1 for private transfers, step 9: the literal 136-entry copy registry on the placed trace of
a general transfer (`HonestSpend.DataT`): any path, either pair slot, any append index, any
canonical fee.

The five weight-kind-1 links (active for a transfer) are PROVED, none dismissed:
1124073475 / 1124073476 (`link3T` / `link4T`, recipient chain carries), 1124073484 (`link12T`,
recipient value = output value), 1124073492 (`change_outT`, change digest = row 1018),
1124073493 (`recipient_pairT`, recipient digest = block 33 left input). Link 1124073495 is
`out_pairT` (row 1018 = block 33 right input). The only link dismissed by weight is 1124073494
(weight kind 2, `variant = withdrawal`), whose weight is 0 for every transfer. Append links as in
G (bit-selected branch). Only the finite registry dispatch is reduced. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestPlacedRegistry
open R0P AspisR1 HonestDigestPlacement
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition nodeCompress

theorem balanceT (g : HonestSpend.DataT) :
    CopyLinkBalance (HonestSpend.statementT g) (traceT g) := by
  intro link hl hw
  simp only [copyLinks, List.mem_append] at hl
  rcases hl with (hl | hl) | hl
  · simp only [copyLinksBeforePositivity, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact HonestRegistryPrefix.link0T g _
    · exact HonestRegistryPrefix.link1T g _
    · exact HonestRegistryPrefix.link2T g _
    · exact HonestRegistryPrefix.link3T g _
    · exact HonestRegistryPrefix.link4T g _
    · exact HonestRegistryPrefix.link5T g _
    · exact HonestRegistryPrefix.link6T g _
    · exact HonestRegistryPrefix.link7T g _
    · exact HonestRegistryPrefix.link8T g _
    · exact HonestRegistryPrefix.link9T g _
    · exact HonestRegistryPrefix.link10T g _
    · exact HonestRegistryPrefix.link11T g _
    · exact HonestRegistryPrefix.link12T g _
    · exact HonestRegistryPrefix.link13T g _
  · simp only [copyPositivityLinks, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact HonestRegistryPrefix.link14T g _
    · exact HonestRegistryPrefix.link15T g _
    · exact HonestRegistryPrefix.link16T g _
    · exact HonestRegistryPrefix.link17T g _
  · simp only [copyLinksAfterPositivity, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact HonestRegistryPaths.input_pairT g _
    · exact HonestRegistryPaths.side_linkT g _
    · exact HonestRegistryPaths.change_outT g _
    · exact HonestRegistryPaths.recipient_pairT g _
    · simp [copyLinkWeight, HonestSpend.statementT_variant] at hw
    · exact HonestRegistryPaths.out_pairT g _
    · have hb := HonestRegistryPaths.kind3_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_zeroT g 1124073496 0 hb
    · have hb := HonestRegistryPaths.kind4_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_oneT g 1124073497 0 hb
    · have hb := HonestRegistryPaths.kind3_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_zeroT g 1124073498 1 hb
    · have hb := HonestRegistryPaths.kind4_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_oneT g 1124073499 1 hb
    · have hb := HonestRegistryPaths.kind3_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_zeroT g 1124073500 2 hb
    · have hb := HonestRegistryPaths.kind4_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_oneT g 1124073501 2 hb
    · have hb := HonestRegistryPaths.kind3_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_zeroT g 1124073502 3 hb
    · have hb := HonestRegistryPaths.kind4_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_oneT g 1124073503 3 hb
    · have hb := HonestRegistryPaths.kind3_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_zeroT g 1124073504 4 hb
    · have hb := HonestRegistryPaths.kind4_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_oneT g 1124073505 4 hb
    · have hb := HonestRegistryPaths.kind3_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_zeroT g 1124073506 5 hb
    · have hb := HonestRegistryPaths.kind4_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_oneT g 1124073507 5 hb
    · have hb := HonestRegistryPaths.kind3_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_zeroT g 1124073508 6 hb
    · have hb := HonestRegistryPaths.kind4_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_oneT g 1124073509 6 hb
    · have hb := HonestRegistryPaths.kind3_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_zeroT g 1124073510 7 hb
    · have hb := HonestRegistryPaths.kind4_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_oneT g 1124073511 7 hb
    · have hb := HonestRegistryPaths.kind3_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_zeroT g 1124073512 8 hb
    · have hb := HonestRegistryPaths.kind4_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_oneT g 1124073513 8 hb
    · have hb := HonestRegistryPaths.kind3_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_zeroT g 1124073514 9 hb
    · have hb := HonestRegistryPaths.kind4_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_oneT g 1124073515 9 hb
    · have hb := HonestRegistryPaths.kind3_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_zeroT g 1124073516 10 hb
    · have hb := HonestRegistryPaths.kind4_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_oneT g 1124073517 10 hb
    · have hb := HonestRegistryPaths.kind3_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_zeroT g 1124073518 11 hb
    · have hb := HonestRegistryPaths.kind4_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_oneT g 1124073519 11 hb
    · have hb := HonestRegistryPaths.kind3_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_zeroT g 1124073520 12 hb
    · have hb := HonestRegistryPaths.kind4_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_oneT g 1124073521 12 hb
    · have hb := HonestRegistryPaths.kind3_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_zeroT g 1124073522 13 hb
    · have hb := HonestRegistryPaths.kind4_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_oneT g 1124073523 13 hb
    · have hb := HonestRegistryPaths.kind3_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_zeroT g 1124073524 14 hb
    · have hb := HonestRegistryPaths.kind4_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_oneT g 1124073525 14 hb
    · have hb := HonestRegistryPaths.kind3_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_zeroT g 1124073526 15 hb
    · have hb := HonestRegistryPaths.kind4_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_oneT g 1124073527 15 hb
    · have hb := HonestRegistryPaths.kind3_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_zeroT g 1124073528 16 hb
    · have hb := HonestRegistryPaths.kind4_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_oneT g 1124073529 16 hb
    · have hb := HonestRegistryPaths.kind3_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_zeroT g 1124073530 17 hb
    · have hb := HonestRegistryPaths.kind4_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_oneT g 1124073531 17 hb
    · have hb := HonestRegistryPaths.kind3_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_zeroT g 1124073532 18 hb
    · have hb := HonestRegistryPaths.kind4_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_oneT g 1124073533 18 hb
    · have hb := HonestRegistryPaths.kind3_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_zeroT g 1124073534 19 hb
    · have hb := HonestRegistryPaths.kind4_bit _ (by rfl) _ _ hw
      simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.append_link_oneT g 1124073535 19 hb
    · exact HonestRegistryPaths.input_leafT g _
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_leftT g 1124073537 0
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_rightT g 1124073538 0
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_outputT g 1124073539 0
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_leftT g 1124073540 1
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_rightT g 1124073541 1
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_outputT g 1124073542 1
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_leftT g 1124073543 2
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_rightT g 1124073544 2
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_outputT g 1124073545 2
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_leftT g 1124073546 3
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_rightT g 1124073547 3
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_outputT g 1124073548 3
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_leftT g 1124073549 4
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_rightT g 1124073550 4
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_outputT g 1124073551 4
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_leftT g 1124073552 5
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_rightT g 1124073553 5
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_outputT g 1124073554 5
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_leftT g 1124073555 6
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_rightT g 1124073556 6
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_outputT g 1124073557 6
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_leftT g 1124073558 7
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_rightT g 1124073559 7
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_outputT g 1124073560 7
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_leftT g 1124073561 8
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_rightT g 1124073562 8
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_outputT g 1124073563 8
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_leftT g 1124073564 9
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_rightT g 1124073565 9
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_outputT g 1124073566 9
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_leftT g 1124073567 10
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_rightT g 1124073568 10
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_outputT g 1124073569 10
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_leftT g 1124073570 11
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_rightT g 1124073571 11
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_outputT g 1124073572 11
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_leftT g 1124073573 12
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_rightT g 1124073574 12
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_outputT g 1124073575 12
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_leftT g 1124073576 13
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_rightT g 1124073577 13
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_outputT g 1124073578 13
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_leftT g 1124073579 14
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_rightT g 1124073580 14
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_outputT g 1124073581 14
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_leftT g 1124073582 15
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_rightT g 1124073583 15
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_outputT g 1124073584 15
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_leftT g 1124073585 16
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_rightT g 1124073586 16
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_outputT g 1124073587 16
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_leftT g 1124073588 17
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_rightT g 1124073589 17
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_outputT g 1124073590 17
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_leftT g 1124073591 18
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_rightT g 1124073592 18
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_outputT g 1124073593 18
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_leftT g 1124073594 19
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_rightT g 1124073595 19
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_outputT g 1124073596 19
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_leftT g 1124073597 20
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_rightT g 1124073598 20
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_outputT g 1124073599 20
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_leftT g 1124073600 21
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_rightT g 1124073601 21
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_outputT g 1124073602 21
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_leftT g 1124073603 22
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_rightT g 1124073604 22
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_outputT g 1124073605 22
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_leftT g 1124073606 23
    · simpa [copyProducerTuple, copyConsumerTuple, copyEndpointTuple, succRow, poseidonBlockRow, nodeBlock, pathBaseRow] using
        HonestRegistryPaths.path_rightT g 1124073607 23

#print axioms balanceT
end AspisRefine.HonestPlacedRegistry
