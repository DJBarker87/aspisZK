import P14.Owner
import P14.Condition
import P14.Issued

set_option format.width 110
set_option maxRecDepth 4096
set_option pp.proofs false

-- Active.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.firstOK
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.firstOK
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.question
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.question
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.rawRate
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.rawRate
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.chooseBucket
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.chooseBucket
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.privateLeaf
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.privateLeaf
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.caseOfSuccess
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.caseOfSuccess

-- Attempted.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.observe8
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.observe8
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.raw8
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.raw8
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.hashed8
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.hashed8
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.observation8
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.observation8
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.schedule8
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.schedule8
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.stopped8
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.stopped8
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.Family8
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.Family8
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.projected8
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.projected8
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.report8
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.report8
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.conditional8
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.conditional8
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.masked8
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.masked8
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.Witness8
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.Witness8
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.projected8Campaign
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.projected8Campaign
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.projected8Privacy
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.projected8Privacy
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.treeSlot_not_selected
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.treeSlot_not_selected
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.byQuery_snd_snd
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.byQuery_snd_snd
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.byQuery_symm_not_selected
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.byQuery_symm_not_selected
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.tape_eq_rest
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.tape_eq_rest
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.tape_treeSlot
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.tape_treeSlot
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.byQuery_parts_fst
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.byQuery_parts_fst
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.byQuery_parts_snd
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.byQuery_parts_snd
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.tape_hashAt_same
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.tape_hashAt_same
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.nonChallenge_not_selected
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.nonChallenge_not_selected
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.tape_nonChallenge_indep
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.tape_nonChallenge_indep
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.slot_r_not_challenge
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.slot_r_not_challenge
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.slot_mixer_not_challenge
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.slot_mixer_not_challenge
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.realFixed_tape_indep
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.realFixed_tape_indep
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.zeroPool
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.zeroPool
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.realFamily
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.realFamily
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.realFamily_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Attempted.realFamily_eq

-- Campaign.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.once
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.once
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.increase
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.increase
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.lowerHit
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.lowerHit
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.cumulative
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.cumulative

-- Causal.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.ValidPayment
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.ValidPayment
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.maskCoeffVec
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.maskCoeffVec
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.fullTrace
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.fullTrace
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.inactive_col_is_inactive
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.inactive_col_is_inactive
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.balance_helper_sum
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.balance_helper_sum
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.fullTrace_openedAt_base
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.fullTrace_openedAt_base
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.fullTrace_openedAt_helper
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.fullTrace_openedAt_helper
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.fullTrace_openedAt_mask
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.fullTrace_openedAt_mask
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.terminalAt_vary_eq_summand
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.terminalAt_vary_eq_summand
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.fullTrace_rows_zero
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.fullTrace_rows_zero
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.fullTrace_sums_zero
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.fullTrace_sums_zero
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.backward10_indep
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.backward10_indep
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.copyCh_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.copyCh_eq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.realArith_second_causal
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.realArith_second_causal
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.mixers_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.mixers_eq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.points_component_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.points_component_eq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.points_pairAt_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.points_pairAt_eq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.points_x_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.points_x_eq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.points_g_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.points_g_eq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.points_kappa_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.points_kappa_eq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.points_alpha_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.points_alpha_eq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.points_beta_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.points_beta_eq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.realArith_folded_causal
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.realArith_folded_causal
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.pick_firstDifference
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.pick_firstDifference
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.sequenceStable
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.sequenceStable
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.W_small_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.W_small_eq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.dualWeight_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.dualWeight_eq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.dual_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.dual_eq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.partialPoly_congr
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.partialPoly_congr
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.baseWeight_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.baseWeight_eq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.realArith_body_causal
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.realArith_body_causal

-- Clock.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.attemptOf
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.attemptOf
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.readAt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.readAt
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.treeAt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.treeAt
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.time
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.time
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.step
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.step
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.readTime
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.readTime
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.treeTime
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.treeTime
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.priorRead
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.priorRead
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.challengePast
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.challengePast
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.active
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.active
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.earlier
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.earlier
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.stable
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.stable
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.parentUsed
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.parentUsed

-- Compare.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.transcript
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.transcript
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.disagreement
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.disagreement
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.compareViews
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.compareViews
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.observable
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.observable
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.deferredKey
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.deferredKey

-- Condition.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.iid
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.iid
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.later
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.later

-- Frames.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.shapeOK
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.shapeOK
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.lengths
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.lengths
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.pack
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.pack
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.frameOK
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.frameOK

-- Frontier.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.IdealTrace
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.IdealTrace
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdeal
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdeal
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.save_mono
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.save_mono
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.save_mem
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.save_mem
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.publish_mono
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.publish_mono
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.publish_mem
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.publish_mem
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdeal_mono
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdeal_mono
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdeal_first_unique
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdeal_first_unique
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdeal_store_mem
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdeal_store_mem
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.isOpenedLeaf
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.isOpenedLeaf
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.isDisclosedParent
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.isDisclosedParent
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.leafKeyOf
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.leafKeyOf
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepClear_start
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepClear_start
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.treeSlot_injective
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.treeSlot_injective
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.slot_ne_selected
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.slot_ne_selected
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.slot_ne_salt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.slot_ne_salt
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.slot_ne_hashAt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.slot_ne_hashAt
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepAgree
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepAgree
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepAgree_coinsAt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepAgree_coinsAt
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepAgree_byQuery_fst
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepAgree_byQuery_fst
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepAgree_attemptLive
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepAgree_attemptLive
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepAgree_wonAttempt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepAgree_wonAttempt
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepAgree_isFrontierLeaf
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepAgree_isFrontierLeaf
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepAgree_isDeepLeaf
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepAgree_isDeepLeaf
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepAgree_symm
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepAgree_symm
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.replay_leafKey_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.replay_leafKey_eq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.leafKeyOf_origin2
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.leafKeyOf_origin2
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.B1
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.B1
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.B2
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.B2
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.B3
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.B3
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.B4a
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.B4a
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.B4b
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.B4b
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.B4c
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.B4c
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.B4d
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.B4d
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.B4e
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.B4e
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.GoodIdeal
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.GoodIdeal
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.IsSwap
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.IsSwap
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.isSwap_origin2
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.isSwap_origin2
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.isSwap_unique_pay
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.isSwap_unique_pay
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.isSwap_unique_ask
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.isSwap_unique_ask
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.swapCoins
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.swapCoins
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.swapCoins_word_of_swap
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.swapCoins_word_of_swap
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.swapCoins_word_of_not_swap
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.swapCoins_word_of_not_swap
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.swapCoins_ask_of_swap
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.swapCoins_ask_of_swap
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.swapCoins_ask_of_not_swap
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.swapCoins_ask_of_not_swap
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.swapCoins_deepAgree
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.swapCoins_deepAgree
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.swapCoins_inj_all
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.swapCoins_inj_all

-- History.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.Info
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.Info
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.Record8
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.Record8
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.detail
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.detail
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.entry
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.entry
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.rejects
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.rejects
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.reached
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.reached
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.stopped
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.stopped
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.onlineEntry
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.onlineEntry
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.retryIff
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.retryIff
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.stopEq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.stopEq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.observed
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.observed
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.hashedHistory
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.hashedHistory
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.history
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.history
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.alignedWhenLive
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.alignedWhenLive
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.endLabels
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.endLabels
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.historyOf
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.historyOf
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.uniformHistory
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.uniformHistory
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.sameHistory
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.sameHistory
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.joint
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.joint

-- Hits.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.saltHit
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.saltHit
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.manyHits
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.manyHits
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.actualKey
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.actualKey
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.anyHit
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.anyHit
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.addHit
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.addHit

-- Hybrid.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdeal_askPay_mono
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdeal_askPay_mono
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.askPay_lt_imp_lt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.askPay_lt_imp_lt
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.report8_deepAgree
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.report8_deepAgree
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.origin2_collision
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.origin2_collision
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepBranch_collision_origin2
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepBranch_collision_origin2
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.released_origin2_or_branch
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.released_origin2_or_branch
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.ExtraEntry
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.ExtraEntry
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.RealStoreInv
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.RealStoreInv
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.extra_no_origin2_later
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.extra_no_origin2_later
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.extra_no_branch_half_later
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.extra_no_branch_half_later
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.released_no_origin2_later
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.released_no_origin2_later
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.pre_deep_ans_ne_phi
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.pre_deep_ans_ne_phi
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.realStoreInv_deepClear
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.realStoreInv_deepClear
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdeal_payStore_le_askStore
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdeal_payStore_le_askStore
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdeal_payOut_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdeal_payOut_eq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.ExecSummary
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.ExecSummary
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.realSummary
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.realSummary
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.idealSummary
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.idealSummary
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdeal_eq_of_summary_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdeal_eq_of_summary_eq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.coupled_ask_step
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.coupled_ask_step
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.coupled_pay_inv
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.coupled_pay_inv
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.wholeAt_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.wholeAt_eq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.runPayment_eq_replay
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.runPayment_eq_replay
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.report8_eq_of_w8_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.report8_eq_of_w8_eq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.coupled_pay_out
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.coupled_pay_out
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.leafKeyOf_eq_replay
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.leafKeyOf_eq_replay
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.wholeAt_snd
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.wholeAt_snd
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.runPayment_snd_eq_replay
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.runPayment_snd_eq_replay
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.replayDeep_unlet
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.replayDeep_unlet
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.leafKeyOf_eq_replay_store
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.leafKeyOf_eq_replay_store
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.coupled_pay_step
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.coupled_pay_step
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.coupled_exec
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.coupled_exec
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.swapCoins_coupled
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.swapCoins_coupled
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.swapCoins_inj
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.swapCoins_inj
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.observableFrontier
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.observableFrontier

-- Inject.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.extendInjection
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.extendInjection
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.RealWitnesses
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.RealWitnesses
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.witness8Of
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.witness8Of
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.payment8
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.payment8
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.view8
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.view8
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.execute8
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.execute8
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.askLaw8
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.askLaw8
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.payLaw8
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.payLaw8
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.onlineLaw8
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.onlineLaw8
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.idealLaw8
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.idealLaw8
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.compareViews8
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.compareViews8
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.observable8
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.observable8

-- Instance.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.ActiveFn
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.ActiveFn
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.realArith
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.realArith
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.IsRealMasked
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.IsRealMasked
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.realArith_isRealMasked
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.realArith_isRealMasked
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.realArith_baseColumns
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.realArith_baseColumns
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.obsJointLow
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.obsJointLow
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.obsAnswerEq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.obsAnswerEq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.obsLink
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.obsLink
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.obsRestored
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.obsRestored
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.realArith_firstLeaf
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.realArith_firstLeaf
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.realArith_secondLeaf
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.realArith_secondLeaf
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.realArith_foldedLeaf
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.realArith_foldedLeaf
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.realArith_body
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.realArith_body
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.leakArith
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.leakArith
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.freeMapNonzero
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.freeMapNonzero
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.leakProbe_fails
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.leakProbe_fails
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.bodyLeakArith
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.bodyLeakArith
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.readBackPair
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.readBackPair
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.allY
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.allY
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.bodyLeakProbe_fails
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.bodyLeakProbe_fails

-- Issued.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.recorded
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.recorded
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.issued
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.issued
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.issuedHit
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.issuedHit

-- Keys.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.marked
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.marked
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.origin
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.origin
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.identified
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.identified
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.originInj
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.originInj
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.pinned
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.pinned

-- Limit.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.literalHit
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.literalHit
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.hitBoundary
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.hitBoundary

-- Masks.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.X
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.X
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.Ydraw
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.Ydraw
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.readBack
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.readBack
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.allX
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.allX
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.normal
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.normal
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.maskBalanced
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.maskBalanced
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.baseColumns
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.baseColumns

-- Match.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.needed_of_won
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.needed_of_won
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.emit_realFamily_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.emit_realFamily_eq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.priorRead_t1
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.priorRead_t1
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.alignedWhenLive_nonDeep
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.alignedWhenLive_nonDeep
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.signal_verdict_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.signal_verdict_eq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.check_inr_some_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.check_inr_some_eq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.verdict_some_iff
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.verdict_some_iff
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.verdict_none_iff
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.verdict_none_iff
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.wonAttempt_unique
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.wonAttempt_unique
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.earliest_eq_of_prefix
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.earliest_eq_of_prefix
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.stops_eq_of_aligned
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.stops_eq_of_aligned
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.disclose_leaf_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.disclose_leaf_eq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.disclose_not_deepLeaf
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.disclose_not_deepLeaf
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.disclose_parent_children_not_deep
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.disclose_parent_children_not_deep
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.usable_iff_readVec
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.usable_iff_readVec
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.readVec_eq_X
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.readVec_eq_X
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.readVec_eq_Ydraw
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.readVec_eq_Ydraw
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.supply_ok_iff
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.supply_ok_iff
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.observe8_cases
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.observe8_cases
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.realArith_folded_causal_open
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.realArith_folded_causal_open
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.operation_agreeTo
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.operation_agreeTo
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.parentAt_agreeTo
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.parentAt_agreeTo
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.pre_needed
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.pre_needed
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.disclosed_leaf_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.disclosed_leaf_eq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.disclosed_parent_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.disclosed_parent_eq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.disclosed_transcript_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.disclosed_transcript_eq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.realArith_matches_report8
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.realArith_matches_report8

-- Measure.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.Coord
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.Coord
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.getCoord
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.getCoord
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.setCoord
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.setCoord
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.getCoord_setCoord_self
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.getCoord_setCoord_self
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.getCoord_setCoord_ne
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.getCoord_setCoord_ne
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.setCoord_setCoord_self
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.setCoord_setCoord_self
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.setCoord_getCoord
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.setCoord_getCoord
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.chance_uniform_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.chance_uniform_eq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.chance_mono_uniform
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.chance_mono_uniform
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.chance_le_one_uniform
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.chance_le_one_uniform
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.chance_union_uniform
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.chance_union_uniform
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.chance_exists_finset
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.chance_exists_finset
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.chance_exists_fintype
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.chance_exists_fintype
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.chance_guess1_adapt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.chance_guess1_adapt
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.chance_guess2_adapt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.chance_guess2_adapt
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.chance_proj_word
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.chance_proj_word
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.attemptLive_prob_allWords
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.attemptLive_prob_allWords
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.attemptLive_prob
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.attemptLive_prob
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.update_treeSlot_byQuery_fst
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.update_treeSlot_byQuery_fst
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.update_treeSlot_coinsAt_ok
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.update_treeSlot_coinsAt_ok
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.hashAt_ne_selected_ne
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.hashAt_ne_selected_ne
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.update_hashAt_byQuery_ne
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.update_hashAt_byQuery_ne
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.update_hashAt_coinsAt_ok
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.update_hashAt_coinsAt_ok
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.update_hashAt_attemptLive
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.update_hashAt_attemptLive
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.report8_congr_disclosed
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.report8_congr_disclosed
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.report8_indep_unopened_salt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.report8_indep_unopened_salt
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.disclose_child_imp_parent
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.disclose_child_imp_parent
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.report8_indep_undisclosed_child
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.report8_indep_undisclosed_child
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.report8_indep_nonwin_root
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.report8_indep_nonwin_root
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.observe8_rs_length
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.observe8_rs_length
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.report8Skip
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.report8Skip
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.tape_update_hashAt_ne
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.tape_update_hashAt_ne
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.report8Skip_indep_hashAt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.report8Skip_indep_hashAt
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.report8_two_outcomes
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.report8_two_outcomes
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdealOverride
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdealOverride
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdealOverride_indep_target
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdealOverride_indep_target
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdealOverride_askPay_ge
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdealOverride_askPay_ge
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdealOverride_eq_before
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdealOverride_eq_before
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdealOverride_eq_of_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdealOverride_eq_of_eq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdeal_eq_of_payOut_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdeal_eq_of_payOut_eq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdeal_ask_indep_ge
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.traceIdeal_ask_indep_ge
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.leafDigest
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.leafDigest
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.leftDigest
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.leftDigest
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.rightDigest
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.rightDigest
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.markedDigest
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.markedDigest
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.markedDigest_eq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.markedDigest_eq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.prob_B1
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.prob_B1
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.frontierTarget
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.frontierTarget
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.frontierTarget_indep_treeSlot
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.frontierTarget_indep_treeSlot
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.frontierTarget_covers
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.frontierTarget_covers
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.prob_B2
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.prob_B2
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.prob_B3
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.prob_B3
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.height1Parents
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.height1Parents
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.card_height1Parents
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.card_height1Parents
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.height1_children_leaves
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.height1_children_leaves
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.prob_B4a
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.prob_B4a
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.prob_B4b
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.prob_B4b
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.prob_B4c
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.prob_B4c
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.prob_B4d
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.prob_B4d
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.prob_B4e
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.prob_B4e
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.badBound
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.badBound
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.badBound_mono_r
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.badBound_mono_r
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.goodIdeal_compl_bound
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.goodIdeal_compl_bound
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.campaignBound
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.campaignBound
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.campaignPrivacy
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.campaignPrivacy

-- Owner.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.atom_mul_base5_ge_one
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.atom_mul_base5_ge_one
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.accepted_ge_atom
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.accepted_ge_atom
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.four_cost_lower
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.four_cost_lower
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.four_cost_nonneg
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.four_cost_nonneg
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.geom_cost_upper
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.geom_cost_upper
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.geom_cost_lower
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.geom_cost_lower
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.campaignBoundAt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.campaignBoundAt
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.campaignBound_le_of_geom
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.campaignBound_le_of_geom
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.campaignBound_ge_of_geom
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.campaignBound_ge_of_geom
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.geom_sum_le_const
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.geom_sum_le_const
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.geom_sum_ge_const
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.geom_sum_ge_const
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.campaignBound_mono
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.campaignBound_mono
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.owner_campaignBound_enclosure
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.owner_campaignBound_enclosure
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.owner_campaignBound_bits
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.owner_campaignBound_bits
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.owner_campaignBound_le_128
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.owner_campaignBound_le_128
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.owner_boundary_fixed
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.owner_boundary_fixed
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.owner_largest_fixed
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.owner_largest_fixed
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.owner_boundary_diag
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.owner_boundary_diag
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.owner_largest_diag
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.owner_largest_diag
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.ownerPrivacy130
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.ownerPrivacy130
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.ownerPrivacy
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.ownerPrivacy
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.ownerPrivacyMaxN
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.ownerPrivacyMaxN
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.realWitnesses_rejects_leak
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.realWitnesses_rejects_leak
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.realWitnesses_rejects_bodyLeak
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.realWitnesses_rejects_bodyLeak

-- Prior.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.priorInfo
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.priorInfo
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.event
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.event
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.current
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.current
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.pastEq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.pastEq

-- Product.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.independentAt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.independentAt

-- Ratio.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.indicator
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.indicator
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.selectTest
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.selectTest
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.conditioned
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.conditioned

-- RealArith.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.defaultPoints
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.defaultPoints
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.balanceMatrixIndep
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.balanceMatrixIndep
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.balanceRandomIndep
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.balanceRandomIndep
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.correctedValIndep
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.correctedValIndep
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.balCoins
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.balCoins
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.balCoinsEq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.balCoinsEq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.jointVec
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.jointVec
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.jointVecEq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.jointVecEq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.activeColLt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.activeColLt
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.faceBlock2Indep
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.faceBlock2Indep
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.copyCh
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.copyCh
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.realTrace
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.realTrace
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.realFixed
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.realFixed
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.weightsPtsEq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.weightsPtsEq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.weightsPts0
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.weightsPts0
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.scatterAtBlock
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.scatterAtBlock
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.openedBaseEq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.openedBaseEq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.maskColGe
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.maskColGe
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.helperRowEq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.helperRowEq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.maskRowEq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.maskRowEq
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.endValueEq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.endValueEq

-- Replay.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.clearAt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.clearAt
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.advance
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.advance
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.replay
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.replay

-- ReplayDeep.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.attemptLive
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.attemptLive
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.wonAttempt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.wonAttempt
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.isFrontierLeaf
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.isFrontierLeaf
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.isDeepLeaf
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.isDeepLeaf
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.marked2
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.marked2
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.origin2
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.origin2
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.origin2_imp_origin
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.origin2_imp_origin
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepClear
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepClear
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.vertex_inl_val
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.vertex_inl_val
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.left_is_leaf_iff
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.left_is_leaf_iff
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.right_is_leaf_iff
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.right_is_leaf_iff
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.left_right_deep_iff
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.left_right_deep_iff
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.readAt_not_deepLeaf
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.readAt_not_deepLeaf
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.parent_not_deepLeaf
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.parent_not_deepLeaf
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.root_not_deepLeaf
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.root_not_deepLeaf
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepBranchShape
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepBranchShape
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.nonDeepLabels
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.nonDeepLabels
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.activeLogged
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.activeLogged
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepKeyOK
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepKeyOK
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.storeMatch
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.storeMatch
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.replayRecord
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.replayRecord
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.branch_eq_iff
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.branch_eq_iff
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.deep_branch_ne_origin
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.deep_branch_ne_origin
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.deep_branch_ne_branch
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.deep_branch_ne_branch
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepKey_fresh_in_log
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepKey_fresh_in_log
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.live_imp_attemptLive
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.live_imp_attemptLive
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.next_some_live
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.next_some_live
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepStep
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.deepStep
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.advanceDeep
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.advanceDeep
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.replayDeepAux
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.replayDeepAux
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.replayDeep
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.replayDeep

-- Single.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.hit
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.hit
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.paddingUsed
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.paddingUsed
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.changeBit
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.changeBit
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.floorHit
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.floorHit
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.perPayment
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.perPayment
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.growth
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.growth

-- Step.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.labels
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.labels
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.stepOK
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.stepOK
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.treeStep
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.treeStep
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.source
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.source
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.callStep
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.callStep
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.nextStep
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.nextStep

-- View.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.CoinsFor
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.CoinsFor
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.View
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.View
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.askSplit
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.askSplit
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.paySplit
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.paySplit
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.payment
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.payment
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.view
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.view
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.output
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.output
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.execute
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.execute
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.askLaw
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.askLaw
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.payLaw
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.payLaw
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.onlineLaw
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.onlineLaw
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.idealLaw
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.idealLaw
