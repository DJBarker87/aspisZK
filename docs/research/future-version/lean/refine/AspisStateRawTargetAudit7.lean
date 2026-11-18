import AspisStateRawTargets7

/-! Full signatures for the F4 ledger; no new theorem or runtime clause. -/
set_option pp.fullNames true
set_option pp.piBinderNames true
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
#check @AspisRefine.State.RawTargets7.fresh_safe7
#check @AspisRefine.State.RawTargets7.zeroed_safe7
#check @AspisRefine.State.RawTargets7.page_size7
#check @AspisRefine.State.RawTargets7.page_208_rejected7
#check @AspisRefine.State.RawTargets7.validated_page_safe7
#check @AspisRefine.State.RawTargets7.deposit_targets7
#check @AspisRefine.State.RawTargets7.initialize_targets7
#check @AspisRefine.State.RawTargets7.checkpoint_targets7
#check @AspisRefine.State.RawTargets7.planned_marker_safe_seeded7
#check @AspisRefine.State.RawTargets7.prepare_marker_safe_seeded7
#check @AspisRefine.State.RawTargets7.initialize_lane_safe7
#check @AspisRefine.State.RawTargets7.initialize_plan_safe7
#check @AspisRefine.State.RawTargets7.read_range_safe7
#check @AspisRefine.State.RawTargets7.checkpoint_target_safe7
#check @AspisRefine.State.RawTargets7.deposit_page_safe7
#check @AspisRefine.State.RawTargets7.terminal_page_safe7
#check @AspisRefine.State.RawTargets7.fitted_image_safe7
#check @AspisRefine.State.RawTargets7.deposit_lane_safe7
#check @AspisRefine.State.RawTargets7.terminal_lane_safe7
#check @AspisRefine.State.RawTargets7.terminal_targets7
#check @AspisRefine.State.RawTargets7.all_source_targets7
#check @AspisRefine.State.RawTargets7.f4_same_frame7
#print AspisRefine.State.RawTargets7.Safe7
#print AspisRefine.State.RawTargets7.Seeded7
#print AspisRefine.State.Fold8.ExistingMarker8
#print AspisRefine.State.Occupied
#print AspisRefine.State.Fold9.AllWriteBounds9
#print AspisContracts.EntryOwner
