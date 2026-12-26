import iff.TopIff

namespace V2.Refine.Refine9Probe

open Aeneas.Std AspisV2
open aspis_statement.pool_v1.f5w24_copy
open V2.Refine.Pin3Wire

theorem pin5_copy_links_count : COPY_LINKS_24_COUNT = 138#usize := by unfold COPY_LINKS_24_COUNT; rfl
theorem pin5_n_scratch : N_SCRATCH = 74#usize := by unfold N_SCRATCH; rfl
theorem pin5_n_gl : N_GL = 29#usize := by unfold N_GL; rfl
theorem pin5_copy_patterns_count : COPY_PATTERNS_24_COUNT = 12#usize := by unfold COPY_PATTERNS_24_COUNT; rfl
theorem pin5_header_len : pin3Header.length = 74 := pin3Header_length
theorem pin5_magic_eq : pin3MagicBytes = "ASPIS5F5".toUTF8.data.toList := rfl

#check @V2.Refine.Iff.verify_iff_model_recorded_pure
#check @V2.Refine.Iff.verify_iff_model_from_publicMatch_pure
#check @V2.Refine.Iff.verify_iff_model_byteRun_pure
#check @V2.Refine.Iff.verify_iff_model_all_interfaces
#check @V2.Refine.Iff.iff_adaptive_soundness_bound
#check @V2.Refine.Iff.iff_soundness_bound_at_2_96
#check @V2.Refine.Iff.iff_soundness_bound_at_2_127
#check @V2.Refine.Fwd8.forward_extracts
#check @V2.Refine.Fwd8.forward_failure_bound
#check @V2.Refine.Fwd8.forward_failure_bound_at_2_96
#check @V2.Refine.Rev.wire_bound
#check @V2.Refine.OnlineProof.evaluate_pair_with_selectors_24_refines
#check @V2.Refine.OnlineProof.semantic_packed_24_refines

#print axioms pin5_copy_links_count
#print axioms pin5_n_scratch
#print axioms pin5_n_gl
#print axioms pin5_copy_patterns_count
#print axioms pin5_header_len
#print axioms pin5_magic_eq
#print axioms V2.Refine.Iff.verify_iff_model_recorded_pure
#print axioms V2.Refine.Iff.iff_adaptive_soundness_bound
#print axioms V2.Refine.Iff.iff_soundness_bound_at_2_127
#print axioms V2.Refine.Fwd8.forward_extracts
#print axioms V2.Refine.Fwd8.forward_failure_bound_at_2_96
#print axioms V2.Refine.Rev.wire_bound

end V2.Refine.Refine9Probe
