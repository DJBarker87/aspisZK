import AspisHonestAuthenticatedReadRun
import AspisHonestAuthenticationAssembly
import AspisHonestEncodingAppend
import AspisHonestFrozenRoots
import AspisHonestInputAssembly
import AspisHonestReaderAssembly
import AspisHonestRestoredAlignment
import AspisHonestRestoredInput
import AspisHonestRestoredMatching
import AspisHonestRestoredOpening
import AspisHonestStoredAuthentication
import AspisHonestStoredOpening
import AspisHonestStoredOpeningBytes
import AspisHonestStoredRoots

set_option pp.universes true
set_option pp.fullNames true
set_option pp.explicit false
set_option format.width 120

#check @AspisRefine.HonestAuthenticatedReadRun.queries_of_entry
#print axioms AspisRefine.HonestAuthenticatedReadRun.queries_of_entry
#check @AspisRefine.HonestAuthenticatedReadRun.constructed
#print axioms AspisRefine.HonestAuthenticatedReadRun.constructed
#check @AspisRefine.HonestAuthenticationAssembly.fixed_bytes
#print axioms AspisRefine.HonestAuthenticationAssembly.fixed_bytes
#check @AspisRefine.HonestAuthenticationAssembly.root_vector
#print axioms AspisRefine.HonestAuthenticationAssembly.root_vector
#check @AspisRefine.HonestAuthenticationAssembly.leaf_wire
#print axioms AspisRefine.HonestAuthenticationAssembly.leaf_wire
#check @AspisRefine.HonestAuthenticationAssembly.three
#print axioms AspisRefine.HonestAuthenticationAssembly.three
#check @AspisRefine.HonestEncodingAppend.encode_add
#print axioms AspisRefine.HonestEncodingAppend.encode_add
#check @AspisRefine.HonestFrozenRoots.authenticated
#print axioms AspisRefine.HonestFrozenRoots.authenticated
#check @AspisRefine.HonestInputAssembly.input_of_fields
#print axioms AspisRefine.HonestInputAssembly.input_of_fields
#check @AspisRefine.HonestInputAssembly.fields_of_entries
#print axioms AspisRefine.HonestInputAssembly.fields_of_entries
#check @AspisRefine.HonestInputAssembly.fields_query
#print axioms AspisRefine.HonestInputAssembly.fields_query
#check @AspisRefine.HonestInputAssembly.statement
#print axioms AspisRefine.HonestInputAssembly.statement
#check @AspisRefine.HonestReaderAssembly.opening
#print axioms AspisRefine.HonestReaderAssembly.opening
#check @AspisRefine.HonestReaderAssembly.matching
#print axioms AspisRefine.HonestReaderAssembly.matching
#check @AspisRefine.HonestRestoredAlignment.reached
#print axioms AspisRefine.HonestRestoredAlignment.reached
#check @AspisRefine.HonestRestoredInput.fields
#print axioms AspisRefine.HonestRestoredInput.fields
#check @AspisRefine.HonestRestoredInput.source_input
#print axioms AspisRefine.HonestRestoredInput.source_input
#check @AspisRefine.HonestRestoredMatching.restore_semantic
#print axioms AspisRefine.HonestRestoredMatching.restore_semantic
#check @AspisRefine.HonestRestoredMatching.semantic_entry
#print axioms AspisRefine.HonestRestoredMatching.semantic_entry
#check @AspisRefine.HonestRestoredMatching.semantic_prefix
#print axioms AspisRefine.HonestRestoredMatching.semantic_prefix
#check @AspisRefine.HonestRestoredMatching.semantic_read
#print axioms AspisRefine.HonestRestoredMatching.semantic_read
#check @AspisRefine.HonestRestoredMatching.c1_read
#print axioms AspisRefine.HonestRestoredMatching.c1_read
#check @AspisRefine.HonestRestoredMatching.c2_read
#print axioms AspisRefine.HonestRestoredMatching.c2_read
#check @AspisRefine.HonestRestoredMatching.v_read
#print axioms AspisRefine.HonestRestoredMatching.v_read
#check @AspisRefine.HonestRestoredMatching.ordinary
#print axioms AspisRefine.HonestRestoredMatching.ordinary
#check @AspisRefine.HonestRestoredMatching.opening_read
#print axioms AspisRefine.HonestRestoredMatching.opening_read
#check @AspisRefine.HonestRestoredMatching.matching_read
#print axioms AspisRefine.HonestRestoredMatching.matching_read
#check @AspisRefine.HonestRestoredOpening.readAt_restore
#print axioms AspisRefine.HonestRestoredOpening.readAt_restore
#check @AspisRefine.HonestRestoredOpening.erased_entry
#print axioms AspisRefine.HonestRestoredOpening.erased_entry
#check @AspisRefine.HonestRestoredOpening.readAt
#print axioms AspisRefine.HonestRestoredOpening.readAt
#check @AspisRefine.HonestRestoredOpening.at25
#print axioms AspisRefine.HonestRestoredOpening.at25
#check @AspisRefine.HonestRestoredOpening.at26
#print axioms AspisRefine.HonestRestoredOpening.at26
#check @AspisRefine.HonestRestoredOpening.at27
#print axioms AspisRefine.HonestRestoredOpening.at27
#check @AspisRefine.HonestRestoredOpening.at28
#print axioms AspisRefine.HonestRestoredOpening.at28
#check @AspisRefine.HonestRestoredOpening.at29
#print axioms AspisRefine.HonestRestoredOpening.at29
#check @AspisRefine.HonestRestoredOpening.at30
#print axioms AspisRefine.HonestRestoredOpening.at30
#check @AspisRefine.HonestRestoredOpening.at31
#print axioms AspisRefine.HonestRestoredOpening.at31
#check @AspisRefine.HonestRestoredOpening.readSecond
#print axioms AspisRefine.HonestRestoredOpening.readSecond
#check @AspisRefine.HonestStoredAuthentication.authenticated
#print axioms AspisRefine.HonestStoredAuthentication.authenticated
#check @AspisRefine.HonestStoredOpening.row25
#print axioms AspisRefine.HonestStoredOpening.row25
#check @AspisRefine.HonestStoredOpening.row26
#print axioms AspisRefine.HonestStoredOpening.row26
#check @AspisRefine.HonestStoredOpening.later_rows
#print axioms AspisRefine.HonestStoredOpening.later_rows
#check @AspisRefine.HonestStoredOpening.inactive_bytes
#print axioms AspisRefine.HonestStoredOpening.inactive_bytes
#check @AspisRefine.HonestStoredOpening.polynomial_bytes
#print axioms AspisRefine.HonestStoredOpening.polynomial_bytes
#check @AspisRefine.HonestStoredOpening.front_bytes
#print axioms AspisRefine.HonestStoredOpening.front_bytes
#check @AspisRefine.HonestStoredOpening.stage_slices
#print axioms AspisRefine.HonestStoredOpening.stage_slices
#check @AspisRefine.HonestStoredRoots.root2_front
#print axioms AspisRefine.HonestStoredRoots.root2_front
#check @AspisRefine.HonestStoredRoots.semantic_root
#print axioms AspisRefine.HonestStoredRoots.semantic_root
#check @AspisRefine.HonestStoredRoots.roots
#print axioms AspisRefine.HonestStoredRoots.roots
