#!/bin/bash
# V2G review planted violations, applied to a scratch copy of the round tree (with the review tests planted).
# Usage: plant.sh <tree root> <P1|P2|P3>
#  P1: check A skipped. IncrementalMerkleTreeV1::decode_with_empty_roots (the lane decoder's tree decode) returns the
#      tree without validate_with_empty_roots, so the tree the new method receives was not validated.
#  P2: heap only. One extra 24-byte allocation in prepare_deposit_append_v1 after the append; outcome unchanged.
#  P3: the new method validates against another table (POOL_V1_EMPTY_ROOTS, the note-tree table) before appending.
set -eu
T=$1; K=$2
IM=$T/crates/aspis-statement/src/pool_v1/incremental_merkle.rs
PF=$T/programs/aspis-pool/src/pair_forest.rs
case $K in
  P1) perl -0pi -e 's/match ValidatedIncrementalMerkleTreeV1::decode\(bytes, empty\) \{/match decode_tree_image_unvalidated(bytes).map(|inner| ValidatedIncrementalMerkleTreeV1 { inner, empty }) { \/\/ V2G PLANT P1/' $IM
      grep -c "V2G PLANT P1" $IM ;;
  P2) perl -0pi -e 's/(\.append_one_to_validated_with_empty_roots\(pair_leaf, &POOL_V1_PAIR_EMPTY_ROOTS\) \/\/ round 2g: validated by decode_deposit_lane_box_v1 \(check A\)\n\s*\.map_err\(\|_\| PoolV1ProgramError::StateHistoryMismatch\)\?;)/$1\n    let _v2g_plant_p2 = core::hint::black_box(Box::new([0u8; 24])); \/\/ V2G PLANT P2/' $PF
      grep -c "V2G PLANT P2" $PF ;;
  P3) perl -0pi -e 's/(    \) -> Result<\(Self, AppendOneV1\), PoolV1TreeError> \{\n)(        append_one_core_v1\(self\.next_leaf_index, self\.frontier, leaf, empty\)\n)/$1        self.validate_with_empty_roots(\&pool_v1_empty_roots_v2g_plant())?; \/\/ V2G PLANT P3\n$2/' $IM
      printf '\nfn pool_v1_empty_roots_v2g_plant() -> [Digest; POOL_V1_TREE_DEPTH + 1] { pool_v1_empty_roots() } // V2G PLANT P3\n' >> $IM
      grep -c "V2G PLANT P3" $IM ;;
esac
