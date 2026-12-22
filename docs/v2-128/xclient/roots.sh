roots=()
for f in c1_subtrees_range_24 c2_subtrees_range_24 folded_subtrees_range_24 client_sentinel client_nonce::prove_f5w24_with_nonce_store; do
    roots+=(--start-from "crate::f5w24_prover::$f")
done
for f in Callbacks Selected clear install release reserve_seed invoke; do
    roots+=(--opaque "crate::f5w24_prover::wallet_driver::$f")
done
roots+=(--start-from crate::f5w24_prover::client_wallet)
