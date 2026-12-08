#!/usr/bin/env bash
# Devnet setup/provision/checkpoint through relayer_devnet. Expected work: RPC calls and a few transactions; no compilation, no proofs.
set -euo pipefail
O="$HOME/project-offloads"; W="$O/devnet-demo-20261201"
export ASPIS_LOCAL_PYTHON="$O/future-version-20261111/wallet-2/venv/bin/python" ASPIS_DEVNET_RPC_FILE="$HOME/.config/aspis-devnet-demo-20261201/rpc-url"
exec "$W/native-target/release/examples/relayer_devnet" "$1" "$HOME/.config/aspis-devnet-demo-20261201/run" "$W/src/crates/aspis-wallet/examples/relayer_devnet_rpc.py" EEw9HFDbfkenXE4KzrjMgWbofZbeMcdM4Lxr8GmL5GsQ
