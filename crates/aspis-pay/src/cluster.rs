//! Cluster presets: program IDs, pools, genesis hashes and default relayers, as data.

use std::str::FromStr;

use solana_program::pubkey::Pubkey;

use crate::error::{Error, Result};

/// The native-SOL asset mint the pool uses (all zeros).
pub const NATIVE_SOL_MINT: Pubkey = aspis_pool::NATIVE_SOL_ASSET_MINT;

/// Genesis hash of Solana devnet.
pub const DEVNET_GENESIS: &str = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG";
/// Genesis hash of Anza's Edgenet.
pub const EDGENET_GENESIS: &str = "AE5oKD8UMTERYvmqBFaUepp6YFXUHzaeZfsxm4swKqFC";
/// Genesis hash of Solana mainnet-beta.
pub const MAINNET_GENESIS: &str = "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d";

/// Public demo relayer for devnet (Kora gateway).
pub const DEVNET_RELAYER: &str = "https://aspis.djbmaths.uk/relay/devnet";
/// Public demo relayer for Edgenet (Kora gateway, ML-DSA-44 fee payer).
pub const EDGENET_RELAYER: &str = "https://aspis.djbmaths.uk/relay/edgenet";

/// Built-in relayer list for a genesis hash: the demo relayer on devnet and Edgenet, none on
/// mainnet or unknown clusters.
///
/// ```
/// use aspis_pay::cluster::{default_relayers, DEVNET_GENESIS, MAINNET_GENESIS};
/// assert_eq!(default_relayers(DEVNET_GENESIS), vec!["https://aspis.djbmaths.uk/relay/devnet"]);
/// assert!(default_relayers(MAINNET_GENESIS).is_empty());
/// ```
pub fn default_relayers(genesis: &str) -> Vec<String> {
    match genesis {
        DEVNET_GENESIS => vec![DEVNET_RELAYER.to_string()],
        EDGENET_GENESIS => vec![EDGENET_RELAYER.to_string()],
        _ => Vec::new(),
    }
}

/// How the cluster signs transactions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TxFormat {
    /// Solana v0 and v1 transactions with Ed25519 signatures (devnet, mainnet).
    Ed25519,
    /// Solana v2 transactions (`0x82`) with ML-DSA-44 typed signatures (SIMD-0759), as on Edgenet.
    MlDsa44V2,
}

/// The programs and pool a wallet uses.
///
/// Fields left `None` take the CLI defaults: token program, asset id and unit from the mint
/// (native SOL: asset 1, unit 1,000,000 lamports; SPL: asset 77, unit 1,000), and the default
/// statement domain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Deployment {
    /// Pool program.
    pub pool: Pubkey,
    /// Asset mint ([`NATIVE_SOL_MINT`] for SOL).
    pub mint: Pubkey,
    /// Verifier registry program.
    pub registry: Pubkey,
    /// Verifier program.
    pub verifier: Pubkey,
    /// Proof staging (upload) program.
    pub upload: Pubkey,
    /// Token program of the mint.
    pub token_program: Option<Pubkey>,
    /// Asset id in the pool.
    pub asset_id: Option<u32>,
    /// Base units per pool unit.
    pub unit: Option<u64>,
    /// Statement domain, 32 bytes hex.
    pub domain_hex: Option<String>,
    /// Genesis hash checked before network calls; also selects the default relayers.
    pub expected_genesis: Option<String>,
}

const DEVNET_POOL: &str = "HCPGQStVDi2gTAJmohZGhWgUfUhzxqC3uzppuK7q8ZQ4";
const DEVNET_VERIFIER: &str = "Co3qeU1zWaLvAZoqgLuYRv8gnKtu5cFBhWFWWAtSuKS4";
const DEVNET_REGISTRY: &str = "7DSdKPaWmRvboYB1ZjapREFtErRNbkbswGTCf4LFJfip";
const DEVNET_UPLOAD: &str = "6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk";
const DEVNET_DOMAIN: &str = "8200b5a37070e66283f8e05197534257ec9abe2c80b761bb1b6167e681ed9d64";
const DEVNET_SPL_MINT: &str = "DzYFfZdZeNRgMWY2HZkQKbK7P9HCPGZLXHhv5cWiSSpS";

const EDGENET_POOL: &str = "A1QBiZMfVyj2WuV3PmCHzEhASujSoAhsiojM19a8yZcg";
const EDGENET_VERIFIER: &str = "J9VGSXvAC1t5XgtJHEj5rsBfgQQvfNEm5FS1Q6neXk4T";
const EDGENET_REGISTRY: &str = "68yiDoLEye3WwbNfqscsMimdLEyDrDsUB91skkUZ2jxU";
const EDGENET_UPLOAD: &str = "HdF6SrqhJLyDqFo82GjjYL7s9jVNoYCQPY2VENNrFhoo";
const EDGENET_SPL_MINT: &str = "2iWsM2ChCKazhDTXvyRCVZ3tY9X9KyPFqtoBMYfDeVZs";

fn pk(s: &str) -> Pubkey {
    Pubkey::from_str(s).expect("constant pubkey")
}

/// Which asset of a cluster preset.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum Asset {
    /// Native SOL.
    #[default]
    Sol,
    /// The cluster's SPL test mint.
    Spl,
}

/// A cluster: its deployment, transaction format, RPC suggestion and relayers.
///
/// ```
/// use aspis_pay::{Asset, Cluster};
/// let d = Cluster::Devnet.deployment(Asset::Sol);
/// assert_eq!(d.pool.to_string(), "HCPGQStVDi2gTAJmohZGhWgUfUhzxqC3uzppuK7q8ZQ4");
/// assert_eq!(Cluster::Devnet.relayers(), vec!["https://aspis.djbmaths.uk/relay/devnet"]);
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Cluster {
    /// Solana devnet, V2-PIN-9 programs.
    Devnet,
    /// Anza Edgenet, V2-PIN-9 programs with the Edgenet carrier, ML-DSA-44 signatures.
    Edgenet,
    /// Any other deployment.
    Custom {
        /// The deployment.
        deployment: Deployment,
        /// Relayers for Automatic mode (empty: self-submission or Kora only).
        relayers: Vec<String>,
        /// Transaction format of the cluster.
        tx_format: TxFormat,
    },
}

impl Cluster {
    /// The deployment of `asset` on this cluster (`Custom` ignores `asset`).
    pub fn deployment(&self, asset: Asset) -> Deployment {
        match self {
            Cluster::Devnet => Deployment {
                pool: pk(DEVNET_POOL),
                mint: if asset == Asset::Sol { NATIVE_SOL_MINT } else { pk(DEVNET_SPL_MINT) },
                registry: pk(DEVNET_REGISTRY),
                verifier: pk(DEVNET_VERIFIER),
                upload: pk(DEVNET_UPLOAD),
                token_program: None,
                asset_id: None,
                unit: None,
                domain_hex: Some(DEVNET_DOMAIN.to_string()),
                expected_genesis: Some(DEVNET_GENESIS.to_string()),
            },
            Cluster::Edgenet => Deployment {
                pool: pk(EDGENET_POOL),
                mint: if asset == Asset::Sol { NATIVE_SOL_MINT } else { pk(EDGENET_SPL_MINT) },
                registry: pk(EDGENET_REGISTRY),
                verifier: pk(EDGENET_VERIFIER),
                upload: pk(EDGENET_UPLOAD),
                token_program: None,
                asset_id: None,
                unit: None,
                domain_hex: None,
                expected_genesis: Some(EDGENET_GENESIS.to_string()),
            },
            Cluster::Custom { deployment, .. } => deployment.clone(),
        }
    }

    /// Default relayers for Automatic mode.
    pub fn relayers(&self) -> Vec<String> {
        match self {
            Cluster::Devnet => vec![DEVNET_RELAYER.to_string()],
            Cluster::Edgenet => vec![EDGENET_RELAYER.to_string()],
            Cluster::Custom { relayers, .. } => relayers.clone(),
        }
    }

    /// Transaction format.
    pub fn tx_format(&self) -> TxFormat {
        match self {
            Cluster::Devnet => TxFormat::Ed25519,
            Cluster::Edgenet => TxFormat::MlDsa44V2,
            Cluster::Custom { tx_format, .. } => *tx_format,
        }
    }

    /// Public RPC endpoint of the cluster, when there is one (rate-limited; use your own for
    /// anything beyond a test).
    pub fn public_rpc(&self) -> Option<&'static str> {
        match self {
            Cluster::Devnet => Some("https://api.devnet.solana.com"),
            Cluster::Edgenet => Some("https://edgenet.solana.com"),
            Cluster::Custom { .. } => None,
        }
    }

    /// Fail with [`Error::Unsupported`] when this crate cannot build transactions for the
    /// cluster. Edgenet needs Solana v2 packets signed with ML-DSA-44 and a client built with
    /// the Edgenet carrier program id, which is a constant of the translated `aspis-statement`
    /// crate; this crate keeps the translated crates unmodified, so it supports Edgenet for
    /// offline operations (create, restore, addresses, viewing keys) only.
    pub(crate) fn require_ed25519(format: TxFormat) -> Result<()> {
        match format {
            TxFormat::Ed25519 => Ok(()),
            TxFormat::MlDsa44V2 => Err(Error::Unsupported(
                "Edgenet transactions (Solana v2 packets, ML-DSA-44 signatures, Edgenet carrier program) are not built by this crate; offline wallet operations work".into(),
            )),
        }
    }
}

impl Deployment {
    /// The pool's master account (PDA of pool program and mint).
    pub fn master(&self) -> Pubkey {
        aspis_pool::pool_v1_pair_forest_master_address(&self.pool, &self.mint).0
    }

    /// Transaction format implied by the genesis hash.
    pub(crate) fn tx_format(&self) -> TxFormat {
        if self.expected_genesis.as_deref() == Some(EDGENET_GENESIS) {
            TxFormat::MlDsa44V2
        } else {
            TxFormat::Ed25519
        }
    }
}
