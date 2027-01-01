//! Solana signers for deposits, self-submission, destination-pays withdrawals and checkpoints.

use std::fmt;
use std::path::Path;

use ed25519_dalek::{Signer as _, SigningKey};
use solana_program::pubkey::Pubkey;
use zeroize::{Zeroize, Zeroizing};

use crate::error::{Error, Result};

/// Something that signs Solana transaction messages with an Ed25519 key.
///
/// The wallet calls [`Signer::sign_message`] with the serialized transaction message (or, for
/// the wallet-password seed mode, with the fixed wallet key message) and expects the 64-byte
/// Ed25519 signature. Hardware wallets and wallet adapters implement this trait by forwarding
/// the bytes to the device or extension.
///
/// ```
/// use aspis_pay::{Keypair, Signer};
/// let k = Keypair::from_seed([7u8; 32]);
/// let sig = k.sign_message(b"hello").unwrap();
/// assert_eq!(sig.len(), 64);
/// ```
pub trait Signer: Send + Sync {
    /// The signer's public key (the Solana address).
    fn pubkey(&self) -> Pubkey;
    /// Ed25519 signature over `message`.
    fn sign_message(&self, message: &[u8]) -> Result<[u8; 64]>;
    /// The 32-byte Ed25519 secret seed, when the signer holds one in memory.
    ///
    /// Only the retired `signature-only` seed mode needs it; external signers return `None`.
    fn secret_seed(&self) -> Option<Zeroizing<[u8; 32]>> {
        None
    }
}

impl<S: Signer + ?Sized> Signer for &S {
    fn pubkey(&self) -> Pubkey {
        (**self).pubkey()
    }
    fn sign_message(&self, message: &[u8]) -> Result<[u8; 64]> {
        (**self).sign_message(message)
    }
    fn secret_seed(&self) -> Option<Zeroizing<[u8; 32]>> {
        (**self).secret_seed()
    }
}

/// An Ed25519 keypair held in memory; the seed is zeroized on drop.
///
/// ```
/// use aspis_pay::{Keypair, Signer};
/// let a = Keypair::generate().unwrap();
/// let b = Keypair::from_bytes(&a.to_solana_json_bytes()).unwrap();
/// assert_eq!(a.pubkey(), b.pubkey());
/// ```
#[derive(Clone)]
pub struct Keypair {
    seed: Zeroizing<[u8; 32]>,
    pubkey: Pubkey,
}

impl fmt::Debug for Keypair {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Keypair").field("pubkey", &self.pubkey).finish_non_exhaustive()
    }
}

impl Keypair {
    /// A new keypair from the operating system's random number generator.
    pub fn generate() -> Result<Self> {
        let mut seed = Zeroizing::new([0u8; 32]);
        getrandom::fill(&mut seed[..]).map_err(|_| Error::Signer("entropy failed".into()))?;
        Ok(Self::from_seed(*seed))
    }

    /// The keypair of a 32-byte Ed25519 seed.
    pub fn from_seed(mut seed: [u8; 32]) -> Self {
        let sk = SigningKey::from_bytes(&seed);
        let pubkey = Pubkey::new_from_array(sk.verifying_key().to_bytes());
        let kp = Self { seed: Zeroizing::new(seed), pubkey };
        seed.zeroize();
        kp
    }

    /// Parse a raw 32-byte seed or a Solana CLI JSON key file (an array of 64 numbers). The
    /// first 32 bytes are the seed, as in the CLI wallet.
    pub fn from_bytes(raw: &[u8]) -> Result<Self> {
        let seed: [u8; 32] = if raw.len() == 32 {
            raw[..32].try_into().map_err(|_| Error::InvalidInput("key bytes".into()))?
        } else {
            let arr: Zeroizing<Vec<u8>> = Zeroizing::new(
                serde_json::from_slice(raw).map_err(|_| Error::InvalidInput("invalid key file".into()))?,
            );
            if arr.len() < 32 {
                return Err(Error::InvalidInput("key file too short".into()));
            }
            arr[..32].try_into().map_err(|_| Error::InvalidInput("key bytes".into()))?
        };
        Ok(Self::from_seed(seed))
    }

    /// Read a key file (see [`Keypair::from_bytes`]).
    pub fn from_file(path: &Path) -> Result<Self> {
        let raw = Zeroizing::new(
            std::fs::read(path).map_err(|e| Error::InvalidInput(format!("read key file: {}", e.kind())))?,
        );
        Self::from_bytes(&raw)
    }

    /// The Solana CLI JSON key file form (64 numbers: seed then public key).
    pub fn to_solana_json_bytes(&self) -> Zeroizing<Vec<u8>> {
        let mut all = Vec::with_capacity(64);
        all.extend_from_slice(&self.seed[..]);
        all.extend_from_slice(&self.pubkey.to_bytes());
        let s = serde_json::to_vec(&all).unwrap_or_default();
        all.zeroize();
        Zeroizing::new(s)
    }

    pub(crate) fn signing_key(&self) -> SigningKey {
        SigningKey::from_bytes(&self.seed)
    }
}

impl Signer for Keypair {
    fn pubkey(&self) -> Pubkey {
        self.pubkey
    }
    fn sign_message(&self, message: &[u8]) -> Result<[u8; 64]> {
        Ok(self.signing_key().sign(message).to_bytes())
    }
    fn secret_seed(&self) -> Option<Zeroizing<[u8; 32]>> {
        Some(self.seed.clone())
    }
}

/// Check an Ed25519 signature returned by an external signer before it goes on the wire.
pub(crate) fn checked_sign(signer: &dyn Signer, message: &[u8]) -> Result<[u8; 64]> {
    let sig = signer.sign_message(message)?;
    let vk = ed25519_dalek::VerifyingKey::from_bytes(&signer.pubkey().to_bytes())
        .map_err(|_| Error::Signer("signer public key is not an Ed25519 point".into()))?;
    vk.verify_strict(message, &ed25519_dalek::Signature::from_bytes(&sig))
        .map_err(|_| Error::Signer("signer returned an invalid signature".into()))?;
    Ok(sig)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn keypair_formats_round_trip() {
        let k = Keypair::from_seed([9u8; 32]);
        assert_eq!(Keypair::from_bytes(&[9u8; 32]).unwrap().pubkey(), k.pubkey());
        assert_eq!(Keypair::from_bytes(&k.to_solana_json_bytes()).unwrap().pubkey(), k.pubkey());
        assert!(Keypair::from_bytes(b"[1,2,3]").is_err());
        let sig = checked_sign(&k, b"m").unwrap();
        assert_eq!(sig, k.sign_message(b"m").unwrap());
    }

    struct Bad(Keypair);
    impl Signer for Bad {
        fn pubkey(&self) -> Pubkey {
            self.0.pubkey()
        }
        fn sign_message(&self, _m: &[u8]) -> Result<[u8; 64]> {
            Ok([1u8; 64])
        }
    }

    #[test]
    fn invalid_external_signature_is_refused() {
        let b = Bad(Keypair::from_seed([3u8; 32]));
        assert!(matches!(checked_sign(&b, b"m"), Err(Error::Signer(_))));
    }
}

impl fmt::Debug for dyn Signer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Signer({})", self.pubkey())
    }
}
