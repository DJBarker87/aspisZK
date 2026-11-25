//! Status: target not yet established. E1'' seed/address boundary and pinned ABI.
use crate::{Error, OsRandom, Random};
use ed25519_dalek::SigningKey;
use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};
use solana_program::{
    instruction::{AccountMeta, Instruction},
    pubkey::Pubkey,
};

const ALPHABET: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
/// Frozen 15 November demonstration chunk (PIN2_lib / Pin2_upload).
pub const WRITE_CHUNK: usize = 3763;
fn seed_symbol(draw: u8) -> u8 {
    ALPHABET[usize::from(draw & 63)]
}

/// Implementations must durably retain the base before returning success. Never
/// delete it while any controlled account has funds, rent or live authority.
/// This boundary must not log secrets or publish unused seeds.
pub trait RetainBase {
    fn retain(&mut self, public: Pubkey, secret: &[u8; 32]) -> Result<(), Error>;
    /// On-device reservation diagnostics may inspect addresses, never seeds.
    /// Do not export unused keys or order. Retain only base by default.
    fn retain_call(&mut self, public: Pubkey, secret: &[u8; 32], _keys: &[[u8; 32]; 8]) -> Result<(), Error> {
        self.retain(public, secret)
    }

}

#[derive(Zeroize, ZeroizeOnDrop)]
pub(crate) struct CallKeys {
    base_secret: [u8; 32],
    #[zeroize(skip)]
    base: Pubkey,
    seeds: [[u8; 32]; 8],
    pub(crate) keys: [[u8; 32]; 8],
    #[zeroize(skip)]
    program: Pubkey,
}
impl CallKeys {
    pub(crate) fn fresh(program: Pubkey, retain: &mut impl RetainBase) -> Result<Self, Error> {
        let value = Self::draw(&mut OsRandom, program)?;
        retain.retain_call(value.base, &value.base_secret, &value.keys)?;
        Ok(value)
    }
    fn draw(rng: &mut impl Random, program: Pubkey) -> Result<Self, Error> {
        let mut base_secret = Zeroizing::new([0; 32]);
        rng.fill(&mut *base_secret)?;
        let base = Pubkey::new_from_array(
            SigningKey::from_bytes(&base_secret)
                .verifying_key()
                .to_bytes(),
        );
        let mut seeds = Zeroizing::new([[0; 32]; 8]);
        let mut keys = [[0; 32]; 8];
        for i in 0..8 {
            let mut draw = Zeroizing::new([0; 32]);
            rng.fill(&mut *draw)?;
            // Uniform 8-bit draws modulo 64: every symbol has four preimages.
            seeds[i] = (*draw).map(seed_symbol);
            let seed = core::str::from_utf8(&seeds[i]).map_err(|_| Error::Failed)?;
            keys[i] = Pubkey::create_with_seed(&base, seed, &program)
                .map_err(|_| Error::Failed)?
                .to_bytes();
            if keys[..i].contains(&keys[i]) {
                return Err(Error::Failed);
            }
        }
        Ok(Self {
            base_secret: *base_secret,
            base,
            seeds: *seeds,
            keys,
            program,
        })
    }
    pub(crate) fn select(self, index: usize) -> Result<SelectedUpload, Error> {
        if index >= 8 {
            return Err(Error::InvalidPublication);
        }
        Ok(SelectedUpload {
            base_secret: self.base_secret,
            base: self.base,
            seed: self.seeds[index],
            address: Pubkey::new_from_array(self.keys[index]),
            program: self.program,
        })
    }
}

/// Contains only the used seed/address, never its ordinal or unused candidates.
/// The base was retained before the prover call; dropping this value is not key
/// cleanup and must not remove its durable retained copy.
#[derive(Zeroize, ZeroizeOnDrop)]
pub struct SelectedUpload {
    base_secret: [u8; 32],
    #[zeroize(skip)]
    base: Pubkey,
    seed: [u8; 32],
    #[zeroize(skip)]
    address: Pubkey,
    #[zeroize(skip)]
    program: Pubkey,
}
impl SelectedUpload {
    pub fn base(&self) -> Pubkey {
        self.base
    }
    pub fn address(&self) -> Pubkey {
        self.address
    }
    pub fn program(&self) -> Pubkey {
        self.program
    }
    pub fn seed(&self) -> &str {
        core::str::from_utf8(&self.seed).expect("ASCII alphabet")
    }
    /// Signing is an effect boundary; never serialize the secret into a plan.
    pub fn sign(&self, message: &[u8]) -> [u8; 64] {
        use ed25519_dalek::Signer;
        SigningKey::from_bytes(&self.base_secret)
            .sign(message)
            .to_bytes()
    }
    pub fn create(&self, payer: Pubkey, rent: u64, bytes: usize) -> Result<Instruction, Error> {
        if bytes == 0 || bytes > u32::MAX as usize {
            return Err(Error::InvalidPublication);
        }
        #[allow(deprecated)]
        Ok(
            solana_program::system_instruction::create_account_with_seed(
                &payer,
                &self.address,
                &self.base,
                self.seed(),
                rent,
                bytes as u64,
                &self.program,
            ),
        )
    }
    pub fn writes(&self, proof: &[u8]) -> Result<Vec<Instruction>, Error> {
        if proof.is_empty() || proof.len() > u32::MAX as usize {
            return Err(Error::InvalidPublication);
        }
        Ok(proof
            .chunks(WRITE_CHUNK)
            .enumerate()
            .map(|(i, bytes)| {
                let mut data = vec![1, 32];
                data.extend_from_slice(&self.seed);
                data.extend_from_slice(&((i * WRITE_CHUNK) as u32).to_le_bytes());
                data.extend_from_slice(bytes);
                Instruction {
                    program_id: self.program,
                    accounts: vec![
                        AccountMeta::new(self.address, false),
                        AccountMeta::new_readonly(self.base, true),
                    ],
                    data,
                }
            })
            .collect())
    }
    /// CLOSE first returns rent to base. The subsequent transfer must use the
    /// finalized base balance, less the exact fee when base is fee payer.
    pub fn close(&self) -> Instruction {
        let mut data = vec![2, 32];
        data.extend_from_slice(&self.seed);
        Instruction {
            program_id: self.program,
            accounts: vec![
                AccountMeta::new(self.address, false),
                AccountMeta::new(self.base, true),
            ],
            data,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    struct Draw {
        n: u8,
        fail: bool,
        repeat: bool,
    }
    impl Random for Draw {
        fn fill(&mut self, b: &mut [u8]) -> Result<(), Error> {
            if self.fail {
                return Err(Error::Failed);
            }
            b.fill(self.n);
            if !self.repeat {
                self.n += 1;
            }
            Ok(())
        }
    }
    #[test]
    fn e1_double_prime_seed_law_and_used_only_bytes() {
        let program = Pubkey::new_from_array([88; 32]);
        let call = CallKeys::draw(
            &mut Draw {
                n: 0,
                fail: false,
                repeat: false,
            },
            program,
        )
        .unwrap();
        let keys = call.keys;
        let seeds = call.seeds;
        assert_eq!(
            call.base,
            Pubkey::new_from_array(SigningKey::from_bytes(&[0; 32]).verifying_key().to_bytes())
        );
        let base = call.base;
        for i in 0..8 {
            assert_eq!(seeds[i], [ALPHABET[i + 1]; 32]);
            assert_eq!(
                keys[i],
                Pubkey::create_with_seed(&base, core::str::from_utf8(&seeds[i]).unwrap(), &program)
                    .unwrap()
                    .to_bytes()
            );
        }
        let selected = call.select(3).unwrap();
        let proof = vec![42; 1701];
        let writes = selected.writes(&proof).unwrap();
        assert_eq!(writes.len(), 1);
        let mut restored = Vec::new();
        for (i, ix) in writes.iter().enumerate() {
            assert_eq!(&ix.data[..2], &[1, 32]);
            assert_eq!(&ix.data[2..34], &seeds[3]);
            assert_eq!(
                u32::from_le_bytes(ix.data[34..38].try_into().unwrap()),
                (i * WRITE_CHUNK) as u32
            );
            restored.extend_from_slice(&ix.data[38..]);
        }
        assert_eq!(restored, proof);
        let mut all = vec![selected.create(selected.base(), 5000, proof.len()).unwrap()];
        all.extend(writes);
        all.push(selected.close());
        for ix in all {
            let mut bytes = crate::submission::signed_transaction(
                core::slice::from_ref(&ix),
                &selected,
                [1; 32],
                None,
            )
            .unwrap();
            bytes.extend_from_slice(&ix.data);
            for account in &ix.accounts {
                bytes.extend_from_slice(account.pubkey.as_ref());
            }
            for i in 0..8 {
                if i != 3 {
                    assert!(!bytes.windows(32).any(|w| w == seeds[i]));
                    assert!(!bytes.windows(32).any(|w| w == keys[i]));
                }
            }
        }
        assert_eq!(selected.close().accounts[1], AccountMeta::new(base, true));
    }
    #[test]
    fn e1_double_prime_full_uniform_alphabet() {
        let mut counts = [0; 64];
        for byte in 0..=255u8 {
            let symbol = seed_symbol(byte);
            let index = ALPHABET.iter().position(|s| *s == symbol).unwrap();
            counts[index] += 1;
        }
        assert_eq!(counts, [4; 64]);
    }
    #[test]
    fn e1_rng_error_each_draw_aborts_without_fallback() {
        struct OnceFail {
            calls: usize,
            fail_at: usize,
        }
        impl Random for OnceFail {
            fn fill(&mut self, bytes: &mut [u8]) -> Result<(), Error> {
                let index = self.calls;
                self.calls += 1;
                if index == self.fail_at {
                    return Err(Error::Failed);
                }
                bytes.fill(index as u8);
                Ok(())
            }
        }
        for fail_at in 0..9 {
            let mut rng = OnceFail { calls: 0, fail_at };
            assert!(CallKeys::draw(&mut rng, Pubkey::new_from_array([88; 32])).is_err());
            assert_eq!(rng.calls, fail_at + 1);
        }
    }
    #[test]
    fn e1_double_prime_collision_and_rng_failure_abort() {
        for (fail, repeat) in [(true, false), (false, true)] {
            assert!(CallKeys::draw(
                &mut Draw { n: 0, fail, repeat },
                Pubkey::new_from_array([88; 32])
            )
            .is_err());
        }
    }
}

#[cfg(test)]
pub(crate) fn test_call() -> CallKeys {
    CallKeys::fresh(Pubkey::new_from_array([88; 32]), &mut TestRetain).unwrap()
}
#[cfg(test)]
struct TestRetain;
#[cfg(test)]
impl RetainBase for TestRetain {
    fn retain(&mut self, _: Pubkey, _: &[u8; 32]) -> Result<(), Error> {
        Ok(())
    }
}

#[cfg(test)]
mod overhead_measurement {
    use super::*;
    use std::{
        fs,
        io::Write,
        os::unix::fs::{DirBuilderExt, OpenOptionsExt},
        time::Instant,
    };
    struct Retain(std::path::PathBuf);
    impl RetainBase for Retain {
        fn retain(&mut self, base: Pubkey, secret: &[u8; 32]) -> Result<(), Error> {
            let mut f = fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .mode(0o600)
                .open(self.0.join(base.to_string()))
                .map_err(|_| Error::Failed)?;
            f.write_all(secret).map_err(|_| Error::Failed)?;
            f.sync_all().map_err(|_| Error::Failed)?;
            fs::File::open(&self.0)
                .and_then(|f| f.sync_all())
                .map_err(|_| Error::Failed)
        }
    }
    /// Run only as the G-SIZE diagnostic after individual pairs fail. No prover,
    /// no RPC, no funding. Retention uses a Rust file/fsync adapter, not Python.
    #[test]
    #[ignore]
    fn wallet_only_overhead_without_prover() {
        use aspis_prover::state_only_entropy::DurableStateOnlyMaskNonceStore;
        let root = std::env::temp_dir()
            .canonicalize()
            .unwrap()
            .join(format!("wallet3-overhead-{}", std::process::id()));
        fs::DirBuilder::new().mode(0o700).create(&root).unwrap();
        let ledgerpath = root.join("ledger");
        fs::DirBuilder::new()
            .mode(0o700)
            .create(&ledgerpath)
            .unwrap();
        let ledger = crate::ledger::DeviceLedger::open(&ledgerpath).unwrap();
        let mut retain = Retain(root.clone());
        for reservations in [1, 8] {
            for round in 0..10 {
                let start = Instant::now();
                ledger.verify().unwrap();
                let keys_at = Instant::now();
                let call = CallKeys::fresh(Pubkey::new_from_array([55; 32]), &mut retain).unwrap();
                let keys_seconds = keys_at.elapsed().as_secs_f64();
                let sync_at = Instant::now();
                let mut store = DurableStateOnlyMaskNonceStore::open(&ledgerpath).unwrap();
                for key in &call.keys[..reservations] {
                    assert!(store.reserve_fallible([1; 32], *key).unwrap());
                }
                ledger.verify().unwrap();
                println!("status=target not yet established reservations={reservations} round={round} key_generation_and_retention_seconds={keys_seconds:.9} ledger_seconds={:.9} total_seconds={:.9}",sync_at.elapsed().as_secs_f64(),start.elapsed().as_secs_f64());
            }
        }
    }
}

#[cfg(test)]
mod wiping_tests {
    use super::*;
    #[test]
    fn wallet6_wiping_types() {
        fn wipes<T: ZeroizeOnDrop>() {}
        wipes::<CallKeys>();
        wipes::<SelectedUpload>();
        wipes::<crate::notes::Note>();
        wipes::<crate::NoteOpeningV1>();
        wipes::<crate::ViewingSecretKeyV1>();
        wipes::<crate::spend::PreparedSpend>();
        crate::notes::assert_hpke_wipes();
    }
    #[test]
    fn wallet6_public_seed_buffer_wipe() {
        let mut selected = test_call().select(0).unwrap();
        assert!(selected.seed().bytes().all(|b| ALPHABET.contains(&b)));
        // Exercise the same public Zeroize implementation used by derived Drop.
        selected.zeroize();
        assert_eq!(selected.seed().as_bytes(), &[0; 32]);
    }
}
