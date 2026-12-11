//! Production host-side entropy and crash-safe mask-attempt reservation.
//!
//! Proof construction must reserve the public attempt nonce durably before
//! deriving either the affine field masks or the private Merkle salts.  The
//! reservation is append-only: a failed build or process crash burns it.

use std::fs::{self, File, OpenOptions};
use std::io::{self, Write};
use std::path::{Path, PathBuf};

#[cfg(unix)]
use std::os::unix::fs::OpenOptionsExt;

use aspis_core::state_only_hiding::{
    StateOnlyHidingContext, PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1,
    PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1,
    PINNED_POOL_V1_PAYMENT_RELATION_FREE_MASK_FINGERPRINT,
    PINNED_POOL_V1_PRIVATE_TRANSFER_HIDING_LAYOUT_FACTOR_FINGERPRINT,
    PINNED_POOL_V1_WITHDRAWAL_HIDING_LAYOUT_FACTOR_FINGERPRINT,
};
use aspis_core::state_only_masked_switch_basis::PINNED_MASKED_SWITCH_UNIVERSAL_CODE_BASIS_FINGERPRINT;
use aspis_core::{digest::LegacyHashFn, Digest32, HashFn};
use aspis_statement::{
    atomic_state_only_terminal::atomic_state_only_copy_active_rows_v3,
    pool_v1::{
        pool_v1_pair_forest_copy_active_row_masks_v1,
        pool_v1_private_transfer_copy_active_row_masks_compiled_v1,
        pool_v1_withdrawal_copy_active_row_masks_compiled_v1,
    },
    STATE_ONLY_POSEIDON_TRACE_ROWS,
};
// pv-r4n: sha2 is named only by independent pins and tests in this file.
#[cfg(test)]
use sha2::{Digest, Sha256};
use zeroize::{Zeroize, Zeroizing};

use crate::state_only_hiding::{
    build_atomic_state_only_mask_material_v3_from_entropy_ref,
    build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref,
    build_pool_v1_private_transfer_mask_material_v1_from_entropy_ref,
    build_pool_v1_withdrawal_mask_material_v1_from_entropy_ref, StateOnlyMaskBuildError,
    StateOnlyMaskMaterial, StateOnlyMaskNonceStore,
};

const RESERVATION_DOMAIN_BYTES: [u8; 39] = *b"aspis:state-only:attempt-reservation:v1";
#[cfg(test)] const ATTEMPT_RESERVATION_DOMAIN: &[u8] = &RESERVATION_DOMAIN_BYTES;
const PROFILE21_ATTEMPT_BINDING_DOMAIN: &[u8] = b"aspis:state-only:profile21:attempt-binding:v1";
const PROFILE22_PRIVATE_ATTEMPT_BINDING_DOMAIN: &[u8] =
    b"aspis:state-only:profile22-private:attempt-binding:v1";
const PROFILE22_PRIVATE_WIRE_DESCRIPTOR: &[u8] =
    b"profile=22;depths=17,17,15,13,11;widths=416,128,64,64,64;trees=c1,c2,w1,w2,w3";
// The domain-separator byte strings below are hashed into deterministic
// fixture entropy derivation; the committed unmined fixture (and its pinned
// regression values) must stay reproducible byte-for-byte against exactly
// these aspis-spend spellings.
const SPEND_PRIVATE_ATTEMPT_BINDING_DOMAIN: &[u8] =
    b"aspis:state-only:spend-zero-factor:attempt-binding:v1";
const SPEND_PRIVATE_WIRE_DESCRIPTOR: &[u8] =
    b"profile=spend;generators=H26,G27,D28;factorD=0;selector=3;depths=17,17,15,13,11;widths=416,192,64,64,64;trees=c1,c2,w1,w2,w3";
const SPEND_D_SEED_DOMAIN: &[u8] = b"aspis:state-only:spend:zero-factor-d-seed:v1";
const POOL_V1_PRIVATE_ATTEMPT_BINDING_DOMAIN: &[u8] =
    b"aspis:state-only:pool-v1:private-attempt-binding:v1";
const POOL_V1_PRIVATE_WIRE_DESCRIPTOR: &[u8] =
    b"profile=pool-v1-tag73;generators=H26,G27,D28;factorD=0;rows=1024;c1=16;selected=28;theta=29;queries=16;first-cap=203";
const POOL_V1_SOURCE_SEED_DOMAIN: &[u8] = b"aspis:state-only:pool-v1:source-seed:v1";
const POOL_V1_D_SEED_DOMAIN: &[u8] = b"aspis:state-only:pool-v1:zero-factor-d-seed:v1";
const PROFILE21_SOURCE_SEED_DOMAIN: &[u8] = b"aspis:state-only:profile21:source-seed:v1";
const PROFILE21_SOURCE_EXPAND_DOMAIN: &[u8] = b"aspis:state-only:profile21:source-expand:v1";
const LEAF_SALT_DOMAIN: &[u8] = b"aspis:state-only:private-leaf-salt:v1";
const RESERVATION_MAGIC: &[u8; 16] = b"ASPIS-MASK-V1\0\0\0";
const ENTROPY_RETRY_LIMIT: usize = 16;
const LOWER_HEX_DIGITS: [u8; 16] = *b"0123456789abcdef";

/// Mutable world for one sequence of entropy events. Errors may modify the buffer.
pub trait EntropySource {
    fn fill(&mut self, buf: &mut [u8]) -> Result<(), getrandom::Error>;
}

/// Operating-system boundary; the generic rejection loops remain in Aspis.
pub struct OsEntropy {}

impl EntropySource for OsEntropy {
    fn fill(&mut self, buf: &mut [u8]) -> Result<(), getrandom::Error> {
        getrandom::fill(buf)
    }
}

#[derive(Debug)]
pub enum StateOnlyAttemptEntropyError {
    Os(getrandom::Error),
    RepeatedZeroBlock,
}

impl From<getrandom::Error> for StateOnlyAttemptEntropyError {
    fn from(value: getrandom::Error) -> Self {
        Self::Os(value)
    }
}

/// Three independent 256-bit attempt values sampled from the operating
/// system. The public nonce is serialized; both private seeds are zeroized on
/// drop. The field seed and leaf-salt seed are never derived from one another.
pub struct StateOnlyAttemptSecrets {
    mask_nonce: [u8; 32],
    field_mask_entropy: Zeroizing<[u8; 32]>,
    leaf_salt_seed: Zeroizing<[u8; 32]>,
}

/// A successful durable reservation and affine-mask build is the only way to
/// obtain this type. Private leaf salts therefore cannot be derived before
/// the public attempt nonce is burned.
pub struct ReservedStateOnlyAttemptSecrets {
    mask_nonce: [u8; 32],
    precommit_binding: [u8; 32],
    reserved_context: StateOnlyHidingContext,
    leaf_salt_seed: Zeroizing<[u8; 32]>,
    source_mask_seed: Zeroizing<[u8; 32]>,
}

struct SensitiveQm31Vec(Vec<aspis_core::field::QM31>);

/// pv-rw-a: appends the lower-case two-digit hex of each digest byte, in byte
/// order (the pin's `write!(name, "{byte:02x}")` loop). Public data only.
// pv-r4n: called only by the pins since the name is built in `reservation_name`.
#[cfg(test)]
fn push_lower_hex(name: &mut String, digest: &[u8; 32]) {
    let mut index = 0;
    while index < 32 {
        push_lower_hex_byte(name, digest[index]);
        index += 1;
    }
}

/// pv-rw-a: one byte of `push_lower_hex`.
// pv-r4n: called only by the pins and their tests.
#[cfg(test)]
fn push_lower_hex_byte(name: &mut String, byte: u8) {
    // pv-r3b: the shift amount is spelled `4u32` (the translator's library
    // takes a `u32` amount); same value.
    name.push(char::from(LOWER_HEX_DIGITS[usize::from(byte >> 4u32)]));
    name.push(char::from(LOWER_HEX_DIGITS[usize::from(byte & 0x0f)]));
}

/// Body of `push_lower_hex_byte` at 4e8dec876c7, kept only for the
/// rewrite-equivalence test.
#[cfg(test)]
fn push_lower_hex_byte_pin(name: &mut String, byte: u8) {
    name.push(char::from(LOWER_HEX_DIGITS[usize::from(byte >> 4)]));
    name.push(char::from(LOWER_HEX_DIGITS[usize::from(byte & 0x0f)]));
}

/// pv-rw-a: the zero-factor D source draw. Appends `count` (= 1024 at the
/// only call site) `Profile21SourceExpander::qm31` draws to `values`, in
/// order; on the first sampling error it returns that error with the draws
/// made so far left in `values` (the caller's drop guard clears them, as with
/// the pin's `?`).
fn sample_source_d<H: Digest32>(
    expander: &mut Profile21SourceExpander<H>,
    values: &mut Vec<aspis_core::field::QM31>,
    count: usize,
) -> Result<(), StateOnlyMaskBuildError> {
    let mut index = 0;
    while index < count {
        let value = expander.qm31()?;
        values.push(value);
        index += 1;
    }
    Ok(())
}

/// pv-rw-a: sum, in row order, of `values[row]` over rows that are inactive
/// and not `dependent` (the pin's enumerate/filter/fold). `values` has
/// `STATE_ONLY_POSEIDON_TRACE_ROWS` entries.
fn inactive_qm31_sum_except(
    values: &[aspis_core::field::QM31],
    active: &[bool; STATE_ONLY_POSEIDON_TRACE_ROWS],
    dependent: usize,
) -> aspis_core::field::QM31 {
    let mut sum = aspis_core::field::QM31::ZERO;
    let mut row = 0;
    while row < STATE_ONLY_POSEIDON_TRACE_ROWS {
        sum = inactive_qm31_sum_except_step(sum, active[row], row, dependent, values[row]);
        row += 1;
    }
    sum
}

/// pv-rw-a: one row of `inactive_qm31_sum_except`; the branch lives here so
/// the loop body is straight-line (Aeneas 1991 workaround).
fn inactive_qm31_sum_except_step(
    sum: aspis_core::field::QM31,
    is_active: bool,
    row: usize,
    dependent: usize,
    value: aspis_core::field::QM31,
) -> aspis_core::field::QM31 {
    if !is_active && row != dependent {
        sum.add(value)
    } else {
        sum
    }
}

/// pv-rw-a: counted-loop form of
/// `array::from_fn(|row| masks[row >> 4] & (1 << (row & 15)) != 0)`.
/// The masks are the public compiled copy layout.
fn pool_v1_active_rows_from_masks(masks: &[u16; 64]) -> [bool; STATE_ONLY_POSEIDON_TRACE_ROWS] {
    let mut active = [false; STATE_ONLY_POSEIDON_TRACE_ROWS];
    let mut row = 0;
    // pv-r3b: both shift amounts are `u32`: the literal `4u32`, and
    // `row_amount & 15` where `row_amount` is the row counted in a `u32`
    // (declared `u32`, no cast; equal to `row` at every step). Same values,
    // same `u16` bit.
    let mut row_amount: u32 = 0;
    while row < STATE_ONLY_POSEIDON_TRACE_ROWS {
        active[row] = masks[row >> 4u32] & (1u16 << (row_amount & 15)) != 0;
        row += 1;
        row_amount += 1;
    }
    active
}

/// Body of `pool_v1_active_rows_from_masks` at 4e8dec876c7, kept only for the
/// rewrite-equivalence test.
#[cfg(test)]
fn pool_v1_active_rows_from_masks_pin(masks: &[u16; 64]) -> [bool; STATE_ONLY_POSEIDON_TRACE_ROWS] {
    let mut active = [false; STATE_ONLY_POSEIDON_TRACE_ROWS];
    let mut row = 0;
    while row < STATE_ONLY_POSEIDON_TRACE_ROWS {
        active[row] = masks[row >> 4] & (1 << (row & 15)) != 0;
        row += 1;
    }
    active
}

/// pv-rw-a: counted-loop form of `active.iter().position(|a| !*a)`, with
/// `STATE_ONLY_POSEIDON_TRACE_ROWS` standing for `None`. Scans every row (no
/// early exit); the layout is public.
fn first_inactive_row_or_rows(active: &[bool; STATE_ONLY_POSEIDON_TRACE_ROWS]) -> usize {
    let mut found = STATE_ONLY_POSEIDON_TRACE_ROWS;
    let mut row = 0;
    while row < STATE_ONLY_POSEIDON_TRACE_ROWS {
        found = first_inactive_row_step(found, row, active[row]);
        row += 1;
    }
    found
}

/// pv-rw-a: one row of `first_inactive_row_or_rows` (branch outside the loop).
fn first_inactive_row_step(found: usize, row: usize, is_active: bool) -> usize {
    if found == STATE_ONLY_POSEIDON_TRACE_ROWS && !is_active {
        row
    } else {
        found
    }
}

impl Drop for SensitiveQm31Vec {
    fn drop(&mut self) {
        // pv-r3b: the body is the named function below.
        clear_sensitive_qm31_vec(self);
    }
}

/// pv-r3b (extraction rewrite): body of `<SensitiveQm31Vec as Drop>::drop`;
/// called only from that `drop`. The loop of volatile stores followed by the
/// fence is `state_only_hiding::volatile_clear` (counted loop, the store in
/// the one opaque helper `volatile_store`). Same stores, same order, same
/// fence.
fn clear_sensitive_qm31_vec(values: &mut SensitiveQm31Vec) {
    crate::state_only_hiding::volatile_clear(&mut values.0, aspis_core::field::QM31::ZERO);
}

/// Body of `<SensitiveQm31Vec as Drop>::drop` at 4e8dec876c7 (on the inner
/// vector), kept only for the rewrite-equivalence test.
#[cfg(test)]
fn sensitive_qm31_vec_drop_pin(values: &mut Vec<aspis_core::field::QM31>) {
    for value in values {
        // SAFETY: the buffer is uniquely owned by this drop guard.
        unsafe { core::ptr::write_volatile(value, aspis_core::field::QM31::ZERO) };
    }
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

impl StateOnlyAttemptSecrets {
    /// Construct fixed attempt secrets for a byte-exact profile-21 fixture.
    ///
    /// This API does not exist in a default or production build. Enabling the
    /// feature that exposes it is unsafe for proof generation because reusing
    /// these values reuses both affine-mask entropy and private-leaf salts.
    #[cfg(any(test, feature = "insecure-profile21-fixture"))]
    pub fn deterministic_profile21_fixture(
        mask_nonce: [u8; 32],
        field_mask_entropy: [u8; 32],
        leaf_salt_seed: [u8; 32],
    ) -> Self {
        assert_ne!(mask_nonce, [0; 32]);
        assert_ne!(field_mask_entropy, [0; 32]);
        assert_ne!(leaf_salt_seed, [0; 32]);
        Self {
            mask_nonce,
            field_mask_entropy: Zeroizing::new(field_mask_entropy),
            leaf_salt_seed: Zeroizing::new(leaf_salt_seed),
        }
    }

    /// Construct fixed attempt secrets for the byte-exact profile-22 fixture.
    /// This is deliberately absent from production builds.
    #[cfg(any(test, feature = "insecure-profile22-fixture"))]
    pub fn deterministic_profile22_fixture(
        mask_nonce: [u8; 32],
        field_mask_entropy: [u8; 32],
        leaf_salt_seed: [u8; 32],
    ) -> Self {
        assert_ne!(mask_nonce, [0; 32]);
        assert_ne!(field_mask_entropy, [0; 32]);
        assert_ne!(leaf_salt_seed, [0; 32]);
        Self {
            mask_nonce,
            field_mask_entropy: Zeroizing::new(field_mask_entropy),
            leaf_salt_seed: Zeroizing::new(leaf_salt_seed),
        }
    }

    /// Construct fixed attempt secrets for a byte-exact, nondefault
    /// spend fixture. This API is never present in a production build.
    #[cfg(any(test, feature = "insecure-spend-fixture"))]
    pub fn deterministic_spend_fixture(
        mask_nonce: [u8; 32],
        field_mask_entropy: [u8; 32],
        leaf_salt_seed: [u8; 32],
    ) -> Self {
        assert_ne!(mask_nonce, [0; 32]);
        assert_ne!(field_mask_entropy, [0; 32]);
        assert_ne!(leaf_salt_seed, [0; 32]);
        Self {
            mask_nonce,
            field_mask_entropy: Zeroizing::new(field_mask_entropy),
            leaf_salt_seed: Zeroizing::new(leaf_salt_seed),
        }
    }

    pub fn generate() -> Result<Self, StateOnlyAttemptEntropyError> {
        Self::generate_with_entropy(&mut OsEntropy {})
    }

    pub fn generate_with_entropy(entropy: &mut impl EntropySource) -> Result<Self, StateOnlyAttemptEntropyError> {
        for _ in 0..ENTROPY_RETRY_LIMIT {
            let mut bytes = Zeroizing::new([0u8; 96]);
            entropy.fill(bytes.as_mut())?;

            let mut mask_nonce = [0u8; 32];
            let mut field_mask_entropy = Zeroizing::new([0u8; 32]);
            let mut leaf_salt_seed = Zeroizing::new([0u8; 32]);
            mask_nonce.copy_from_slice(&bytes[..32]);
            field_mask_entropy.copy_from_slice(&bytes[32..64]);
            leaf_salt_seed.copy_from_slice(&bytes[64..]);

            if mask_nonce != [0; 32] && *field_mask_entropy != [0; 32] && *leaf_salt_seed != [0; 32]
            {
                return Ok(Self {
                    mask_nonce,
                    field_mask_entropy,
                    leaf_salt_seed,
                });
            }
        }
        Err(StateOnlyAttemptEntropyError::RepeatedZeroBlock)
    }

    /// Generate fresh private attempt entropy for a preselected public nonce.
    ///
    /// A deployed proof binds this nonce to the proof-account address. Clients
    /// therefore generate the account keypair first and pass its public key
    /// here. The public nonce only needs to be unique; both secret seeds still
    /// come independently from the operating system and are zeroized on drop.
    pub fn generate_for_mask_nonce(
        mask_nonce: [u8; 32],
    ) -> Result<Self, StateOnlyAttemptEntropyError> {
        Self::generate_for_mask_nonce_with_entropy(mask_nonce, &mut OsEntropy {})
    }

    pub fn generate_for_mask_nonce_with_entropy(
        mask_nonce: [u8; 32],
        entropy: &mut impl EntropySource,
    ) -> Result<Self, StateOnlyAttemptEntropyError> {
        if mask_nonce == [0; 32] {
            return Err(StateOnlyAttemptEntropyError::RepeatedZeroBlock);
        }
        for _ in 0..ENTROPY_RETRY_LIMIT {
            let mut bytes = Zeroizing::new([0u8; 64]);
            entropy.fill(bytes.as_mut())?;

            let mut field_mask_entropy = Zeroizing::new([0u8; 32]);
            let mut leaf_salt_seed = Zeroizing::new([0u8; 32]);
            field_mask_entropy.copy_from_slice(&bytes[..32]);
            leaf_salt_seed.copy_from_slice(&bytes[32..]);
            if *field_mask_entropy != [0; 32] && *leaf_salt_seed != [0; 32] {
                return Ok(Self {
                    mask_nonce,
                    field_mask_entropy,
                    leaf_salt_seed,
                });
            }
        }
        Err(StateOnlyAttemptEntropyError::RepeatedZeroBlock)
    }

    pub fn mask_nonce(&self) -> [u8; 32] {
        self.mask_nonce
    }

    /// Durably burn the public nonce, then build the atomic affine masks.
    /// Success returns the only type capable of deriving private leaf salts.
    /// Any later build failure drops and zeroizes both private seeds while the
    /// durable reservation remains present.
    pub fn reserve_and_build_atomic_mask_material_v3(
        mut self,
        hash: HashFn,
        precommit_binding: [u8; 32],
        context: StateOnlyHidingContext,
        nonce_store: &mut impl StateOnlyMaskNonceStore,
    ) -> Result<(ReservedStateOnlyAttemptSecrets, StateOnlyMaskMaterial), StateOnlyMaskBuildError>
    {
        if context.mask_nonce != self.mask_nonce {
            return Err(StateOnlyMaskBuildError::Layout);
        }
        if !nonce_store.reserve(context.statement_digest, context.mask_nonce) {
            return Err(StateOnlyMaskBuildError::ReusedMaskNonce);
        }
        // The ordinary builder retains its exact reserve-before-derivation
        // invariant. This single-use adapter acknowledges the reservation
        // already made durably above without touching storage a second time.
        let mut pre_reserved = PreReservedNonce {
            statement_digest: context.statement_digest,
            mask_nonce: context.mask_nonce,
            consumed: false,
        };
        let material = build_atomic_state_only_mask_material_v3_from_entropy_ref(
            hash,
            precommit_binding,
            context,
            &self.field_mask_entropy,
            &mut pre_reserved,
        )?;
        if !pre_reserved.consumed {
            return Err(StateOnlyMaskBuildError::ReusedMaskNonce);
        }
        let source_mask_seed = Zeroizing::new(hash(&[
            PROFILE21_SOURCE_SEED_DOMAIN,
            &precommit_binding,
            &context.encode(),
            self.field_mask_entropy.as_ref(),
        ]));
        self.field_mask_entropy.zeroize();
        Ok((
            ReservedStateOnlyAttemptSecrets {
                mask_nonce: self.mask_nonce,
                precommit_binding,
                reserved_context: context,
                leaf_salt_seed: self.leaf_salt_seed,
                source_mask_seed,
            },
            material,
        ))
    }

    pub fn reserve_and_build_pool_v1_private_transfer_mask_material_v1(
        mut self,
        hash: HashFn,
        precommit_binding: [u8; 32],
        context: StateOnlyHidingContext,
        nonce_store: &mut impl StateOnlyMaskNonceStore,
    ) -> Result<(ReservedStateOnlyAttemptSecrets, StateOnlyMaskMaterial), StateOnlyMaskBuildError>
    {
        if context.mask_nonce != self.mask_nonce
            || context.mask_layout_fingerprint
                != PINNED_POOL_V1_PAYMENT_RELATION_FREE_MASK_FINGERPRINT
            || context.layout_factor_fingerprint
                != PINNED_POOL_V1_PRIVATE_TRANSFER_HIDING_LAYOUT_FACTOR_FINGERPRINT
        {
            return Err(StateOnlyMaskBuildError::Layout);
        }
        if !nonce_store.reserve(context.statement_digest, context.mask_nonce) {
            return Err(StateOnlyMaskBuildError::ReusedMaskNonce);
        }
        let mut pre_reserved = PreReservedNonce {
            statement_digest: context.statement_digest,
            mask_nonce: context.mask_nonce,
            consumed: false,
        };
        let material = build_pool_v1_private_transfer_mask_material_v1_from_entropy_ref(
            hash,
            precommit_binding,
            context,
            &self.field_mask_entropy,
            &mut pre_reserved,
        )?;
        if !pre_reserved.consumed {
            return Err(StateOnlyMaskBuildError::ReusedMaskNonce);
        }
        let source_mask_seed = Zeroizing::new(hash(&[
            POOL_V1_SOURCE_SEED_DOMAIN,
            &precommit_binding,
            &context.encode(),
            self.field_mask_entropy.as_ref(),
        ]));
        self.field_mask_entropy.zeroize();
        Ok((
            ReservedStateOnlyAttemptSecrets {
                mask_nonce: self.mask_nonce,
                precommit_binding,
                reserved_context: context,
                leaf_salt_seed: self.leaf_salt_seed,
                source_mask_seed,
            },
            material,
        ))
    }

    pub fn reserve_and_build_pool_v1_withdrawal_mask_material_v1(
        mut self,
        hash: HashFn,
        precommit_binding: [u8; 32],
        context: StateOnlyHidingContext,
        nonce_store: &mut impl StateOnlyMaskNonceStore,
    ) -> Result<(ReservedStateOnlyAttemptSecrets, StateOnlyMaskMaterial), StateOnlyMaskBuildError>
    {
        if context.mask_nonce != self.mask_nonce
            || context.mask_layout_fingerprint
                != PINNED_POOL_V1_PAYMENT_RELATION_FREE_MASK_FINGERPRINT
            || context.layout_factor_fingerprint
                != PINNED_POOL_V1_WITHDRAWAL_HIDING_LAYOUT_FACTOR_FINGERPRINT
        {
            return Err(StateOnlyMaskBuildError::Layout);
        }
        if !nonce_store.reserve(context.statement_digest, context.mask_nonce) {
            return Err(StateOnlyMaskBuildError::ReusedMaskNonce);
        }
        let mut pre_reserved = PreReservedNonce {
            statement_digest: context.statement_digest,
            mask_nonce: context.mask_nonce,
            consumed: false,
        };
        let material = build_pool_v1_withdrawal_mask_material_v1_from_entropy_ref(
            hash,
            precommit_binding,
            context,
            &self.field_mask_entropy,
            &mut pre_reserved,
        )?;
        if !pre_reserved.consumed {
            return Err(StateOnlyMaskBuildError::ReusedMaskNonce);
        }
        let source_mask_seed = Zeroizing::new(hash(&[
            POOL_V1_SOURCE_SEED_DOMAIN,
            &precommit_binding,
            &context.encode(),
            self.field_mask_entropy.as_ref(),
        ]));
        self.field_mask_entropy.zeroize();
        Ok((
            ReservedStateOnlyAttemptSecrets {
                mask_nonce: self.mask_nonce,
                precommit_binding,
                reserved_context: context,
                leaf_salt_seed: self.leaf_salt_seed,
                source_mask_seed,
            },
            material,
        ))
    }

    // pv-r3b: `inline(always)` asks the compiler to inline this one-call
    // shell (it passes the attempt secrets by value to the `_with_digest`
    // body). What was measured: in this crate's optimized code (rustc 1.93.0,
    // aarch64) the shell was already inlined without the attribute and no
    // instruction changed with it; callers in other crates and copies of the
    // by-value argument were not examined
    // (evidence/pv-aspis-r3b-20261114/notes/06-inline-shell.md).
    #[inline(always)]
    pub fn reserve_and_build_pool_v1_pair_forest_mask_material_v1(
        self,
        hash: HashFn,
        precommit_binding: [u8; 32],
        context: StateOnlyHidingContext,
        nonce_store: &mut impl StateOnlyMaskNonceStore,
    ) -> Result<(ReservedStateOnlyAttemptSecrets, StateOnlyMaskMaterial), StateOnlyMaskBuildError>
    {
        // pv-hashfn shell: the body is
        // `reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest`.
        self.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest(
            LegacyHashFn(hash),
            precommit_binding,
            context,
            nonce_store,
        )
    }

    /// pv-hashfn: `reserve_and_build_pool_v1_pair_forest_mask_material_v1` with the hash as
    /// a `Digest32` value (the former body, unchanged apart from that parameter).
    pub fn reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest<H: Digest32>(
        mut self,
        hash: H,
        precommit_binding: [u8; 32],
        context: StateOnlyHidingContext,
        nonce_store: &mut impl StateOnlyMaskNonceStore,
    ) -> Result<(ReservedStateOnlyAttemptSecrets, StateOnlyMaskMaterial), StateOnlyMaskBuildError>
    {
        if context.mask_nonce != self.mask_nonce
            || context.mask_layout_fingerprint
                != PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1
            || context.layout_factor_fingerprint
                != PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1
        {
            return Err(StateOnlyMaskBuildError::Layout);
        }
        if !nonce_store.reserve(context.statement_digest, context.mask_nonce) {
            return Err(StateOnlyMaskBuildError::ReusedMaskNonce);
        }
        let mut pre_reserved = PreReservedNonce {
            statement_digest: context.statement_digest,
            mask_nonce: context.mask_nonce,
            consumed: false,
        };
        let material = build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref(
            hash,
            precommit_binding,
            context,
            &self.field_mask_entropy,
            &mut pre_reserved,
        )?;
        if !pre_reserved.consumed {
            return Err(StateOnlyMaskBuildError::ReusedMaskNonce);
        }
        let source_mask_seed = Zeroizing::new(hash.digest(&[
            POOL_V1_SOURCE_SEED_DOMAIN,
            &precommit_binding,
            &context.encode(),
            self.field_mask_entropy.as_ref(),
        ]));
        self.field_mask_entropy.zeroize();
        Ok((
            ReservedStateOnlyAttemptSecrets {
                mask_nonce: self.mask_nonce,
                precommit_binding,
                reserved_context: context,
                leaf_salt_seed: self.leaf_salt_seed,
                source_mask_seed,
            },
            material,
        ))
    }
}

struct PreReservedNonce {
    statement_digest: [u8; 32],
    mask_nonce: [u8; 32],
    consumed: bool,
}

impl StateOnlyMaskNonceStore for PreReservedNonce {
    fn reserve(&mut self, statement_digest: [u8; 32], mask_nonce: [u8; 32]) -> bool {
        if self.consumed
            || statement_digest != self.statement_digest
            || mask_nonce != self.mask_nonce
        {
            return false;
        }
        self.consumed = true;
        true
    }
}

impl ReservedStateOnlyAttemptSecrets {
    pub fn mask_nonce(&self) -> [u8; 32] {
        self.mask_nonce
    }

    /// Derive one profile-21 private salt from the canonical attempt binding.
    /// Callers cannot omit the statement, mask/layout, source-basis or burned
    /// nonce fields from this binding.
    pub fn derive_profile21_leaf_salt(
        &self,
        hash: HashFn,
        context: StateOnlyHidingContext,
        tree_tag: u8,
        leaf_index: u32,
    ) -> Result<[u8; 32], StateOnlyMaskBuildError> {
        if context.mask_nonce != self.mask_nonce {
            return Err(StateOnlyMaskBuildError::Layout);
        }
        let attempt_binding = profile21_attempt_binding(hash, &self.precommit_binding, context);
        Ok(hash(&[
            LEAF_SALT_DOMAIN,
            &attempt_binding,
            &self.mask_nonce,
            &[tree_tag],
            &leaf_index.to_le_bytes(),
            self.leaf_salt_seed.as_ref(),
        ]))
    }

    /// Derive one profile-22 private salt without importing profile 21's
    /// retired masked-switch basis into the attempt binding.
    pub fn derive_profile22_leaf_salt(
        &self,
        hash: HashFn,
        context: StateOnlyHidingContext,
        tree_tag: u8,
        leaf_index: u32,
    ) -> Result<[u8; 32], StateOnlyMaskBuildError> {
        if context.mask_nonce != self.mask_nonce {
            return Err(StateOnlyMaskBuildError::Layout);
        }
        let attempt_binding =
            profile22_private_attempt_binding(hash, &self.precommit_binding, context);
        Ok(hash(&[
            LEAF_SALT_DOMAIN,
            &attempt_binding,
            &self.mask_nonce,
            &[tree_tag],
            &leaf_index.to_le_bytes(),
            self.leaf_salt_seed.as_ref(),
        ]))
    }

    /// Spend salt binding includes the widened C2 descriptor and the
    /// q3 selector envelope, so no private opening can be replayed as p22.
    pub fn derive_spend_leaf_salt(
        &self,
        hash: HashFn,
        context: StateOnlyHidingContext,
        tree_tag: u8,
        leaf_index: u32,
    ) -> Result<[u8; 32], StateOnlyMaskBuildError> {
        if context.mask_nonce != self.mask_nonce {
            return Err(StateOnlyMaskBuildError::Layout);
        }
        let attempt_binding = spend_private_attempt_binding(hash, &self.precommit_binding, context);
        Ok(hash(&[
            LEAF_SALT_DOMAIN,
            &attempt_binding,
            &self.mask_nonce,
            &[tree_tag],
            &leaf_index.to_le_bytes(),
            self.leaf_salt_seed.as_ref(),
        ]))
    }

    fn validate_pool_v1_context(
        &self,
        context: StateOnlyHidingContext,
    ) -> Result<(), StateOnlyMaskBuildError> {
        let legacy = context.mask_layout_fingerprint
            == PINNED_POOL_V1_PAYMENT_RELATION_FREE_MASK_FINGERPRINT
            && matches!(
                context.layout_factor_fingerprint,
                PINNED_POOL_V1_PRIVATE_TRANSFER_HIDING_LAYOUT_FACTOR_FINGERPRINT
                    | PINNED_POOL_V1_WITHDRAWAL_HIDING_LAYOUT_FACTOR_FINGERPRINT
            );
        let forest = context.mask_layout_fingerprint
            == PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1
            && context.layout_factor_fingerprint
                == PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1;
        if context != self.reserved_context
            || context.mask_nonce != self.mask_nonce
            || !(legacy || forest)
        {
            return Err(StateOnlyMaskBuildError::Layout);
        }
        Ok(())
    }

    /// Derive one Pool V1 private tree salt under the complete width-29
    /// Tag-73 attempt descriptor. The exact reserved statement and variant
    /// context must be replayed; atomic/spend and crossed Pool contexts fail.
    pub fn derive_pool_v1_leaf_salt(
        &self,
        hash: HashFn,
        context: StateOnlyHidingContext,
        tree_tag: u8,
        leaf_index: u32,
    ) -> Result<[u8; 32], StateOnlyMaskBuildError> {
        // pv-hashfn shell: the body is `derive_pool_v1_leaf_salt_with_digest`.
        self.derive_pool_v1_leaf_salt_with_digest(LegacyHashFn(hash), context, tree_tag, leaf_index)
    }

    /// pv-hashfn: `derive_pool_v1_leaf_salt` with the hash as a `Digest32` value (the
    /// former body, unchanged apart from that parameter).
    pub fn derive_pool_v1_leaf_salt_with_digest<H: Digest32>(
        &self,
        hash: H,
        context: StateOnlyHidingContext,
        tree_tag: u8,
        leaf_index: u32,
    ) -> Result<[u8; 32], StateOnlyMaskBuildError> {
        self.validate_pool_v1_context(context)?;
        let attempt_binding =
            pool_v1_private_attempt_binding_with_digest(hash, &self.precommit_binding, context);
        Ok(hash.digest(&[
            LEAF_SALT_DOMAIN,
            &attempt_binding,
            &self.mask_nonce,
            &[tree_tag],
            &leaf_index.to_le_bytes(),
            self.leaf_salt_seed.as_ref(),
        ]))
    }

    /// Expand one independently domain-separated full-domain QM31 D lane.
    /// Values on copy-inactive rows have zero sum, matching the raw-block
    /// balancing convention used by G/H1 while leaving every active row and
    /// all four tower coordinates private. D is not passed to the H oracle.
    pub fn derive_spend_zero_factor_d(
        &self,
        hash: HashFn,
        context: StateOnlyHidingContext,
    ) -> Result<Vec<aspis_core::field::QM31>, StateOnlyMaskBuildError> {
        if context.mask_nonce != self.mask_nonce
            || context.layout_factor_fingerprint
                != aspis_core::state_only_hiding::PINNED_ATOMIC_STATE_ONLY_SPEND_LAYOUT_FACTOR_FINGERPRINT_V3
        {
            return Err(StateOnlyMaskBuildError::Layout);
        }
        let attempt_binding = spend_private_attempt_binding(hash, &self.precommit_binding, context);
        let mut expander = Profile21SourceExpander::new(
            LegacyHashFn(hash),
            hash(&[
                SPEND_D_SEED_DOMAIN,
                &attempt_binding,
                self.source_mask_seed.as_ref(),
            ]),
        );
        let mut d = SensitiveQm31Vec(Vec::with_capacity(STATE_ONLY_POSEIDON_TRACE_ROWS));
        for _ in 0..STATE_ONLY_POSEIDON_TRACE_ROWS {
            d.0.push(expander.qm31()?);
        }
        let mut active = [false; STATE_ONLY_POSEIDON_TRACE_ROWS];
        for &row in atomic_state_only_copy_active_rows_v3() {
            active[usize::from(row)] = true;
        }
        let dependent = active
            .iter()
            .position(|is_active| !*is_active)
            .ok_or(StateOnlyMaskBuildError::Layout)?;
        let sum =
            d.0.iter()
                .copied()
                .enumerate()
                .filter(|(row, _)| !active[*row] && *row != dependent)
                .fold(aspis_core::field::QM31::ZERO, |sum, value| sum.add(value.1));
        d.0[dependent] = aspis_core::field::QM31::ZERO.sub(sum);
        Ok(core::mem::replace(&mut d.0, Vec::new()))
    }

    fn derive_pool_v1_zero_factor_d<H: Digest32>(
        &self,
        hash: H,
        context: StateOnlyHidingContext,
        expected_factor_fingerprint: u64,
        active_masks: &[u16; 64],
    ) -> Result<Vec<aspis_core::field::QM31>, StateOnlyMaskBuildError> {
        self.validate_pool_v1_context(context)?;
        if context.layout_factor_fingerprint != expected_factor_fingerprint {
            return Err(StateOnlyMaskBuildError::Layout);
        }
        let attempt_binding =
            pool_v1_private_attempt_binding_with_digest(hash, &self.precommit_binding, context);
        let mut expander = Profile21SourceExpander::new(
            hash,
            hash.digest(&[
                POOL_V1_D_SEED_DOMAIN,
                &attempt_binding,
                self.source_mask_seed.as_ref(),
            ]),
        );
        // pv-rw-a (extraction rewrite, behaviour unchanged): every loop is a
        // counted loop in its own helper (no loop in this body).
        // DRAW ORDER (unchanged from the pin): exactly
        // STATE_ONLY_POSEIDON_TRACE_ROWS = 1024 `Profile21SourceExpander::qm31`
        // draws (each four rejection-sampled m31 words) from the expander
        // seeded by hash(POOL_V1_D_SEED_DOMAIN, attempt binding, source seed),
        // one per row in row order 0..1023, *including* the dependent row
        // whose draw is then discarded and overwritten by the balancing value.
        // The first sampling error is returned. Then: the same rows summed in
        // the same order, the same dependent row (first inactive row).
        let mut d = SensitiveQm31Vec(Vec::with_capacity(STATE_ONLY_POSEIDON_TRACE_ROWS));
        sample_source_d(&mut expander, &mut d.0, STATE_ONLY_POSEIDON_TRACE_ROWS)?;
        let active = pool_v1_active_rows_from_masks(active_masks);
        let dependent = first_inactive_row_or_rows(&active);
        if dependent == STATE_ONLY_POSEIDON_TRACE_ROWS {
            return Err(StateOnlyMaskBuildError::Layout);
        }
        let sum = inactive_qm31_sum_except(&d.0, &active, dependent);
        d.0[dependent] = aspis_core::field::QM31::ZERO.sub(sum);
        Ok(core::mem::replace(&mut d.0, Vec::new()))
    }

    pub fn derive_pool_v1_private_transfer_zero_factor_d(
        &self,
        hash: HashFn,
        context: StateOnlyHidingContext,
    ) -> Result<Vec<aspis_core::field::QM31>, StateOnlyMaskBuildError> {
        self.derive_pool_v1_zero_factor_d(
            LegacyHashFn(hash),
            context,
            PINNED_POOL_V1_PRIVATE_TRANSFER_HIDING_LAYOUT_FACTOR_FINGERPRINT,
            pool_v1_private_transfer_copy_active_row_masks_compiled_v1(),
        )
    }

    pub fn derive_pool_v1_withdrawal_zero_factor_d(
        &self,
        hash: HashFn,
        context: StateOnlyHidingContext,
    ) -> Result<Vec<aspis_core::field::QM31>, StateOnlyMaskBuildError> {
        self.derive_pool_v1_zero_factor_d(
            LegacyHashFn(hash),
            context,
            PINNED_POOL_V1_WITHDRAWAL_HIDING_LAYOUT_FACTOR_FINGERPRINT,
            pool_v1_withdrawal_copy_active_row_masks_compiled_v1(),
        )
    }

    pub fn derive_pool_v1_pair_forest_zero_factor_d(
        &self,
        hash: HashFn,
        context: StateOnlyHidingContext,
    ) -> Result<Vec<aspis_core::field::QM31>, StateOnlyMaskBuildError> {
        // pv-hashfn shell: the body is `derive_pool_v1_pair_forest_zero_factor_d_with_digest`.
        self.derive_pool_v1_pair_forest_zero_factor_d_with_digest(LegacyHashFn(hash), context)
    }

    /// pv-hashfn: `derive_pool_v1_pair_forest_zero_factor_d` with the hash as a `Digest32`
    /// value (the former body, unchanged apart from that parameter).
    pub fn derive_pool_v1_pair_forest_zero_factor_d_with_digest<H: Digest32>(
        &self,
        hash: H,
        context: StateOnlyHidingContext,
    ) -> Result<Vec<aspis_core::field::QM31>, StateOnlyMaskBuildError> {
        let active_masks = pool_v1_pair_forest_copy_active_row_masks_v1()
            .map_err(|_| StateOnlyMaskBuildError::Layout)?;
        self.derive_pool_v1_zero_factor_d(
            hash,
            context,
            PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1,
            &active_masks,
        )
    }

    /// Deterministically expand the reserved attempt's field-mask domain into
    /// the two independent 35-QM31 logical source words `(X,F)`. This method
    /// exists only on the post-reservation typestate, so neither source word
    /// can be generated under an unburned public attempt nonce.
    pub fn derive_profile21_source_masks(
        &self,
        hash: HashFn,
        context: StateOnlyHidingContext,
    ) -> Result<
        ([aspis_core::field::QM31; 35], [aspis_core::field::QM31; 35]),
        StateOnlyMaskBuildError,
    > {
        if context.mask_nonce != self.mask_nonce {
            return Err(StateOnlyMaskBuildError::Layout);
        }
        let attempt_binding = profile21_attempt_binding(hash, &self.precommit_binding, context);
        let mut expander = Profile21SourceExpander::new(
            LegacyHashFn(hash),
            hash(&[
                PROFILE21_SOURCE_SEED_DOMAIN,
                &attempt_binding,
                self.source_mask_seed.as_ref(),
            ]),
        );
        let mut x = [aspis_core::field::QM31::ZERO; 35];
        let mut f = [aspis_core::field::QM31::ZERO; 35];
        for value in x.iter_mut().chain(f.iter_mut()) {
            *value = expander.qm31()?;
        }
        Ok((x, f))
    }
}

/// pv-hashfn: the hash is a `Digest32` type parameter (was the pointer `HashFn`); the
/// callers that hold a pointer pass `LegacyHashFn(pointer)`, whose `digest` is that call.
struct Profile21SourceExpander<H: Digest32> {
    hash: H,
    seed: Zeroizing<[u8; 32]>,
    counter: u64,
    block: [u8; 32],
    word: usize,
}

impl<H: Digest32> Profile21SourceExpander<H> {
    fn new(hash: H, seed: [u8; 32]) -> Self {
        Self {
            hash,
            seed: Zeroizing::new(seed),
            counter: 0,
            block: [0; 32],
            word: 8,
        }
    }

    #[cfg_attr(kani, kani::requires(self.word <= 8))]
    #[cfg_attr(kani, kani::requires(crate::kani_hash_is_host(&self.hash)))]
    #[cfg_attr(kani, kani::requires(crate::prover_commit_oracle::expander_domain(
        b"aspis:state-only:profile21:source-expand:v1", *self.seed, self.counter, self.word)))]
    #[cfg_attr(kani, kani::modifies(&mut self.counter, &mut self.block, &mut self.word))]
    #[cfg_attr(kani, kani::ensures(|result| crate::prover_commit_reference::next_matches(
        b"aspis:state-only:profile21:source-expand:v1",
        crate::prover_commit_reference::State { seed: old(*self.seed), counter: old(self.counter), block: old(self.block), word: old(self.word) },
        *result,
        crate::prover_commit_reference::State { seed: *self.seed, counter: self.counter, block: self.block, word: self.word })))]
    fn next_word(&mut self) -> u32 {
        if self.word == 8 {
            let hash = self.hash;
            let seed: [u8; 32] = *self.seed;
            let counter = self.counter;
            self.block = profile21_source_expander_block(hash, seed, counter);
            self.counter = self.counter.wrapping_add(1);
            self.word = 0;
        }
        let start = 4 * self.word;
        self.word += 1;
        u32::from_le_bytes(self.block[start..start + 4].try_into().unwrap())
    }

    fn m31(&mut self) -> Result<aspis_core::field::M31, StateOnlyMaskBuildError> {
        for _ in 0..16 {
            let candidate = self.next_word() & 0x7fff_ffff;
            if candidate < aspis_core::field::P {
                return Ok(aspis_core::field::M31(candidate));
            }
        }
        Err(StateOnlyMaskBuildError::MaskSampleExhausted)
    }

    fn qm31(&mut self) -> Result<aspis_core::field::QM31, StateOnlyMaskBuildError> {
        Ok(aspis_core::field::QM31 {
            c0: aspis_core::field::CM31::new(self.m31()?, self.m31()?),
            c1: aspis_core::field::CM31::new(self.m31()?, self.m31()?),
        })
    }
}

impl<H: Digest32> Drop for Profile21SourceExpander<H> {
    fn drop(&mut self) {
        // pv-r3b: the body is the named function below.
        clear_profile21_source_expander(self);
    }
}

/// pv-r3b: body of `<Profile21SourceExpander<H> as Drop>::drop`, statement
/// for statement; called only from that `drop`. (The seed is a `Zeroizing`
/// field and is cleared by its own drop, as before.)
fn clear_profile21_source_expander<H: Digest32>(expander: &mut Profile21SourceExpander<H>) {
    expander.block.zeroize();
    expander.counter.zeroize();
    expander.word.zeroize();
}

/// Canonical public binding shared by every field-mask and private-leaf
/// derivation in one profile-21 attempt.
pub fn profile21_attempt_binding(
    hash: HashFn,
    precommit_binding: &[u8; 32],
    context: StateOnlyHidingContext,
) -> [u8; 32] {
    hash(&[
        PROFILE21_ATTEMPT_BINDING_DOMAIN,
        precommit_binding,
        &context.encode(),
        &PINNED_MASKED_SWITCH_UNIVERSAL_CODE_BASIS_FINGERPRINT.to_le_bytes(),
    ])
}

/// Canonical profile-22 salt binding.  It deliberately has no source-code or
/// switch-basis input because profile 22 is the ordinary width-28 protocol.
pub fn profile22_private_attempt_binding(
    hash: HashFn,
    precommit_binding: &[u8; 32],
    context: StateOnlyHidingContext,
) -> [u8; 32] {
    hash(&[
        PROFILE22_PRIVATE_ATTEMPT_BINDING_DOMAIN,
        precommit_binding,
        &context.encode(),
        PROFILE22_PRIVATE_WIRE_DESCRIPTOR,
    ])
}

pub fn spend_private_attempt_binding(
    hash: HashFn,
    precommit_binding: &[u8; 32],
    context: StateOnlyHidingContext,
) -> [u8; 32] {
    hash(&[
        SPEND_PRIVATE_ATTEMPT_BINDING_DOMAIN,
        precommit_binding,
        &context.encode(),
        SPEND_PRIVATE_WIRE_DESCRIPTOR,
    ])
}

pub fn pool_v1_private_attempt_binding(
    hash: HashFn,
    precommit_binding: &[u8; 32],
    context: StateOnlyHidingContext,
) -> [u8; 32] {
    // pv-hashfn shell: the body is `pool_v1_private_attempt_binding_with_digest`.
    pool_v1_private_attempt_binding_with_digest(LegacyHashFn(hash), precommit_binding, context)
}

/// pv-hashfn: `pool_v1_private_attempt_binding` with the hash as a `Digest32` value (the
/// former body, unchanged apart from that parameter).
pub fn pool_v1_private_attempt_binding_with_digest<H: Digest32>(
    hash: H,
    precommit_binding: &[u8; 32],
    context: StateOnlyHidingContext,
) -> [u8; 32] {
    hash.digest(&[
        POOL_V1_PRIVATE_ATTEMPT_BINDING_DOMAIN,
        precommit_binding,
        &context.encode(),
        POOL_V1_PRIVATE_WIRE_DESCRIPTOR,
    ])
}

/// pv-r4n: the file-system primitives of the nonce ledger. The ledger logic
/// (`NonceLedger`, `reservation_name`) is written against this trait and
/// contains no file-system, I/O or path item itself; the one implementation
/// used by the wallet is `StdFs`, each method of which is one standard-library
/// call or a fixed straight-line sequence of them. What each primitive is
/// assumed to do is written out in
/// evidence/pv-aspis-r4n-20261115/notes/01-nonce-ledger-boundary.md.
pub trait NonceLedgerFs {
    /// An open, writable record file.
    type File;
    /// The error value of a failed primitive, returned to the caller as it is.
    type Error;
    /// The diagnostic kind of an error, retained by `NonceLedger::last_error`.
    type ErrorKind: Copy;

    /// Creates the ledger directory and its missing parents.
    fn create_dir_all(&mut self) -> Result<(), Self::Error>;
    /// Whether the ledger path is a directory.
    fn is_dir(&mut self) -> Result<bool, Self::Error>;
    /// The error value for a ledger path that is not a directory.
    fn not_a_directory(message: &'static str) -> Self::Error;
    /// Creates the record file `name` in the ledger directory for writing,
    /// failing if an entry of that name exists (`mode`: unix permission bits).
    fn create_new(
        &mut self,
        name: &[u8; RESERVATION_NAME_LEN],
        mode: u32,
    ) -> Result<Self::File, Self::Error>;
    /// Appends all of `bytes` to the record file.
    fn write_all(&mut self, file: &mut Self::File, bytes: &[u8]) -> Result<(), Self::Error>;
    /// Makes the record file's contents durable.
    fn sync_file(&mut self, file: &Self::File) -> Result<(), Self::Error>;
    /// Makes the ledger directory's entries durable.
    fn sync_dir(&mut self) -> Result<(), Self::Error>;
    /// The kind of an error.
    fn error_kind(error: &Self::Error) -> Self::ErrorKind;
    /// Whether `error` says that the entry to be created exists already.
    fn already_exists(error: &Self::Error) -> bool;
}

/// pv-r4n: length of a record file name: 64 lower-case hex digits and ".burn".
pub const RESERVATION_NAME_LEN: usize = 69;
const RESERVATION_SUFFIX: [u8; 5] = *b".burn";
const RESERVATION_FILE_MODE: u32 = 0o600;
const NOT_A_DIRECTORY_MESSAGE: &str = "mask nonce ledger path is not a directory";

/// pv-r4n: the record file name of a nonce, as bytes: the lower-case
/// two-digit hex of SHA-256(`ATTEMPT_RESERVATION_DOMAIN` || nonce), byte by
/// byte in order, then ".burn". The fixed-input SHA-256 below is translated;
/// no third-party hasher is reached on this path. Public data only. The name is the former `reservation_path`'s file name (differential
/// test `pv_r4n_names_match_pin`, and the golden names of
/// `pv_rw_a_reservation_path_matches_pin_body`).
fn reservation_name(mask_nonce: &[u8; 32]) -> [u8; RESERVATION_NAME_LEN] {
    // The nonce is burned globally within this wallet ledger, even if a
    // caller tries to reuse it under a different statement digest.
    let digest = reservation_digest(mask_nonce);
    reservation_name_of_digest(&digest)
}

/// SHA-256 of the fixed domain followed by the public 32-byte nonce.
/// Padding occupies exactly two blocks for this domain; no attempt secret enters here.
fn reservation_digest(mask_nonce: &[u8; 32]) -> [u8; 32] {
    let mut padded = [0u8; 128];
    let domain = RESERVATION_DOMAIN_BYTES;
    let mut i = 0;
    while i < domain.len() {
        padded[i] = domain[i];
        i += 1;
    }
    let mut j = 0;
    while j < 32 {
        padded[i + j] = mask_nonce[j];
        j += 1;
    }
    let len = i + 32;
    padded[len] = 0x80;
    let bits = (len as u64 * 8).to_be_bytes();
    let mut k = 0;
    while k < 8 {
        padded[120 + k] = bits[k];
        k += 1;
    }
    reservation_sha256_blocks(&padded)
}

// SHA-256 round constants and initial state, confined to the public ledger name.
const RESERVATION_SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

fn reservation_sha256_blocks(padded: &[u8; 128]) -> [u8; 32] {
    let mut state = [0x6a09e667u32, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
    let mut block = 0;
    while block < 2 {
        reservation_sha256_compress(&mut state, padded, block * 64);
        block += 1;
    }
    let mut digest = [0u8; 32];
    let mut i = 0;
    while i < 8 {
        let bytes = state[i].to_be_bytes();
        let mut j = 0;
        while j < 4 {
            digest[4 * i + j] = bytes[j];
            j += 1;
        }
        i += 1;
    }
    digest
}

fn reservation_sha256_compress(state: &mut [u32; 8], padded: &[u8; 128], offset: usize) {
    let mut words = [0u32; 64];
    let mut i = 0;
    while i < 16 {
        let pos = offset + 4 * i;
        words[i] = u32::from_be_bytes([padded[pos], padded[pos + 1], padded[pos + 2], padded[pos + 3]]);
        i += 1;
    }
    while i < 64 {
        let x = words[i - 15];
        let y = words[i - 2];
        let s0 = ((x >> 7u32) | (x << 25u32)) ^ ((x >> 18u32) | (x << 14u32)) ^ (x >> 3u32);
        let s1 = ((y >> 17u32) | (y << 15u32)) ^ ((y >> 19u32) | (y << 13u32)) ^ (y >> 10u32);
        words[i] = words[i - 16].wrapping_add(s0).wrapping_add(words[i - 7]).wrapping_add(s1);
        i += 1;
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    i = 0;
    while i < 64 {
        let s1 = ((e >> 6u32) | (e << 26u32)) ^ ((e >> 11u32) | (e << 21u32)) ^ ((e >> 25u32) | (e << 7u32));
        let ch = (e & f) ^ ((!e) & g);
        let t1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(RESERVATION_SHA256_K[i]).wrapping_add(words[i]);
        let s0 = ((a >> 2u32) | (a << 30u32)) ^ ((a >> 13u32) | (a << 19u32)) ^ ((a >> 22u32) | (a << 10u32));
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);
        h = g; g = f; f = e; e = d.wrapping_add(t1);
        d = c; c = b; b = a; a = t1.wrapping_add(t2);
        i += 1;
    }
    state[0] = state[0].wrapping_add(a);
    state[1] = state[1].wrapping_add(b);
    state[2] = state[2].wrapping_add(c);
    state[3] = state[3].wrapping_add(d);
    state[4] = state[4].wrapping_add(e);
    state[5] = state[5].wrapping_add(f);
    state[6] = state[6].wrapping_add(g);
    state[7] = state[7].wrapping_add(h);
}

/// pv-r4n: 64 lower-case hex digits of the digest, then ".burn".
fn reservation_name_of_digest(digest: &[u8; 32]) -> [u8; RESERVATION_NAME_LEN] {
    let mut name = [0u8; RESERVATION_NAME_LEN];
    let mut index = 0;
    while index < 32 {
        let byte = digest[index];
        name[2 * index] = LOWER_HEX_DIGITS[usize::from(byte >> 4u32)];
        name[2 * index + 1] = LOWER_HEX_DIGITS[usize::from(byte & 0x0f)];
        index += 1;
    }
    let mut tail = 0;
    while tail < 5 {
        name[64 + tail] = RESERVATION_SUFFIX[tail];
        tail += 1;
    }
    name
}

/// Append-only nonce ledger over the file-system primitives `F`.
/// `create_new` is the concurrency linearization point; file and directory
/// sync make a successful reservation durable before mask derivation. Any
/// I/O error is fail-closed through the boolean trait and is retained for
/// diagnostics.
pub struct NonceLedger<F: NonceLedgerFs> {
    fs: F,
    last_error: Option<F::ErrorKind>,
}

/// Append-only filesystem-backed nonce ledger: `NonceLedger` over the
/// standard library's file system.
pub type DurableStateOnlyMaskNonceStore = NonceLedger<StdFs>;

impl<F: NonceLedgerFs> NonceLedger<F> {
    pub fn open<D: NonceLedgerDirectory<F, F::Error>>(mut directory: D) -> Result<Self, F::Error> {
        match directory.create() {
            Ok(()) => {}
            Err(error) => return Err(error),
        }
        let is_dir = match directory.directory_status() {
            Ok(is_dir) => is_dir,
            Err(error) => return Err(error),
        };
        if !is_dir {
            return Err(F::not_a_directory(NOT_A_DIRECTORY_MESSAGE));
        }
        Ok(NonceLedger { fs: directory.into_fs(), last_error: None })
    }

    /// pv-r4n: the body of the former `open`, on the primitives.
    pub fn open_in(mut fs: F) -> Result<Self, F::Error> {
        match fs.create_dir_all() {
            Ok(()) => {}
            Err(error) => return Err(error),
        }
        let is_dir = match fs.is_dir() {
            Ok(is_dir) => is_dir,
            Err(error) => return Err(error),
        };
        if !is_dir {
            return Err(F::not_a_directory(NOT_A_DIRECTORY_MESSAGE));
        }
        Ok(Self {
            fs,
            last_error: None,
        })
    }

    pub fn last_error(&self) -> Option<F::ErrorKind> {
        self.last_error
    }

    pub fn reserve_fallible(
        &mut self,
        statement_digest: [u8; 32],
        mask_nonce: [u8; 32],
    ) -> Result<bool, F::Error> {
        self.last_error = None;
        let name = reservation_name(&mask_nonce);
        let mut file = match self.fs.create_new(&name, RESERVATION_FILE_MODE) {
            Ok(file) => file,
            Err(error) => {
                if F::already_exists(&error) {
                    return Ok(false);
                }
                return Err(error);
            }
        };

        // A partially written file is still a burned nonce. Never remove it
        // on failure.
        match self.fs.write_all(&mut file, RESERVATION_MAGIC) {
            Ok(()) => {}
            Err(error) => return Err(error),
        }
        match self.fs.write_all(&mut file, &statement_digest) {
            Ok(()) => {}
            Err(error) => return Err(error),
        }
        match self.fs.write_all(&mut file, &mask_nonce) {
            Ok(()) => {}
            Err(error) => return Err(error),
        }
        match self.fs.sync_file(&file) {
            Ok(()) => {}
            Err(error) => return Err(error),
        }
        match self.fs.sync_dir() {
            Ok(()) => {}
            Err(error) => return Err(error),
        }
        Ok(true)
    }
}

impl<F: NonceLedgerFs> StateOnlyMaskNonceStore for NonceLedger<F> {
    fn reserve(&mut self, statement_digest: [u8; 32], mask_nonce: [u8; 32]) -> bool {
        match self.reserve_fallible(statement_digest, mask_nonce) {
            Ok(reserved) => reserved,
            Err(error) => {
                self.last_error = Some(F::error_kind(&error));
                false
            }
        }
    }
}

/// Opening primitives retain the original three evaluations of AsRef<Path>:
/// create, metadata, then path ownership, with no evaluation after an error.
pub trait NonceLedgerDirectory<F, E> {
    fn create(&mut self) -> Result<(), E>;
    fn directory_status(&mut self) -> Result<bool, E>;
    fn into_fs(self) -> F;
}

// pv-r4n BOUNDARY BEGIN: everything from here to BOUNDARY END is outside the
// translation. Each function is one standard-library call or a fixed
// straight-line sequence of them.

/// pv-r4n: the standard library's file system, rooted at the ledger directory.
pub struct StdFs {
    directory: PathBuf,
}

impl NonceLedgerFs for StdFs {
    type File = File;
    type Error = io::Error;
    type ErrorKind = io::ErrorKind;

    fn create_dir_all(&mut self) -> io::Result<()> {
        fs::create_dir_all(&self.directory)
    }

    fn is_dir(&mut self) -> io::Result<bool> {
        Ok(fs::metadata(&self.directory)?.is_dir())
    }

    fn not_a_directory(message: &'static str) -> io::Error {
        io::Error::new(io::ErrorKind::NotADirectory, message)
    }

    fn create_new(&mut self, name: &[u8; RESERVATION_NAME_LEN], mode: u32) -> io::Result<File> {
        let path = self.directory.join(&*String::from_utf8_lossy(name));
        let mut options = OpenOptions::new();
        options.write(true).create_new(true);
        #[cfg(unix)]
        options.mode(mode);
        #[cfg(not(unix))]
        let _ = mode;
        options.open(path)
    }

    fn write_all(&mut self, file: &mut File, bytes: &[u8]) -> io::Result<()> {
        file.write_all(bytes)
    }

    fn sync_file(&mut self, file: &File) -> io::Result<()> {
        file.sync_all()
    }

    #[cfg(unix)]
    fn sync_dir(&mut self) -> io::Result<()> {
        File::open(&self.directory)?.sync_all()
    }

    #[cfg(not(unix))]
    fn sync_dir(&mut self) -> io::Result<()> {
        // `create_new` remains atomic. Platforms without directory-fsync support
        // must place this ledger on a storage layer whose metadata is durable.
        Ok(())
    }

    fn error_kind(error: &io::Error) -> io::ErrorKind {
        error.kind()
    }

    fn already_exists(error: &io::Error) -> bool {
        error.kind() == io::ErrorKind::AlreadyExists
    }
}

impl<P: AsRef<Path>> NonceLedgerDirectory<StdFs, io::Error> for P {
    fn create(&mut self) -> io::Result<()> {
        fs::create_dir_all(self.as_ref())
    }

    fn directory_status(&mut self) -> io::Result<bool> {
        Ok(fs::metadata(self.as_ref())?.is_dir())
    }

    fn into_fs(self) -> StdFs {
        StdFs { directory: self.as_ref().to_path_buf() }
    }
}

// pv-r4n BOUNDARY END

#[cfg(test)]
impl NonceLedger<StdFs> {
    /// pv-r4n (tests only): the path `StdFs::create_new` opens for a nonce.
    fn reservation_path(&self, mask_nonce: &[u8; 32]) -> PathBuf {
        self.fs
            .directory
            .join(&*String::from_utf8_lossy(&reservation_name(mask_nonce)))
    }

    /// Pin body of `reservation_path` (4bb3b3f), kept only for the
    /// rewrite-equivalence test. (pv-r4n: `self.directory` is now
    /// `self.fs.directory`; nothing else changed.)
    fn reservation_path_pin(&self, mask_nonce: &[u8; 32]) -> PathBuf {
        let mut hasher = Sha256::new();
        hasher.update(ATTEMPT_RESERVATION_DOMAIN);
        hasher.update(mask_nonce);
        let digest: [u8; 32] = hasher.finalize().into();
        let mut name = String::with_capacity(69);
        for byte in digest {
            use std::fmt::Write as _;
            write!(&mut name, "{byte:02x}").expect("writing to String cannot fail");
        }
        name.push_str(".burn");
        self.fs.directory.join(name)
    }
}

// pv-r3b PIN BLOCK BEGIN (evidence/pv-aspis-r3b-20261114/host/mkpins.py, from 4bb3b3f; not edited by hand)
// Old bodies at 4bb3b3f, cut by script; only the identifiers listed in mkpins.py are renamed and the Kani
// contract attributes removed. Still shared with the code under test: ReservedStateOnlyAttemptSecrets (its
// fields), StateOnlyMaskBuildError, StateOnlyHidingContext (and its encode), QM31/CM31/M31 arithmetic, the
// domain constants and pinned fingerprints, STATE_ONLY_POSEIDON_TRACE_ROWS, Zeroizing/zeroize.

#[cfg(test)]
struct SensitiveQm31VecPin(Vec<aspis_core::field::QM31>);

#[cfg(test)]
impl Drop for SensitiveQm31VecPin {
    fn drop(&mut self) {
        for value in &mut self.0 {
            // SAFETY: the buffer is uniquely owned by this drop guard.
            unsafe { core::ptr::write_volatile(value, aspis_core::field::QM31::ZERO) };
        }
        core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
    }
}

#[cfg(test)]
struct Profile21SourceExpanderPin {
    hash: HashFn,
    seed: Zeroizing<[u8; 32]>,
    counter: u64,
    block: [u8; 32],
    word: usize,
}

#[cfg(test)]
impl Profile21SourceExpanderPin {
    fn new(hash: HashFn, seed: [u8; 32]) -> Self {
        Self {
            hash,
            seed: Zeroizing::new(seed),
            counter: 0,
            block: [0; 32],
            word: 8,
        }
    }

    fn next_word(&mut self) -> u32 {
        if self.word == 8 {
            let hash = self.hash;
            let seed: [u8; 32] = *self.seed;
            let counter = self.counter;
            self.block = profile21_source_expander_block_pin(hash, seed, counter);
            self.counter = self.counter.wrapping_add(1);
            self.word = 0;
        }
        let start = 4 * self.word;
        self.word += 1;
        u32::from_le_bytes(self.block[start..start + 4].try_into().unwrap())
    }

    fn m31(&mut self) -> Result<aspis_core::field::M31, StateOnlyMaskBuildError> {
        for _ in 0..16 {
            let candidate = self.next_word() & 0x7fff_ffff;
            if candidate < aspis_core::field::P {
                return Ok(aspis_core::field::M31(candidate));
            }
        }
        Err(StateOnlyMaskBuildError::MaskSampleExhausted)
    }

    fn qm31(&mut self) -> Result<aspis_core::field::QM31, StateOnlyMaskBuildError> {
        Ok(aspis_core::field::QM31 {
            c0: aspis_core::field::CM31::new(self.m31()?, self.m31()?),
            c1: aspis_core::field::CM31::new(self.m31()?, self.m31()?),
        })
    }
}

#[cfg(test)]
impl Drop for Profile21SourceExpanderPin {
    fn drop(&mut self) {
        self.block.zeroize();
        self.counter.zeroize();
        self.word.zeroize();
    }
}

#[cfg(test)]
pub fn pool_v1_private_attempt_binding_pin(
    hash: HashFn,
    precommit_binding: &[u8; 32],
    context: StateOnlyHidingContext,
) -> [u8; 32] {
    hash(&[
        POOL_V1_PRIVATE_ATTEMPT_BINDING_DOMAIN,
        precommit_binding,
        &context.encode(),
        POOL_V1_PRIVATE_WIRE_DESCRIPTOR,
    ])
}

#[cfg(test)]
fn profile21_source_expander_block_pin(hash: HashFn, seed: [u8;32], counter: u64) -> [u8;32] {
    hash(&[PROFILE21_SOURCE_EXPAND_DOMAIN, &seed, &counter.to_le_bytes()])
}

#[cfg(test)]
impl ReservedStateOnlyAttemptSecrets {
    fn validate_pool_v1_context_pin(
        &self,
        context: StateOnlyHidingContext,
    ) -> Result<(), StateOnlyMaskBuildError> {
        let legacy = context.mask_layout_fingerprint
            == PINNED_POOL_V1_PAYMENT_RELATION_FREE_MASK_FINGERPRINT
            && matches!(
                context.layout_factor_fingerprint,
                PINNED_POOL_V1_PRIVATE_TRANSFER_HIDING_LAYOUT_FACTOR_FINGERPRINT
                    | PINNED_POOL_V1_WITHDRAWAL_HIDING_LAYOUT_FACTOR_FINGERPRINT
            );
        let forest = context.mask_layout_fingerprint
            == PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1
            && context.layout_factor_fingerprint
                == PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1;
        if context != self.reserved_context
            || context.mask_nonce != self.mask_nonce
            || !(legacy || forest)
        {
            return Err(StateOnlyMaskBuildError::Layout);
        }
        Ok(())
    }

    fn derive_pool_v1_zero_factor_d_pin(
        &self,
        hash: HashFn,
        context: StateOnlyHidingContext,
        expected_factor_fingerprint: u64,
        active_masks: &[u16; 64],
    ) -> Result<Vec<aspis_core::field::QM31>, StateOnlyMaskBuildError> {
        self.validate_pool_v1_context_pin(context)?;
        if context.layout_factor_fingerprint != expected_factor_fingerprint {
            return Err(StateOnlyMaskBuildError::Layout);
        }
        let attempt_binding =
            pool_v1_private_attempt_binding_pin(hash, &self.precommit_binding, context);
        let mut expander = Profile21SourceExpanderPin::new(
            hash,
            hash(&[
                POOL_V1_D_SEED_DOMAIN,
                &attempt_binding,
                self.source_mask_seed.as_ref(),
            ]),
        );
        let mut d = SensitiveQm31VecPin(Vec::with_capacity(STATE_ONLY_POSEIDON_TRACE_ROWS));
        for _ in 0..STATE_ONLY_POSEIDON_TRACE_ROWS {
            d.0.push(expander.qm31()?);
        }
        let active: [bool; STATE_ONLY_POSEIDON_TRACE_ROWS] =
            core::array::from_fn(|row| active_masks[row >> 4] & (1 << (row & 15)) != 0);
        let dependent = active
            .iter()
            .position(|is_active| !*is_active)
            .ok_or(StateOnlyMaskBuildError::Layout)?;
        let sum =
            d.0.iter()
                .copied()
                .enumerate()
                .filter(|(row, _)| !active[*row] && *row != dependent)
                .fold(aspis_core::field::QM31::ZERO, |sum, (_, value)| {
                    sum.add(value)
                });
        d.0[dependent] = aspis_core::field::QM31::ZERO.sub(sum);
        Ok(core::mem::take(&mut d.0))
    }
}

// pv-r3b PIN BLOCK END

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::{Arc, Barrier};
    use std::thread;

    fn temporary_ledger(label: &str) -> PathBuf {
        let mut random = [0u8; 16];
        getrandom::fill(&mut random).unwrap();
        let suffix = random
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect::<String>();
        std::env::temp_dir().join(format!("aspis-{label}-{}-{suffix}", std::process::id()))
    }

    fn copy_inactive_sum(
        values: &[aspis_core::field::QM31],
        masks: &[u16; 64],
    ) -> aspis_core::field::QM31 {
        values
            .iter()
            .copied()
            .enumerate()
            .filter(|(row, _)| masks[row >> 4] & (1 << (row & 15)) == 0)
            .fold(aspis_core::field::QM31::ZERO, |sum, (_, value)| {
                sum.add(value)
            })
    }

    #[test]
    fn pool_attempt_typestates_build_masks_and_variant_balanced_d() {
        let transfer_nonce = [0x41; 32];
        let transfer_context =
            StateOnlyHidingContext::pool_v1_private_transfer([0x73; 32], transfer_nonce);
        let transfer_attempt = StateOnlyAttemptSecrets::deterministic_spend_fixture(
            transfer_nonce,
            [0x31; 32],
            [0x51; 32],
        );
        let mut transfer_store =
            crate::state_only_hiding::InMemoryStateOnlyMaskNonceStore::default();
        let (transfer_reserved, _material) = transfer_attempt
            .reserve_and_build_pool_v1_private_transfer_mask_material_v1(
                crate::HOST_HASH,
                [0x21; 32],
                transfer_context,
                &mut transfer_store,
            )
            .unwrap();
        let transfer_salt = transfer_reserved
            .derive_pool_v1_leaf_salt(crate::HOST_HASH, transfer_context, 0x76, 7)
            .unwrap();
        assert_eq!(
            transfer_salt,
            transfer_reserved
                .derive_pool_v1_leaf_salt(crate::HOST_HASH, transfer_context, 0x76, 7)
                .unwrap(),
        );
        assert_ne!(
            transfer_salt,
            transfer_reserved
                .derive_pool_v1_leaf_salt(crate::HOST_HASH, transfer_context, 0x77, 7)
                .unwrap(),
        );
        assert_eq!(
            transfer_reserved
                .derive_pool_v1_leaf_salt(
                    crate::HOST_HASH,
                    StateOnlyHidingContext::pool_v1_withdrawal([0x73; 32], transfer_nonce),
                    0x76,
                    7,
                )
                .unwrap_err(),
            StateOnlyMaskBuildError::Layout,
        );
        assert_eq!(
            transfer_reserved
                .derive_pool_v1_leaf_salt(
                    crate::HOST_HASH,
                    StateOnlyHidingContext::pool_v1_private_transfer([0x74; 32], transfer_nonce,),
                    0x76,
                    7,
                )
                .unwrap_err(),
            StateOnlyMaskBuildError::Layout,
        );
        assert_eq!(
            transfer_reserved
                .derive_pool_v1_leaf_salt(
                    crate::HOST_HASH,
                    StateOnlyHidingContext::atomic_spend_v3([0x73; 32], transfer_nonce),
                    0x76,
                    7,
                )
                .unwrap_err(),
            StateOnlyMaskBuildError::Layout,
        );
        let transfer_d = transfer_reserved
            .derive_pool_v1_private_transfer_zero_factor_d(crate::HOST_HASH, transfer_context)
            .unwrap();
        assert_eq!(transfer_d.len(), STATE_ONLY_POSEIDON_TRACE_ROWS);
        assert_eq!(
            copy_inactive_sum(
                &transfer_d,
                pool_v1_private_transfer_copy_active_row_masks_compiled_v1(),
            ),
            aspis_core::field::QM31::ZERO,
        );
        assert_eq!(
            transfer_reserved
                .derive_pool_v1_withdrawal_zero_factor_d(crate::HOST_HASH, transfer_context)
                .unwrap_err(),
            StateOnlyMaskBuildError::Layout,
        );

        let withdrawal_nonce = [0x42; 32];
        let withdrawal_context =
            StateOnlyHidingContext::pool_v1_withdrawal([0x73; 32], withdrawal_nonce);
        let withdrawal_attempt = StateOnlyAttemptSecrets::deterministic_spend_fixture(
            withdrawal_nonce,
            [0x32; 32],
            [0x52; 32],
        );
        let mut withdrawal_store =
            crate::state_only_hiding::InMemoryStateOnlyMaskNonceStore::default();
        let (withdrawal_reserved, _material) = withdrawal_attempt
            .reserve_and_build_pool_v1_withdrawal_mask_material_v1(
                crate::HOST_HASH,
                [0x22; 32],
                withdrawal_context,
                &mut withdrawal_store,
            )
            .unwrap();
        assert!(withdrawal_reserved
            .derive_pool_v1_leaf_salt(crate::HOST_HASH, withdrawal_context, 0x76, 7)
            .is_ok());
        let withdrawal_d = withdrawal_reserved
            .derive_pool_v1_withdrawal_zero_factor_d(crate::HOST_HASH, withdrawal_context)
            .unwrap();
        assert_eq!(withdrawal_d.len(), STATE_ONLY_POSEIDON_TRACE_ROWS);
        assert_eq!(
            copy_inactive_sum(
                &withdrawal_d,
                pool_v1_withdrawal_copy_active_row_masks_compiled_v1(),
            ),
            aspis_core::field::QM31::ZERO,
        );

        let forest_nonce = [0x48; 32];
        let forest_context =
            StateOnlyHidingContext::pool_v1_pair_forest_v1([0x73; 32], forest_nonce);
        let forest_attempt = StateOnlyAttemptSecrets::deterministic_spend_fixture(
            forest_nonce,
            [0x38; 32],
            [0x58; 32],
        );
        let mut forest_store = crate::state_only_hiding::InMemoryStateOnlyMaskNonceStore::default();
        let (forest_reserved, _material) = forest_attempt
            .reserve_and_build_pool_v1_pair_forest_mask_material_v1(
                crate::HOST_HASH,
                [0x28; 32],
                forest_context,
                &mut forest_store,
            )
            .unwrap();
        assert!(forest_reserved
            .derive_pool_v1_leaf_salt(crate::HOST_HASH, forest_context, 0x76, 7)
            .is_ok());
        let forest_d = forest_reserved
            .derive_pool_v1_pair_forest_zero_factor_d(crate::HOST_HASH, forest_context)
            .unwrap();
        let forest_active = pool_v1_pair_forest_copy_active_row_masks_v1().unwrap();
        assert_eq!(forest_d.len(), STATE_ONLY_POSEIDON_TRACE_ROWS);
        assert_eq!(
            copy_inactive_sum(&forest_d, &forest_active),
            aspis_core::field::QM31::ZERO,
        );
        assert_eq!(
            forest_reserved
                .derive_pool_v1_private_transfer_zero_factor_d(crate::HOST_HASH, forest_context)
                .unwrap_err(),
            StateOnlyMaskBuildError::Layout,
        );
        assert_ne!(transfer_d, withdrawal_d);
        assert_ne!(transfer_d, forest_d);
    }

    #[test]
    fn os_attempt_separates_field_and_leaf_domains() {
        let attempt = StateOnlyAttemptSecrets::generate().unwrap();
        let nonce = attempt.mask_nonce();
        assert_ne!(nonce, [0; 32]);
        let context = StateOnlyHidingContext::atomic_v3([0x11; 32], nonce);
        let mut store = crate::state_only_hiding::InMemoryStateOnlyMaskNonceStore::default();
        let (attempt, _material) = attempt
            .reserve_and_build_atomic_mask_material_v3(
                crate::HOST_HASH,
                [0x21; 32],
                context,
                &mut store,
            )
            .unwrap();
        let a = attempt
            .derive_profile21_leaf_salt(crate::HOST_HASH, context, 1, 7)
            .unwrap();
        let b = attempt
            .derive_profile21_leaf_salt(crate::HOST_HASH, context, 2, 7)
            .unwrap();
        let c = attempt
            .derive_profile21_leaf_salt(crate::HOST_HASH, context, 1, 8)
            .unwrap();
        let profile22 = attempt
            .derive_profile22_leaf_salt(crate::HOST_HASH, context, 1, 7)
            .unwrap();
        assert_ne!(a, b);
        assert_ne!(a, c);
        assert_ne!(b, c);
        assert_ne!(a, profile22);
        let (x, f) = attempt
            .derive_profile21_source_masks(crate::HOST_HASH, context)
            .unwrap();
        let (x_again, f_again) = attempt
            .derive_profile21_source_masks(crate::HOST_HASH, context)
            .unwrap();
        assert_eq!(x, x_again);
        assert_eq!(f, f_again);
        assert_ne!(x, f);
        assert!(x
            .iter()
            .all(|value| *value != aspis_core::field::QM31::ZERO));

        let wrong_context = StateOnlyHidingContext::atomic_v3([0x11; 32], [0x99; 32]);
        assert_eq!(
            attempt
                .derive_profile21_leaf_salt(crate::HOST_HASH, wrong_context, 1, 7)
                .unwrap_err(),
            StateOnlyMaskBuildError::Layout
        );
    }

    #[test]
    fn durable_ledger_burns_nonce_across_reopen_and_statements() {
        let directory = temporary_ledger("nonce-reopen");
        let nonce = [0xa5; 32];
        let mut first = DurableStateOnlyMaskNonceStore::open(&directory).unwrap();
        assert!(first.reserve([1; 32], nonce));
        assert_eq!(first.last_error(), None);
        drop(first);

        let mut reopened = DurableStateOnlyMaskNonceStore::open(&directory).unwrap();
        assert!(!reopened.reserve([1; 32], nonce));
        assert!(!reopened.reserve([2; 32], nonce));
        assert_eq!(reopened.last_error(), None);
        fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn concurrent_reservation_has_exactly_one_winner() {
        let directory = temporary_ledger("nonce-race");
        fs::create_dir_all(&directory).unwrap();
        let barrier = Arc::new(Barrier::new(3));
        let mut handles = Vec::new();
        for statement in [[3u8; 32], [4u8; 32]] {
            let directory = directory.clone();
            let barrier = Arc::clone(&barrier);
            handles.push(thread::spawn(move || {
                let mut store = DurableStateOnlyMaskNonceStore::open(directory).unwrap();
                barrier.wait();
                store.reserve(statement, [0x7b; 32])
            }));
        }
        barrier.wait();
        let winners = handles
            .into_iter()
            .map(|handle| handle.join().unwrap())
            .filter(|won| *won)
            .count();
        assert_eq!(winners, 1);
        fs::remove_dir_all(directory).unwrap();
    }

    /// pv-rw-a: host hash with the top bit forced on in words 0..3 of every
    /// output, so the rejection-sampling retry path is exercised.
    fn pv_rw_a_partly_rejecting_hash(inputs: &[&[u8]]) -> [u8; 32] {
        let mut out = crate::HOST_HASH(inputs);
        for word in 0..3 {
            out[4 * word + 3] |= 0x80;
            out[4 * word] |= 0xff;
            out[4 * word + 1] |= 0xff;
            out[4 * word + 2] |= 0xff;
        }
        out
    }

    /// pv-rw-a: every 31-bit candidate equals P, so sampling is exhausted.
    fn pv_rw_a_rejecting_hash(_inputs: &[&[u8]]) -> [u8; 32] {
        [0xff; 32]
    }

    #[test]
    fn pv_rw_a_zero_factor_d_matches_pin_body() {
        let hashes: [HashFn; 3] = [
            crate::HOST_HASH,
            pv_rw_a_partly_rejecting_hash,
            pv_rw_a_rejecting_hash,
        ];
        let forest_masks = pool_v1_pair_forest_copy_active_row_masks_v1().unwrap();
        for trial in 0..24u8 {
            let mut seeds = [0u8; 96];
            getrandom::fill(&mut seeds).unwrap();
            let mut nonce = [0u8; 32];
            nonce.copy_from_slice(&seeds[..32]);
            nonce[0] |= 1;
            let mut field = [0u8; 32];
            field.copy_from_slice(&seeds[32..64]);
            field[0] |= 1;
            let mut leaf = [0u8; 32];
            leaf.copy_from_slice(&seeds[64..]);
            leaf[0] |= 1;
            let variant = trial % 3;
            let context = match variant {
                0 => StateOnlyHidingContext::pool_v1_private_transfer([0x73; 32], nonce),
                1 => StateOnlyHidingContext::pool_v1_withdrawal([0x73; 32], nonce),
                _ => StateOnlyHidingContext::pool_v1_pair_forest_v1([0x73; 32], nonce),
            };
            let attempt = StateOnlyAttemptSecrets::deterministic_spend_fixture(nonce, field, leaf);
            let mut store = crate::state_only_hiding::InMemoryStateOnlyMaskNonceStore::default();
            let reserved = match variant {
                0 => {
                    attempt
                        .reserve_and_build_pool_v1_private_transfer_mask_material_v1(
                            crate::HOST_HASH,
                            [trial; 32],
                            context,
                            &mut store,
                        )
                        .unwrap()
                        .0
                }
                1 => {
                    attempt
                        .reserve_and_build_pool_v1_withdrawal_mask_material_v1(
                            crate::HOST_HASH,
                            [trial; 32],
                            context,
                            &mut store,
                        )
                        .unwrap()
                        .0
                }
                _ => {
                    attempt
                        .reserve_and_build_pool_v1_pair_forest_mask_material_v1(
                            crate::HOST_HASH,
                            [trial; 32],
                            context,
                            &mut store,
                        )
                        .unwrap()
                        .0
                }
            };
            let mut random_masks = [0u16; 64];
            let mut mask_bytes = [0u8; 128];
            getrandom::fill(&mut mask_bytes).unwrap();
            for (index, mask) in random_masks.iter_mut().enumerate() {
                *mask = u16::from_le_bytes([mask_bytes[2 * index], mask_bytes[2 * index + 1]]);
            }
            let fingerprints = [
                PINNED_POOL_V1_PRIVATE_TRANSFER_HIDING_LAYOUT_FACTOR_FINGERPRINT,
                PINNED_POOL_V1_WITHDRAWAL_HIDING_LAYOUT_FACTOR_FINGERPRINT,
                PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1,
            ];
            let mask_sets: [&[u16; 64]; 6] = [
                pool_v1_private_transfer_copy_active_row_masks_compiled_v1(),
                pool_v1_withdrawal_copy_active_row_masks_compiled_v1(),
                &forest_masks,
                &random_masks,
                &[0xffff; 64],
                &[0; 64],
            ];
            for hash in hashes {
                for fingerprint in fingerprints {
                    for masks in mask_sets {
                        assert_eq!(
                            reserved.derive_pool_v1_zero_factor_d(LegacyHashFn(hash), context, fingerprint, masks),
                            reserved.derive_pool_v1_zero_factor_d_pin(
                                hash,
                                context,
                                fingerprint,
                                masks
                            ),
                        );
                    }
                }
                // A context other than the reserved one is rejected identically.
                let other = StateOnlyHidingContext::pool_v1_private_transfer([0x74; 32], nonce);
                assert_eq!(
                    reserved.derive_pool_v1_zero_factor_d(LegacyHashFn(hash), other, fingerprints[0], mask_sets[0]),
                    reserved.derive_pool_v1_zero_factor_d_pin(
                        hash,
                        other,
                        fingerprints[0],
                        mask_sets[0]
                    ),
                );
            }
        }
    }

    /// pv-r3b: the two shift respellings against the bodies they replace:
    /// every byte; the three compiled layouts, edge masks and random masks.
    #[test]
    fn pv_r3b_shift_spellings_match_pin_bodies() {
        for byte in 0..=255u8 {
            let mut name = String::new();
            let mut name_pin = String::new();
            push_lower_hex_byte(&mut name, byte);
            push_lower_hex_byte_pin(&mut name_pin, byte);
            assert_eq!(name, name_pin);
            assert_eq!(name, format!("{byte:02x}"));
        }
        let mut masks: Vec<[u16; 64]> = vec![
            *pool_v1_private_transfer_copy_active_row_masks_compiled_v1(),
            *pool_v1_withdrawal_copy_active_row_masks_compiled_v1(),
            pool_v1_pair_forest_copy_active_row_masks_v1().unwrap(),
            [0; 64],
            [0xffff; 64],
            [0x8000; 64],
            [0x0001; 64],
            [0x5555; 64],
        ];
        for bit in 0..16 {
            let mut one = [0u16; 64];
            one[bit * 4] = 1 << bit;
            masks.push(one);
        }
        for _ in 0..256 {
            let mut bytes = [0u8; 128];
            getrandom::fill(&mut bytes).unwrap();
            masks.push(core::array::from_fn(|i| u16::from_le_bytes([bytes[2 * i], bytes[2 * i + 1]])));
        }
        for mask in &masks {
            assert_eq!(
                pool_v1_active_rows_from_masks(mask),
                pool_v1_active_rows_from_masks_pin(mask)
            );
        }
    }

    /// pv-r3b: the drop guard's clear against the loop it replaces.
    #[test]
    fn pv_r3b_sensitive_qm31_vec_clear_matches_pin_body() {
        use aspis_core::field::{CM31, M31, P, QM31};
        for case in 0..64usize {
            let mut bytes = [0u8; 64];
            getrandom::fill(&mut bytes).unwrap();
            let len = match case % 4 {
                0 => 0,
                1 => STATE_ONLY_POSEIDON_TRACE_ROWS,
                _ => usize::from(bytes[0]),
            };
            let limb = |i: usize| M31(u32::from_le_bytes([bytes[i % 61], bytes[i % 61 + 1], bytes[i % 61 + 2], bytes[i % 61 + 3]]) % P);
            let values: Vec<QM31> = (0..len)
                .map(|row| QM31 { c0: CM31::new(limb(row), limb(row + 1)), c1: CM31::new(limb(row + 2), M31(P - 1)) })
                .collect();
            let mut new = SensitiveQm31Vec(values.clone());
            let mut pin = values;
            clear_sensitive_qm31_vec(&mut new);
            sensitive_qm31_vec_drop_pin(&mut pin);
            assert_eq!(new.0, pin, "case {case}");
            assert_eq!(new.0.len(), len);
            assert!(new.0.iter().all(|value| *value == QM31::ZERO));

            let mut expander = Profile21SourceExpander::new(LegacyHashFn(crate::HOST_HASH), bytes[..32].try_into().unwrap());
            expander.counter = u64::from_le_bytes(bytes[32..40].try_into().unwrap()) | 1;
            expander.block = bytes[16..48].try_into().unwrap();
            expander.word = 1 + usize::from(bytes[40] % 8);
            let mut expander_pin = Profile21SourceExpanderPin::new(crate::HOST_HASH, bytes[..32].try_into().unwrap());
            expander_pin.counter = expander.counter;
            expander_pin.block = expander.block;
            expander_pin.word = expander.word;
            clear_profile21_source_expander(&mut expander);
            // The old impl's body, statement for statement, on the pin copy.
            expander_pin.block.zeroize();
            expander_pin.counter.zeroize();
            expander_pin.word.zeroize();
            assert_eq!(expander.block, expander_pin.block);
            assert_eq!(expander.counter, expander_pin.counter);
            assert_eq!(expander.word, expander_pin.word);
            assert_eq!(*expander.seed, *expander_pin.seed);
            assert_eq!((expander.block, expander.counter, expander.word), ([0; 32], 0, 0));
            assert_eq!(*expander.seed, <[u8; 32]>::try_from(&bytes[..32]).unwrap());
        }
    }

    /// pv-r3b: the wiring `Drop::drop` -> `clear_*` for the two guards of
    /// this file, against the pinned types' own `Drop` (4bb3b3f). The vector
    /// of `SensitiveQm31Vec` is read through the dealloc probe of `lib.rs`
    /// (its bytes at the moment it is freed); the expander's inline fields are
    /// read from the storage of the dropped value, which is still a live local.
    #[test]
    fn pv_r3b_drop_runs_the_clear_bodies() {
        use aspis_core::field::{CM31, M31, QM31};
        use core::mem::{size_of, ManuallyDrop};
        let _user = crate::pv_r3b_dealloc_probe::USER.lock().unwrap_or_else(|poison| poison.into_inner());
        let values: Vec<QM31> = (0..STATE_ONLY_POSEIDON_TRACE_ROWS)
            .map(|row| QM31 { c0: CM31::new(M31(row as u32 + 1), M31(7)), c1: CM31::new(M31(3), M31(row as u32 + 2)) })
            .collect();
        let len = values.len() * size_of::<QM31>();

        let mut new = ManuallyDrop::new(SensitiveQm31Vec(values.clone()));
        crate::pv_r3b_dealloc_probe::watch(new.0.as_ptr() as *const u8, len);
        // SAFETY: dropped once, not used afterwards.
        unsafe { ManuallyDrop::drop(&mut new) };
        let seen = crate::pv_r3b_dealloc_probe::seen().expect("vector freed by the drop");

        let mut pin = ManuallyDrop::new(SensitiveQm31VecPin(values.clone()));
        crate::pv_r3b_dealloc_probe::watch(pin.0.as_ptr() as *const u8, len);
        // SAFETY: as above.
        unsafe { ManuallyDrop::drop(&mut pin) };
        let seen_pin = crate::pv_r3b_dealloc_probe::seen().expect("pinned vector freed by the drop");

        assert_eq!(seen, seen_pin);
        assert_eq!(seen.len(), len);
        assert!(seen.iter().all(|byte| *byte == 0), "the vector was freed without being cleared");

        // Control: the same contents in a plain vector are freed as they are.
        let mut plain = ManuallyDrop::new(values);
        crate::pv_r3b_dealloc_probe::watch(plain.as_ptr() as *const u8, len);
        // SAFETY: as above.
        unsafe { ManuallyDrop::drop(&mut plain) };
        assert!(crate::pv_r3b_dealloc_probe::seen().expect("control freed").iter().any(|byte| *byte != 0));

        let mut expander = ManuallyDrop::new(Profile21SourceExpander::new(LegacyHashFn(crate::HOST_HASH), [0x33; 32]));
        expander.counter = 0x0102_0304_0506_0708;
        expander.block = [0x44; 32];
        expander.word = 6;
        let mut expander_pin = ManuallyDrop::new(Profile21SourceExpanderPin::new(crate::HOST_HASH, [0x33; 32]));
        expander_pin.counter = 0x0102_0304_0506_0708;
        expander_pin.block = [0x44; 32];
        expander_pin.word = 6;
        let fields = (&expander.block as *const [u8; 32], &expander.counter as *const u64, &expander.word as *const usize);
        let fields_pin =
            (&expander_pin.block as *const [u8; 32], &expander_pin.counter as *const u64, &expander_pin.word as *const usize);
        // SAFETY: each dropped once; afterwards only inline integer fields of
        // the still-live locals are read.
        let (after, after_pin) = unsafe {
            ManuallyDrop::drop(&mut expander);
            ManuallyDrop::drop(&mut expander_pin);
            (
                (core::ptr::read(fields.0), core::ptr::read(fields.1), core::ptr::read(fields.2)),
                (core::ptr::read(fields_pin.0), core::ptr::read(fields_pin.1), core::ptr::read(fields_pin.2)),
            )
        };
        assert_eq!(after, after_pin);
        assert_eq!(after, ([0; 32], 0, 0));
    }

    /// pv-r3b: a `Digest32` that is not `LegacyHashFn`: SHA-256 of the parts
    /// in order, computed here with `sha2` (the function `HOST_HASH` computes).
    #[derive(Clone, Copy)]
    struct PvR3bSha256;

    impl Digest32 for PvR3bSha256 {
        fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
            let mut hasher = Sha256::new();
            let mut index = 0;
            while index < parts.len() {
                hasher.update(parts[index]);
                index += 1;
            }
            hasher.finalize().into()
        }
    }

    /// pv-r3b: a second non-`LegacyHashFn` digest, the function of
    /// `pv_rw_a_partly_rejecting_hash` (sampling rejects three words a block).
    #[derive(Clone, Copy)]
    struct PvR3bPartlyRejecting;

    impl Digest32 for PvR3bPartlyRejecting {
        fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
            let mut out = PvR3bSha256.digest(parts);
            for word in 0..3 {
                out[4 * word + 3] |= 0x80;
                out[4 * word] |= 0xff;
                out[4 * word + 1] |= 0xff;
                out[4 * word + 2] |= 0xff;
            }
            out
        }
    }

    /// pv-r3b: a non-`LegacyHashFn` digest under which sampling is exhausted
    /// (the function of `pv_rw_a_rejecting_hash`).
    #[derive(Clone, Copy)]
    struct PvR3bRejecting;

    impl Digest32 for PvR3bRejecting {
        fn digest(&self, _parts: &[&[u8]]) -> [u8; 32] {
            [0xff; 32]
        }
    }

    fn pv_r3b_ledger_files(directory: &Path) -> Vec<(std::ffi::OsString, Vec<u8>)> {
        let mut files: Vec<_> = fs::read_dir(directory)
            .unwrap()
            .map(|entry| {
                let entry = entry.unwrap();
                (entry.file_name(), fs::read(entry.path()).unwrap())
            })
            .collect();
        files.sort();
        files
    }

    /// pv-r3b: each pointer shell of this file against its `_with_digest`
    /// twin, the twin being given a `Digest32` that is not `LegacyHashFn`.
    /// Same inputs on both sides, each side with its own durable ledger.
    /// Compared: every result (values and errors), every field of the
    /// reserved secrets and of the mask material, the salts, the D lane, the
    /// attempt binding, and the ledgers (file names, file bytes, last error).
    fn pv_r3b_shells_match_twins<H: Digest32>(pointer: HashFn, digest: H, label: &str, expect_build: bool) {
        let directory = temporary_ledger(&format!("pv-r3b-twin-{label}-a"));
        let directory_twin = temporary_ledger(&format!("pv-r3b-twin-{label}-b"));
        let mut store = DurableStateOnlyMaskNonceStore::open(&directory).unwrap();
        let mut store_twin = DurableStateOnlyMaskNonceStore::open(&directory_twin).unwrap();
        let mut built = 0usize;
        for case in 0..10usize {
            let mut random = [0u8; 160];
            getrandom::fill(&mut random).unwrap();
            let take = |i: usize| -> [u8; 32] { random[32 * i..32 * i + 32].try_into().unwrap() };
            let (nonce, entropy, salt_seed, binding, statement) = match case {
                0 => ([0x48; 32], [0x38; 32], [0x58; 32], [0x28; 32], [0x73; 32]),
                1 => ([0xff; 32], [0xff; 32], [0xff; 32], [0xff; 32], [0xff; 32]),
                2 => ([1; 32], [1; 32], [1; 32], [0; 32], [0; 32]),
                _ => (take(0), take(1), take(2), take(3), take(4)),
            };
            let forest = StateOnlyHidingContext::pool_v1_pair_forest_v1(statement, nonce);
            // Contexts the shell must refuse before the ledger is touched.
            let mut other_nonce = nonce;
            other_nonce[31] ^= 1;
            let refused = [
                StateOnlyHidingContext::pinned(statement, nonce),
                StateOnlyHidingContext::pool_v1_withdrawal(statement, nonce),
                StateOnlyHidingContext::pool_v1_pair_forest_v1(statement, other_nonce),
            ];
            let attempt = || StateOnlyAttemptSecrets::deterministic_spend_fixture(nonce, entropy, salt_seed);
            for context in refused {
                let before = pv_r3b_ledger_files(&directory);
                let shell = attempt()
                    .reserve_and_build_pool_v1_pair_forest_mask_material_v1(pointer, binding, context, &mut store)
                    .map(|_| ())
                    .unwrap_err();
                let twin = attempt()
                    .reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest(
                        digest, binding, context, &mut store_twin,
                    )
                    .map(|_| ())
                    .unwrap_err();
                assert_eq!(shell, twin, "{label} case {case}");
                assert_eq!(shell, StateOnlyMaskBuildError::Layout);
                assert_eq!(pv_r3b_ledger_files(&directory), before);
                assert_eq!(pv_r3b_ledger_files(&directory_twin), before);
            }
            assert_eq!(
                pool_v1_private_attempt_binding(pointer, &binding, forest),
                pool_v1_private_attempt_binding_with_digest(digest, &binding, forest),
                "{label} case {case}"
            );
            let shell = attempt().reserve_and_build_pool_v1_pair_forest_mask_material_v1(
                pointer, binding, forest, &mut store,
            );
            let twin = attempt().reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest(
                digest, binding, forest, &mut store_twin,
            );
            assert_eq!(store.last_error(), store_twin.last_error());
            assert_eq!(pv_r3b_ledger_files(&directory), pv_r3b_ledger_files(&directory_twin), "{label} case {case}");
            assert_eq!(pv_r3b_ledger_files(&directory).len(), case + 1);
            // The nonce is burned on both sides whatever the build returned.
            for (store, digest_side) in [(&mut store, false), (&mut store_twin, true)] {
                let again = if digest_side {
                    attempt()
                        .reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest(digest, binding, forest, store)
                        .map(|_| ())
                } else {
                    attempt()
                        .reserve_and_build_pool_v1_pair_forest_mask_material_v1(pointer, binding, forest, store)
                        .map(|_| ())
                };
                assert_eq!(again.unwrap_err(), StateOnlyMaskBuildError::ReusedMaskNonce);
            }
            let ((reserved, material), (reserved_twin, material_twin)) = match (shell, twin) {
                (Ok(shell), Ok(twin)) => (shell, twin),
                (Err(shell), Err(twin)) => {
                    assert_eq!(shell, twin, "{label} case {case}");
                    continue;
                }
                _ => panic!("{label} case {case}: one side built, the other did not"),
            };
            built += 1;
            assert_eq!(
                crate::state_only_hiding::mask_material_parts(&material),
                crate::state_only_hiding::mask_material_parts(&material_twin),
                "{label} case {case}"
            );
            assert_eq!(reserved.mask_nonce, reserved_twin.mask_nonce);
            assert_eq!(reserved.precommit_binding, reserved_twin.precommit_binding);
            assert_eq!(reserved.reserved_context, reserved_twin.reserved_context);
            assert_eq!(*reserved.leaf_salt_seed, *reserved_twin.leaf_salt_seed);
            assert_eq!(*reserved.source_mask_seed, *reserved_twin.source_mask_seed);
            assert_eq!(*reserved.leaf_salt_seed, salt_seed);
            for (tree_tag, leaf_index) in [(0u8, 0u32), (0x76, 7), (0xff, u32::MAX), (random[0], u32::from(random[1]) << 9)] {
                assert_eq!(
                    reserved.derive_pool_v1_leaf_salt(pointer, forest, tree_tag, leaf_index),
                    reserved_twin.derive_pool_v1_leaf_salt_with_digest(digest, forest, tree_tag, leaf_index),
                    "{label} case {case}"
                );
            }
            for context in refused {
                let shell = reserved.derive_pool_v1_leaf_salt(pointer, context, 1, 2);
                assert_eq!(shell, reserved_twin.derive_pool_v1_leaf_salt_with_digest(digest, context, 1, 2));
                assert_eq!(shell, Err(StateOnlyMaskBuildError::Layout));
                let shell = reserved.derive_pool_v1_pair_forest_zero_factor_d(pointer, context);
                assert_eq!(shell, reserved_twin.derive_pool_v1_pair_forest_zero_factor_d_with_digest(digest, context));
                assert_eq!(shell, Err(StateOnlyMaskBuildError::Layout));
            }
            let d = reserved.derive_pool_v1_pair_forest_zero_factor_d(pointer, forest);
            let d_twin = reserved_twin.derive_pool_v1_pair_forest_zero_factor_d_with_digest(digest, forest);
            assert_eq!(d, d_twin, "{label} case {case}");
            assert_eq!(d.unwrap().len(), STATE_ONLY_POSEIDON_TRACE_ROWS);
        }
        assert_eq!(built == 10, expect_build, "{label}: {built} of 10 built");
        assert_eq!(built == 0, !expect_build, "{label}: {built} of 10 built");
        fs::remove_dir_all(directory).unwrap();
        fs::remove_dir_all(directory_twin).unwrap();
    }

    #[test]
    fn pv_r3b_pointer_shells_match_with_digest_twins() {
        // The two digests are the same function as the two pointers.
        for parts in [&[][..], &[&b""[..]][..], &[&b"a"[..], &[0u8; 100][..], &b""[..]][..]] {
            assert_eq!(crate::HOST_HASH(parts), PvR3bSha256.digest(parts));
            assert_eq!(pv_rw_a_partly_rejecting_hash(parts), PvR3bPartlyRejecting.digest(parts));
            assert_eq!(pv_rw_a_rejecting_hash(parts), PvR3bRejecting.digest(parts));
        }
        pv_r3b_shells_match_twins(crate::HOST_HASH, PvR3bSha256, "sha256", true);
        pv_r3b_shells_match_twins(pv_rw_a_partly_rejecting_hash, PvR3bPartlyRejecting, "partly", true);
        pv_r3b_shells_match_twins(pv_rw_a_rejecting_hash, PvR3bRejecting, "rejecting", false);
    }

    #[test]
    fn pv_rw_a_reservation_path_matches_pin_body() {
        let directory = temporary_ledger("pv-rw-a-path");
        let store = DurableStateOnlyMaskNonceStore::open(&directory).unwrap();
        let mut fixed = vec![[0u8; 32], [0xff; 32], [0x0f; 32], [0xf0; 32]];
        for _ in 0..256 {
            let mut nonce = [0u8; 32];
            getrandom::fill(&mut nonce).unwrap();
            fixed.push(nonce);
        }
        for nonce in &fixed {
            assert_eq!(store.reservation_path(nonce), store.reservation_path_pin(nonce));
        }
        // Fixed-nonce burn-file names, computed independently with Python
        // hashlib: sha256(b"aspis:state-only:attempt-reservation:v1" || nonce).
        let mut counting = [0u8; 32];
        for (index, byte) in counting.iter_mut().enumerate() {
            *byte = index as u8;
        }
        let golden: [([u8; 32], &str); 4] = [
            ([0; 32], "ff050d8be9672ba59db1dac8d8850a71fae7056b53919636473dae72c3c8f5ee.burn"),
            ([0xff; 32], "b18b8f55dee2bff8816d1fd921bef43ba8431e5a014009a7aec0e6ba7edbbf5d.burn"),
            (counting, "efb1f38646d97aacc1de40856b2a27bc5e20b181e77b172ae53c3b2a93e43723.burn"),
            ([0x7b; 32], "f2a7382c2b831bbd30a9baf3804ae105fe6a4b3113bab3c2ee5240acdc34d9f3.burn"),
        ];
        for (nonce, name) in golden {
            assert_eq!(store.reservation_path(&nonce), directory.join(name));
            assert_eq!(store.reservation_path_pin(&nonce), directory.join(name));
        }
        fs::remove_dir_all(directory).unwrap();
    }
}

fn profile21_source_expander_block<H: Digest32>(hash: H, seed: [u8;32], counter: u64) -> [u8;32] {
    hash.digest(&[PROFILE21_SOURCE_EXPAND_DOMAIN, &seed, &counter.to_le_bytes()])
}

#[cfg(kani)]
mod prover_commit_rom {
    use super::*;
    use crate::prover_commit_oracle as rom;

    #[kani::proof]
    #[kani::unwind(516)]
    #[kani::stub(crate::host_hashv, rom::query)]
    fn source_block() {
        rom::reset(2);
        let seed: [u8; 32] = kani::any();
        let counter: u64 = kani::any();
        assert_eq!(profile21_source_expander_block(LegacyHashFn(crate::HOST_HASH), seed, counter),
            crate::HOST_HASH(&[b"aspis:state-only:profile21:source-expand:v1", &seed, &counter.to_le_bytes()]));
    }

    #[kani::proof]
    #[kani::unwind(516)]
    #[kani::stub(crate::host_hashv, rom::query)]
    fn source_next_word() {
        rom::reset(2);
        let seed: [u8; 32] = kani::any();
        let counter: u64 = kani::any();
        let block: [u8; 32] = kani::any();
        let word: usize = kani::any();
        kani::assume(word <= 8);
        let mut actual = Profile21SourceExpander { hash: LegacyHashFn(crate::HOST_HASH), seed: Zeroizing::new(seed), counter, block, word };
        let (expected_block, expected_counter, slot) = if word == 8 {
            (crate::HOST_HASH(&[b"aspis:state-only:profile21:source-expand:v1", &seed, &counter.to_le_bytes()]), counter.wrapping_add(1), 0)
        } else { (block, counter, word) };
        let offset = 4 * slot;
        let expected = u32::from_le_bytes([expected_block[offset], expected_block[offset+1], expected_block[offset+2], expected_block[offset+3]]);
        assert_eq!(actual.next_word(), expected);
        assert_eq!(actual.block, expected_block);
        assert_eq!(actual.counter, expected_counter);
        assert_eq!(actual.word, slot + 1);
        assert_eq!(*actual.seed, seed);
    }

    #[kani::proof]
    #[kani::unwind(516)]
    #[kani::stub(crate::host_hashv, rom::query)]
    fn pool_binding() {
        rom::reset(2);
        let binding: [u8; 32] = kani::any();
        let context = StateOnlyHidingContext { statement_digest: kani::any(), mask_nonce: kani::any(), mask_layout_fingerprint: kani::any(), layout_factor_fingerprint: kani::any() };
        let mut encoded = [0u8; 81];
        encoded[0] = 1;
        encoded[1..33].copy_from_slice(&context.statement_digest);
        encoded[33..65].copy_from_slice(&context.mask_nonce);
        encoded[65..73].copy_from_slice(&context.mask_layout_fingerprint.to_le_bytes());
        encoded[73..81].copy_from_slice(&context.layout_factor_fingerprint.to_le_bytes());
        let expected = crate::HOST_HASH(&[
            b"aspis:state-only:pool-v1:private-attempt-binding:v1", &binding, &encoded,
            b"profile=pool-v1-tag73;generators=H26,G27,D28;factorD=0;rows=1024;c1=16;selected=28;theta=29;queries=16;first-cap=203",
        ]);
        assert_eq!(pool_v1_private_attempt_binding(crate::HOST_HASH, &binding, context), expected);
    }
    #[kani::proof]
    #[kani::unwind(516)]
    #[kani::stub(crate::host_hashv, rom::query)]
    fn pool_leaf_salt() {
        rom::reset(4);
        let nonce: [u8; 32] = kani::any();
        let binding: [u8; 32] = kani::any();
        let secret: [u8; 32] = kani::any();
        let tag: u8 = kani::any();
        let index: u32 = kani::any();
        let context = StateOnlyHidingContext {
            statement_digest: kani::any(), mask_nonce: nonce,
            mask_layout_fingerprint: PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1,
            layout_factor_fingerprint: PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1,
        };
        let reserved = ReservedStateOnlyAttemptSecrets {
            mask_nonce: nonce, precommit_binding: binding, reserved_context: context,
            leaf_salt_seed: Zeroizing::new(secret), source_mask_seed: Zeroizing::new(kani::any()),
        };
        let mut encoded = [0u8; 81];
        encoded[0] = 1;
        encoded[1..33].copy_from_slice(&context.statement_digest);
        encoded[33..65].copy_from_slice(&nonce);
        encoded[65..73].copy_from_slice(&0xe07edb1abe0dbb6eu64.to_le_bytes());
        encoded[73..81].copy_from_slice(&0x646001fe5a810b4eu64.to_le_bytes());
        let attempt = crate::HOST_HASH(&[
            b"aspis:state-only:pool-v1:private-attempt-binding:v1", &binding, &encoded,
            b"profile=pool-v1-tag73;generators=H26,G27,D28;factorD=0;rows=1024;c1=16;selected=28;theta=29;queries=16;first-cap=203",
        ]);
        let expected = crate::HOST_HASH(&[
            b"aspis:state-only:private-leaf-salt:v1", &attempt, &nonce, &[tag], &index.to_le_bytes(), &secret,
        ]);
        assert_eq!(reserved.derive_pool_v1_leaf_salt(crate::HOST_HASH, context, tag, index), Ok(expected));
    }

    // Exact m31 try body, with its return carried as an absorbing result.
    // The source m31 body is pinned and checked by harness/check-step-source.py.
    #[kani::proof]
    #[kani::unwind(516)]
    #[kani::stub(crate::host_hashv, rom::query)]
    fn source_try_step() {
        rom::reset(2);
        let seed: [u8; 32] = kani::any();
        let counter: u64 = kani::any();
        let block: [u8; 32] = kani::any();
        let word: usize = kani::any();
        kani::assume(word <= 8);
        let successful: bool = kani::any();
        let value: u32 = kani::any();
        kani::assume(value < aspis_core::field::P);
        let result = if successful { Ok(aspis_core::field::M31(value)) }
            else { Err(StateOnlyMaskBuildError::MaskSampleExhausted) };
        let state = crate::prover_commit_reference::State { seed, counter, block, word };
        let (expected, after) = crate::prover_commit_reference::try_step(
            crate::HOST_HASH, b"aspis:state-only:profile21:source-expand:v1", state, result);
        let mut actual = Profile21SourceExpander { hash: LegacyHashFn(crate::HOST_HASH), seed: Zeroizing::new(seed), counter, block, word };
        let observed = match result {
            Ok(value) => Ok(value),
            Err(_) => {
                let candidate = actual.next_word() & 0x7fff_ffff;
                if candidate < aspis_core::field::P {
                    Ok(aspis_core::field::M31(candidate))
                } else { Err(StateOnlyMaskBuildError::MaskSampleExhausted) }
            }
        };
        assert_eq!(observed, expected);
        assert_eq!(*actual.seed, after.seed);
        assert_eq!(actual.counter, after.counter);
        assert_eq!(actual.block, after.block);
        assert_eq!(actual.word, after.word);
        assert!(actual.word <= 8);
    }

    #[kani::proof]
    #[kani::unwind(516)]
    #[kani::stub(crate::host_hashv, rom::query)]
    fn source_limb() {
        // At most three fresh blocks per side from any valid word slot.
        rom::reset(6);
        let seed: [u8; 32] = kani::any();
        let counter: u64 = kani::any();
        let block: [u8; 32] = kani::any();
        let word: usize = kani::any();
        kani::assume(word <= 8);
        let state = crate::prover_commit_reference::State { seed, counter, block, word };
        let (expected, after) = crate::prover_commit_reference::limb(crate::HOST_HASH, b"aspis:state-only:profile21:source-expand:v1", state);
        let mut actual = Profile21SourceExpander { hash: LegacyHashFn(crate::HOST_HASH), seed: Zeroizing::new(seed), counter, block, word };
        assert_eq!(actual.m31(), expected);
        assert_eq!(*actual.seed, after.seed);
        assert_eq!(actual.counter, after.counter);
        assert_eq!(actual.block, after.block);
        assert_eq!(actual.word, after.word);
    }

}

#[cfg(kani)]
mod prover_commit_caller7 {
    use super::*;
    use crate::prover_commit_oracle as rom;
    #[kani::proof]
    #[kani::unwind(84)]
    #[kani::stub(crate::host_hashv, rom::expander_query)]
    #[kani::stub_verified(Profile21SourceExpander::next_word)]
    fn source_limb_caller() {
        let seed: [u8;32] = kani::any();
        let counter: u64 = kani::any();
        let block: [u8;32] = kani::any();
        let word: usize = kani::any();
        kani::assume(word <= 8);
        rom::reset_expander(b"aspis:state-only:profile21:source-expand:v1", seed, counter);
        let state = crate::prover_commit_reference::State { seed, counter, block, word };
        let (expected, after) = crate::prover_commit_reference::limb_caller(
            crate::HOST_HASH, b"aspis:state-only:profile21:source-expand:v1", state);
        let mut actual = Profile21SourceExpander { hash: LegacyHashFn(crate::HOST_HASH), seed: Zeroizing::new(seed), counter, block, word };
        assert_eq!(actual.m31(), expected);
        assert_eq!(*actual.seed, after.seed);
        assert_eq!(actual.counter, after.counter);
        assert_eq!(actual.block, after.block);
        assert_eq!(actual.word, after.word);
    }
    #[kani::proof]
    #[kani::unwind(84)]
    #[kani::stub(crate::host_hashv, rom::expander_query)]
    #[kani::stub_verified(rom::expander_query)]
    fn source_qm31_caller() {
        let seed: [u8;32] = kani::any();
        let counter: u64 = kani::any();
        let block: [u8;32] = kani::any();
        let word: usize = kani::any();
        kani::assume(word <= 8);
        rom::reset_expander(b"aspis:state-only:profile21:source-expand:v1", seed, counter);
        let state = crate::prover_commit_reference::State { seed, counter, block, word };
        let (expected, after) = crate::prover_commit_reference::qm31_caller(
            crate::HOST_HASH, b"aspis:state-only:profile21:source-expand:v1", state);
        let mut actual = Profile21SourceExpander { hash: LegacyHashFn(crate::HOST_HASH), seed: Zeroizing::new(seed), counter, block, word };
        assert_eq!(actual.qm31(), expected);
        assert_eq!(*actual.seed, after.seed);
        assert_eq!(actual.counter, after.counter);
        assert_eq!(actual.block, after.block);
        assert_eq!(actual.word, after.word);
    }
    #[kani::proof_for_contract(Profile21SourceExpander::next_word)]
    #[kani::unwind(84)]
    #[kani::stub(crate::host_hashv, rom::expander_query)]
    fn source_next_contract() {
        let seed: [u8;32] = kani::any();
        let base_counter: u64 = kani::any();
        let counter: u64 = kani::any();
        let block: [u8;32] = kani::any();
        let word: usize = kani::any();
        kani::assume(word <= 8);
        kani::assume(word < 8 || counter.wrapping_sub(base_counter) < 9);
        rom::reset_expander(b"aspis:state-only:profile21:source-expand:v1", seed, base_counter);
        let mut actual = Profile21SourceExpander { hash: LegacyHashFn(crate::HOST_HASH), seed: Zeroizing::new(seed), counter, block, word };
        let _ = actual.next_word();
    }


}

/// Universal four-call control-flow comparison over an arbitrary scalar trace.
/// Stubs are relational inputs, not asserted scalar contracts. Each side sees
/// the same trace; all sampled results and successor states are unconstrained.
#[cfg(kani)]
mod prover_commit_four8 {
    use super::*;
    use aspis_core::field::{M31, QM31};
    use crate::prover_commit_reference::State;
    type Sample = Result<M31, StateOnlyMaskBuildError>;
    const ZERO: State = State { seed: [0;32], counter: 0, block: [0;32], word: 0 };
    static mut STATES: [State;4] = [ZERO;4];
    static mut VALUES: [Sample;4] = [Ok(M31::ZERO);4];
    static mut CURSOR: usize = 0;
    fn transition() -> (Sample, State) {
        unsafe {
            assert!(CURSOR < 4);
            let pair = (VALUES[CURSOR], STATES[CURSOR]);
            CURSOR += 1;
            pair
        }
    }
    fn shipped_scalar<H: Digest32>(state: &mut Profile21SourceExpander<H>) -> Sample {
        let (value, after) = transition();
        *state.seed = after.seed;
        state.counter = after.counter;
        state.block = after.block;
        state.word = after.word;
        value
    }
    fn reference_scalar(_: aspis_core::HashFn, _: &[u8], _: State) -> (Sample, State) {
        transition()
    }
    #[kani::proof]
    #[kani::unwind(34)]
    #[kani::stub(Profile21SourceExpander::m31, shipped_scalar)]
    #[kani::stub(crate::prover_commit_reference::limb_caller, reference_scalar)]
    fn four_control() {
        for i in 0..4 {
            unsafe {
                STATES[i] = kani::any();
                VALUES[i] = if kani::any::<bool>() { Ok(M31(kani::any())) }
                    else { Err(StateOnlyMaskBuildError::MaskSampleExhausted) };
            }
        }
        let state: State = kani::any();
        unsafe { CURSOR = 0; }
        let (expected, after) = crate::prover_commit_reference::qm31_caller(
            crate::HOST_HASH, b"unused relational input", state);
        let expected_calls = unsafe { CURSOR };
        unsafe { CURSOR = 0; }
        let mut actual = Profile21SourceExpander { hash: LegacyHashFn(crate::HOST_HASH),
            seed: Zeroizing::new(state.seed), counter: state.counter, block: state.block, word: state.word };
        let observed: Result<QM31, StateOnlyMaskBuildError> = actual.qm31();
        assert_eq!(observed, expected);
        assert_eq!(*actual.seed, after.seed);
        assert_eq!(actual.counter, after.counter);
        assert_eq!(actual.block, after.block);
        assert_eq!(actual.word, after.word);
        assert_eq!(unsafe { CURSOR }, expected_calls);
    }
}

// pv-r4n PIN BLOCK BEGIN (evidence/pv-aspis-r4n-20261115/tools/mkpin.py; not edited by hand)
// The nonce store as it was at dfde157c450 (text equal to 4e8dec876c7), from the doc comment of the struct to the
// end of `sync_directory`; renamed: the type (`..Pin`) and `sync_directory` (`sync_directory_pin`). It calls none
// of the pv-r4n code. Shared with the code under test: the trait `StateOnlyMaskNonceStore`, the constants
// `ATTEMPT_RESERVATION_DOMAIN`, `RESERVATION_MAGIC`, `LOWER_HEX_DIGITS`, and `push_lower_hex` /
// `push_lower_hex_byte` (old text, test-only since pv-r4n; the new code does not call them).
#[cfg(test)]
#[allow(dead_code)]
mod pv_r4n_pin {
    use super::*;

    /// Append-only filesystem-backed nonce ledger. `create_new` is the
    /// concurrency linearization point; file and directory `fsync` make a
    /// successful reservation durable before mask derivation. Any I/O error is
    /// fail-closed through the boolean trait and is retained for diagnostics.
    pub struct DurableStateOnlyMaskNonceStorePin {
        directory: PathBuf,
        last_error: Option<io::ErrorKind>,
    }

    impl DurableStateOnlyMaskNonceStorePin {
        pub fn open(directory: impl AsRef<Path>) -> io::Result<Self> {
            fs::create_dir_all(directory.as_ref())?;
            let metadata = fs::metadata(directory.as_ref())?;
            if !metadata.is_dir() {
                return Err(io::Error::new(
                    io::ErrorKind::NotADirectory,
                    "mask nonce ledger path is not a directory",
                ));
            }
            Ok(Self {
                directory: directory.as_ref().to_path_buf(),
                last_error: None,
            })
        }

        pub fn last_error(&self) -> Option<io::ErrorKind> {
            self.last_error
        }

        fn reservation_path(&self, mask_nonce: &[u8; 32]) -> PathBuf {
            // The nonce is burned globally within this wallet ledger, even if a
            // caller tries to reuse it under a different statement digest.
            // pv-rw-a (extraction rewrite): the digest is the pin's direct sha2
            // call, unchanged. (Routing it through `crate::HOST_HASH`, which is
            // byte-equal, was tried in run r3 and blocks extraction: see
            // evidence/pv-rw-a-20261110/REPORT.md, request R4.) The hex is
            // lower-case two-digit by table, byte for byte the pin's `{byte:02x}`,
            // in a counted loop in `push_lower_hex`. The file name is unchanged, so
            // nonces burned by the pin build stay recognised (test
            // `pv_rw_a_reservation_path_matches_pin_body`, with golden names).
            let mut hasher = Sha256::new();
            hasher.update(ATTEMPT_RESERVATION_DOMAIN);
            hasher.update(mask_nonce);
            let digest: [u8; 32] = hasher.finalize().into();
            let mut name = String::with_capacity(69);
            push_lower_hex(&mut name, &digest);
            name.push_str(".burn");
            self.directory.join(name)
        }

        /// Pin body of `reservation_path` (4bb3b3f), kept only for the
        /// rewrite-equivalence test.
        #[cfg(test)]
        fn reservation_path_pin(&self, mask_nonce: &[u8; 32]) -> PathBuf {
            let mut hasher = Sha256::new();
            hasher.update(ATTEMPT_RESERVATION_DOMAIN);
            hasher.update(mask_nonce);
            let digest: [u8; 32] = hasher.finalize().into();
            let mut name = String::with_capacity(69);
            for byte in digest {
                use std::fmt::Write as _;
                write!(&mut name, "{byte:02x}").expect("writing to String cannot fail");
            }
            name.push_str(".burn");
            self.directory.join(name)
        }

        pub fn reserve_fallible(
            &mut self,
            statement_digest: [u8; 32],
            mask_nonce: [u8; 32],
        ) -> io::Result<bool> {
            self.last_error = None;
            let path = self.reservation_path(&mask_nonce);
            let mut options = OpenOptions::new();
            options.write(true).create_new(true);
            #[cfg(unix)]
            options.mode(0o600);
            let mut file = match options.open(path) {
                Ok(file) => file,
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => return Ok(false),
                Err(error) => return Err(error),
            };

            // A partially written file is still a burned nonce. Never remove it
            // on failure.
            file.write_all(RESERVATION_MAGIC)?;
            file.write_all(&statement_digest)?;
            file.write_all(&mask_nonce)?;
            file.sync_all()?;
            sync_directory_pin(&self.directory)?;
            Ok(true)
        }
    }

    impl StateOnlyMaskNonceStore for DurableStateOnlyMaskNonceStorePin {
        fn reserve(&mut self, statement_digest: [u8; 32], mask_nonce: [u8; 32]) -> bool {
            match self.reserve_fallible(statement_digest, mask_nonce) {
                Ok(reserved) => reserved,
                Err(error) => {
                    self.last_error = Some(error.kind());
                    false
                }
            }
        }
    }

    #[cfg(unix)]
    fn sync_directory_pin(directory: &Path) -> io::Result<()> {
        File::open(directory)?.sync_all()
    }

    #[cfg(not(unix))]
    fn sync_directory_pin(_directory: &Path) -> io::Result<()> {
        // `create_new` remains atomic. Platforms without directory-fsync support
        // must place this ledger on a storage layer whose metadata is durable.
        Ok(())
    }
}
// pv-r4n PIN BLOCK END

/// pv-r4n (tests only): differential tests of the nonce ledger against the
/// pinned old store `pv_r4n_pin::DurableStateOnlyMaskNonceStorePin`, each
/// store in its own temporary directory unless a test says otherwise, and
/// fixture tests of the ledger logic on a scripted file system.
#[cfg(test)]
mod pv_r4n_nonce_ledger_tests {
    use super::pv_r4n_pin::DurableStateOnlyMaskNonceStorePin as PinStore;
    use super::*;
    use std::cell::RefCell;
    use std::sync::{Arc, Barrier};
    use std::thread;

    fn temporary(label: &str) -> PathBuf {
        let mut random = [0u8; 16];
        getrandom::fill(&mut random).unwrap();
        let suffix = random
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect::<String>();
        std::env::temp_dir().join(format!("aspis-pv-r4n-{label}-{}-{suffix}", std::process::id()))
    }

    /// One directory entry as a test sees it: name, kind, file bytes, and
    /// (unix) the permission bits.
    #[derive(Debug, PartialEq, Eq, Clone)]
    struct Entry {
        name: String,
        is_file: bool,
        bytes: Vec<u8>,
        mode: u32,
    }

    fn listing(directory: &Path) -> Vec<Entry> {
        let mut entries = Vec::new();
        for entry in fs::read_dir(directory).unwrap() {
            let entry = entry.unwrap();
            let metadata = fs::symlink_metadata(entry.path()).unwrap();
            let is_file = metadata.is_file();
            #[cfg(unix)]
            let mode = {
                use std::os::unix::fs::PermissionsExt;
                metadata.permissions().mode() & 0o7777
            };
            #[cfg(not(unix))]
            let mode = 0;
            entries.push(Entry {
                name: entry.file_name().into_string().unwrap(),
                is_file,
                bytes: if is_file { fs::read(entry.path()).unwrap() } else { Vec::new() },
                mode,
            });
        }
        entries.sort_by(|a, b| a.name.cmp(&b.name));
        entries
    }

    /// What a test compares of an `io::Result<bool>`.
    fn shape(result: io::Result<bool>) -> Result<bool, (io::ErrorKind, Option<i32>, String)> {
        result.map_err(|error| (error.kind(), error.raw_os_error(), error.to_string()))
    }

    fn shape_open<T>(result: &io::Result<T>) -> Result<(), (io::ErrorKind, Option<i32>, String)> {
        match result {
            Ok(_) => Ok(()),
            Err(error) => Err((error.kind(), error.raw_os_error(), error.to_string())),
        }
    }

    /// Deterministic 32-byte values (xorshift64), for generated inputs.
    struct Generator(u64);
    impl Generator {
        fn bytes32(&mut self) -> [u8; 32] {
            let mut out = [0u8; 32];
            for chunk in out.chunks_mut(8) {
                self.0 ^= self.0 << 13;
                self.0 ^= self.0 >> 7;
                self.0 ^= self.0 << 17;
                chunk.copy_from_slice(&self.0.to_le_bytes());
            }
            out
        }
    }

    fn edge_nonces() -> Vec<[u8; 32]> {
        let mut counting = [0u8; 32];
        for (index, byte) in counting.iter_mut().enumerate() {
            *byte = index as u8;
        }
        let mut edges = vec![[0u8; 32], [0xff; 32], [0x0f; 32], [0xf0; 32], [0x7b; 32], [0xa5; 32], counting];
        for position in [0usize, 1, 15, 16, 30, 31] {
            for bit in [0x01u8, 0x80] {
                let mut nonce = [0u8; 32];
                nonce[position] = bit;
                edges.push(nonce);
                let mut nonce = [0xffu8; 32];
                nonce[position] ^= bit;
                edges.push(nonce);
            }
        }
        edges
    }

    /// Both stores, each on its own fresh directory.
    struct Pair {
        new_dir: PathBuf,
        pin_dir: PathBuf,
        new: DurableStateOnlyMaskNonceStore,
        pin: PinStore,
    }

    impl Pair {
        fn open(label: &str) -> Self {
            let new_dir = temporary(&format!("{label}-new"));
            let pin_dir = temporary(&format!("{label}-pin"));
            let new = DurableStateOnlyMaskNonceStore::open(&new_dir).unwrap();
            let pin = PinStore::open(&pin_dir).unwrap();
            Self { new_dir, pin_dir, new, pin }
        }

        fn reopen(&mut self) {
            self.new = DurableStateOnlyMaskNonceStore::open(&self.new_dir).unwrap();
            self.pin = PinStore::open(&self.pin_dir).unwrap();
        }

        /// `reserve` on both; asserts equal results and equal `last_error`.
        fn reserve(&mut self, digest: [u8; 32], nonce: [u8; 32]) -> bool {
            let new = self.new.reserve(digest, nonce);
            let pin = self.pin.reserve(digest, nonce);
            assert_eq!(new, pin, "reserve");
            assert_eq!(self.new.last_error(), self.pin.last_error(), "last_error");
            new
        }

        /// `reserve_fallible` on both; asserts equal results (error kind, OS
        /// code and text) and equal `last_error`.
        fn reserve_fallible(&mut self, digest: [u8; 32], nonce: [u8; 32]) -> Result<bool, (io::ErrorKind, Option<i32>, String)> {
            let new = shape(self.new.reserve_fallible(digest, nonce));
            let pin = shape(self.pin.reserve_fallible(digest, nonce));
            assert_eq!(new, pin, "reserve_fallible");
            assert_eq!(self.new.last_error(), self.pin.last_error(), "last_error");
            new
        }

        fn assert_same_listing(&self) -> Vec<Entry> {
            let new = listing(&self.new_dir);
            let pin = listing(&self.pin_dir);
            assert_eq!(new, pin, "directory listing and file bytes");
            new
        }

        fn remove(self) {
            let _ = fs::remove_dir_all(&self.new_dir);
            let _ = fs::remove_dir_all(&self.pin_dir);
        }
    }

    fn expected_record(digest: &[u8; 32], nonce: &[u8; 32]) -> Vec<u8> {
        let mut record = b"ASPIS-MASK-V1\0\0\0".to_vec();
        record.extend_from_slice(digest);
        record.extend_from_slice(nonce);
        record
    }

    fn expected_name(nonce: &[u8; 32]) -> String {
        let mut hasher = Sha256::new();
        hasher.update(b"aspis:state-only:attempt-reservation:v1");
        hasher.update(nonce);
        let digest: [u8; 32] = hasher.finalize().into();
        let mut name = String::new();
        for byte in digest {
            name.push_str(&format!("{byte:02x}"));
        }
        name + ".burn"
    }

    #[test]
    fn pv_r4n_fresh_reservation_matches_pin() {
        let mut pair = Pair::open("fresh");
        assert!(pair.assert_same_listing().is_empty());
        let digest = [0x11; 32];
        let nonce = [0xa5; 32];
        assert!(pair.reserve(digest, nonce));
        let entries = pair.assert_same_listing();
        assert_eq!(entries.len(), 1);
        assert_eq!(entries[0].name, expected_name(&nonce));
        assert!(entries[0].is_file);
        assert_eq!(entries[0].bytes, expected_record(&digest, &nonce));
        assert_eq!(entries[0].bytes.len(), 80);
        // the fallible form on a second fresh nonce
        assert_eq!(pair.reserve_fallible([0x22; 32], [0x5a; 32]), Ok(true));
        assert_eq!(pair.assert_same_listing().len(), 2);
        pair.remove();
    }

    #[test]
    fn pv_r4n_double_reservation_matches_pin() {
        let mut pair = Pair::open("double");
        let nonce = [0x3c; 32];
        assert!(pair.reserve([1; 32], nonce));
        let first = pair.assert_same_listing();
        // same nonce and digest; same nonce under another digest; fallible form
        assert!(!pair.reserve([1; 32], nonce));
        assert!(!pair.reserve([2; 32], nonce));
        assert_eq!(pair.reserve_fallible([1; 32], nonce), Ok(false));
        assert_eq!(pair.reserve_fallible([3; 32], nonce), Ok(false));
        assert_eq!(pair.new.last_error(), None);
        // the record of the first reservation is untouched
        assert_eq!(pair.assert_same_listing(), first);
        assert_eq!(first[0].bytes, expected_record(&[1; 32], &nonce));
        pair.remove();
    }

    #[test]
    fn pv_r4n_reservation_after_reopen_matches_pin() {
        let mut pair = Pair::open("reopen");
        let nonces = [[0x01; 32], [0x02; 32], [0x03; 32]];
        for nonce in nonces {
            assert!(pair.reserve([9; 32], nonce));
        }
        let before = pair.assert_same_listing();
        pair.reopen();
        assert_eq!(pair.assert_same_listing(), before);
        for nonce in nonces {
            assert!(!pair.reserve([9; 32], nonce));
            assert!(!pair.reserve([8; 32], nonce));
        }
        assert!(pair.reserve([9; 32], [0x04; 32]));
        pair.reopen();
        assert!(!pair.reserve([9; 32], [0x04; 32]));
        assert_eq!(pair.assert_same_listing().len(), 4);
        pair.remove();
    }

    #[test]
    fn pv_r4n_many_and_edge_nonces_match_pin() {
        let mut pair = Pair::open("many");
        let mut generator = Generator(0x9e37_79b9_7f4a_7c15);
        let mut nonces = edge_nonces();
        for _ in 0..384 {
            nonces.push(generator.bytes32());
        }
        for _ in 0..64 {
            let mut nonce = [0u8; 32];
            getrandom::fill(&mut nonce).unwrap();
            nonces.push(nonce);
        }
        let mut expected = Vec::new();
        for (index, nonce) in nonces.iter().enumerate() {
            let digest = generator.bytes32();
            assert!(pair.reserve(digest, *nonce), "nonce {index}");
            assert!(!pair.reserve(generator.bytes32(), *nonce), "nonce {index} again");
            expected.push((expected_name(nonce), expected_record(&digest, nonce)));
        }
        expected.sort();
        let entries = pair.assert_same_listing();
        assert_eq!(entries.len(), nonces.len());
        for (entry, (name, record)) in entries.iter().zip(&expected) {
            assert_eq!(&entry.name, name);
            assert_eq!(&entry.bytes, record);
            assert!(entry.is_file);
        }
        pair.reopen();
        for nonce in &nonces {
            assert!(!pair.reserve([0; 32], *nonce));
        }
        assert_eq!(pair.assert_same_listing(), entries);
        pair.remove();
    }

    /// The name bytes of the new code against the file the pinned store
    /// creates, against the path the new store's boundary opens, and against
    /// SHA-256 and `{:02x}` computed here.
    #[test]
    fn pv_r4n_names_match_pin() {
        let mut pair = Pair::open("names");
        let mut generator = Generator(0x0123_4567_89ab_cdef);
        let mut nonces = edge_nonces();
        for _ in 0..256 {
            nonces.push(generator.bytes32());
        }
        for nonce in &nonces {
            let name = reservation_name(nonce);
            assert_eq!(name.len(), 69);
            for (index, byte) in name.iter().enumerate() {
                if index < 64 {
                    assert!(b"0123456789abcdef".contains(byte));
                }
            }
            assert_eq!(&name[64..], b".burn");
            let text = String::from_utf8(name.to_vec()).unwrap();
            assert_eq!(text, expected_name(nonce));
            assert_eq!(pair.new.reservation_path(nonce), pair.new_dir.join(&text));
            assert_eq!(pair.new.reservation_path(nonce), pair.new.reservation_path_pin(nonce));
            // the pinned store creates exactly this name
            let before = listing(&pair.pin_dir).len();
            assert!(pair.pin.reserve([0; 32], *nonce));
            assert!(pair.pin_dir.join(&text).is_file());
            assert_eq!(listing(&pair.pin_dir).len(), before + 1);
        }
        pair.remove();
    }

    /// The directory does not exist at `open` (both create it, with missing
    /// parents), and the directory is gone at `reserve`.
    #[test]
    fn pv_r4n_missing_directory_matches_pin() {
        let root_new = temporary("missing-new");
        let root_pin = temporary("missing-pin");
        let new_dir = root_new.join("a").join("b").join("ledger");
        let pin_dir = root_pin.join("a").join("b").join("ledger");
        let new = DurableStateOnlyMaskNonceStore::open(&new_dir).unwrap();
        let pin = PinStore::open(&pin_dir).unwrap();
        assert!(new_dir.is_dir() && pin_dir.is_dir());
        let mut pair = Pair { new_dir, pin_dir, new, pin };
        assert!(pair.assert_same_listing().is_empty());
        assert!(pair.reserve([1; 32], [1; 32]));

        fs::remove_dir_all(&pair.new_dir).unwrap();
        fs::remove_dir_all(&pair.pin_dir).unwrap();
        assert!(!pair.reserve([1; 32], [2; 32]));
        assert_eq!(pair.new.last_error(), Some(io::ErrorKind::NotFound));
        let failed = pair.reserve_fallible([1; 32], [2; 32]);
        assert_eq!(failed.as_ref().unwrap_err().0, io::ErrorKind::NotFound);
        // `reserve_fallible` clears `last_error` and does not set it
        assert_eq!(pair.new.last_error(), None);
        assert!(!pair.new_dir.exists() && !pair.pin_dir.exists());

        // the ledger path is now a regular file
        fs::write(&pair.new_dir, b"x").unwrap();
        fs::write(&pair.pin_dir, b"x").unwrap();
        assert!(!pair.reserve([1; 32], [3; 32]));
        assert!(pair.new.last_error().is_some());
        assert!(pair.reserve_fallible([1; 32], [3; 32]).is_err());
        assert_eq!(fs::read(&pair.new_dir).unwrap(), b"x");

        // `open` on a path that is a regular file, and below a regular file
        let open_new = DurableStateOnlyMaskNonceStore::open(&pair.new_dir);
        let open_pin = PinStore::open(&pair.pin_dir);
        assert!(open_new.is_err());
        assert_eq!(shape_open(&open_new), shape_open(&open_pin));
        let open_new = DurableStateOnlyMaskNonceStore::open(pair.new_dir.join("below"));
        let open_pin = PinStore::open(pair.pin_dir.join("below"));
        assert!(open_new.is_err());
        assert_eq!(shape_open(&open_new), shape_open(&open_pin));
        let _ = fs::remove_dir_all(root_new);
        let _ = fs::remove_dir_all(root_pin);
    }

    #[cfg(unix)]
    #[test]
    fn pv_r4n_read_only_directory_matches_pin() {
        use std::os::unix::fs::PermissionsExt;
        let mut pair = Pair::open("read-only");
        assert!(pair.reserve([1; 32], [1; 32]));
        let before = pair.assert_same_listing();
        fs::set_permissions(&pair.new_dir, fs::Permissions::from_mode(0o555)).unwrap();
        fs::set_permissions(&pair.pin_dir, fs::Permissions::from_mode(0o555)).unwrap();
        let reserved = pair.reserve([1; 32], [2; 32]);
        let fallible = pair.reserve_fallible([1; 32], [3; 32]);
        // an existing nonce is still reported as reserved
        assert!(!pair.reserve([1; 32], [1; 32]));
        assert_eq!(pair.new.last_error(), None);
        fs::set_permissions(&pair.new_dir, fs::Permissions::from_mode(0o755)).unwrap();
        fs::set_permissions(&pair.pin_dir, fs::Permissions::from_mode(0o755)).unwrap();
        if reserved {
            // a user that ignores directory permissions (root): the
            // comparison above still ran; the denial itself was not seen.
            eprintln!("pv_r4n_read_only_directory_matches_pin: permissions not enforced for this user");
        } else {
            assert_eq!(fallible.unwrap_err().0, io::ErrorKind::PermissionDenied);
            assert_eq!(pair.assert_same_listing(), before);
        }
        pair.remove();
    }

    /// An entry of the record's name exists already and is not a record
    /// written by the store: a shorter file, an empty file, a directory, and
    /// (unix) a dangling symbolic link.
    #[test]
    fn pv_r4n_existing_entries_match_pin() {
        let mut pair = Pair::open("existing");
        let nonces = [[0x10u8; 32], [0x20; 32], [0x30; 32], [0x40; 32]];
        for directory in [&pair.new_dir, &pair.pin_dir] {
            fs::write(directory.join(expected_name(&nonces[0])), b"ASPIS-MASK").unwrap();
            fs::write(directory.join(expected_name(&nonces[1])), b"").unwrap();
            fs::create_dir(directory.join(expected_name(&nonces[2]))).unwrap();
            #[cfg(unix)]
            std::os::unix::fs::symlink("no-such-target", directory.join(expected_name(&nonces[3]))).unwrap();
        }
        let before = pair.assert_same_listing();
        for nonce in nonces {
            #[cfg(not(unix))]
            if nonce == nonces[3] {
                continue;
            }
            assert!(!pair.reserve([7; 32], nonce));
            assert_eq!(pair.new.last_error(), None);
            assert_eq!(pair.reserve_fallible([7; 32], nonce), Ok(false));
        }
        assert_eq!(pair.assert_same_listing(), before);
        pair.remove();
    }

    /// Both stores on ONE directory: a nonce reserved by either is refused by
    /// the other, also after reopening, and the records are the same bytes.
    #[test]
    fn pv_r4n_new_and_pin_share_one_ledger() {
        let directory = temporary("shared");
        let mut new = DurableStateOnlyMaskNonceStore::open(&directory).unwrap();
        let mut pin = PinStore::open(&directory).unwrap();
        let mut generator = Generator(0xfeed_face_cafe_beef);
        let mut by_new = Vec::new();
        let mut by_pin = Vec::new();
        for _ in 0..32 {
            let (nonce, digest) = (generator.bytes32(), generator.bytes32());
            assert!(new.reserve(digest, nonce));
            assert!(!pin.reserve(digest, nonce));
            by_new.push((nonce, digest));
            let (nonce, digest) = (generator.bytes32(), generator.bytes32());
            assert!(pin.reserve(digest, nonce));
            assert!(!new.reserve(digest, nonce));
            by_pin.push((nonce, digest));
        }
        let mut new = DurableStateOnlyMaskNonceStore::open(&directory).unwrap();
        let mut pin = PinStore::open(&directory).unwrap();
        for (nonce, digest) in by_new.iter().chain(&by_pin) {
            assert!(!new.reserve(*digest, *nonce));
            assert!(!pin.reserve(*digest, *nonce));
            assert_eq!(fs::read(directory.join(expected_name(nonce))).unwrap(), expected_record(digest, nonce));
        }
        let entries = listing(&directory);
        assert_eq!(entries.len(), 64);
        // one permission mode for the records of both stores
        assert!(entries.iter().all(|entry| entry.mode == entries[0].mode && entry.is_file));
        fs::remove_dir_all(directory).unwrap();
    }

    /// Four threads with the new store and four with the pinned store race
    /// for one nonce in one directory: one winner in all.
    #[test]
    fn pv_r4n_mixed_race_has_exactly_one_winner() {
        for round in 0..8u8 {
            let directory = temporary("race");
            fs::create_dir_all(&directory).unwrap();
            let barrier = Arc::new(Barrier::new(9));
            let mut handles = Vec::new();
            for worker in 0..8u8 {
                let directory = directory.clone();
                let barrier = Arc::clone(&barrier);
                handles.push(thread::spawn(move || {
                    if worker % 2 == 0 {
                        let mut store = DurableStateOnlyMaskNonceStore::open(directory).unwrap();
                        barrier.wait();
                        store.reserve([worker; 32], [round; 32])
                    } else {
                        let mut store = PinStore::open(directory).unwrap();
                        barrier.wait();
                        store.reserve([worker; 32], [round; 32])
                    }
                }));
            }
            barrier.wait();
            let winners = handles
                .into_iter()
                .map(|handle| handle.join().unwrap())
                .filter(|won| *won)
                .count();
            assert_eq!(winners, 1);
            assert_eq!(listing(&directory).len(), 1);
            fs::remove_dir_all(directory).unwrap();
        }
    }

    /// `open` takes the argument types it took.
    #[test]
    fn pv_r4n_open_argument_types() {
        let directory = temporary("open-types");
        let text = directory.to_str().unwrap().to_string();
        let mut a = DurableStateOnlyMaskNonceStore::open(&directory).unwrap();
        let mut b = DurableStateOnlyMaskNonceStore::open(directory.clone()).unwrap();
        let mut c = DurableStateOnlyMaskNonceStore::open(text.as_str()).unwrap();
        let mut d = DurableStateOnlyMaskNonceStore::open(text.clone() + "/").unwrap();
        assert!(a.reserve([0; 32], [1; 32]));
        assert!(!b.reserve([0; 32], [1; 32]));
        assert!(!c.reserve([0; 32], [1; 32]));
        assert!(!d.reserve([0; 32], [1; 32]));
        assert!(d.reserve([0; 32], [2; 32]));
        assert_eq!(listing(&directory).len(), 2);
        fs::remove_dir_all(directory).unwrap();
    }

    // Body of reservation_digest at 10b79849eb3, independent of the fixed-input implementation.
    fn reservation_digest_pin(mask_nonce: &[u8; 32]) -> [u8; 32] {
        crate::host_hashv(&[ATTEMPT_RESERVATION_DOMAIN, mask_nonce])
    }

    #[test]
    fn pv_r4n_digest_matches_pin() {
        assert_eq!(ATTEMPT_RESERVATION_DOMAIN.len(), 39);
        let mut generator = Generator(0x6a09_e667_bb67_ae85);
        for nonce in edge_nonces().into_iter().chain((0..4096).map(|_| generator.bytes32())) {
            assert_eq!(reservation_digest(&nonce), reservation_digest_pin(&nonce));
        }
    }

    /// Caller-defined path adapters may change paths or panic at any conversion.
    /// Compare conversion counts, panics, errors, and resulting files with the old body.
    #[test]
    fn pv_r4n_effectful_open_matches_pin() {
        use std::cell::Cell;
        use std::panic::{catch_unwind, AssertUnwindSafe};
        struct Paths<'a> {
            paths: &'a [PathBuf; 3],
            calls: &'a Cell<usize>,
            panic_at: usize,
        }
        impl AsRef<Path> for Paths<'_> {
            fn as_ref(&self) -> &Path {
                let i = self.calls.get();
                self.calls.set(i + 1);
                assert_ne!(i + 1, self.panic_at, "path adapter panic");
                &self.paths[i]
            }
        }
        for panic_at in 0..=3 {
            for scenario in 0..4 {
                let root = temporary("effectful-open");
                let mut outcomes = Vec::new();
                let mut snapshots = Vec::new();
                for old in [false, true] {
                    let base = root.join(if old { "pin" } else { "new" });
                    fs::create_dir_all(&base).unwrap();
                    let paths = [base.join("created"), base.join("metadata"), base.join("retained")];
                    if scenario == 0 {
                        fs::create_dir(&paths[1]).unwrap();
                        fs::create_dir(&paths[2]).unwrap();
                    } else if scenario == 1 {
                        fs::write(&paths[0], b"blocks creation").unwrap();
                    } else if scenario == 2 {
                        fs::write(&paths[1], b"not a directory").unwrap();
                    } // scenario 3 leaves the metadata path missing.
                    let calls = Cell::new(0);
                    let argument = Paths { paths: &paths, calls: &calls, panic_at };
                    let result = catch_unwind(AssertUnwindSafe(|| {
                        if old {
                            PinStore::open(argument).map(|mut store| store.reserve([4; 32], [5; 32]))
                        } else {
                            DurableStateOnlyMaskNonceStore::open(argument).map(|mut store| store.reserve([4; 32], [5; 32]))
                        }
                    }));
                    let result = match result {
                        Ok(Ok(value)) => Ok(Ok(value)),
                        Ok(Err(error)) => Ok(Err((error.kind(), error.raw_os_error(), error.to_string()))),
                        Err(payload) => Err(payload.downcast_ref::<String>().cloned().unwrap_or_else(||
                            payload.downcast_ref::<&str>().unwrap().to_string())),
                    };
                    outcomes.push((result, calls.get()));
                    snapshots.push(paths.iter().map(|path| {
                        if path.is_dir() { (true, listing(path), Vec::new()) }
                        else { (false, Vec::new(), fs::read(path).unwrap_or_default()) }
                    }).collect::<Vec<_>>());
                }
                assert_eq!(outcomes[0], outcomes[1]);
                assert_eq!(snapshots[0], snapshots[1]);
                fs::remove_dir_all(root).unwrap();
            }
        }
    }

    /// The boundary's three functions that do not touch the file system.
    #[test]
    fn pv_r4n_boundary_error_functions() {
        let kinds = [
            io::ErrorKind::NotFound,
            io::ErrorKind::PermissionDenied,
            io::ErrorKind::AlreadyExists,
            io::ErrorKind::NotADirectory,
            io::ErrorKind::IsADirectory,
            io::ErrorKind::WriteZero,
            io::ErrorKind::Interrupted,
            io::ErrorKind::StorageFull,
            io::ErrorKind::ReadOnlyFilesystem,
            io::ErrorKind::InvalidInput,
            io::ErrorKind::Other,
        ];
        for kind in kinds {
            let error = io::Error::new(kind, "x");
            assert_eq!(<StdFs as NonceLedgerFs>::error_kind(&error), kind);
            assert_eq!(<StdFs as NonceLedgerFs>::already_exists(&error), kind == io::ErrorKind::AlreadyExists);
            let error = io::Error::from(kind);
            assert_eq!(<StdFs as NonceLedgerFs>::error_kind(&error), kind);
            assert_eq!(<StdFs as NonceLedgerFs>::already_exists(&error), kind == io::ErrorKind::AlreadyExists);
        }
        // the old `open`'s error value for a path that is not a directory
        let old = io::Error::new(
            io::ErrorKind::NotADirectory,
            "mask nonce ledger path is not a directory",
        );
        let new = <StdFs as NonceLedgerFs>::not_a_directory(NOT_A_DIRECTORY_MESSAGE);
        assert_eq!(new.kind(), old.kind());
        assert_eq!(new.to_string(), old.to_string());
        assert_eq!(new.raw_os_error(), old.raw_os_error());
        assert_eq!(RESERVATION_FILE_MODE, 0o600);
        assert_eq!(RESERVATION_NAME_LEN, 69);
    }

    // ---- the ledger logic on a scripted file system -----------------------

    #[derive(Debug, Clone, PartialEq, Eq)]
    enum Call {
        CreateDirAll,
        IsDir,
        NotADirectory(&'static str),
        CreateNew(Vec<u8>, u32),
        Write(Vec<u8>),
        SyncFile,
        SyncDir,
        ErrorKind(u8),
        AlreadyExists(u8),
        Close,
    }

    /// The point at which the scripted file system fails, and the code of
    /// the error (code 0 means "the entry exists already").
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum Fail {
        Never,
        CreateDirAll(u8),
        IsDir(u8),
        CreateNew(u8),
        Write(usize, u8),
        SyncFile(u8),
        SyncDir(u8),
    }

    thread_local! {
        /// The calls of the scripted primitives made on this thread (each
        /// test runs on its own thread), in order.
        static LOG: RefCell<Vec<Call>> = const { RefCell::new(Vec::new()) };
    }

    fn log(call: Call) {
        LOG.with(|log| log.borrow_mut().push(call));
    }

    fn take_log() -> Vec<Call> {
        LOG.with(|log| std::mem::take(&mut *log.borrow_mut()))
    }

    struct ScriptedFs {
        fail: Fail,
        is_dir: bool,
    }

    struct ScriptedFile {
        fail: Fail,
        writes: usize,
    }

    impl Drop for ScriptedFile {
        fn drop(&mut self) {
            log(Call::Close);
        }
    }

    #[derive(Debug, PartialEq, Eq)]
    struct ScriptedError(u8);

    impl NonceLedgerFs for ScriptedFs {
        type File = ScriptedFile;
        type Error = ScriptedError;
        type ErrorKind = u8;

        fn create_dir_all(&mut self) -> Result<(), ScriptedError> {
            log(Call::CreateDirAll);
            match self.fail {
                Fail::CreateDirAll(code) => Err(ScriptedError(code)),
                _ => Ok(()),
            }
        }
        fn is_dir(&mut self) -> Result<bool, ScriptedError> {
            log(Call::IsDir);
            match self.fail {
                Fail::IsDir(code) => Err(ScriptedError(code)),
                _ => Ok(self.is_dir),
            }
        }
        fn not_a_directory(message: &'static str) -> ScriptedError {
            log(Call::NotADirectory(message));
            ScriptedError(200)
        }
        fn create_new(&mut self, name: &[u8; RESERVATION_NAME_LEN], mode: u32) -> Result<ScriptedFile, ScriptedError> {
            log(Call::CreateNew(name.to_vec(), mode));
            match self.fail {
                Fail::CreateNew(code) => Err(ScriptedError(code)),
                _ => Ok(ScriptedFile { fail: self.fail, writes: 0 }),
            }
        }
        fn write_all(&mut self, file: &mut ScriptedFile, bytes: &[u8]) -> Result<(), ScriptedError> {
            log(Call::Write(bytes.to_vec()));
            file.writes += 1;
            match file.fail {
                Fail::Write(ordinal, code) if ordinal == file.writes => Err(ScriptedError(code)),
                _ => Ok(()),
            }
        }
        fn sync_file(&mut self, file: &ScriptedFile) -> Result<(), ScriptedError> {
            log(Call::SyncFile);
            match file.fail {
                Fail::SyncFile(code) => Err(ScriptedError(code)),
                _ => Ok(()),
            }
        }
        fn sync_dir(&mut self) -> Result<(), ScriptedError> {
            log(Call::SyncDir);
            match self.fail {
                Fail::SyncDir(code) => Err(ScriptedError(code)),
                _ => Ok(()),
            }
        }
        fn error_kind(error: &ScriptedError) -> u8 {
            log(Call::ErrorKind(error.0));
            error.0
        }
        fn already_exists(error: &ScriptedError) -> bool {
            log(Call::AlreadyExists(error.0));
            error.0 == 0
        }
    }

    fn scripted(fail: Fail) -> NonceLedger<ScriptedFs> {
        let _ = take_log();
        let fs = ScriptedFs { fail, is_dir: true };
        let ledger = match NonceLedger::open_in(fs) {
            Ok(ledger) => ledger,
            Err(error) => panic!("open_in failed: {error:?}"),
        };
        assert_eq!(take_log(), vec![Call::CreateDirAll, Call::IsDir]);
        ledger
    }

    /// The calls of the old `reserve_fallible` text, in its order, up to the
    /// failing one; `Close` is the drop of the file at the function's end.
    fn expected_calls(fail: Fail, digest: &[u8; 32], nonce: &[u8; 32]) -> (Vec<Call>, Result<bool, ScriptedError>) {
        let mut calls = vec![Call::CreateNew(expected_name(nonce).into_bytes(), 0o600)];
        if let Fail::CreateNew(code) = fail {
            // the guard `error.kind() == AlreadyExists`
            calls.push(Call::AlreadyExists(code));
            return (calls, if code == 0 { Ok(false) } else { Err(ScriptedError(code)) });
        }
        let parts: [&[u8]; 3] = [b"ASPIS-MASK-V1\0\0\0", digest, nonce];
        for (index, part) in parts.iter().enumerate() {
            calls.push(Call::Write(part.to_vec()));
            if let Fail::Write(ordinal, code) = fail {
                if ordinal == index + 1 {
                    calls.push(Call::Close);
                    return (calls, Err(ScriptedError(code)));
                }
            }
        }
        calls.push(Call::SyncFile);
        if let Fail::SyncFile(code) = fail {
            calls.push(Call::Close);
            return (calls, Err(ScriptedError(code)));
        }
        calls.push(Call::SyncDir);
        if let Fail::SyncDir(code) = fail {
            calls.push(Call::Close);
            return (calls, Err(ScriptedError(code)));
        }
        calls.push(Call::Close);
        (calls, Ok(true))
    }

    /// Every failure point of `reserve_fallible` and `reserve`: which
    /// primitives are called, in which order, with which arguments, and what
    /// is returned. A failure after `create_new` leaves the record in place
    /// (no primitive removes anything), and nothing is retried.
    #[test]
    fn pv_r4n_scripted_reserve_order_and_errors() {
        let fails = [
            Fail::Never,
            Fail::CreateNew(0),
            Fail::CreateNew(1),
            Fail::CreateNew(17),
            Fail::Write(1, 21),
            Fail::Write(2, 22),
            Fail::Write(3, 23),
            Fail::Write(1, 0),
            Fail::SyncFile(31),
            Fail::SyncFile(0),
            Fail::SyncDir(41),
            Fail::SyncDir(0),
        ];
        let mut generator = Generator(0x1357_9bdf_0246_8ace);
        for fail in fails {
            let (digest, nonce) = (generator.bytes32(), generator.bytes32());
            let (calls, result) = expected_calls(fail, &digest, &nonce);

            let mut ledger = scripted(fail);
            assert_eq!(ledger.reserve_fallible(digest, nonce), result, "{fail:?}");
            assert_eq!(take_log(), calls, "{fail:?}");
            assert_eq!(ledger.last_error(), None, "{fail:?}");

            // `reserve`: the same calls, then the kind of the error is kept
            let mut ledger = scripted(fail);
            let reserved = ledger.reserve(digest, nonce);
            let fallible_calls = calls.clone();
            let mut calls = calls;
            match &result {
                Ok(value) => {
                    assert_eq!(reserved, *value, "{fail:?}");
                    assert_eq!(ledger.last_error(), None, "{fail:?}");
                }
                Err(error) => {
                    assert!(!reserved, "{fail:?}");
                    calls.push(Call::ErrorKind(error.0));
                    assert_eq!(ledger.last_error(), Some(error.0), "{fail:?}");
                }
            }
            assert_eq!(take_log(), calls, "{fail:?}");

            // a later call clears the retained kind, and makes the same calls
            // again (nothing is remembered between calls but the kind)
            let again = ledger.reserve_fallible(digest, nonce);
            assert_eq!(again, result, "{fail:?}");
            assert_eq!(ledger.last_error(), None, "{fail:?}");
            assert_eq!(take_log(), fallible_calls, "{fail:?}");
        }
    }

    #[test]
    fn pv_r4n_scripted_open_order_and_errors() {
        let open = |fail: Fail, is_dir: bool| {
            let _ = take_log();
            let fs = ScriptedFs { fail, is_dir };
            let result = NonceLedger::open_in(fs).map(|ledger| ledger.last_error());
            (result, take_log())
        };
        assert_eq!(open(Fail::Never, true), (Ok(None), vec![Call::CreateDirAll, Call::IsDir]));
        assert_eq!(open(Fail::CreateDirAll(5), true), (Err(ScriptedError(5)), vec![Call::CreateDirAll]));
        assert_eq!(open(Fail::CreateDirAll(0), false), (Err(ScriptedError(0)), vec![Call::CreateDirAll]));
        assert_eq!(open(Fail::IsDir(6), true), (Err(ScriptedError(6)), vec![Call::CreateDirAll, Call::IsDir]));
        // not a directory: the error is the boundary's `not_a_directory` value
        assert_eq!(
            open(Fail::Never, false),
            (
                Err(ScriptedError(200)),
                vec![
                    Call::CreateDirAll,
                    Call::IsDir,
                    Call::NotADirectory("mask nonce ledger path is not a directory")
                ]
            )
        );
    }
}

// pv-r5: bodies from acd34a8e4c2, with only names, source parameter and
// getrandom::fill replaced by the scripted event. No new helper is called.
#[cfg(test)]
impl StateOnlyAttemptSecrets {
    fn generate_pinned(entropy: &mut impl EntropySource) -> Result<Self, StateOnlyAttemptEntropyError> {
        for _ in 0..ENTROPY_RETRY_LIMIT {
            let mut bytes = Zeroizing::new([0u8; 96]);
            entropy.fill(bytes.as_mut())?;

            let mut mask_nonce = [0u8; 32];
            let mut field_mask_entropy = Zeroizing::new([0u8; 32]);
            let mut leaf_salt_seed = Zeroizing::new([0u8; 32]);
            mask_nonce.copy_from_slice(&bytes[..32]);
            field_mask_entropy.copy_from_slice(&bytes[32..64]);
            leaf_salt_seed.copy_from_slice(&bytes[64..]);

            if mask_nonce != [0; 32] && *field_mask_entropy != [0; 32] && *leaf_salt_seed != [0; 32]
            {
                return Ok(Self {
                    mask_nonce,
                    field_mask_entropy,
                    leaf_salt_seed,
                });
            }
        }
        Err(StateOnlyAttemptEntropyError::RepeatedZeroBlock)
    }

    /// Generate fresh private attempt entropy for a preselected public nonce.
    ///
    /// A deployed proof binds this nonce to the proof-account address. Clients
    /// therefore generate the account keypair first and pass its public key
    /// here. The public nonce only needs to be unique; both secret seeds still
    /// come independently from the operating system and are zeroized on drop.
    fn generate_for_mask_nonce_pinned(
        entropy: &mut impl EntropySource,
        mask_nonce: [u8; 32],
    ) -> Result<Self, StateOnlyAttemptEntropyError> {
        if mask_nonce == [0; 32] {
            return Err(StateOnlyAttemptEntropyError::RepeatedZeroBlock);
        }
        for _ in 0..ENTROPY_RETRY_LIMIT {
            let mut bytes = Zeroizing::new([0u8; 64]);
            entropy.fill(bytes.as_mut())?;

            let mut field_mask_entropy = Zeroizing::new([0u8; 32]);
            let mut leaf_salt_seed = Zeroizing::new([0u8; 32]);
            field_mask_entropy.copy_from_slice(&bytes[..32]);
            leaf_salt_seed.copy_from_slice(&bytes[32..]);
            if *field_mask_entropy != [0; 32] && *leaf_salt_seed != [0; 32] {
                return Ok(Self {
                    mask_nonce,
                    field_mask_entropy,
                    leaf_salt_seed,
                });
            }
        }
        Err(StateOnlyAttemptEntropyError::RepeatedZeroBlock)
    }

}

#[cfg(test)]
mod pv_r5_entropy_tests {
    use super::*;

    // Script contains public fixture bytes only; live secrets stay in Zeroizing.
    #[derive(Clone)]
    struct Script {
        rejects: usize,
        zero_block: usize,
        fail_at: Option<usize>,
        draws: Vec<usize>,
    }
    impl EntropySource for Script {
        fn fill(&mut self, buf: &mut [u8]) -> Result<(), getrandom::Error> {
            let draw = self.draws.len();
            self.draws.push(buf.len());
            // Include partial effects on an error, as the OS boundary permits.
            buf[0] = 19;
            if self.fail_at == Some(draw) { return Err(getrandom::Error::UNSUPPORTED); }
            for (i, byte) in buf.iter_mut().enumerate() {
                *byte = ((i + draw) % 255 + 1) as u8;
            }
            if draw < self.rejects {
                buf[self.zero_block * 32..(self.zero_block + 1) * 32].fill(0);
            }
            Ok(())
        }
    }
    fn compare(a: Result<StateOnlyAttemptSecrets, StateOnlyAttemptEntropyError>, b: Result<StateOnlyAttemptSecrets, StateOnlyAttemptEntropyError>) {
        match (a, b) {
            (Ok(a), Ok(b)) => {
                assert_eq!(a.mask_nonce, b.mask_nonce);
                assert_eq!(&*a.field_mask_entropy, &*b.field_mask_entropy);
                assert_eq!(&*a.leaf_salt_seed, &*b.leaf_salt_seed);
            }
            (Err(StateOnlyAttemptEntropyError::RepeatedZeroBlock), Err(StateOnlyAttemptEntropyError::RepeatedZeroBlock)) => {}
            (Err(StateOnlyAttemptEntropyError::Os(a)), Err(StateOnlyAttemptEntropyError::Os(b))) => assert_eq!(a, b),
            _ => panic!("result mismatch"),
        }
    }
    #[test]
    fn pv_r5_entropy_scripted_differential() {
        for fixed in [false, true] {
            let blocks = if fixed { 2 } else { 3 };
            for zero_block in 0..blocks {
                for rejects in 0..=16 {
                    for fail_at in (0..16).map(Some).chain([None]) {
                        let mut a = Script { rejects, zero_block, fail_at, draws: Vec::new() };
                        let mut b = a.clone();
                        let ra = if fixed { StateOnlyAttemptSecrets::generate_for_mask_nonce_with_entropy([7;32], &mut a) } else { StateOnlyAttemptSecrets::generate_with_entropy(&mut a) };
                        let rb = if fixed { StateOnlyAttemptSecrets::generate_for_mask_nonce_pinned(&mut b, [7;32]) } else { StateOnlyAttemptSecrets::generate_pinned(&mut b) };
                        compare(ra, rb);
                        assert_eq!(a.draws, b.draws);
                        assert_eq!(a.draws.len(), fail_at.map_or(rejects.min(15)+1, |n| (n+1).min(rejects.min(15)+1)));
                        assert!(a.draws.iter().all(|n| *n == if fixed {64} else {96}));
                    }
                }
            }
        }
    }
    #[test]
    fn pv_r5_entropy_zero_nonce_no_draw() {
        let mut a = Script { rejects: 0, zero_block: 0, fail_at: Some(0), draws: Vec::new() };
        let mut b = a.clone();
        compare(StateOnlyAttemptSecrets::generate_for_mask_nonce_with_entropy([0;32], &mut a), StateOnlyAttemptSecrets::generate_for_mask_nonce_pinned(&mut b, [0;32]));
        assert!(a.draws.is_empty());
        assert!(b.draws.is_empty());
    }
    #[test]
    fn pv_r5_entropy_os_wrappers() {
        for _ in 0..16 {
            let a = StateOnlyAttemptSecrets::generate().unwrap();
            assert_ne!(a.mask_nonce, [0;32]);
            assert_ne!(*a.field_mask_entropy, [0;32]);
            assert_ne!(*a.leaf_salt_seed, [0;32]);
            let b = StateOnlyAttemptSecrets::generate_for_mask_nonce([7;32]).unwrap();
            assert_eq!(b.mask_nonce, [7;32]);
            assert_ne!(*b.field_mask_entropy, [0;32]);
            assert_ne!(*b.leaf_salt_seed, [0;32]);
        }
        assert!(matches!(StateOnlyAttemptSecrets::generate_for_mask_nonce([0;32]), Err(StateOnlyAttemptEntropyError::RepeatedZeroBlock)));
    }
}
