//! Status: target not yet established. SIMD-0385 assembly using the same Solana
//! compiler/serializer as devnet_spend; no wallet wire encoder.
use crate::Error;
use solana_address_v1::Address;
use solana_hash_v1::Hash;
use solana_instruction_v1::{AccountMeta as V1AccountMeta, Instruction as V1Instruction};
use solana_message_v1::{v1, VersionedMessage};
use solana_program::{instruction::Instruction, pubkey::Pubkey};
use solana_signature_v1::Signature;
use solana_transaction_v1::versioned::VersionedTransaction;

/// SIMD-0385 v1 envelope, also used by the 15 November devnet_spend signer.
pub const MAX_SIGNED_TRANSACTION_WIRE_BYTES_V1: usize = 4096;

// Conversion copied from lane_forest_transaction_v1::to_v1_instruction_v2;
// only the local error type/name changes. The Solana compiler owns encoding.
fn to_v1_instruction(instruction: &Instruction) -> Result<V1Instruction, Error> {
    if instruction.data.len() > usize::from(u16::MAX) {
        return Err(Error::TransactionV1Compile);
    }
    Ok(V1Instruction {
        program_id: Address::from(instruction.program_id.to_bytes()),
        accounts: instruction
            .accounts
            .iter()
            .map(|meta| V1AccountMeta {
                pubkey: Address::from(meta.pubkey.to_bytes()),
                is_signer: meta.is_signer,
                is_writable: meta.is_writable,
            })
            .collect(),
        data: instruction.data.clone(),
    })
}

/// Resource requests live in the v1 config. ComputeBudget instructions are
/// consumed here, never sent to the runtime; callers bind carrier ordinals
/// after removing them. No Legacy/v0 branch exists.
pub fn message(
    instructions: &[Instruction],
    payer: Pubkey,
    blockhash: [u8; 32],
) -> Result<VersionedMessage, Error> {
    let budget = solana_program::pubkey!("ComputeBudget111111111111111111111111111111");
    let (resources, body): (Vec<_>, Vec<_>) =
        instructions.iter().partition(|i| i.program_id == budget);
    crate::submission::validate_resources(&resources.into_iter().cloned().collect::<Vec<_>>())?;
    let mut config = v1::TransactionConfig::empty()
        .with_priority_fee(0)
        .with_compute_unit_limit(1_400_000)
        .with_loaded_accounts_data_size_limit(8 * 1024 * 1024)
        .with_heap_size(256 * 1024);
    for ix in instructions.iter().filter(|i| i.program_id == budget) {
        let value = u32::from_le_bytes(
            ix.data[1..5]
                .try_into()
                .map_err(|_| Error::InvalidBinding)?,
        );
        config = match ix.data[0] {
            1 => config.with_heap_size(value),
            2 => config.with_compute_unit_limit(value),
            _ => return Err(Error::InvalidBinding),
        };
    }
    let ixs = body
        .into_iter()
        .map(to_v1_instruction)
        .collect::<Result<Vec<_>, _>>()?;
    // Same try_compile_with_config as the demonstration and existing v1 module.
    let m = v1::Message::try_compile_with_config(
        &Address::from(payer.to_bytes()),
        &ixs,
        Hash::new_from_array(blockhash),
        config,
    )
    .map_err(|_| Error::TransactionV1Compile)?;
    if m.account_keys.len() > 64 {
        return Err(Error::TransactionV1TooManyKeys);
    }
    let m = VersionedMessage::V1(m);
    m.sanitize().map_err(|_| Error::TransactionV1Compile)?;
    Ok(m)
}

pub fn wire(message: VersionedMessage, signatures: Vec<[u8; 64]>) -> Result<Vec<u8>, Error> {
    let tx = VersionedTransaction {
        signatures: signatures.into_iter().map(Signature::from).collect(),
        message,
    };
    tx.sanitize().map_err(|_| Error::TransactionV1Compile)?;
    let bytes = wincode::serialize(&tx).map_err(|_| Error::TransactionV1Compile)?;
    if bytes.len() > MAX_SIGNED_TRANSACTION_WIRE_BYTES_V1 {
        return Err(Error::TransactionV1TooLarge);
    }
    Ok(bytes)
}
