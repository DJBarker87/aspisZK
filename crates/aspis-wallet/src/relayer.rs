//! Publication-only relay boundary. No wallet signer, identity or retry metadata.
use crate::{
    ciphertext_carrier::*,
    delivery::SealedDelivery,
    ledger::DeviceLedger,
    spend::{PreparedSpend, ProofArtifact},
    submission::{self, Finalized, Rpc},
    terminal::Deployment,
    upload::{CallKeys, RetainBase},
    Error,
};
use aspis_statement::pool_v1::*;
use solana_program::{instruction::Instruction, pubkey::Pubkey};

/// One table is published identically to all wallets. One payout for all rows.
#[derive(Clone, Debug)]
pub struct FeeTable {
    pub payout: [u8; 32],
    /// (asset id, transfer fee, withdrawal fee), in statement value units (below `VALUE_LIMIT`), NOT base units: the Pool
    /// pays `fee * unit` base units, `unit = 10^(decimals - 3)` above 3 decimals (see `units`).
    pub assets: Vec<(u32, u32, u32)>,
}
impl FeeTable {
    /// The fee the Pool pays out, in token base units, for a mint of `decimals` (value x unit, checked).
    pub fn fee_base_units(&self, asset: u32, withdrawal: bool, decimals: u8) -> Result<u64, Error> {
        crate::units::value_to_base_units(self.fee(asset, withdrawal)?, decimals)
    }
    pub fn fee(&self, asset: u32, withdrawal: bool) -> Result<u32, Error> {
        if self.payout == [0; 32] || self.assets.len() > 32 {
            return Err(Error::InvalidBinding);
        }
        let mut selected = None;
        for (id, transfer, withdraw) in &self.assets {
            if *transfer == 0
                || *withdraw == 0
                || *transfer >= aspis_statement::VALUE_LIMIT
                || *withdraw >= aspis_statement::VALUE_LIMIT
            {
                return Err(Error::InvalidValue);
            }
            if *id == asset {
                if selected.is_some() {
                    return Err(Error::InvalidAsset);
                }
                selected = Some(if withdrawal { *withdraw } else { *transfer });
            }
        }
        selected.ok_or(Error::InvalidAsset)
    }
    pub fn validate(&self, request: &PoolV1PairForestTerminalRequestV1) -> Result<(), Error> {
        let (asset, withdrawal, fee, payout) = match request.public {
            PoolV1PairForestTerminalPaymentV1::PrivateTransfer(p) => (
                p.asset_id.0,
                false,
                p.fee_amount,
                p.fee_payout_token_account,
            ),
            PoolV1PairForestTerminalPaymentV1::Withdrawal(p) => {
                (p.asset_id.0, true, p.fee_amount, p.fee_payout_token_account)
            }
        };
        if fee != self.fee(asset, withdrawal)? || payout != self.payout {
            return Err(Error::InvalidBinding);
        }
        Ok(())
    }
}

/// Wire fields: canonical ASQ8 v2 (388, including the statement's delivery digest), framed proof
/// artifact (56,503), and exact canonical v2 (`scheme_id = 0x02`) ciphertext payload (recipient
/// 1,232 B iff transfer, then change 136 B).
/// The ciphertexts are the ones sealed before proving; their digest is inside the proved statement,
/// so the service cannot substitute them. Enforcing exact canonical payload sizes prevents
/// arbitrary padding spam and length fingerprinting inside the Pool's `320..=2700 B` window.
pub struct PublicationRequest {
    request: PoolV1PairForestTerminalRequestV1,
    proof: Vec<u8>,
    delivery: SealedDelivery,
}
pub const PROOF_BYTES: usize = 56503;
const REQUEST_BYTES: usize = 388;
const V2_TRANSFER_CIPHERTEXTS_BYTES: usize =
    aspis_pq_notes::RECIPIENT_ENVELOPE_BYTES + aspis_pq_notes::CHANGE_ENVELOPE_BYTES;
const V2_WITHDRAWAL_CIPHERTEXTS_BYTES: usize = aspis_pq_notes::CHANGE_ENVELOPE_BYTES;
/// Largest canonical request body (a private transfer): the HTTP size cap of the relayer service.
pub const MAX_REQUEST_BYTES: usize = REQUEST_BYTES + PROOF_BYTES + V2_TRANSFER_CIPHERTEXTS_BYTES;
impl PublicationRequest {
    pub fn from_artifact(artifact: ProofArtifact) -> Result<Self, Error> {
        let value = Self {
            request: *artifact.request(),
            proof: artifact.proof().to_vec(),
            delivery: artifact.delivery().clone(),
        };
        // The wallet's proof nonce reservation is retained locally, never sent.
        Self::decode(&value.encode()?)
    }
    pub fn encode(&self) -> Result<Vec<u8>, Error> {
        let mut bytes = encode_pool_v1_pair_forest_terminal_request_v1(&self.request)
            .map_err(|_| Error::InvalidBinding)?
            .to_vec();
        bytes.extend_from_slice(&self.proof);
        if let Some(recipient) = self.delivery.recipient_ciphertext() {
            bytes.extend_from_slice(recipient);
        }
        bytes.extend_from_slice(self.delivery.change_ciphertext());
        Ok(bytes)
    }
    pub fn decode(bytes: &[u8]) -> Result<Self, Error> {
        let request = decode_pool_v1_pair_forest_terminal_request_v1(
            bytes.get(..REQUEST_BYTES).ok_or(Error::InvalidBinding)?,
        )
        .map_err(|_| Error::InvalidBinding)?;
        let transfer = matches!(
            request.public,
            PoolV1PairForestTerminalPaymentV1::PrivateTransfer(_)
        );
        let expected_ct_len = if transfer {
            V2_TRANSFER_CIPHERTEXTS_BYTES
        } else {
            V2_WITHDRAWAL_CIPHERTEXTS_BYTES
        };
        if bytes.len() != REQUEST_BYTES + PROOF_BYTES + expected_ct_len {
            return Err(Error::InvalidBinding);
        }
        let payload = REQUEST_BYTES + PROOF_BYTES;
        let recipient: Option<[u8; aspis_pq_notes::RECIPIENT_ENVELOPE_BYTES]> = if transfer {
            Some(
                bytes[payload..payload + aspis_pq_notes::RECIPIENT_ENVELOPE_BYTES]
                    .try_into()
                    .unwrap(),
            )
        } else {
            None
        };
        let change: [u8; aspis_pq_notes::CHANGE_ENVELOPE_BYTES] = bytes
            [bytes.len() - aspis_pq_notes::CHANGE_ENVELOPE_BYTES..]
            .try_into()
            .unwrap();
        let delivery = SealedDelivery::from_ciphertexts(recipient, change)?;
        // The proved statement must commit to exactly these ciphertext bytes. The service refuses
        // a substituted carrier before it funds anything.
        if !delivery.matches(&request) {
            return Err(Error::InvalidBinding);
        }
        let value = Self {
            request,
            proof: bytes[REQUEST_BYTES..payload].to_vec(),
            delivery,
        };
        value.index()?;
        // Validate canonical v2 carrier encoding/presence before funding.
        TxV1CiphertextCarrierV2::from_terminal_pq_v2(
            &value.request,
            [1; 32],
            0,
            1,
            value.delivery.recipient_ciphertext().copied(),
            *value.delivery.change_ciphertext(),
        )
        .map_err(|_| Error::InvalidBinding)?;
        Ok(value)
    }
    pub fn request(&self) -> &PoolV1PairForestTerminalRequestV1 {
        &self.request
    }
    fn index(&self) -> Result<u64, Error> {
        let after = decode_pool_v1_pair_verified_afterstate_v1(
            self.proof
                .get(..POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES)
                .ok_or(Error::InvalidBinding)?,
        )
        .map_err(|_| Error::InvalidBinding)?;
        after
            .next_pair_index
            .checked_sub(1)
            .ok_or(Error::InvalidBinding)
    }
    pub(crate) fn terminal_pair(
        &self,
        artifact: &ProofArtifact,
        d: &Deployment,
        checkpoint: Pubkey,
    ) -> Result<[Instruction; 2], Error> {
        let carrier = TxV1CiphertextCarrierV2::from_terminal_pq_v2(
            &self.request,
            artifact.used_key(),
            0,
            1,
            self.delivery.recipient_ciphertext().copied(),
            *self.delivery.change_ciphertext(),
        )
        .map_err(|_| Error::InvalidBinding)?;
        Ok([
            build_tx_v1_ciphertext_carrier_instruction_v2(&carrier, artifact.upload().base())
                .map_err(|_| Error::InvalidBinding)?,
            crate::terminal::terminal_instruction(
                artifact,
                d,
                artifact.upload().base(),
                checkpoint,
            )?,
        ])
    }
    /// Fee table and output-lane check (`keeper::check_output_lane`) before anything is funded. The returned token
    /// lets `submit_preflighted` skip repeating the same check moments later.
    pub fn preflight(
        &self,
        rpc: &mut impl Rpc,
        table: &FeeTable,
        d: &Deployment,
    ) -> Result<Preflighted, Error> {
        table.validate(&self.request)?;
        let index = self.index()?;
        crate::keeper::check_output_lane(rpc, d, &self.request, index)?;
        Ok(Preflighted {
            index,
            nullifier: *self.request.public.nullifier(),
        })
    }
    /// Service side only: retain a fresh service base before any funding. Runs `preflight` itself.
    pub fn submit(
        self,
        rpc: &mut impl Rpc,
        retain: &mut impl RetainBase,
        table: &FeeTable,
        d: &Deployment,
        upload_program: Pubkey,
        funding: Pubkey,
        reserve: u64,
    ) -> Result<Finalized, Error> {
        let checked = self.preflight(rpc, table, d)?;
        self.submit_preflighted(checked, rpc, retain, table, d, upload_program, funding, reserve)
    }
    /// `submit` after a `preflight` of this same request that nothing was sent after: the output-lane check is not
    /// repeated (its result could change after this call just as well as between the two). The token must come from
    /// this request (same nullifier and output index), otherwise nothing is done.
    #[allow(clippy::too_many_arguments)]
    pub fn submit_preflighted(
        self,
        checked: Preflighted,
        rpc: &mut impl Rpc,
        retain: &mut impl RetainBase,
        table: &FeeTable,
        d: &Deployment,
        upload_program: Pubkey,
        funding: Pubkey,
        reserve: u64,
    ) -> Result<Finalized, Error> {
        table.validate(&self.request)?;
        let index = self.index()?;
        if checked.index != index || checked.nullifier != *self.request.public.nullifier() {
            return Err(Error::InvalidBinding);
        }
        let upload = CallKeys::fresh(upload_program, retain)?.select(0)?;
        let artifact = ProofArtifact {
            request: self.request,
            delivery: self.delivery.clone(),
            proof: self.proof.clone(),
            upload,
            next_pair_index: index,
        };
        submission::submit_inner(
            rpc,
            artifact,
            d,
            funding,
            Pubkey::default(),
            &submission::terminal_resources(1_400_000)?,
            reserve,
            None,
            Some(&self),
        )
    }
}

/// Evidence that `PublicationRequest::preflight` passed for one request (its output index and nullifier). Only
/// `preflight` constructs it.
#[derive(Debug)]
pub struct Preflighted {
    index: u64,
    nullifier: aspis_statement::poseidon2::Digest,
}

/// Application transport makes exactly one publication POST per fresh proof.
/// A refusal/rejection consumes it. Unknown outcomes must be reconciled before
/// proceeding; the application must never invoke the self-funded submit path.
pub trait RelayTransport {
    fn submit(&mut self, publication: &[u8]) -> Result<Finalized, Error>;
}
pub fn prove_and_submit(
    prepared: &mut PreparedSpend,
    ledger: &DeviceLedger,
    upload_program: Pubkey,
    retain: &mut impl RetainBase,
    relay: &mut impl RelayTransport,
    table: &FeeTable,
) -> Result<Finalized, Error> {
    table.validate(prepared.request())?;
    let artifact = prepared.prove(ledger, upload_program, retain)?;
    let request = PublicationRequest::from_artifact(artifact)?;
    relay.submit(&request.encode()?)
}

/// Minimal native HTTP transport; a TLS reverse proxy can serve a deployment.
/// The address is application configuration, never a per-payment URL or query.
pub struct HttpRelay {
    pub address: String,
}
impl HttpRelay {
    fn exchange(&self, method: &str, path: &str, body: &[u8]) -> Result<(u16, Vec<u8>), Error> {
        use std::io::{Read, Write};
        let mut stream = std::net::TcpStream::connect(&self.address).map_err(|_| Error::Failed)?;
        stream
            .set_read_timeout(Some(std::time::Duration::from_secs(600)))
            .map_err(|_| Error::Failed)?;
        write!(stream,"{method} {path} HTTP/1.1\r\nHost: {}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",self.address,body.len()).map_err(|_|Error::Failed)?;
        stream.write_all(body).map_err(|_| Error::Failed)?;
        let mut result = Vec::new();
        stream
            .take(16384)
            .read_to_end(&mut result)
            .map_err(|_| Error::Failed)?;
        let split = result
            .windows(4)
            .position(|w| w == b"\r\n\r\n")
            .ok_or(Error::Failed)?;
        let header = std::str::from_utf8(&result[..split]).map_err(|_| Error::Failed)?;
        let status = header
            .split_whitespace()
            .nth(1)
            .ok_or(Error::Failed)?
            .parse()
            .map_err(|_| Error::Failed)?;
        Ok((status, result[split + 4..].to_vec()))
    }
    pub fn fee_table(&self) -> Result<FeeTable, Error> {
        let (status, bytes) = self.exchange("GET", "/fees", &[])?;
        if status != 200 {
            return Err(Error::Failed);
        }
        let v: serde_json::Value = serde_json::from_slice(&bytes).map_err(|_| Error::Failed)?;
        let payout = v["payout_token_account"]
            .as_str()
            .ok_or(Error::InvalidBinding)?
            .parse::<Pubkey>()
            .map_err(|_| Error::InvalidBinding)?
            .to_bytes();
        let assets = v["fee_table"]
            .as_array()
            .ok_or(Error::InvalidBinding)?
            .iter()
            .map(|r| {
                let n = |i| {
                    r[i].as_u64()
                        .and_then(|v| u32::try_from(v).ok())
                        .ok_or(Error::InvalidValue)
                };
                Ok((n(0)?, n(1)?, n(2)?))
            })
            .collect::<Result<Vec<_>, Error>>()?;
        Ok(FeeTable { payout, assets })
    }
}
impl RelayTransport for HttpRelay {
    fn submit(&mut self, publication: &[u8]) -> Result<Finalized, Error> {
        let (status, body) = self.exchange("POST", "/submit", publication)?;
        match (status, body.as_slice()) {
            (200, b"finalized") => Ok(Finalized::Success),
            (409, b"reprove") => Ok(Finalized::Rejected),
            _ => Err(Error::Failed), // reconcile unknown outcome; never auto-retry
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn fixed_fee_table_is_only_public_asset_and_variant() {
        let mut table = FeeTable {
            payout: [9; 32],
            assets: vec![(77, 37, 41)],
        };
        assert_eq!(table.fee(77, false), Ok(37));
        assert_eq!(table.fee(77, true), Ok(41));
        assert!(table.fee(78, false).is_err());
        table.assets.push((77, 37, 41));
        assert!(table.fee(77, false).is_err());
        table.assets = vec![(77, aspis_statement::VALUE_LIMIT, 41)];
        assert!(table.fee(77, false).is_err());
    }
    #[test]
    fn publication_decoder_rejects_unframed_and_metadata() {
        for n in [0, 355, 356, 387, 388, 57035, 57180] {
            assert!(PublicationRequest::decode(&vec![0; n]).is_err());
        }
    }
    fn wire(delivery: &SealedDelivery, request: PoolV1PairForestTerminalRequestV1) -> Vec<u8> {
        use aspis_core::field::M31;
        let after = PoolV1PairVerifiedAfterstateV1 {
            next_pair_index: 21,
            next_root: [M31(1); 8],
            next_frontier: [[M31(2); 8]; POOL_V1_PAIR_TREE_DEPTH],
        };
        let mut proof = encode_pool_v1_pair_verified_afterstate_v1(&after).unwrap().to_vec();
        proof.resize(PROOF_BYTES, 42);
        let mut bytes = encode_pool_v1_pair_forest_terminal_request_v1(&delivery.bind(request)).unwrap().to_vec();
        bytes.extend_from_slice(&proof);
        if let Some(r) = delivery.recipient_ciphertext() {
            bytes.extend_from_slice(r);
        }
        bytes.extend_from_slice(delivery.change_ciphertext());
        bytes
    }
    /// Any chain or retention call fails the test: `submit_preflighted` must refuse a token from another request
    /// before it reads, retains or sends anything.
    struct NoCalls;
    impl Rpc for NoCalls {
        fn rent(&mut self, _: usize) -> Result<u64, Error> { panic!("rent") }
        fn slot(&mut self) -> Result<u64, Error> { panic!("slot") }
        fn recent_slot(&mut self) -> Result<u64, Error> { panic!("recent_slot") }
        fn wait_until_slot(&mut self, _: u64) -> Result<(), Error> { panic!("wait") }
        fn retain_plan(&mut self, _: &[Instruction]) -> Result<(), Error> { panic!("retain_plan") }
        fn approve_funding(&mut self, _: Pubkey, _: &crate::upload::SelectedUpload, _: &[Instruction]) -> Result<Finalized, Error> { panic!("fund") }
        fn execute_batch(&mut self, _: &[Vec<Instruction>], _: &crate::upload::SelectedUpload, _: Option<&solana_program::message::AddressLookupTableAccount>) -> Result<Vec<Finalized>, Error> { panic!("send") }
        fn read_owned(&mut self, _: Pubkey, _: Pubkey) -> Result<Vec<u8>, Error> { panic!("read") }
        fn balance(&mut self, _: Pubkey) -> Result<u64, Error> { panic!("balance") }
        fn fee(&mut self, _: &[Instruction], _: Pubkey) -> Result<u64, Error> { panic!("fee") }
    }
    impl RetainBase for NoCalls {
        fn retain(&mut self, _: Pubkey, _: &[u8; 32]) -> Result<(), Error> { panic!("retain") }
    }
    #[test]
    fn preflight_token_binds_index_and_nullifier() {
        let delivery = crate::delivery::test_delivery(true);
        let request = PublicationRequest::decode(&wire(&delivery, transfer_template())).unwrap();
        let table = FeeTable { payout: [9; 32], assets: vec![(77, 37, 41)] };
        let d = Deployment {
            pool: Pubkey::new_from_array([3; 32]),
            mint: Pubkey::new_from_array([2; 32]),
            registry_program: Pubkey::new_from_array([6; 32]),
            verifier: Pubkey::new_from_array([7; 32]),
            token_program: Pubkey::new_from_array([8; 32]),
        };
        let index = request.index().unwrap();
        let nullifier = *request.request().public.nullifier();
        let mut other = nullifier;
        other[0] = aspis_core::field::M31(if other[0] == aspis_core::field::M31(5) { 6 } else { 5 });
        for token in [
            Preflighted { index: index + 1, nullifier },
            Preflighted { index, nullifier: other },
        ] {
            let request = PublicationRequest::decode(&request.encode().unwrap()).unwrap();
            assert_eq!(
                request.submit_preflighted(token, &mut NoCalls, &mut NoCalls, &table, &d, Pubkey::new_unique(), Pubkey::new_unique(), 1),
                Err(Error::InvalidBinding)
            );
        }
    }
    fn transfer_template() -> PoolV1PairForestTerminalRequestV1 {
        use aspis_core::field::M31;
        PoolV1PairForestTerminalRequestV1 {
            verifier_profile: [1; 32],
            verifier_release: [2; 32],
            pool_program: [3; 32],
            public: PoolV1PairForestTerminalPaymentV1::PrivateTransfer(PoolV1PrivateTransferPublicV1 {
                fee_amount: 37,
                fee_payout_token_account: [9; 32],
                delivery_digest: [0; 32],
                pool: [4; 32],
                deployment_domain: [5; 32],
                anchor_sequence: 0,
                anchor_root: [M31(6); 8],
                nullifier: [M31(7); 8],
                asset_id: M31(77),
                recipient_commitment: [M31(8); 8],
                change_commitment: [M31(9); 8],
            }),
        }
    }
    /// The service cannot substitute carrier ciphertexts: the proved statement commits to their digest, and
    /// the service refuses any other bytes before funding anything.
    #[test]
    fn s5_service_refuses_substituted_ciphertexts_and_passes_the_carrier_unchanged() {
        let good = crate::delivery::test_delivery(true);
        let other = crate::delivery::test_delivery(true);
        assert_ne!(good.digest(), other.digest());
        let bytes = wire(&good, transfer_template());
        assert_eq!(bytes.len(), 388 + PROOF_BYTES + V2_TRANSFER_CIPHERTEXTS_BYTES);
        let decoded = PublicationRequest::decode(&bytes).unwrap();
        assert_eq!(decoded.encode().unwrap(), bytes, "the carrier travels byte for byte");
        let payload = 388 + PROOF_BYTES;
        let recip_len = aspis_pq_notes::RECIPIENT_ENVELOPE_BYTES;
        for (name, range, with) in [
            ("recipient ciphertext", payload..payload + recip_len, other.recipient_ciphertext().unwrap().as_slice()),
            ("change ciphertext", payload + recip_len..payload + V2_TRANSFER_CIPHERTEXTS_BYTES, other.change_ciphertext().as_slice()),
        ] {
            let mut m = bytes.clone();
            m[range].copy_from_slice(with);
            assert_eq!(PublicationRequest::decode(&m).err(), Some(Error::InvalidBinding), "{name}");
        }
        for offset in [
            payload,
            payload + 100,
            payload + recip_len - 1,
            payload + recip_len,
            payload + V2_TRANSFER_CIPHERTEXTS_BYTES - 1,
        ] {
            let mut m = bytes.clone();
            m[offset] ^= 1;
            assert!(PublicationRequest::decode(&m).is_err(), "byte {offset}");
        }
        // Arbitrary padding within the Pool's 320..=2700 B window is rejected by the relayer.
        let mut padded = bytes.clone();
        padded.push(0);
        assert_eq!(PublicationRequest::decode(&padded).err(), Some(Error::InvalidBinding));
        // A legacy v1-sized body (288 B ciphertexts) or withdrawal-sized body (136 B) cannot carry a transfer statement.
        assert!(PublicationRequest::decode(&bytes[..payload + 288]).is_err());
        assert!(PublicationRequest::decode(&bytes[..payload + V2_WITHDRAWAL_CIPHERTEXTS_BYTES]).is_err());
        // Statement digest flipped: the carrier no longer matches.
        let mut m = bytes.clone();
        m[388 - 1] ^= 1;
        assert_eq!(PublicationRequest::decode(&m).err(), Some(Error::InvalidBinding));
    }
    #[test]
    fn canonical_body_lengths_and_the_http_cap() {
        let transfer = wire(&crate::delivery::test_delivery(true), transfer_template());
        assert_eq!(transfer.len(), MAX_REQUEST_BYTES);
        assert_eq!(transfer.len(), 58_259);
        assert!(PublicationRequest::decode(&transfer).is_ok());
        let withdrawal = wire(&crate::delivery::test_delivery(false), withdrawal_template());
        assert_eq!(withdrawal.len(), 57_027);
        assert!(withdrawal.len() < MAX_REQUEST_BYTES);
        assert!(PublicationRequest::decode(&withdrawal).is_ok());
    }
    fn withdrawal_template() -> PoolV1PairForestTerminalRequestV1 {
        use aspis_core::field::M31;
        PoolV1PairForestTerminalRequestV1 {
            verifier_profile: [1; 32],
            verifier_release: [2; 32],
            pool_program: [3; 32],
            public: PoolV1PairForestTerminalPaymentV1::Withdrawal(PoolV1WithdrawalPublicV1 {
                fee_amount: 41,
                fee_payout_token_account: [9; 32],
                delivery_digest: [0; 32],
                pool: [4; 32],
                deployment_domain: [5; 32],
                anchor_sequence: 0,
                anchor_root: [M31(6); 8],
                nullifier: [M31(7); 8],
                asset_id: M31(77),
                amount: 100,
                destination_token_account: [12; 32],
                change_commitment: [M31(9); 8],
            }),
        }
    }
}
