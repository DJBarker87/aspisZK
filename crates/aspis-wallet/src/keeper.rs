//! Status: target not yet established. Public-state preflight and operator-only
//! deposit selection. Never use the operator sampler for user notes (K3).
use crate::{
    notes::{generate_note, Note},
    submission::Rpc,
    terminal::Deployment,
    Error,
};
use aspis_pool::*;
use aspis_statement::{
    pool_v1::{
        root_history::{read_root_history_page_root_v1, validate_root_history_page_bytes_v1},
        *,
    },
    poseidon2::Digest,
};
use solana_program::pubkey::Pubkey;

const PAIR_LANES: usize = 8;

/// Verify the canonical output lane, exact live index and current retained root.
/// Missing, full or corrupt pages fail before funding/upload. Re-read after any
/// keeper deposit and recompile against the new live snapshot, without changing
/// user secrets or immutable public payment fields.
pub fn check_output_lane(
    rpc: &mut impl Rpc,
    d: &Deployment,
    request: &PoolV1PairForestTerminalRequestV1,
    index: u64,
) -> Result<(), Error> {
    let master = pool_v1_pair_forest_master_address(&d.pool, &d.mint).0;
    if request.pool_program != d.pool.to_bytes()
        || match request.public {
            PoolV1PairForestTerminalPaymentV1::PrivateTransfer(p) => p.pool,
            PoolV1PairForestTerminalPaymentV1::Withdrawal(p) => p.pool,
        } != master.to_bytes()
    {
        return Err(Error::InvalidBinding);
    }
    let id = pool_v1_pair_forest_output_lane_v1(request.public.nullifier())
        .map_err(|_| Error::InvalidBinding)?;
    // Privacy: the lane is a function of the note's nullifier, so a read of only that lane (and its root
    // page) would tell the RPC server three bits of the upcoming payment. Every call reads all eight lane
    // accounts, then all eight current root pages, in lane order, whatever the note is; the needed lane is
    // selected locally afterwards. Reads of the other lanes may fail without affecting the result.
    // The reads go through `read_owned_many` (one request per group where the transport supports it): the same
    // accounts in the same order, eight lanes then eight pages.
    let mut addresses = [Pubkey::default(); PAIR_LANES];
    for lane_index in 0..PAIR_LANES {
        addresses[lane_index] = pool_v1_pair_forest_lane_address(&d.pool, &master, lane_index as u8)
            .map_err(|_| Error::InvalidBinding)?
            .0;
    }
    let mut lane_bytes = fixed_lanes(rpc.read_owned_many(&addresses, d.pool));
    let mut pages = [Pubkey::default(); PAIR_LANES];
    for lane_index in 0..PAIR_LANES {
        // The page address depends only on public chain state of that lane, never on the note. A lane
        // that does not decode still costs the same read (page 0), so the sequence has a fixed length.
        let page_number = match lane_bytes[lane_index]
            .as_ref()
            .ok()
            .and_then(|b| decode_pool_v1_pair_forest_lane_state_v1(b, &POOL_V1_PAIR_EMPTY_ROOTS).ok())
        {
            Some(l) => root_history_location(l.tree.next_leaf_index).page_number,
            None => 0,
        };
        pages[lane_index] = pool_v1_root_page_address(&d.pool, &addresses[lane_index], page_number).0;
    }
    let mut page_bytes = fixed_lanes(rpc.read_owned_many(&pages, d.pool));
    let selected = usize::from(id);
    if selected >= PAIR_LANES {
        return Err(Error::InvalidBinding);
    }
    let address = addresses[selected];
    let bytes = std::mem::replace(&mut lane_bytes[selected], Err(Error::Failed))?;
    let lane = decode_pool_v1_pair_forest_lane_state_v1(&bytes, &POOL_V1_PAIR_EMPTY_ROOTS)
        .map_err(|_| Error::InvalidBinding)?;
    if lane.master != master.to_bytes() || lane.lane_id != id || lane.tree.next_leaf_index != index
    {
        return Err(Error::InvalidBinding);
    }
    // The page read above was for the lane's live index; `index == next_leaf_index` was just checked.
    let bytes = std::mem::replace(&mut page_bytes[selected], Err(Error::Failed))
        .map_err(|_| Error::OutputLaneUnprovisioned)?;
    check_page(address, index, &lane.tree.root, &bytes)
}

/// Exactly eight results; a transport that returned another count fails every lane (each then reads as failed).
fn fixed_lanes(results: Vec<Result<Vec<u8>, Error>>) -> [Result<Vec<u8>, Error>; PAIR_LANES] {
    if results.len() != PAIR_LANES {
        return std::array::from_fn(|_| Err(Error::Failed));
    }
    let mut it = results.into_iter();
    std::array::from_fn(|_| it.next().unwrap_or(Err(Error::Failed)))
}

pub fn check_page(lane: Pubkey, index: u64, root: &Digest, bytes: &[u8]) -> Result<(), Error> {
    if index >= POOL_V1_PAIR_CAPACITY
        || root_history_location(index).page_number != root_history_location(index + 1).page_number
    {
        return Err(Error::OutputLaneUnprovisioned);
    }
    let h =
        validate_root_history_page_bytes_v1(bytes).map_err(|_| Error::OutputLaneUnprovisioned)?;
    let location = root_history_location(index);
    if h.pool != lane.to_bytes()
        || h.page_number != location.page_number
        || h.first_sequence != location.page_number * POOL_V1_ROOT_HISTORY_CAPACITY as u64
        || h.filled != location.slot + 1
        || read_root_history_page_root_v1(bytes, index)
            .map_err(|_| Error::OutputLaneUnprovisioned)?
            != *root
    {
        return Err(Error::OutputLaneUnprovisioned);
    }
    Ok(())
}

/// Bounded operator-only search. Value is exactly one smallest asset unit.
/// Retain the returned authority/opening durably BEFORE depositing it. Exhaustion
/// is an error; no user-note retry or mutation is exposed by this API.
pub fn operator_note_for_lane(lane: u8, asset: u32, draw_budget: u32) -> Result<Note, Error> {
    if lane >= 8 || draw_budget == 0 {
        return Err(Error::InvalidBinding);
    }
    for _ in 0..draw_budget {
        let note = generate_note(1, asset)?;
        if pool_v1_pair_forest_deposit_lane_v1(&note.commitment())
            .map_err(|_| Error::InvalidBinding)?
            == lane
        {
            return Ok(note);
        }
    }
    Err(Error::Failed)
}

/// The operator's durable secret store must persist the full note authority
/// before returning success. No keeper deposit instruction escapes on failure.
pub trait RetainKeeper {
    fn retain_note(&mut self, note: &Note, lane: u8, index: u64) -> Result<(), Error>;
}
pub struct KeeperDeposit {
    pub instruction: solana_program::instruction::Instruction,
    pub commitment: Digest,
    pub lane: u8,
    pub index: u64,
}
/// One step of the public deposit-only keeper. Re-read public state after
/// finalization; repeat at near-full indices until `None`. A failed/unknown
/// submission retains the note and must be reconciled before planning again.
#[allow(clippy::too_many_arguments)]
pub fn provision_step(
    rpc: &mut impl Rpc,
    d: &Deployment,
    domain: [u8; 32],
    asset: u32,
    lane_id: u8,
    payer: Pubkey,
    owner: Pubkey,
    source: Pubkey,
    change_key: &crate::ChangeNoteKey,
    retain: &mut impl RetainKeeper,
) -> Result<Option<KeeperDeposit>, Error> {
    let master = pool_v1_pair_forest_master_address(&d.pool, &d.mint).0;
    let master_bytes = rpc.read_owned(master, d.pool)?;
    let state =
        decode_pool_v1_pair_forest_master_v1(&master_bytes).map_err(|_| Error::InvalidBinding)?;
    if state.identity.pool != master.to_bytes()
        || state.identity.asset_mint != d.mint.to_bytes()
        || state.identity.token_program != d.token_program.to_bytes()
        || state.identity.deployment_domain != domain
        || state.identity.asset_id.0 != asset
    {
        return Err(Error::InvalidBinding);
    }
    let address = pool_v1_pair_forest_lane_address(&d.pool, &master, lane_id)
        .map_err(|_| Error::InvalidBinding)?
        .0;
    let bytes = rpc.read_owned(address, d.pool)?;
    let lane = decode_pool_v1_pair_forest_lane_state_v1(&bytes, &POOL_V1_PAIR_EMPTY_ROOTS)
        .map_err(|_| Error::InvalidBinding)?;
    if lane.master != master.to_bytes() || lane.lane_id != lane_id {
        return Err(Error::InvalidBinding);
    }
    let index = lane.tree.next_leaf_index;
    if index >= POOL_V1_PAIR_CAPACITY {
        return Err(Error::InvalidBinding);
    }
    let page =
        pool_v1_root_page_address(&d.pool, &address, root_history_location(index).page_number).0;
    let bytes = rpc.read_owned(page, d.pool);
    let missing = bytes.is_err();
    if missing && index != 0 {
        return Err(Error::OutputLaneUnprovisioned);
    }
    if let Ok(bytes) = bytes {
        // A full last slot is deliberately rejected by check_page; validate the
        // full page using its header/root before authorizing its rollover.
        if index % 256 != 255 {
            check_page(address, index, &lane.tree.root, &bytes)?;
        } else {
            let h =
                validate_root_history_page_bytes_v1(&bytes).map_err(|_| Error::InvalidBinding)?;
            if h.pool != address.to_bytes()
                || h.page_number != index / 256
                || h.filled != 256
                || read_root_history_page_root_v1(&bytes, index)
                    .map_err(|_| Error::InvalidBinding)?
                    != lane.tree.root
            {
                return Err(Error::InvalidBinding);
            }
        }
    }
    if !needs_provision(index, missing) {
        return Ok(None);
    }
    let note = operator_note_for_lane(lane_id, asset, 1024)?;
    retain.retain_note(&note, lane_id, index)?;
    let instruction = crate::deposit::deposit_instruction(
        d,
        domain,
        payer,
        owner,
        source,
        index,
        index == 0,
        crate::delivery::Delivery {
            opening: note.opening(),
            change_key,
        },
    )?;
    Ok(Some(KeeperDeposit {
        instruction,
        commitment: note.commitment(),
        lane: lane_id,
        index,
    }))
}
fn needs_provision(index: u64, missing: bool) -> bool {
    missing || index % POOL_V1_ROOT_HISTORY_CAPACITY as u64 >= 254
}

#[cfg(test)]
mod tests {
    use super::*;
    use aspis_core::field::M31;
    use aspis_statement::pool_v1::root_history::initialize_root_history_page_bytes_v1;
    #[test]
    fn keeper_missing_full_wrong_root_and_rollover() {
        let lane = Pubkey::new_unique();
        let root = [M31(9); 8];
        assert_eq!(
            check_page(lane, 0, &root, &[]),
            Err(Error::OutputLaneUnprovisioned)
        );
        let mut page = vec![0; POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES];
        initialize_root_history_page_bytes_v1(&mut page, lane.to_bytes(), 0, &[root]).unwrap();
        assert_eq!(check_page(lane, 0, &root, &page), Ok(()));
        assert!(check_page(lane, 0, &[M31(8); 8], &page).is_err());
        assert!(check_page(Pubkey::new_unique(), 0, &root, &page).is_err());
        let mut full = vec![0; POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES];
        initialize_root_history_page_bytes_v1(&mut full, lane.to_bytes(), 0, &vec![root; 256])
            .unwrap();
        assert!(check_page(lane, 255, &root, &full).is_err());
        let mut next = vec![0; POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES];
        initialize_root_history_page_bytes_v1(&mut next, lane.to_bytes(), 1, &[root]).unwrap();
        assert_eq!(check_page(lane, 256, &root, &next), Ok(()));
    }
    /// Records every account read, one entry per request; serves nothing (every read fails).
    struct Reads {
        batched: bool,
        requests: Vec<Vec<Pubkey>>,
    }
    impl Rpc for Reads {
        fn rent(&mut self, _: usize) -> Result<u64, Error> { unreachable!() }
        fn slot(&mut self) -> Result<u64, Error> { unreachable!() }
        fn recent_slot(&mut self) -> Result<u64, Error> { unreachable!() }
        fn wait_until_slot(&mut self, _: u64) -> Result<(), Error> { unreachable!() }
        fn retain_plan(&mut self, _: &[solana_program::instruction::Instruction]) -> Result<(), Error> { unreachable!() }
        fn approve_funding(&mut self, _: Pubkey, _: &crate::upload::SelectedUpload, _: &[solana_program::instruction::Instruction]) -> Result<crate::submission::Finalized, Error> { unreachable!() }
        fn execute_batch(&mut self, _: &[Vec<solana_program::instruction::Instruction>], _: &crate::upload::SelectedUpload, _: Option<&solana_program::message::AddressLookupTableAccount>) -> Result<Vec<crate::submission::Finalized>, Error> { unreachable!() }
        fn read_owned(&mut self, a: Pubkey, _: Pubkey) -> Result<Vec<u8>, Error> {
            self.requests.push(vec![a]);
            Err(Error::Failed)
        }
        fn read_owned_many(&mut self, a: &[Pubkey], owner: Pubkey) -> Vec<Result<Vec<u8>, Error>> {
            if !self.batched {
                return a.iter().map(|x| self.read_owned(*x, owner)).collect();
            }
            self.requests.push(a.to_vec());
            a.iter().map(|_| Err(Error::Failed)).collect()
        }
        fn balance(&mut self, _: Pubkey) -> Result<u64, Error> { unreachable!() }
        fn fee(&mut self, _: &[solana_program::instruction::Instruction], _: Pubkey) -> Result<u64, Error> { unreachable!() }
    }
    /// Batched and one-at-a-time transports read the same sixteen accounts in the same order (eight lanes, then
    /// eight pages), whatever the note: a batched transport only groups them into two requests.
    #[test]
    fn output_lane_reads_same_accounts_batched_or_not() {
        use aspis_statement::pool_v1::PoolV1PairForestTerminalPaymentV1 as P;
        let d = Deployment {
            pool: Pubkey::new_from_array([1; 32]),
            mint: Pubkey::new_from_array([2; 32]),
            registry_program: Pubkey::new_from_array([3; 32]),
            verifier: Pubkey::new_from_array([5; 32]),
            token_program: Pubkey::new_from_array([6; 32]),
        };
        let master = pool_v1_pair_forest_master_address(&d.pool, &d.mint).0;
        let mut seen = Vec::new();
        for (batched, nullifier) in [(false, 9u32), (true, 9), (true, 10)] {
            let request = PoolV1PairForestTerminalRequestV1 {
                verifier_profile: [10; 32],
                verifier_release: [11; 32],
                pool_program: d.pool.to_bytes(),
                public: P::Withdrawal(PoolV1WithdrawalPublicV1 {
                    fee_amount: 0,
                    fee_payout_token_account: [0; 32],
                    delivery_digest: [0; 32],
                    pool: master.to_bytes(),
                    deployment_domain: [7; 32],
                    anchor_sequence: 1,
                    anchor_root: [M31(8); 8],
                    nullifier: [M31(nullifier); 8],
                    asset_id: M31(77),
                    amount: 100,
                    destination_token_account: [12; 32],
                    change_commitment: [M31(3); 8],
                }),
            };
            let mut rpc = Reads { batched, requests: Vec::new() };
            assert!(check_output_lane(&mut rpc, &d, &request, 0).is_err());
            assert_eq!(rpc.requests.len(), if batched { 2 } else { 16 });
            seen.push(rpc.requests.concat());
        }
        assert_eq!(seen[0].len(), 16);
        assert!(seen.iter().all(|s| *s == seen[0]));
        assert_eq!(fixed_lanes(vec![Ok(vec![1])]).iter().filter(|r| r.is_err()).count(), PAIR_LANES);
    }
    #[test]
    fn keeper_missing_near_full_and_healthy_schedule() {
        assert!(needs_provision(0, true));
        assert!(!needs_provision(1, false));
        assert!(needs_provision(254, false));
        assert!(needs_provision(255, false));
        assert!(!needs_provision(256, false));
    }
    #[test]
    fn keeper_operator_smallest_positive_targets_public_lane() {
        for lane in 0..8 {
            let n = operator_note_for_lane(lane, 77, 512).unwrap();
            assert_eq!(n.opening().value(), 1);
            assert_eq!(
                pool_v1_pair_forest_deposit_lane_v1(&n.commitment()).unwrap(),
                lane
            );
        }
        assert!(operator_note_for_lane(8, 77, 1).is_err());
    }
}
