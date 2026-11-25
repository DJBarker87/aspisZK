//! Status: target not yet established. One approval, immutable request, gross
//! lamport allowance and finite entry-call budget. Errors never replenish either.
use crate::{
    ledger::DeviceLedger,
    spend::{PreparedSpend, ProofArtifact},
    submission::Rpc,
    terminal::Deployment,
    upload::RetainBase,
    Error,
};
use aspis_statement::pool_v1::*;
use solana_program::pubkey::Pubkey;

pub struct PaymentSession {
    prepared: PreparedSpend,
    pub(crate) budget: SessionBudget,
}
pub(crate) struct SessionBudget {
    request: PoolV1PairForestTerminalRequestV1,
    payer: Pubkey,
    allowance: u64,
    remaining_calls: u32,
    pending: Vec<[u8; 32]>,
}
impl PaymentSession {
    pub fn approve(
        rpc: &mut impl Rpc,
        prepared: PreparedSpend,
        payer: Pubkey,
        allowance: u64,
        calls: u32,
    ) -> Result<Self, Error> {
        crate::validate_call_budget(calls)?;
        if allowance == 0 || calls == 0 || prepared.calls() != 0 {
            return Err(Error::InvalidBinding);
        }
        let budget = SessionBudget::approve(rpc, *prepared.request(), payer, allowance, calls)?;
        Ok(Self { prepared, budget })
    }
    pub fn request(&self) -> &PoolV1PairForestTerminalRequestV1 {
        self.prepared.request()
    }
    pub fn calls(&self) -> u32 {
        self.prepared.calls()
    }
    pub fn remaining_allowance(&self) -> u64 {
        self.budget.allowance
    }
    pub fn prove(
        &mut self,
        rpc: &mut (impl Rpc + RetainBase),
        deployment: &Deployment,
        ledger: &DeviceLedger,
        upload: Pubkey,
    ) -> Result<ProofArtifact, Error> {
        self.budget.begin_call()?;
        crate::keeper::check_output_lane(
            rpc,
            deployment,
            self.prepared.request(),
            self.prepared.next_pair_index(),
        )?;
        let artifact = self.prepared.prove(ledger, upload, rpc)?;
        self.budget.pending.push(artifact.used_key());
        Ok(artifact)
    }
}
impl SessionBudget {
    pub(crate) fn approve(
        rpc: &mut impl Rpc,
        request: PoolV1PairForestTerminalRequestV1,
        payer: Pubkey,
        allowance: u64,
        calls: u32,
    ) -> Result<Self, Error> {
        crate::validate_call_budget(calls)?;
        if allowance == 0 || calls == 0 {
            return Err(Error::InvalidBinding);
        }
        let bytes = encode_pool_v1_pair_forest_terminal_request_v1(&request)
            .map_err(|_| Error::InvalidBinding)?;
        rpc.approve_payment(&bytes, allowance, calls)?;
        Ok(Self {
            request,
            payer,
            allowance,
            remaining_calls: calls,
            pending: Vec::new(),
        })
    }
    pub(crate) fn begin_call(&mut self) -> Result<(), Error> {
        crate::spend::charge_call(&mut self.remaining_calls)
    }
    #[cfg(test)]
    pub(crate) fn record_test_artifact(&mut self, artifact: &ProofArtifact) {
        self.pending.push(artifact.used_key());
    }
    pub(crate) fn consume_artifact(
        &mut self,
        artifact: &ProofArtifact,
        payer: Pubkey,
    ) -> Result<(), Error> {
        if artifact.request() != &self.request || payer != self.payer {
            return Err(Error::InvalidBinding);
        }
        let index = self
            .pending
            .iter()
            .position(|key| *key == artifact.used_key())
            .ok_or(Error::InvalidBinding)?;
        self.pending.remove(index);
        Ok(())
    }
    pub(crate) fn debit(&mut self, gross: u64) -> Result<(), Error> {
        self.allowance = debit(self.allowance, gross)?;
        Ok(())
    }
}
fn debit(remaining: u64, gross: u64) -> Result<u64, Error> {
    remaining.checked_sub(gross).ok_or(Error::SessionAllowance)
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn session_gross_allowance_never_replenished() {
        let left = debit(100, 60).unwrap();
        assert_eq!(left, 40);
        assert_eq!(debit(left, 41), Err(Error::SessionAllowance));
        assert_eq!(debit(left, u64::MAX), Err(Error::SessionAllowance));
        assert_eq!(debit(left, 40), Ok(0));
    }
}
