// The wallet module binds only the call to prove_f5w24_attempt. Insert the
// pinned master driver verbatim, including its type, private helpers and loop.
mod wallet_driver {
    use super::*;
    use core::cell::RefCell;

    type Reserve = Box<dyn FnMut(&[u8; 32], &[u8; 32]) -> bool>;
    pub type Sweep = fn(u8, &[u8], &[u8]) -> Result<Vec<u8>, Error>;

    struct Request {
        digest: [u8; 32],
        reserve: Reserve,
        sweep: Option<Sweep>,
    }

    // One synchronous call per coordinator. A callback cannot install another
    // request on the same thread. The helpers never invoke the driver.
    std::thread_local! {
        static ACTIVE: RefCell<Option<Request>> = const { RefCell::new(None) };
    }

    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            ACTIVE.with(|slot| slot.take());
        }
    }

    pub(super) fn run(
        public: &PairForestTerminalStatement24, trace: &Trace24, variant: Variant,
        master: &[u8; 32], reserve: Reserve, sweep: Option<Sweep>,
    ) -> Result<(Vec<u8>, [usize; 4], u8), Error> {
        let bytes = public.encode_public_bytes().map_err(|_| Error::Semantic)?;
        let digest = Host.digest(&[&bytes]);
        ACTIVE.with(|slot| {
            let mut active = slot.try_borrow_mut().map_err(|_| Error::Entropy)?;
            if active.is_some() { return Err(Error::Entropy); }
            *active = Some(Request { digest, reserve, sweep });
            Ok(())
        })?;
        let _reset = Reset;
        prove_f5w24_with_master_seed(public, trace, variant, master)
    }

    fn prove_f5w24_attempt(
        public: &PairForestTerminalStatement24, trace: &Trace24,
        large: &SharedLoPoints, small: &SharedLoPoints, hash: Host, seed: &[u8; 32],
    ) -> Result<(Vec<u8>, [usize; 4]), Error> {
        let sweep = ACTIVE.with(|slot| {
            let mut active = slot.borrow_mut();
            let req = active.as_mut().ok_or(Error::Entropy)?;
            if !(req.reserve)(&req.digest, seed) { return Err(Error::Entropy); }
            Ok(req.sweep)
        })?;
        match sweep {
            None => super::prove_f5w24_attempt(public, trace, large, small, hash, seed),
            Some(commit) => {
                let (c1, job, salt) = ProverSessionC1::start_attempt(public.clone(), trace, seed)?;
                let (c2, job, salt) = c1.finish_c1(&commit(1, &job, &salt)?)?;
                let (fold, job, salt) = c2.finish_c2(&commit(2, &job, &salt)?)?;
                fold.finish_folded(&commit(3, &job, &salt)?)
            }
        }
    }

__PINNED_DRIVER__
}

pub fn prove_f5w24_with_nonce_store(
    public: &PairForestTerminalStatement24, trace: &Trace24, variant: Variant,
    reserve: impl FnMut(&[u8; 32], &[u8; 32]) -> bool + 'static,
    sweep: Option<wallet_driver::Sweep>,
) -> Result<(Vec<u8>, [usize; 4], u8), Error> {
    let mut master = [0; 32];
    getrandom::fill(&mut master).map_err(|_| Error::Entropy)?;
    wallet_driver::run(public, trace, variant, &master, Box::new(reserve), sweep)
}
