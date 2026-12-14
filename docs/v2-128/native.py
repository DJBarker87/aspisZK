exec(open('full.py').read())
s=p.read_text().replace('let f = fixture(withdrawal, fee, &cache)?;', '''let native=std::env::var_os("NATIVE").is_some();
            let profile=if native {Profile {decimals:9,native:true}} else {DEFAULT_PROFILE};
            let f = fixture_with(withdrawal,fee,&cache,native)?;''').replace('let (mut s, ix, keys) = setup(', 'let (mut s, ix, keys) = setup_with(').replace('                    &noop,','                    &noop,profile,')
s=s.replace('token_calls == usize::from(withdrawal) + usize::from(!baseline && fee > 0)', 'token_calls == if native {0} else {usize::from(withdrawal) + usize::from(!baseline && fee > 0)}')
s=s.replace('let unit = DEFAULT_PROFILE.unit();','''let unit = profile.unit();
                let bal=|s:&LiteSVM,p:Pubkey| -> u64 { if native {s.get_account(&address(p)).unwrap().lamports - NATIVE_RENT_MIN - if p==keys[5]{NATIVE_DONATION}else{0}}else{balance(s,p)} };''').replace('balance(&s,','bal(&s,')
s=s.replace('let mut s = LiteSVM::new().with_sigverify(false);','''let mut s = LiteSVM::new().with_sigverify(false);
    if std::env::var_os("DIAG").is_some() {
      let mut b=solana_compute_budget::compute_budget::ComputeBudget::new_with_defaults(false);
      b.compute_unit_limit=2_000_000;b.heap_size=256*1024;s=s.with_compute_budget(b);
    }''')
p.write_text(s)
