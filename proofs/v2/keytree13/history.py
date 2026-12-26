"""Extract per-record decisions after parsing and searching the wallet's maps."""
def lower(keys, history, cut):
    spent = cut(keys, 'pub fn spent_tag_bytes', '/// Receiving addresses')
    assert 'prk.expand_multi_info(&[b"aspis:v2:spent-tag", input_commitment], &mut out)' in spent
    assert 'let mut out = [0u8; 24];' in spent
    out = cut(history, 'pub fn outgoing_history', '// ----')
    amount = cut(out,'if ev.withdrawal {',';\n        let mut rec')
    amount = amount.replace('ev.', '').replace(
        'change_value.and_then(|c| in_value.checked_sub(c)).and_then(|x| x.checked_sub(fee))',
        '''match change_value {
                Some(c) => match in_value.checked_sub(c) {
                    Some(x) => x.checked_sub(fee),
                    None => None,
                },
                None => None,
            }''')
    payee = cut(out,'let (_, rec_salt)', 'rec["payee_owner"]')
    assert 'if encode_digest24_canonical(&cm) == rcm' in payee
    assert 'compute_note_commitment_24(&o, amount, in_open.asset_id(), &rec_salt)' in payee
    verify = cut(history, 'pub fn verify_disclosure', '#[cfg(test)]')
    checks = [
        ('format_bad', 'pkg["format"].as_str() != Some(DISCLOSURE_FORMAT)'),
        ('unexpected_program','e != pool_program'),
        ('failed','tx.is_null() || tx["meta"].is_null() || !tx["meta"]["err"].is_null()'),
        ('wrong_signature','tx["transaction"]["signatures"][0].as_str() != Some(signature)'),
        ('wrong_opening','pkg["commitment"].as_str() != Some(hex(&cm).as_str())'),
        ('wrong_program','keys.get(pi).and_then(Value::as_str) != Some(pool_program)'),
        ('wrong_account','keys.get(a0).and_then(Value::as_str) != Some(pool_account)'),
    ]
    conditions = []
    for name, expression in checks:
        test = cut(verify, 'if '+expression, ' {')
        guard = test.replace(expression, name)
        if name == 'wrong_opening':
            guard += ' && !withdrawal_role'
        conditions.append(guard+' {return Verdict::Skip;}')
    assert 'if role == "withdrawal" && p.deployment_domain == domain {' in verify
    assert 'if !domain_ok {' in verify
    assert verify.index('matched("transfer-recipient"') < verify.index('matched("transfer-change"')
    deposit = verify.split('} else if data.starts_with(&POOL_V24_DEPOSIT_MAGIC) {')[1]
    assert 'matched("deposit"' in deposit and 'domain' not in deposit
    # A match flag describes equality with Some(cm) for a decoded opening.
    return '''
pub fn recovered(withdrawal:bool,amount:Option<u32>,in_value:u32,change_value:Option<u32>,fee:u32)
    -> Option<u32> {
    '''+amount+'''
}
pub trait Notes<D> {
    fn recipient_salt(nk:D,salt:D)->D;
    fn commitment(owner:D,amount:u32,asset:u32,salt:D)->D;
    fn equal(a:D,b:D)->bool;
}
pub fn candidate<D,O:Notes<D>>(nk:D,salt:D,o:D,amount:u32,asset:u32,rcm:D) -> bool {
    let rec_salt = O::recipient_salt(nk,salt);
    let cm = O::commitment(o,amount,asset,rec_salt);
    O::equal(cm,rcm)
}
pub enum Verdict { Skip, Withdrawal, Recipient, Change, Deposit }
pub enum Instruction { Transfer, Withdrawal, Deposit }
pub fn verify_decoded('''+', '.join(name+':bool' for name,_ in checks)+''',
    withdrawal_role:bool, ix:Instruction, domain_ok:bool, recipient_match:bool,
    change_match:bool, deposit_match:bool) -> Verdict {
    '''+'\n    '.join(conditions)+'''
    match ix {
        Instruction::Deposit => if !withdrawal_role && deposit_match {
            Verdict::Deposit
        } else {Verdict::Skip},
        _ => {
            if !domain_ok {return Verdict::Skip;}
            if withdrawal_role {
                return match ix {
                    Instruction::Withdrawal => Verdict::Withdrawal,
                    _ => Verdict::Skip,
                };
            }
            if let Instruction::Transfer = ix {
                if recipient_match {return Verdict::Recipient;}
            }
            if change_match {Verdict::Change} else {Verdict::Skip}
        }
    }
}
'''
