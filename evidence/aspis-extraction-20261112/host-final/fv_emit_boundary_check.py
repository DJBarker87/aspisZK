#!/usr/bin/env python3
"""X7 gate (vi): grammar check of the account write boundaries and of the hash call.

usage: fv_emit_boundary_check.py [--only name,...] <rust file>...      forms D, Z, L (account writes)
       fv_emit_boundary_check.py --hash <name> <rust file>             form H (the hash call), separate

Forms D, Z and L are X2c's checker, fv_x2c_write_boundary_check.py, imported UNCHANGED (its file is not edited; its
tokenizer still rejects every string or character literal, so nothing here loosens those three forms). The first
usage simply runs it.

Form H is a clearly separate fourth form for `SolanaDigest::digest_into` (programs/r1-cost-probe/src/lib.rs), the
runtime hash call of PIN-RULES section 5: a method with exactly two cfg-gated branches, each ONE runtime call whose
arguments are the method's parameters, and nothing else. Token for token (comments, whitespace and the two parameter
names are free; nothing else is):

    [#[inline] | #[inline(always)]]
    fn NAME(&self, PARTS: &[&[u8]], OUT: &mut [u8; 32]) {
        #[cfg(target_os = "solana")]
        [#[allow(deprecated)]]
        unsafe {
            solana_program::syscalls::sol_sha256(PARTS as *const _ as *const u8, PARTS.len() as u64, OUT.as_mut_ptr());
        }
        #[cfg(not(target_os = "solana"))]
        {
            *OUT = hashv(PARTS).to_bytes();
        }
    }

So: on SBF one call of the runtime's `sol_sha256` syscall whose three arguments are the parts slice (as a raw
pointer), its length (as u64) and the output buffer's pointer; on the host one call of the SDK's `hashv` over the same
parts, its value stored into the output parameter. No arithmetic beyond the two casts the syscall's signature needs,
no branch on data, no loop, no other call, no read of anything but the parameters, no third branch. The only string
literal accepted is `"solana"`, and only in the two cfg attributes (form H has its own tokenizer; X2c's is not used
for it). Exit status 0 iff the function is found exactly once and matches.

Form C (lane R2F, round 2f): the CPI read boundary of ASPIS-PIN-RULES section 5's fourth form. A separate form with
its own parser on X2c's tokenizer (which rejects every string and char literal). Token for token (comments,
whitespace and the parameter and local names are free; nothing else is):

    [#[inline] | #[inline(always)] | #[inline(never)]]
    [pub | pub(crate)] fn NAME(INSTR: &Instruction, INFOS: &[AccountInfo<LT>], [SEEDS: &[&[&[u8]]],] I1: usize [, I2: usize])
        -> Result<RET, ProgramError> {
        match program::invoke(INSTR, INFOS) { Ok(()) => {} Err(E) => return Err(E), }      (or invoke_signed(INSTR, INFOS, SEEDS))
        let D1 = match INFOS[I1].try_borrow_data() { Ok(X) => X, Err(E) => return Err(E), };
        [let D2 = match INFOS[I2].try_borrow_data() { Ok(X) => X, Err(E) => return Err(E), };]
        Ok(COPY(I1, D1))                         RET = AccountCopyV1, one index
        Ok((COPY(I1, D1), COPY(I2, D2),))        RET = (AccountCopyV1, AccountCopyV1), two indices
    }
    COPY(I, D) = AccountCopyV1 { copied_owner: *INFOS[I].owner, copied_lamports: INFOS[I].lamports(), copied_data: D.to_vec(), }

Owner element (fix of round 2f): with RET = (Pubkey, AccountCopyV1) the two index parameters are O, the element whose
owner alone is copied, and I, the element copied in full. The borrows are then the one of I only, and the value is

        Ok((*INFOS[O].owner, COPY(I, D),))

that is: the owner of O and nothing else of it (no borrow, no lamports, no data, no other field).

So: exactly one SDK call (`program::invoke` with the instruction and infos parameters, or `program::invoke_signed`
with those and the seeds parameter, present exactly when the signed call is made), its error returned unchanged;
then one shared data borrow per copied account, each of an element of the SAME infos slice by an index parameter;
then the copies of the owner, the lamports and the data of those elements, and nothing else: no check, no branch on
data, no arithmetic, no loop, no other call, no read of another field (key, is_signer, is_writable, executable,
rent_epoch) or of an account not passed to the call. The match arms may appear in either order; trailing commas are
optional where Rust allows them.

usage: fv_emit_boundary_check.py --cpi NAME[,NAME...] <rust file>   form C on the named functions
       fv_emit_boundary_check.py --module <rust file>                every item of a boundary module: `use` items,
           `extern crate alloc;`, the `AccountCopyV1` struct exactly as below, and functions of form D, Z, L (X2c's
           checker) or C; anything else fails. Exit 0 iff every item passes and at least one function is found.

    #[derive(Clone, Debug, PartialEq, Eq)]
    [pub | pub(crate)] struct AccountCopyV1 { [pub(crate)] copied_owner: Pubkey, [pub(crate)] copied_lamports: u64,
        [pub(crate)] copied_data: alloc::vec::Vec<u8>, }"""
import re, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import fv_x2c_write_boundary_check as X2C   # forms D, Z, L, unchanged

TOKH = re.compile(r'\s+|//[^\n]*|/\*.*?\*/|"solana"|[A-Za-z_][A-Za-z0-9_]*|[0-9]+|[^\sA-Za-z0-9_]', re.S)


def tokens_h(text):
    out, pos = [], 0
    while pos < len(text):
        m = TOKH.match(text, pos)
        if not m:
            raise X2C.Fail('untokenizable input at offset %d' % pos)
        t = m.group(0)
        pos = m.end()
        if t.isspace() or t.startswith('//') or t.startswith('/*'):
            continue
        if t in ('"', "'"):
            raise X2C.Fail('string or char literal other than "solana" at line %d' % (text.count('\n', 0, m.start()) + 1))
        out.append((t, text.count('\n', 0, m.start()) + 1))
    return out


def check_h(c):
    first = c.line()
    if c.peek() == '#':
        c.seq('# [ inline')
        if c.peek() == '(':
            c.seq('( always )')
        c.take(']')
    c.take('fn')
    name = c.ident()
    c.seq('( & self ,')
    parts = c.ident()
    c.seq(': & [ & [ u8 ] ] ,')
    out = c.ident()
    c.seq(': & mut [ u8 ; 32 ] ) {')
    if parts == out:
        raise X2C.Fail('the two parameters have one name')
    # SBF branch
    c.seq('# [ cfg ( target_os = "solana" ) ]')
    if c.peek() == '#':
        c.seq('# [ allow ( deprecated ) ]')
    c.seq('unsafe { solana_program : : syscalls : : sol_sha256 (')
    if c.ident() != parts: raise X2C.Fail('line %d: first syscall argument is not the parts parameter' % c.line())
    c.seq('as * const _ as * const u8 ,')
    if c.ident() != parts: raise X2C.Fail('line %d: second syscall argument is not the length of the parts parameter' % c.line())
    c.seq('. len ( ) as u64 ,')
    if c.ident() != out: raise X2C.Fail('line %d: third syscall argument is not the output parameter' % c.line())
    c.seq('. as_mut_ptr ( ) ) ; }')
    # host branch
    c.seq('# [ cfg ( not ( target_os = "solana" ) ) ] { *')
    if c.ident() != out: raise X2C.Fail('line %d: the host branch does not store into the output parameter' % c.line())
    c.seq('= hashv (')
    if c.ident() != parts: raise X2C.Fail('line %d: hashv is not applied to the parts parameter' % c.line())
    c.seq(') . to_bytes ( ) ; } }')
    return name, first, c.t[c.i - 1][1]


def check_hash(path, name):
    text = open(path).read()
    found = list(re.finditer(r'(?m)^[ \t]*(?:#\[inline[^\]\n]*\]\s*\n[ \t]*)?fn[ \t]+' + re.escape(name) + r'\b', text))
    if len(found) != 1:
        return False, (name, 0, 0, 'FAIL', 'found %d definitions' % len(found))
    start = found[0].start()
    k = text.index('{', found[0].end())
    depth = 0
    while k < len(text):
        if text[k] == '{': depth += 1
        elif text[k] == '}':
            depth -= 1
            if depth == 0: break
        k += 1
    off = text.count('\n', 0, start)
    try:
        toks = [(t, l + off) for t, l in tokens_h(text[start:k + 1])]
        c = X2C.Cursor(toks, 0)
        n, a, b = check_h(c)
        if c.i != len(toks):
            raise X2C.Fail('trailing tokens after the function')
        return True, (n, a, b, 'pass', '')
    except (X2C.Fail, ValueError) as exc:
        return False, (name, off + 1, text.count('\n', 0, k) + 1, 'FAIL', str(exc))


FIELDS_C = ('copied_owner', 'copied_lamports', 'copied_data')


def take_arms_unit(c, call_line):
    """{ Ok(()) => {} [,] Err(E) => return Err(E) [,] } in either order"""
    c.take('{')
    arms = set()
    for k in range(2):
        head = c.take()
        if head == 'Ok' and 'ok' not in arms:
            c.seq('( ( ) ) = > { }')
            arms.add('ok')
        elif head == 'Err' and 'err' not in arms:
            c.take('(')
            e = c.ident()
            c.seq(') = > return Err (')
            if c.ident() != e:
                raise X2C.Fail('line %d: the Err arm does not return the call error unchanged' % c.line())
            c.take(')')
            arms.add('err')
        else:
            raise X2C.Fail('line %d: unexpected match arm %r after the call' % (c.line(), head))
        if c.peek() == ',':
            c.take(',')
    c.take('}')


def take_borrow_c(c, infos, indices):
    """let D = match INFOS[I].try_borrow_data() { Ok(X) => X, Err(E) => return Err(E), };  -> (D, I)"""
    c.seq('let')
    d = c.ident()
    c.seq('= match')
    if c.ident() != infos:
        raise X2C.Fail('line %d: the borrow is not of an element of the infos passed to the call' % c.line())
    c.take('[')
    i = c.ident()
    if i not in indices:
        raise X2C.Fail('line %d: the element index is not an index parameter' % c.line())
    c.seq('] . try_borrow_data ( ) {')
    arms = set()
    for k in range(2):
        head = c.take()
        if head == 'Ok' and 'ok' not in arms:
            c.take('(')
            x = c.ident()
            c.seq(') = >')
            if c.ident() != x:
                raise X2C.Fail('line %d: the Ok arm does not return its binding unchanged' % c.line())
            arms.add('ok')
        elif head == 'Err' and 'err' not in arms:
            c.take('(')
            e = c.ident()
            c.seq(') = > return Err (')
            if c.ident() != e:
                raise X2C.Fail('line %d: the Err arm does not return the borrow error unchanged' % c.line())
            c.take(')')
            arms.add('err')
        else:
            raise X2C.Fail('line %d: unexpected match arm %r in the borrow' % (c.line(), head))
        if k == 0:
            c.take(',')
        elif c.peek() == ',':
            c.take(',')
    c.seq('} ;')
    return d, i


def take_copy_c(c, infos, i, d):
    """AccountCopyV1 { copied_owner: *INFOS[I].owner, copied_lamports: INFOS[I].lamports(), copied_data: D.to_vec(), }"""
    c.seq('AccountCopyV1 {')
    seen = []
    for k in range(3):
        f = c.take()
        if f not in FIELDS_C or f in seen:
            raise X2C.Fail('line %d: field %r of the copy is outside the grammar' % (c.line(), f))
        seen.append(f)
        c.take(':')
        if f == 'copied_owner':
            c.take('*')
        if f in ('copied_owner', 'copied_lamports'):
            if c.ident() != infos:
                raise X2C.Fail('line %d: the copy reads an account that is not an element of the infos passed to the call' % c.line())
            c.take('[')
            if c.ident() != i:
                raise X2C.Fail('line %d: the copy reads another element than the one borrowed for it' % c.line())
            c.seq('] .')
            fld = c.take()
            if f == 'copied_owner' and fld != 'owner':
                raise X2C.Fail('line %d: the owner copy reads the field %r' % (c.line(), fld))
            if f == 'copied_lamports':
                if fld != 'lamports':
                    raise X2C.Fail('line %d: the lamports copy reads %r' % (c.line(), fld))
                c.seq('( )')
        else:
            if c.ident() != d:
                raise X2C.Fail('line %d: the data copy is not of the borrowed data of the same element' % c.line())
            c.seq('. to_vec ( )')
        if k < 2:
            c.take(',')
        elif c.peek() == ',':
            c.take(',')
    c.take('}')


def check_c(c):
    """Form C at c (first token of the item). Returns (name, first line, last line)."""
    first = c.line()
    if c.peek() == '#':
        c.seq('# [ inline')
        if c.peek() == '(':
            c.take('(')
            if c.take() not in ('always', 'never'):
                raise X2C.Fail('line %d: inline argument outside the grammar' % c.line())
            c.take(')')
        c.take(']')
    if c.peek() == 'pub':
        c.take('pub')
        if c.peek() == '(':
            c.seq('( crate )')
    c.take('fn')
    name = c.ident()
    lifetimes = set()
    if c.peek() == '<':
        c.take('<')
        lt = c.take()
        if not lt.startswith("'") or lt == "'_":
            raise X2C.Fail('line %d: only one lifetime parameter is allowed' % c.line())
        lifetimes.add(lt)
        c.take('>')
    c.take('(')
    instr = c.ident()
    c.seq(': & Instruction ,')
    infos = c.ident()
    c.seq(': & [ AccountInfo <')
    lt = c.take()
    if lt != "'_" and lt not in lifetimes:
        raise X2C.Fail('line %d: lifetime %r not declared' % (c.line(), lt))
    c.seq('> ] ,')
    seeds = None
    nxt = c.ident()
    if c.peek() == ':' and c.peek(1) == '&':
        seeds = nxt
        c.seq(': & [ & [ & [ u8 ] ] ] ,')
        nxt = c.ident()
    indices = [nxt]
    c.seq(': usize')
    if c.peek() == ',' and c.peek(1) != ')':
        c.take(',')
        indices.append(c.ident())
        c.seq(': usize')
    if c.peek() == ',':
        c.take(',')
    c.take(')')
    names = [instr, infos] + ([seeds] if seeds else []) + indices
    if len(set(names)) != len(names):
        raise X2C.Fail('duplicate parameter names')
    c.seq('- > Result <')
    owner = None
    if len(indices) == 1:
        c.take('AccountCopyV1')
    else:
        c.take('(')
        if c.peek() == 'Pubkey':
            c.seq('Pubkey , AccountCopyV1 )')
            owner = indices[0]
            indices = indices[1:]
        else:
            c.seq('AccountCopyV1 , AccountCopyV1 )')
    c.seq(', ProgramError > {')
    # the one call
    c.seq('match program : :')
    callee = c.take()
    if callee not in ('invoke', 'invoke_signed'):
        raise X2C.Fail('line %d: the call is %r, not invoke or invoke_signed' % (c.line(), callee))
    if (callee == 'invoke_signed') != (seeds is not None):
        raise X2C.Fail('line %d: the seeds parameter and the signed call do not go together' % c.line())
    c.take('(')
    if c.ident() != instr:
        raise X2C.Fail('line %d: the first call argument is not the instruction parameter' % c.line())
    c.take(',')
    if c.ident() != infos:
        raise X2C.Fail('line %d: the second call argument is not the infos parameter' % c.line())
    if seeds:
        c.take(',')
        if c.ident() != seeds:
            raise X2C.Fail('line %d: the third call argument is not the seeds parameter' % c.line())
    c.take(')')
    take_arms_unit(c, c.line())
    borrows = []
    for i in indices:
        d, j = take_borrow_c(c, infos, indices)  # the owner index is not among `indices`: it cannot be borrowed
        if j != i:
            raise X2C.Fail('line %d: the borrows are not one per index parameter, in parameter order' % c.line())
        borrows.append((d, j))
    c.seq('Ok (')
    if owner is not None:
        c.seq('( *')
        if c.ident() != infos:
            raise X2C.Fail('line %d: the owner copy reads an account that is not an element of the infos passed to the call' % c.line())
        c.take('[')
        if c.ident() != owner:
            raise X2C.Fail('line %d: the owner copy reads another element than the owner index parameter' % c.line())
        c.seq('] .')
        fld = c.take()
        if fld != 'owner':
            raise X2C.Fail('line %d: the owner element copies the field %r' % (c.line(), fld))
        c.take(',')
        take_copy_c(c, infos, borrows[0][1], borrows[0][0])
        if c.peek() == ',':
            c.take(',')
        c.take(')')
    elif len(indices) == 1:
        take_copy_c(c, infos, borrows[0][1], borrows[0][0])
    else:
        c.take('(')
        take_copy_c(c, infos, borrows[0][1], borrows[0][0])
        c.take(',')
        take_copy_c(c, infos, borrows[1][1], borrows[1][0])
        if c.peek() == ',':
            c.take(',')
        c.take(')')
    c.seq(') }')
    return name, first, c.t[c.i - 1][1]


def check_struct_c(c):
    first = c.line()
    c.seq('# [ derive ( Clone , Debug , PartialEq , Eq ) ]')
    if c.peek() == 'pub':
        c.take('pub')
        if c.peek() == '(':
            c.seq('( crate )')
    c.seq('struct AccountCopyV1 {')
    for k, (f, ty) in enumerate((('copied_owner', 'Pubkey'), ('copied_lamports', 'u64'),
                                 ('copied_data', 'alloc : : vec : : Vec < u8 >'))):
        if c.peek() == 'pub':
            c.seq('pub ( crate )')
        c.seq(f + ' :')
        c.seq(ty)
        if k < 2:
            c.take(',')
        elif c.peek() == ',':
            c.take(',')
    c.take('}')
    return 'AccountCopyV1', first, c.t[c.i - 1][1]


def item_end(toks, j):
    depth, k, seen = 0, j, False
    while k < len(toks):
        if toks[k][0] == '{':
            depth += 1; seen = True
        elif toks[k][0] == '}':
            depth -= 1
            if seen and depth == 0:
                return k
        k += 1
    return len(toks) - 1


def check_5(c):
    first = c.line()
    c.seq('# [ inline ( never ) ] fn')
    name = c.ident()
    c.take('(')
    data = c.ident()
    c.seq(': & [ u8 ] ) { solana_program : : program : : set_return_data (')
    if c.ident() != data: raise X2C.Fail('form 5 output argument differs from parameter')
    c.seq(') ; }')
    return name, first, c.t[c.i - 1][1]


def check_6(c):
    first = c.line()
    c.seq('# [ inline ( never ) ] pub ( crate ) fn')
    name = c.ident()
    c.take('(')
    instruction = c.ident()
    c.seq(': & Instruction ,')
    infos = c.ident()
    if infos == instruction: raise X2C.Fail('duplicate parameter names')
    c.seq(": & [ AccountInfo < '_ > ] , ) - > Result < Option < ( Pubkey , alloc : : vec : : Vec < u8 > ) > , ProgramError > {")
    c.seq('program : : set_return_data ( & [ ] ) ; program : : invoke (')
    if c.ident() != instruction: raise X2C.Fail('form 6 wrong instruction argument')
    c.take(',')
    if c.ident() != infos: raise X2C.Fail('form 6 wrong account infos argument')
    c.seq(') ? ; Ok ( program : : get_return_data ( ) ) }')
    return name, first, c.t[c.i - 1][1]


def check_cpi_named(path, wanted, checker=check_c):
    text = open(path).read()
    results, ok = [], True
    for name in wanted:
        found = list(re.finditer(r'(?m)^[ \t]*(?:#\[inline[^\]\n]*\]\s*\n[ \t]*)?(?:pub(?:\(crate\))?[ \t]+)?fn[ \t]+' + re.escape(name) + r'\b', text))
        if len(found) != 1:
            results.append((name, 0, 0, 'FAIL', 'found %d definitions' % len(found))); ok = False
            continue
        start = found[0].start()
        toks_all = X2C.tokens(text[start:])
        off = text.count('\n', 0, start)
        toks_all = [(t, l + off) for t, l in toks_all]
        end = item_end(toks_all, 0)
        toks = toks_all[:end + 1]
        try:
            c = X2C.Cursor(toks, 0)
            n, a, b = checker(c)
            if c.i != len(toks):
                raise X2C.Fail('trailing tokens after the function')
            results.append((n, a, b, 'pass', ''))
        except (X2C.Fail, ValueError) as exc:
            ok = False
            results.append((name, off + 1, toks[-1][1] if toks else off + 1, 'FAIL', str(exc)))
    return ok and bool(results), results


def check_module(path):
    text = open(path).read()
    toks = X2C.tokens(text)
    c = X2C.Cursor(toks, 0)
    results, ok, nfn = [], True, 0
    while c.peek() is not None:
        start = c.i
        if c.peek() == 'use':
            while c.take() != ';':
                pass
            continue
        if c.peek() == 'extern':
            try:
                c.seq('extern crate alloc ;')
                results.append(('extern crate alloc', toks[start][1], toks[c.i - 1][1], '-', 'pass', ''))
            except X2C.Fail as exc:
                ok = False
                results.append(('extern', toks[start][1], toks[start][1], '-', 'FAIL', str(exc)))
                c.i = start + 1
            continue
        if c.peek() == '#' and c.peek(2) == 'derive':
            try:
                n, a, b = check_struct_c(c)
                results.append((n, a, b, 'struct', 'pass', ''))
            except X2C.Fail as exc:
                ok = False
                k = item_end(toks, start)
                results.append(('struct', toks[start][1], toks[k][1], '-', 'FAIL', str(exc)))
                c.i = k + 1
            continue
        k = item_end(toks, start)
        sub = toks[start:k + 1]
        verdicts = []
        for form, fn in (('D/Z/L', X2C.check_fn), ('C', check_c), ('6', check_6)):
            try:
                cc = X2C.Cursor(sub, 0)
                r = fn(cc)
                if cc.i != len(sub):
                    raise X2C.Fail('trailing tokens after the function')
                verdicts.append((form, r, ''))
                break
            except (X2C.Fail, ValueError) as exc:
                verdicts.append((form, None, str(exc)))
        nfn += 1
        if verdicts[-1][1] is not None:
            form, r, _ = verdicts[-1]
            name, a, b = r[0], r[1], r[2]
            results.append((name, a, b, r[3] if form == 'D/Z/L' else form, 'pass', ''))
        else:
            ok = False
            j = start
            while j < len(sub) + start and toks[j][0] != 'fn':
                j += 1
            name = toks[j + 1][0] if j + 1 < len(toks) else '?'
            results.append((name, toks[start][1], toks[k][1], '-', 'FAIL', '; '.join('form %s: %s' % (f, w) for f, _, w in verdicts)))
        c.i = k + 1
    return ok and nfn > 0, results


def main():
    a = sys.argv[1:]
    if a and a[0] in ('--output', '--return-data'):
        form, checker = ('5', check_5) if a[0] == '--output' else ('6', check_6)
        ok, res = check_cpi_named(a[2], [a[1]], checker)
        print('file %s' % a[2])
        for n, f, l, v, why in res:
            print('  %s %s lines %d-%d form %s %s' % (v,n,f,l,form,why))
        print('overall', 'pass' if ok else 'FAIL')
        sys.exit(0 if ok else 1)
    if a and a[0] == '--cpi':
        ok, res = check_cpi_named(a[2], a[1].split(','))
        print('file %s' % a[2])
        for n, f, l, v, why in res:
            print('  %-4s %s lines %d-%d (%d lines) form C%s' % (v, n, f, l, l - f + 1 if f else 0, (': ' + why) if why else ''))
        print('overall', 'pass' if ok else 'FAIL')
        sys.exit(0 if ok else 1)
    if a and a[0] == '--module':
        ok, res = check_module(a[1])
        print('file %s' % a[1])
        for n, f, l, form, v, why in res:
            print('  %-4s %s lines %d-%d (%d lines) form %s%s' % (v, n, f, l, l - f + 1, form, (': ' + why) if why else ''))
        print('overall', 'pass' if ok else 'FAIL')
        sys.exit(0 if ok else 1)
def main_dzlh():
    a = sys.argv[1:]
    if a and a[0] == '--hash':
        ok, (n, f, l, v, why) = check_hash(a[2], a[1])
        print('file %s' % a[2])
        print('  %-4s %s lines %d-%d (%d lines) form H%s' % (v, n, f, l, l - f + 1 if f else 0, (': ' + why) if why else ''))
        print('overall', 'pass' if ok else 'FAIL')
        sys.exit(0 if ok else 1)
    sys.argv = [sys.argv[0]] + a
    X2C.main()


if __name__ == '__main__':
    main()
    main_dzlh()
