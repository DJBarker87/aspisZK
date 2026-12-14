"""Apply the opening-profile brackets to the four-coordinate COPY tree."""
from pathlib import Path

# Keep the syscall helper identical to opening_profile.py without executing it.
import ast
tree = ast.parse(Path('opening_profile.py').read_text())
helper = next(ast.literal_eval(n.value) for n in tree.body
              if isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'helper' for t in n.targets))

def edit(path, pairs):
    p = Path(path)
    s = p.read_text()
    for a, b in pairs:
        assert a in s, (path, a)
        s = s.replace(a, b)
    p.write_text(s + helper)

src = 'crates/aspis-r1-cost-probe/src/'
edit(src+'r1_semantic.rs', [
    ('        let value = wide_round(row,record.payload(),running,alpha[round])?;',
     '        opening_mark(20);\n        let value = wide_round(row,record.payload(),running,alpha[round])?;\n        opening_mark(21);'),
])
edit('crates/aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs', [
    ('    let selectors = Selectors::boxed_at_point(point);', '    opening_mark(100);\n    let selectors = Selectors::boxed_at_point(point);\n    opening_mark(101);'),
    ('    let semantic = semantic_packed', '    opening_mark(102);\n    let semantic = semantic_packed'),
    ('    let h1_z =', '    opening_mark(103);\n    let h1_z ='),
    ('    let prepared_theta =', '    opening_mark(104);\n    let prepared_theta ='),
    ('    Ok((\n        aspis_core::field::WideExact::new(composition,high),', '    opening_mark(105);\n    Ok((\n        aspis_core::field::WideExact::new(composition,high),'),
])
edit(src+'one_tx.rs', [
    ('    let w=wide_batch(&mut p,hash)?;', '    opening_mark(80);\n    opening_mark(81);\n    opening_mark(30);\n    let w=wide_batch(&mut p,hash)?;\n    opening_mark(31);'),
    ('    let sums=wide_folds(&p,&w,openings,&g,&geometry,hook)?;', '    let sums=wide_folds(&p,&w,openings,&g,&geometry,hook)?;\n    opening_mark(32);'),
    ('    let weights = Weights::new(p.variant, &p.semantic_alpha, &p.z)?;', '    opening_mark(40);\n    let weights = Weights::new(p.variant, &p.semantic_alpha, &p.z)?;'),
    ('    let w_at = weights.mle_at(&p.alpha[..2], p.kappa, &eq, &digits)?;', '    let w_at = weights.mle_at(&p.alpha[..2], p.kappa, &eq, &digits)?;\n    opening_mark(41);'),
    ('    merged_merkle(proof, &p, &folded_root, hash)?;', '    opening_mark(50);\n    merged_merkle(proof, &p, &folded_root, hash)?;\n    opening_mark(51);'),
])
