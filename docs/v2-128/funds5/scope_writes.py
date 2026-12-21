"""Restrict the three pass-four write implications to arguments of the actual calls."""


def scope_writes(source):
    def change(old, new, count=1):
        nonlocal source
        if source.count(old) != count:
            raise ValueError(f"Unexpected pass-four input at {old}")
        source = source.replace(old, new)

    # Keep the index equations discarded by the original nine-write inversion.
    selections = [('mAi', 'accounts', 0)]
    for i in range(8):
        selections.extend([(f'l{i}', 'accounts', i+1), (f'a{i}', 'lane_images', i)])
    facts = []
    for name, seq, i in selections:
        change(f'⟨{name}, _, hWrite⟩', f'⟨{name}, pick{name}, hWrite⟩')
        facts.append(f'Slice.index_usize {seq} {i}#usize = .ok {name}')
    names = [f'pick{name}' for name, _, _ in selections]
    for glue in ['∧', '→']:
        target = 'account_write.write_account_data_v1 mAi 0#usize 384#usize ' \
                 f'(Array.to_slice master_image) = .ok (.Ok ()) {glue}'
        change(target, ''.join(f'{f} {glue}\n        ' for f in facts) + target)
    change('hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8,',
           ', '.join(names) + ',\n        hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8,', 3)
    change('hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9',
           ' '.join(names) + '\n          hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9', 2)

    # Keep the Result of the page selection, including the computed byte range.
    for i, mode, args in [
        (1, 'rD', 'deposit_page_write_24 mode writable_page_idx laneAi.key '
                  'inputs.lane.tree.root inputs.next_root inputs.next_seq'),
        (2, 'rT', 'terminal_page_write_24 page_mode laneAi.key lane_old_root next_root next_pair_index'),
    ]:
        change(f'⟨{mode}, _, hWrite⟩', f'⟨{mode}, hPick, hWrite⟩')
        for glue in ['∧', '→']:
            target = f'Slice.index_usize accounts {i}#usize = .ok laneAi {glue}'
            change(target, target + f'\n        (∃ err, pair_forest_w24.{args} = '
                   f'.ok (.Ok (page_idx,page_write,err))) {glue}')
    change('hLane, hPage,', 'hLane, ⟨page_err,hPick⟩, hPage,', 2)
    change('hLIdx, hPIdx,', 'hLIdx, hPick, hPIdx,', 4)
    change('hLIdx hPIdx ', 'hLIdx hPick hPIdx ', 4)
    return source
