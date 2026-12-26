"""Specialise both export loops to one indexed loop with a choice of owner method."""
def lower(keys, cut):
    src = cut(keys, '    fn export_keys', '    /// `master` encoded')
    for fragment in ('let (xw, ck) = self.viewing_keys();',
        'for d in 0..n_owners.max(1)', 't.push(self.owner_addr(d)?);',
        'for k in 0..n_issue', 'issue.push(self.owner_issue(k)?);',
        'tag_key: with_tag.then(|| *self.tag_key()),',
        'self.export_keys(n_owners, IVK_DEFAULT_ISSUE, false)',
        'self.export_keys(n_owners, IVK_DEFAULT_ISSUE, true)'):
        assert fragment in src
    assert 'let o = *self.issue_owners.get(k).ok_or(KeysError::BadViewingKey)?;' in keys
    return """pub trait Tree<K,D> {
    fn viewing_keys() -> (K,K);
    fn tag_key() -> K;
    fn owner_addr(i:u32) -> Option<D>;
    fn owner_issue(i:u32) -> Option<D>;
}
pub fn rows<K,D,T:Tree<K,D>>(end:usize,issued:bool) -> Option<Vec<D>> {
    let mut v = Vec::new();
    let mut failed = false;
    for i in 0..end {
        let x = if issued { T::owner_issue(i as u32) } else { T::owner_addr(i as u32) };
        match x {
            Some(o) => v.push(o),
            None => { failed = true; break; }
        }
    }
    if failed {None} else {Some(v)}
}
pub fn export_keys<K,D,T:Tree<K,D>>(n_owners:u32,with_tag:bool)
    -> Option<(K,K,Option<K>,Vec<D>,Vec<D>)> {
    let (xw,ck) = T::viewing_keys();
    let n = if n_owners == 0 {1} else {n_owners};
    if n > 65535 {return None;}
    let owners = rows::<K,D,T>(n as usize,false)?;
    let issue = rows::<K,D,T>(64,true)?;
    let tag = if with_tag {Some(T::tag_key())} else {None};
    Some((xw,ck,tag,owners,issue))
}
pub fn issue_address<D:Copy>(issue_owners:&[D],k:usize) -> Option<D> {
    if k < issue_owners.len() {Some(issue_owners[k])} else {None}
}
"""
