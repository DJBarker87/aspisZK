"""Reference multiproofs on sparse synthetic trees. Each empty subtree has one cached digest."""
from hashlib import sha256
from itertools import groupby
from model import slots


def parent(children):
    return sha256(bytes((0x52, len(children))) + b''.join(children)).digest()


def open_tree(leaves, plan, queries):
    empty = bytes(32)
    nodes = dict(leaves)
    active = sorted(queries)
    proof = []
    for bits in plan:
        arity = 1 << bits
        parents = sorted({j >> bits for j in active})
        known = set(active)
        proof.extend(nodes.get(i, empty) for p in parents for i in range(p*arity,(p+1)*arity) if i not in known)
        nodes = {p: parent([nodes.get(i, empty) for i in range(p*arity,(p+1)*arity)])
                 for p in {j >> bits for j in nodes}}
        empty = parent([empty]*arity)
        active = parents
    return nodes[0], proof


def verify(root, plan, opened, proof):
    if not opened or min(opened) < 0 or max(opened) >= 1 << sum(plan):
        return False
    if any(len(x)!=32 for x in [*opened.values(),*proof]):
        return False
    it = iter(proof)
    cur = sorted(opened.items())
    try:
        for bits in plan:
            layer = []
            for p, group in groupby(cur, key=lambda x: x[0] >> bits):
                values = dict(group)
                children = []
                for i in range(p << bits,(p+1) << bits):
                    children.append(values[i] if i in values else next(it))
                layer.append((p,parent(children)))
            cur = layer
    except StopIteration:
        return False
    return cur == [(0,root)] and next(it,None) is None


def test():
    for plan,q in [([1,2]+[3]*6,21),([1]+[3]*7,21),([1,2]+[3]*7,18),([1]+[3]*8,17)]:
        for folded in (False,True):
            d = sum(plan)-2*folded
            for dense in (True,False):
                indices = [i if dense else int(f'{i:0{d}b}'[::-1],2) for i in range(q)]
                opened = {j:sha256(j.to_bytes(4,'little')).digest() for j in indices}
                other = {j:sha256(b'x'+j.to_bytes(4,'little')).digest() for j in range(1,120,3)}
                root,proof = open_tree(other | opened,plan,indices)
                limit,_ = slots(plan,q,folded)
                assert len(proof) <= limit and (dense or len(proof)==limit)
                assert verify(root,plan,opened,proof)
                assert not verify(root,plan,opened,proof[:-1])
                assert not verify(root,plan,opened,proof+[bytes(32)])
                assert not verify(root,plan,opened,[bytes([proof[0][0]^1])+proof[0][1:]]+proof[1:])
                assert not verify(root,plan,opened | {indices[0]:bytes(32)},proof)
    print('16 synthetic mixed-tree proofs accepted, 64 invalid openings rejected')


if __name__ == '__main__':
    test()
