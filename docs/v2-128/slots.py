"""Sibling capacities for 24 or 25 distinct queries, including the folded tree."""
def capacity(q,bits,depth):
    # At each level, every active parent contributes arity minus one.
    # Subtract distinct leaves minus one once for the entire tree.
    # For merged folded indices the maximum is attained with 24 or 25 distinct leaves.
    height=0
    siblings=1-q
    while height<19:
        step=min(bits,19-height)
        height+=step
        siblings+=((1<<step)-1)*min(q,1<<max(0,depth-height))
    return siblings

for q in (24,25):
    for step in (1,2,3,4):
        counts=[capacity(q,step,d) for d in (19,19,17)]
        print(q,2**step,counts,[10439+832*q+w*sum(counts) for w in (32,36,40)])
