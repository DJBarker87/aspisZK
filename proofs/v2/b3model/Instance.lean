import b3model.Example

/-!
The degenerate single-withdrawal experiment `V2Model.B3.One.positive` (and its
helper declarations `execute`, `fixed`, `experiment`, `meter`, `replay`,
`noGames`, `noBinding`, `impossible`, `risk`) has been retired because its
client discarded the prover reply and its simulator ignored the campaign run.

For the non-degenerate two-spend B3 chain with continuous append-tree state,
full settled ledger and reply-dependent branching, see
`b3witness/ChainExample.lean` and `b3witness/ChainInstance.lean`.
For the running-prover coupling with `r ≥ 1` adaptive oracle queries, see
`b3couple/Running.lean` and `b3couple/Interface.lean`.
-/

noncomputable section
namespace V2Model.B3.One
end V2Model.B3.One
