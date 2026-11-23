Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to `genN`.
Terminal-arm target: `RR_end_N_composed` (round 212) now has its `RefBudget` premise discharged by a compression-call budget of the adversary (`RR_end_N_comp`, below). The realisation lemma (item 1) is NOT proved and is not used. The terminal-arm target is established at model level relative to the premises listed below. Status: target not yet established.

# Round 214

One new module in `lean/refine/`: `AspisRR214Comp.lean`. No earlier file is edited, no earlier premise or theorem is changed.

## Item 1: the realisation lemma (not proved; no counterexample)

Not attempted beyond the analysis of round 213: it needs the address sequence of `Round77.buildProgram` for `n` calls, the identification of each root with the oracle value at a top-node address that depends on the lower nodes, and a counting argument over tapes. The statement is believed true. Nothing below depends on it.

## Items 2 and 3: the budget in compression calls

The reference run `refProg rho D n z` is a program in the oracle monad whose log is a function of the campaign, the oracle `J` and the replies. A budget on the adversary's compression calls against every oracle and every reply therefore bounds the reference log directly, in the form of rounds 187 and 190 (`forall l r H, compSum (eval H (post l r)).1 <= C_H`), with no oracle and tape realising the roots.

* `CampComp J C u c` (`AspisRR214Comp.lean`): by recursion on the campaign, `submit P`: `u + compSum (eval J P).1 <= c`; `ask a f`: continue at `f (J a)` with `u + compressionCalls a.length`; `call f`: the bound for every reply `r` at `f r`. `OkSt` is the same for the state of the reference run.
* `postRef_comp`: for every root and oracle, the 73 public reads of one honest call (72 duplex-chain reads, the challenge read; each of length at most 4096, from `producing_len`, `payload_len`, `startAddr_len`) cost at most `Ppost = 73 * compressionCalls 4096 = 4745`.
* `ref_comp`: if `OkSt J z u c` then `compSum (eval J (refProg rho D k z)).1 + u <= c + k * Pst + Ppost + C_V`, with `Pst = Ppost + 1` (the read at `[]` of the call and the post reads) and `C_V = 2,276,439` (`Round133.C_V`, through `Round187.verifier_compSum`).
* `refBudget_of_comp`: for `QRef n c = c + n * Pst + Ppost + C_V`, from `forall J, CampComp J C 0 c`: `RefBudget C D (QRef n c) (64 * QRef n c)`. First reads are at most the log length, which is at most the compression sum (every read costs at least one call); distinct windows are at most 64 per call (`Round187.distinctW_le_compressions`).
* `RR_end_N_comp`: `RR_end_N_composed` at `Q = QRef n c`, `W = 64 * QRef n c`. Statement (all terms as in round 212): the mean over the honest seeds of `weakMass` is at most `ksEps (traceLenN n + Q_H) + (Q_H + QSc n + 1111) * C(264,22)/C(262144,22) + (threeTermN n (64 * QRef n c) (QRef n c) + sum over j < n of the alias, duplicate and Pal terms) + collisionEps (QN n Q_H) + sum over m of (Qv m + KK * Qv m)/2^256 + C(n,2)/2^256`.
* `campComp_example`: the premise is satisfiable (one honest call, then the empty submission, budget 0).

## Premises of `RR_end_N_comp` and their classes

* `viewBudget`: query counts of the views (as round 212).
* `advBudget : AdvBudgetN C Q_H`: the adversary's read count on real runs; used by the key-schedule, collision and inventory terms (as round 212).
* `hcomp : forall J, CampComp J C 0 c`: the adversary's compression-call budget against every oracle and every reply. It is a work budget of the class of `C_H` in rounds 187 and 190; it constrains how much the adversary hashes, not what it queries or submits.
* `RefBudget` is no longer a premise.

Difference from the requested form (reported): the compression budget is stated on the campaign against every oracle and every reply, not on real runs with injective tapes. A real-run compression budget would imply `hcomp` only through the realisation lemma (item 1), which is open. `hcomp` is the stronger-looking statement as worded (it ranges over replies the real wallet may never produce); it is the form rounds 187 and 190 used for their continuation. The read part of `RefBudget` is obtained from `hcomp` (every read costs at least one compression call), not from `AdvBudgetN`; `advBudget` remains a premise for the other terms.

## Receipts

`RR-LEAN-ROUND214-RECEIPTS.json`; search path `RR-LEAN-ROUND214-LEAN-PATH.txt`. Attempt `rr-r214-Comp-a1`: exit 0, 3.76 s wall, peak RSS 4,746,152 KiB, swap 0, cgroup cap MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. `#print axioms` of `postRef_comp`, `ref_comp`, `refBudget_of_comp`, `RR_end_N_comp`, `campComp_example`: `[propext, Classical.choice, Quot.sound]`. Earlier modules are reused from unchanged objects. Scratch probes during development (attempts `rr-r214-T-a1` to `rr-r214-T-a9`) are not cited.

## Obligation 9 after round 214

Closed at model level relative to `viewBudget`, `AdvBudgetN` and `hcomp`. Open: realisation of root vectors by an oracle and tape (relates a real-run compression budget to `hcomp`).

Out of scope: the real program; any bit figure.
Status: target not yet established.
