# RR-SALT round 127: second pass

Proved that the model's public-reply callback can distinguish two renamed internal logs, and that the actual `finC` finalizer can produce different replies on those logs with the same public data and acceptance function. This is an interface counterexample; it does not construct a reachable complete campaign. Honest-call simulation, adaptive campaign coupling, lazy-oracle transport, the salt-guess bound, attachment of the seed-collision charge, RR_end_R3 and the size table remain open. Out of scope: the real program; any bit figure.

Obligation note: this model result advances RR obligation 15 toward obligation 13 by identifying a missing interface condition. It is not a source refinement or probability bound.

`AspisRR.RoundSalt127Exposure.public_callback_distinguishes` (AspisRRSalt127Exposure.lean:15):

```lean
theorem public_callback_distinguishes (m k : Nat) (seeds : CallSeeds)
    (input : Input) (a b : Bytes) (v : State) (hne : a ≠ b) :
    ∃ F : Nat → CallSeeds → Nat → List (Bytes × State) → AspisRR.Reply,
      F m seeds k [(a,v)] ≠ F m seeds k [(b,v)]
```

`AspisRR.RoundSalt127Exposure.finC_distinguishes_logs` (AspisRRSalt127Exposure.lean:30):

```lean
theorem finC_distinguishes_logs (D : R3Data) (tape : RTape) (x : AspisRR.Public)
    (h : AspisRR.History) (K : Bytes → State) (input : Input)
    (a b : Bytes) (v : State) (hne : a ≠ b)
    (active : ¬ exhaustedR D.P D.acc tape h) :
    ∃ D' : R3Data, D'.P = D.P ∧ D'.acc = D.acc ∧
      (eval K (finC D' tape x h ⟨0, 0, 0, [(a,v)]⟩)).2.reply ≠
      (eval K (finC D' tape x h ⟨0, 0, 0, [(b,v)]⟩)).2.reply
```

The parameters are arbitrary. `hne` says the two logged input addresses differ; `active` selects a non-exhausted call. The theorem constructs a reply callback permitted by `R3Data.pubF`, while keeping the public data and acceptance function. It does not establish that these singleton logs occur in a real-shaped execution. The model permits the reply callback to inspect the complete internal log (AspisRRSalt11Code.lean:122-131, 169-177); it also permits the acceptance function to inspect the derivation answers (AspisRRSalt3Run.lean:62-63, 219-220). Therefore equality of oracle answers and renaming of internal input addresses alone cannot establish equality of the finalizer for arbitrary model data. A corrected route needs an independently justified honest-code interface insensitive to that renaming and preserving attempt selection; its satisfiability and relation to the one-call game remain to be proved. No adversary restriction is proposed.

The previous round 127 record gives the pinned-source reader classification and the existing round 2 collision bound `4*n*(8*n-1)/(2^256-1)`. These facts do not discharge the model callback and acceptance obligations. The one-call campaign discards its honest reply, but that special behavior alone does not establish the general adaptive campaign statement. Items 1–10 retain the statuses recorded in the earlier round 127 record. The focused compile and axiom audit are in RR-SALT-ROUND127-SECOND-PASS-RECEIPTS.json. Landing check exits 0.

Status: target not yet established.
