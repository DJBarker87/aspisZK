# Local transaction hashes

Status: target not yet established.

Every finalized transaction is listed in TRANSACTIONS.json; raw signed bytes and finalized metadata are retained in public/. These are local-validator signatures.

| Operation | Signature | Signed bytes SHA-256 | Slot | Error |
| --- | --- | --- | ---: | --- |
| deposit | `2CMMEjr8AVUUJV5MAg2EYjE2nodD7MAdQWHXZRoc8NNXDhgzt4PWg4d3gHoTpMw96ge44tuAQxNfhsXqsxFLZ6fF` | `8e7d1230da2185fdcf2d57114e18bfdc7762605aca5c1fb123e12e2c18644f36` | 523 | null |
| keeper-0-0 | `YPgEdZHpG9y3BULhP4aVMGVMaZ53Yk8P5ZfMDfuhRxLmovq1Ja5wsKYx38NUABiTBfnsHHris44ihbeNCDi1RFj` | `d07f58435b8a5f2ce3863cbdbcd42ab6facb19d40e65fa3824e0b48c27667688` | 563 | null |
| keeper-0-254 | `5hxaQvJjZcVvyQs7WAP3epzSeiHFpJnY2zQ2WT7hpRKFP97g2n1ktJEcnCP814eL94LXhgUdSm8XChXyFEbZiXXQ` | `4fb5a3e3ebe9ff46afc7847036c7aae977966a5f92570811abb96459090473d6` | 10741 | null |
| keeper-0-255 | `2B81rH7TVXb73aDECR8HThzQeA61NU3jBzzWxt1x3gtYSknaH4H1k9E9ESLQbrYWupFaqzUGkVRA1ykASiVrVA5g` | `d453c8e9bd28d51dd64d8ad8947b8aec91713df43eba262df6276d3556d72130` | 10781 | null |
| terminal-rejected | `4uZdCueyLgaps6YDuKB1HEz7tHvg5XzTeY9SUB3dqkY9nfAN1ce8hfFmDiquiMzHpvsnCPKR9mWax414uS7yup4a` | `dda31941b3b848e5c22e27ab2bd536057a210a04078043cadd7c75efedf192f0` | 11882 | {"InstructionError": [0, "ComputationalBudgetExceeded"]} |
| terminal-success | `5iX8AMnjnwhXt6sL81cwodyY2mmdG2Hnt8tFgRF18WrxkWo79SZuj2bsYzN8j7AdgKjGvskiHyZUpkRjygpscZpe` | `2b8c6c05b75cd9c60bb95c240f6c5185376858b32a21f1ceea48922294cb0180` | 13583 | null |
| keeper-1-0 | `z2fkb1wPGaMjqvp9ZgQ7bKzp4jhtHY3h6d1JBjdP5pPFepDDh6JMX1CvgXGW31VyGd8fqcmnQmgNfp6DAAgFcGt` | `410959e8c7ab9d5bdd7f1382bd87771d9107c33384fc0bb08a80c3088d92212c` | 14317 | null |

The rejected terminal is the existing deliberately compute-starved E2E step; it is followed by a fresh real proof of the same payment in the same approval session. It is not a separate plant suite. All keys and authority remain retained on the host.
