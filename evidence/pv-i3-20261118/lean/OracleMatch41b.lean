import OracleMatch41a

/- Oracle component map, model revision 59dfd9aeb98; emitted source revision
   881b95545d0, host_semantic.rs:375-384.

   Summand | Model | Emitted | Required argument encoding
   mask | EarlyRows.lean:62-63, mask w C x | I3.actualMaskPolynomial,
     I3.selectedMaskPolynomial | For each lane, the MLE of C at x must match
     claimAtPolynomial of encode C evaluated at the encoded point. The public
     w must match the emitted weight table (towerBasis, maskExponent and the
     two linear forms); lane 26 and lane 28 carry zero emitted mask weight.
   terminal | EarlyRows.lean:72, eta * terminal (traceClaims (row25 ...)).1 x c |
     I3.actualTerminalPolynomial / I3.completeTerminalPolynomial |
     Claims at x and both shift points, x, eta, and semantic challenges must
     match; TerminalTransport40 maps field elements and lambda representatives.
   extra | EarlyRows.lean:73, extraL (extraCoefficients order first) x[8] x[9]
     (C 28) | I3.actualExtraPolynomial / I3.extraPolynomial |
     Each of dc[0..55] must represent C 28 (order (first i)); the two
     coordinate polynomials evaluate to x.getD 8 0 and x.getD 9 0.

   These are required encodings, not assertions that an arbitrary Public's
   w, order, first or shift already satisfy them. challengeOf22 retains w,
   order, first and shift from g. The model's specPassT has not here been
   shown to imply the encoding. -/
