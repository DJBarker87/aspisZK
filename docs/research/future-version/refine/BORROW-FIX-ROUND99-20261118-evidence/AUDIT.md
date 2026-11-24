# Physical endpoint audit

`checkpoint_run_observations91` concludes source-level handler success and exposes the two planned images. `checkpoint_two_writes98` concludes image equality for `post master ... (post checkpoint ... before)`. Neither statement equates that constructed state with a particular `Transaction21.after`.

`poolWriteData` constrains the supplied interpretation `post` on successful writes. To apply it to a transaction, the physical pre-state of each occurrence and the successive physical states must be related to that transaction's execution. `Transactions13` then relates the supplied transaction endpoints; it does not provide that occurrence relation. The successful reuse path avoids account creation, but this audit does not prove a complete physical trace or the absence of intervening state effects.

No new hypothesis equating the endpoint to the constructed fold is introduced, and no claim is made that a real execution violates the desired equality. The next proof must establish the occurrence-to-endpoint link under the applicable adopted rows and then connect the separate withdrawal invocation to the threaded physical state.
