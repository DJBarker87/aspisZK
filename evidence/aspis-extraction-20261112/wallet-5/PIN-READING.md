# Pinned source reading

Status: target not yet established.

Read with `git show 25693841f3e5e57814811a6a05ccb14d4147b957:PATH`; no execution. PIN3-REPORT.md at `/Users/dominic/aspis-streamb-infra/PIN3-REPORT.md` names client aee17fea8c4c1a015fe04de70cef1a283be2519e.

## crates/aspis-statement/src/pool_v1/pair_forest_trace.rs

```text
577: fn forest_digest_canonical(digest: &Digest) -> bool {
578:     let mut valid = true;
579:     let mut limb = 0;
580:     while limb < digest.len() {
581:         valid = valid && digest[limb].0 < aspis_core::field::P;
582:         limb += 1;
583:     }
584:     valid
585: }
586:
587: fn forest_witness_canonical(
588:     input: &PoolV1PairForestInputNoteWitnessV1,
589:     recipient: Option<&PoolV1OutputNoteWitnessV1>,
590:     change: &PoolV1OutputNoteWitnessV1,
591:     snapshot: &PoolV1PairLiveSnapshotV1,
592:     asset: M31,
593: ) -> Result<(), PoolV1PairTraceErrorV1> {
594:     let pair = &input.pair;
595:     let mut valid = forest_digest_canonical(&pair.nullifier_key)
596:         && forest_digest_canonical(&pair.salt)
597:         && forest_digest_canonical(&pair.pair_leaf.first_commitment)
598:         && forest_digest_canonical(&pair.pair_leaf.second_commitment)
599:         && pair.pair_leaf.second_occupied.0 < aspis_core::field::P
600:         && pair.pair_leaf.second_occupancy_inverse.0 < aspis_core::field::P
601:         && forest_digest_canonical(&change.owner_key)
602:         && forest_digest_canonical(&change.salt)
603:         && forest_digest_canonical(&snapshot.current_root)
604:         && asset.0 < aspis_core::field::P;
605:     match recipient {
606:         Some(note) => {
607:             valid = valid && forest_digest_canonical(&note.owner_key)
608:                 && forest_digest_canonical(&note.salt);
609:         }
610:         None => {}
611:     }
612:     let mut node = 0;
613:     while node < pair.membership.siblings.len() {
614:         valid = valid && forest_digest_canonical(&pair.membership.siblings[node]);
615:         node += 1;
616:     }
617:     node = 0;
618:     while node < input.super_root_siblings.len() {
619:         valid = valid && forest_digest_canonical(&input.super_root_siblings[node]);
620:         node += 1;
621:     }
622:     node = 0;
623:     while node < snapshot.frontier.len() {
624:         valid = valid && forest_digest_canonical(&snapshot.frontier[node]);
625:         node += 1;
626:     }
627:     if valid { Ok(()) } else { Err(PoolV1PairTraceErrorV1::WitnessDigest) }
```

```text
630: pub fn compile_pool_v1_pair_forest_private_transfer_merged_c1_v1(
631:     public: &PoolV1PrivateTransferPublicV1,
632:     witness: &PoolV1PairForestPrivateTransferWitnessV1,
633:     context: PoolV1PaymentRelationContextV1<'_>,
634:     snapshot: PoolV1PairLiveSnapshotV1,
635: ) -> Result<PoolV1PairForestMergedC1CompilationV1, PoolV1PairTraceErrorV1> {
636:     forest_witness_canonical(&witness.input, Some(&witness.recipient), &witness.change, &snapshot, public.asset_id)?;
637:     let lane_anchor = lane_root(&witness.input.pair)?;
638:     let temporary_public = PoolV1PrivateTransferPublicV1 {
639:         anchor_root: lane_anchor,
640:         ..*public
641:     };
642:     validate_pool_v1_private_transfer_public_v1(&temporary_public)
643:         .map_err(PoolV1PairTraceErrorV1::Statement)?;
644:     validate_common(
645:         temporary_public.pool,
646:         temporary_public.deployment_domain,
647:         temporary_public.anchor_sequence,
648:         temporary_public.anchor_root,
649:         temporary_public.nullifier,
650:         temporary_public.asset_id,
651:         &witness.input.pair,
652:         temporary_context(context, lane_anchor),
653:     )?;
654:     if snapshot.pool != public.pool || snapshot.deployment_domain != public.deployment_domain {
655:         return Err(PoolV1PairTraceErrorV1::SnapshotBindingMismatch);
656:     }
657:     if witness.recipient.value == 0
658:         || witness.recipient.value >= VALUE_LIMIT
659:         || witness.change.value >= VALUE_LIMIT
660:         || witness.recipient.value.checked_add(witness.change.value)
661:             != Some(witness.input.pair.value)
662:     {
663:         return Err(PoolV1PairTraceErrorV1::Conservation);
```

```text
682: pub fn compile_pool_v1_pair_forest_withdrawal_merged_c1_v1(
683:     public: &PoolV1WithdrawalPublicV1,
684:     witness: &PoolV1PairForestWithdrawalWitnessV1,
685:     context: PoolV1PaymentRelationContextV1<'_>,
686:     snapshot: PoolV1PairLiveSnapshotV1,
687: ) -> Result<PoolV1PairForestMergedC1CompilationV1, PoolV1PairTraceErrorV1> {
688:     forest_witness_canonical(&witness.input, None, &witness.change, &snapshot, public.asset_id)?;
689:     let lane_anchor = lane_root(&witness.input.pair)?;
690:     let temporary_public = PoolV1WithdrawalPublicV1 {
691:         anchor_root: lane_anchor,
692:         ..*public
693:     };
694:     validate_pool_v1_withdrawal_public_v1(&temporary_public)
695:         .map_err(PoolV1PairTraceErrorV1::Statement)?;
696:     validate_common(
697:         temporary_public.pool,
698:         temporary_public.deployment_domain,
699:         temporary_public.anchor_sequence,
700:         temporary_public.anchor_root,
701:         temporary_public.nullifier,
702:         temporary_public.asset_id,
703:         &witness.input.pair,
704:         temporary_context(context, lane_anchor),
705:     )?;
706:     if snapshot.pool != public.pool || snapshot.deployment_domain != public.deployment_domain {
707:         return Err(PoolV1PairTraceErrorV1::SnapshotBindingMismatch);
708:     }
709:     if witness.change.value >= VALUE_LIMIT
710:         || public.amount.checked_add(witness.change.value) != Some(witness.input.pair.value)
711:     {
712:         return Err(PoolV1PairTraceErrorV1::Conservation);
713:     }
714:     compile_forest_from_copies(
715:         &witness.input,
716:         public.amount,
717:         None,
718:         &witness.change,
719:         ForestPublic {
720:             anchor: public.anchor_root,
721:             nullifier: public.nullifier,
722:             recipient_commitment: None,
723:             change_commitment: public.change_commitment,
```

## crates/aspis-r1-cost-probe/src/prover.rs

```text
395: /// LOG D73.4.1: a LogUp pole (Lean `¬ VR1`, R1Z/MaskImageVR1.lean:29) is a
396: /// rejected attempt. The pole carries no detail; it becomes the same
397: /// `Error::Rejected` as a failed P_R1 check.
398: fn semantic_error(e:SError)->Error {
399:     #[cfg(feature="r1p-check")]
400:     if e==SError::ActivePole || e==SError::EqualCirclePoints { return Error::Rejected; }
401:     let _=e;
402:     Error::Semantic
403: }
404:
405: fn query_error(e:Error)->Error {
406:     #[cfg(feature="r1p-check")]
407:     if e==Error::Transcript { return Error::Rejected; }
408:     e
409: }
```

```text
456:     let folded_salts=derive_private_salts(reserved,context,hash,0x72)?;
457:     let leaves=folded_leaves(hash,&folded_word,&folded_salts);
458:     let tree=some_or(multiproof::BinaryTree::new(hash,leaves),Error::Allocation)?;
459:     let root=tree.root();
460:     let c1=round(&q1,&w1);let c1bytes=encoded_slice(&c1);
461:     let mut payload=root.to_vec();payload.extend_from_slice(&c1bytes);
462:     let alpha1=t.scalar(30,&payload,false);
463:     let final_message=fold(&q1,alpha1,false);
464:     let fbytes=encoded_slice(&final_message);
465:     let queries=match t.queries(31,&fbytes) { Ok(queries)=>queries, Err(error)=>return Err(query_error(error)) };let _rho=t.scalar_k(32,&[]); trace_guard(&w,&sem.alpha,&queries)?;
```

```text
949: fn retry_attempt<H:Digest32,P:AttemptSecretsProvider,S:StateOnlyMaskNonceStore,C:AttemptCheck>(
950:     public:Public<'_>,
951:     compiled:&PoolV1PairForestMergedC1CompilationV1,
952:     variant:Variant,
953:     hash:H,
954:     nonce_store:&mut S,
955:     provider:&mut P,
956:     k:usize,
957:     check:&mut C,
958: )->Result<RetriedProof,Error> {
959:     if k>=ATTEMPT_CAP { return Err(Error::AttemptsExhausted); }
960:     let attempt=provider.attempt_secrets(k)?;
961:     // pv-aspis-rw: the attempt runs through `prove_masked_attempt_timed` (the
962:     // body of `prove_masked_attempt`), so this loop touches no thread-local state.
963:     match prove_masked_attempt_timed_with_digest(public,compiled,variant,hash,attempt,nonce_store,check) {
964:         Ok((proof,audit))=>Ok(RetriedProof{proof,audit,attempts:k+1}),
965:         Err(Error::Rejected)=>retry_attempt(public,compiled,variant,hash,nonce_store,provider,k+1,check),
966:         Err(e)=>Err(e),
967:     }
968: }
```

## crates/aspis-r1-cost-probe/src/RealR1_client.rs

```text
96:     }
97: }
98:
99: /// pv-aspis-rw: first-order form of `prove_for_proof_accounts`, for callers
```

## crates/aspis-prover/src/state_only_entropy.rs

```text
380:         Self::generate_for_mask_nonce_with_entropy(mask_nonce, &mut OsEntropy {})
381:     }
382:
383:     pub fn generate_for_mask_nonce_with_entropy(
384:         mask_nonce: [u8; 32],
385:         entropy: &mut impl EntropySource,
386:     ) -> Result<Self, StateOnlyAttemptEntropyError> {
387:         if mask_nonce == [0; 32] {
388:             return Err(StateOnlyAttemptEntropyError::RepeatedZeroBlock);
389:         }
390:         for _ in 0..ENTROPY_RETRY_LIMIT {
391:             let mut bytes = Zeroizing::new([0u8; 64]);
392:             entropy.fill(bytes.as_mut())?;
393:
394:             let mut field_mask_entropy = Zeroizing::new([0u8; 32]);
395:             let mut leaf_salt_seed = Zeroizing::new([0u8; 32]);
396:             field_mask_entropy.copy_from_slice(&bytes[..32]);
397:             leaf_salt_seed.copy_from_slice(&bytes[32..]);
398:             if *field_mask_entropy != [0; 32] && *leaf_salt_seed != [0; 32] {
399:                 return Ok(Self {
400:                     mask_nonce,
401:                     field_mask_entropy,
402:                     leaf_salt_seed,
403:                 });
404:             }
405:         }
406:         Err(StateOnlyAttemptEntropyError::RepeatedZeroBlock)
407:     }
408:
```
