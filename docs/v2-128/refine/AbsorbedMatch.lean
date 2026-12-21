import CoinValues

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound.IOP
set_option maxRecDepth 4096
local notation "m" => Record.excluded

/-- Exact request positions of rows 27, 30, 31, 32, 33, 35 in `pre ++ post` together with the
emitted coin equations for each row. -/
structure PrepBlocks (H : Bytes → Block) (pre : List Bytes) (s : Stops)
    (p : PreparedF5W24) (g : BatchValues) : Prop where
  ood : ∀ post : List Bytes, ∃ last tail u v w a b' c,
    RequestAt (pre ++ post) 82 (row27 last tail) ∧
    First H (H (row27 last tail)) 0#u8 0 a u ∧
    First H (H (row27 last tail)) 1#u8 0 b' v ∧
    First H (H (row27 last tail)) 2#u8 0 c w ∧
    Different u v w ∧ p.z = triple u v w
  affine : ∀ post : List Bytes, ∃ k30,
    RequestAt (pre ++ post) (82 + width27 s) k30 ∧ BatchPrefix H (H k30) g 30
  kappa : ∀ post : List Bytes, ∃ k31,
    RequestAt (pre ++ post) (82 + width27 s + 60) k31 ∧ absF p.kappa = ordinaryCoin H (H k31)
  fold₀ : ∀ post : List Bytes, ∃ k32 u v, p.alpha.val = [u, v] ∧
    RequestAt (pre ++ post) (82 + width27 s + 63) k32 ∧
    absG u = pairedCoin (H (drawKey (H k32) 0)) (H (drawKey (H k32) 1))
  fold₁ : ∀ post : List Bytes, ∃ k33 u v, p.alpha.val = [u, v] ∧
    RequestAt (pre ++ post) (82 + width27 s + 67) k33 ∧
    absG v = pairedCoin (H (drawKey (H k33) 0)) (H (drawKey (H k33) 1))
  residual : ∀ post : List Bytes, ∃ k35,
    RequestAt (pre ++ post) (82 + width27 s + 71 + width34 s) k35 ∧
    absF p.rho = ordinaryCoin H (H k35)

theorem prepare_absorbed {H : Bytes → Block} (h : SHA H) {b s p g ks}
    (valid : wireChecks (bytes b.val)) (phases : PrepPhases H b s p g ks) :
    ∃ init tagged last rest stops,
      ks = (init :: tagged) ++ rest ∧ tagged.length = 81 ∧
      TaggedChain H (bytes b.val) 0 27 (H init) last tagged ∧
      Segment H (bytes b.val) stops last p.state rest (windows stops) ∧
      ks.length = 156 + width27 stops + width34 stops ∧
      StopEvidence H ks stops p.queries ∧
      PrepBlocks H ks stops p g := by
  have len := valid.1.1
  rw [bytes_length] at len
  obtain ⟨initial,vals,tail,last,seed,ood,inactive,first,second,final,st,t₁,t₂,t₃,t₄,t₅,t₆,u,v,
    win,eo,ed,ef,ec,el,ea,ps,l27,seedCalls,l30,l31,l32,l33,l34,l35,
    r27,rseed,r30,r31,r32,r33,r34,r35,order⟩ := phases
  obtain ⟨init,tagged,_,rfl,size,chain,_,_,fr⟩ := win
  obtain ⟨out,o,k27,h27,retry⟩ := outside_row h s last (fun c => (fr c).2) r27 rseed
  obtain ⟨lt,ff⟩ := final_frame _ _ valid el
  obtain ⟨scan,q,k34,h34,scanOk⟩ := scan_row h (by rw [lt]; decide) ff r34
  let stops : Stops := ⟨out,scan⟩
  have a := one_affine h stops (short_section len (by decide) (by decide) eo) (frame30 _ _ valid eo) r30
  have d := one_short h stops 31#u8 (by decide) (short_section len (by decide) (by decide) ed)
    (frame31 _ _ valid ed) r31
  have f := one_pair_row h stops 32#u8 (by decide) (short_section len (by decide) (by decide) ef)
    (frame32 _ _ valid ef) r32
  have c := one_pair_row h stops 33#u8 (by decide) (short_section len (by decide) (by decide) ec)
    (frame33 _ _ valid ec) r33
  have z := one_short h stops 35#u8 (by decide) (by simp) (frame35 (bytes b.val)) r35
  have u27 := o scan
  have u34 := q out
  have all := u27.cons (a.cons (d.cons (f.cons (c.cons (u34.cons z.last)))))
  -- Exact calls and coin values for rows 27, 30, 31, 32, 33, 35
  obtain ⟨u0,v0,w0,ca,cb,cc,fa,fb,fc,diff,hpz,_,hl27⟩ := outside_run h s last tail r27
  obtain ⟨g0,ev30,hpref30⟩ := affine_run H h st ood (short_section len (by decide) (by decide) eo)
  obtain ⟨eq30,hl30⟩ := r30.same ev30
  have hg0 : g = g0 := (Prod.mk.inj eq30).1
  subst hg0
  obtain ⟨kap0,ev31,_,hkap0⟩ := scalar_log H h t₁ 31#u8 inactive
    (short_section len (by decide) (by decide) ed)
  obtain ⟨eq31,hl31⟩ := r31.same ev31
  have hkap1 : p.kappa = kap0 := (Prod.mk.inj eq31).1
  obtain ⟨u1,ev32⟩ := pair_run H h t₂ 32#u8 first (short_section len (by decide) (by decide) ef)
  obtain ⟨eq32,hl32⟩ := r32.same ev32
  obtain ⟨u2,ev32',_,hu2⟩ := fold_pair H h t₂ 32#u8 first (short_section len (by decide) (by decide) ef)
  have hu_eq : u = u2 := by
    have h1 := r32.1
    rw [Observed.back_TranscriptF5_scalar_g] at h1
    rw [h1, Result.ok.injEq, Prod.mk.injEq] at ev32'
    exact ev32'.1
  obtain ⟨v1,ev33⟩ := pair_run H h t₃ 33#u8 second (short_section len (by decide) (by decide) ec)
  obtain ⟨eq33,hl33⟩ := r33.same ev33
  obtain ⟨v2,ev33',_,hv2⟩ := fold_pair H h t₃ 33#u8 second (short_section len (by decide) (by decide) ec)
  have hv_eq : v = v2 := by
    have h1 := r33.1
    rw [Observed.back_TranscriptF5_scalar_g] at h1
    rw [h1, Result.ok.injEq, Prod.mk.injEq] at ev33'
    exact ev33'.1
  obtain ⟨rho0,ev35,_,hrho0⟩ := scalar_log H h t₅ 35#u8 (Array.to_slice (Std.Array.empty U8)) (by simp)
  obtain ⟨eq35,hl35⟩ := r35.same ev35
  have hrho1 : p.rho = rho0 := (Prod.mk.inj eq35).1
  rw [← List.append_assoc l27 seedCalls] at order
  refine ⟨init,tagged,last,_,stops,order,size,chain,by rw [ps]; exact all,?_,?_,?_⟩
  · rw [order,List.length_append,List.length_cons,size,List.length_append,u27.1]
    simp only [List.length_append,a.1,d.1,f.1,c.1,u34.1,z.1,stops]
    omega
  · intro post
    rw [order]
    refine ⟨k27,k34,?_,?_,retry _ ?_,scanOk _ ?_⟩
    · simpa only [List.append_assoc] using at_head h27 (init::tagged)
        (seedCalls ++ l30 ++ l31 ++ l32 ++ l33 ++ l34 ++ l35 ++ post) (n := 82)
        (by rw [List.length_cons,size])
    · simpa only [List.append_assoc] using at_head h34
        ((init::tagged) ++ (l27 ++ seedCalls) ++ l30 ++ l31 ++ l32 ++ l33) (l35 ++ post)
        (n := 82 + width27 stops + 71) (by
          rw [List.length_append,List.length_append,List.length_append,List.length_append,
            List.length_append,u27.1,List.length_cons,size,a.1,d.1,f.1,c.1])
    · intro key hk; simp [hk]
    · intro key hk; simp [hk]
  · constructor
    · intro post
      refine ⟨last, tail, u0, v0, w0, ca, cb, cc, ?_, fa, fb, fc, diff, hpz⟩
      rw [order]
      have hh27 : l27.head? = some (row27 last tail) := by rw [hl27]; rfl
      simpa only [List.append_assoc] using at_head hh27 (init::tagged)
        (seedCalls ++ l30 ++ l31 ++ l32 ++ l33 ++ l34 ++ l35 ++ post) (n := 82)
        (by rw [List.length_cons,size])
    · intro post
      refine ⟨absorbKey st 30#u8 ood, ?_, hpref30⟩
      rw [order]
      have hh30 : l30.head? = some (absorbKey st 30#u8 ood) := by rw [hl30]; rfl
      simpa only [List.append_assoc] using at_head hh30 ((init::tagged) ++ (l27 ++ seedCalls))
        (l31 ++ l32 ++ l33 ++ l34 ++ l35 ++ post) (n := 82 + width27 stops)
        (by rw [List.length_append, List.length_cons, size, u27.1])
    · intro post
      refine ⟨absorbKey t₁ 31#u8 inactive, ?_, hkap1 ▸ hkap0⟩
      rw [order]
      have hh31 : l31.head? = some (absorbKey t₁ 31#u8 inactive) := by rw [hl31]; rfl
      simpa only [List.append_assoc] using at_head hh31
        ((init::tagged) ++ (l27 ++ seedCalls) ++ l30)
        (l32 ++ l33 ++ l34 ++ l35 ++ post) (n := 82 + width27 stops + 60)
        (by rw [List.length_append, List.length_append, List.length_cons, size, u27.1, a.1])
    · intro post
      refine ⟨absorbKey t₂ 32#u8 first, u, v, ea, ?_, hu_eq ▸ hu2⟩
      rw [order]
      have hh32 : l32.head? = some (absorbKey t₂ 32#u8 first) := by rw [hl32]; rfl
      simpa only [List.append_assoc] using at_head hh32
        ((init::tagged) ++ (l27 ++ seedCalls) ++ l30 ++ l31)
        (l33 ++ l34 ++ l35 ++ post) (n := 82 + width27 stops + 63)
        (by rw [List.length_append, List.length_append, List.length_append,
              List.length_cons, size, u27.1, a.1, d.1])
    · intro post
      refine ⟨absorbKey t₃ 33#u8 second, u, v, ea, ?_, hv_eq ▸ hv2⟩
      rw [order]
      have hh33 : l33.head? = some (absorbKey t₃ 33#u8 second) := by rw [hl33]; rfl
      simpa only [List.append_assoc] using at_head hh33
        ((init::tagged) ++ (l27 ++ seedCalls) ++ l30 ++ l31 ++ l32)
        (l34 ++ l35 ++ post) (n := 82 + width27 stops + 67)
        (by rw [List.length_append, List.length_append, List.length_append,
              List.length_append, List.length_cons, size, u27.1, a.1, d.1, f.1])
    · intro post
      refine ⟨absorbKey t₅ 35#u8 (Array.to_slice (Std.Array.empty U8)), ?_, hrho1 ▸ hrho0⟩
      rw [order]
      have hh35 : l35.head? = some (absorbKey t₅ 35#u8 (Array.to_slice (Std.Array.empty U8))) := by
        rw [hl35]; rfl
      simpa only [List.append_assoc] using at_head hh35
        ((init::tagged) ++ (l27 ++ seedCalls) ++ l30 ++ l31 ++ l32 ++ l33 ++ l34) post
        (n := 82 + width27 stops + 71 + width34 stops)
        (by rw [List.length_append, List.length_append, List.length_append,
              List.length_append, List.length_append, List.length_append,
              List.length_cons, size, u27.1, a.1, d.1, f.1, c.1, u34.1])

theorem absorbed_at {H : Bytes → Block} {ks pre mid : List Bytes} {b : Slice U8} {s : SolanaDigest}
    {r : Values} {stops : Stops} {l : List (Fin (pin3Ks ks).reverse.length)}
    {log : Recorded (Refine.history (pin3H H) (pin3Ks ks)) basisF l} {j : Script ks.reverse.length}
    (order : ks = pre ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H)
    (np : pre.length = preparedSize stops) (nm : mid.length = 21)
    (hpair_r : r.p.alpha.val = [r.u, r.v])
    (pb : PrepBlocks H pre stops r.p r.g) (pos : Positions stops j)
    (same : ∀ p ∈ (.copy,0)::rows.map stageOf,
      input (Refine.history (pin3H H) (pin3Ks ks)) (script log p.1 p.2).pos =
      input (Refine.history (pin3H H) (pin3Ks ks))
        (castScript (by simp [pin3Ks] : ks.reverse.length = (pin3Ks ks).reverse.length) j p.1 p.2).pos) :
    AbsorbedMatch H ks log b s r := by
  have hlenEq : ks.reverse.length = (pin3Ks ks).reverse.length := by simp [pin3Ks]
  let sk : Script (pin3Ks ks).reverse.length := script log
  let k0 : Script ks.reverse.length := castScript hlenEq.symm sk
  have same0 : ∀ p ∈ (.copy,0)::rows.map stageOf,
      input (Refine.history H ks) (k0 p.1 p.2).pos =
      input (Refine.history H ks) (j p.1 p.2).pos := by
    intro q hq
    have hq' : input (Refine.history (pin3H H) (pin3Ks ks)) (sk q.1 q.2).pos =
        input (Refine.history (pin3H H) (pin3Ks ks)) (castScript hlenEq j q.1 q.2).pos := same q hq
    rw [← mapTrace_history, ← castScript_input hlenEq.symm _ sk,
        castScript_input hlenEq _ j] at hq'
    exact input_eq_of_mapTrace hq'
  have habEq : ∀ row,
      output (Refine.history (pin3H H) (pin3Ks ks)) (sk (stageOf row).1 (stageOf row).2).pos =
      output (Refine.history H ks) (k0 (stageOf row).1 (stageOf row).2).pos := by
    intro row
    rw [← mapTrace_history, ← castScript_output hlenEq.symm _ sk]
    exact Pin3Wire.mapTrace_output (Refine.history H ks) (k0 (stageOf row).1 (stageOf row).2).pos
  let post := mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H
  have hks : ks = pre ++ post := by rw [order, List.append_assoc]
  have sameRow (row : ℕ) (hmem : row ∈ rows) :
      input (Refine.history H ks) (k0 (stageOf row).1 (stageOf row).2).pos =
      input (Refine.history H ks) (j (stageOf row).1 (stageOf row).2).pos :=
    same0 (stageOf row) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨row, hmem, rfl⟩))
  obtain ⟨_, _, slots, p49, p50⟩ := pos
  obtain ⟨p27, p30, p31, p32, p33, _, p35, _⟩ := slots
  constructor
  · obtain ⟨last, tail, u, v, w, ca, cb, cc, hreq, fa, fb, fc, diff, hpz⟩ := pb.ood post
    rw [← hks] at hreq
    refine ⟨last, tail, H (row27 last tail), u, v, w, ca, cb, cc, rfl, fa, fb, fc, diff, hpz, ?_⟩
    exact (habEq 27).trans (request_value hreq p27 (sameRow 27 (by decide)))
  · obtain ⟨k30, hreq, hpref⟩ := pb.affine post
    rw [← hks] at hreq
    exact ⟨H k30, hpref, (habEq 30).trans (request_value hreq p30 (sameRow 30 (by decide)))⟩
  · obtain ⟨k31, hreq, hkap⟩ := pb.kappa post
    rw [← hks] at hreq
    exact ⟨H k31, hkap, (habEq 31).trans (request_value hreq p31 (sameRow 31 (by decide)))⟩
  · obtain ⟨k32, u, v, hpair, hreq, hu⟩ := pb.fold₀ post
    rw [hpair_r, List.cons.injEq, List.cons.injEq] at hpair
    have hu' : u = r.u := hpair.1.symm
    rw [← hks] at hreq
    exact ⟨H k32, hu' ▸ hu, (habEq 32).trans (request_value hreq p32 (sameRow 32 (by decide)))⟩
  · obtain ⟨k33, u, v, hpair, hreq, hv⟩ := pb.fold₁ post
    rw [hpair_r, List.cons.injEq, List.cons.injEq] at hpair
    have hv' : v = r.v := hpair.2.1.symm
    rw [← hks] at hreq
    exact ⟨H k33, hv' ▸ hv, (habEq 33).trans (request_value hreq p33 (sameRow 33 (by decide)))⟩
  · obtain ⟨k35, hreq, hrho⟩ := pb.residual post
    rw [← hks] at hreq
    exact ⟨H k35, hrho, (habEq 35).trans (request_value hreq p35 (sameRow 35 (by decide)))⟩
  · intro pre' mid' order' fin' v lrun
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, nm', good', _⟩ := fin'
    have hpre_len : pre'.length = preparedSize stops := by
      have hlen1 := congrArg List.length order
      have hlen2 := congrArg List.length order'
      simp only [List.length_append] at hlen1 hlen2
      omega
    obtain ⟨data, henc, hcoin, _, hmid', hcoins, _, _⟩ := lrun
    let st : State := { state := r.p.state, hash := s }
    let key := absorbKey st ROW_CLAIMS (Array.to_slice data)
    let d49 := H key
    let st' : State := { st with state := H (suffix d49 2) }
    let start := absG r.claim + absG r.rhs * algebraMap F G (absF v.coin)
    let run := readFinal H (bytes r.cert.val) 6 0 st' start
    have h49_req : RequestAt ks (preparedSize stops) key := by
      refine ⟨pre', suffix d49 1 :: suffix d49 2 :: (run.calls ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H),
        ?_, hpre_len⟩
      rw [order', hmid']
      simp [st, key, d49, st', start, run]
    constructor
    · refine ⟨d49, hcoin, ?_⟩
      have hstage49 : stageOf 49 = (.finalBatch, 0) := by decide
      have hs49 := sameRow 49 (by decide)
      rw [hstage49] at hs49
      have hab := request_value h49_req p49 hs49
      change output (Refine.history (pin3H H) (pin3Ks ks)) (script log (stageOf 49).1 (stageOf 49).2).pos = value d49
      rw [habEq 49, hstage49]
      exact hab
    · intro idx
      have good0 : ∀ k < 6, WellFormed (slice (bytes r.cert.val) (80 * (0 + k)) 80) := by
        intro k hk; simpa using good' k hk
      have hord_run : ks = (pre' ++ [key, suffix d49 1, suffix d49 2]) ++
          run.calls ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H := by
        rw [order', hmid']
        simp [st, key, d49, st', start, run]
      obtain ⟨kj, hreqj, hcoinj⟩ := readFinal_at H (bytes r.cert.val) 6 0 st' start good0
        ks (pre' ++ [key, suffix d49 1, suffix d49 2])
        (callsOf (Observed.merged_merkle_f5 b r.p r.root s) H) hord_run idx.val idx.isLt
      rw [← hcoins] at hcoinj
      have hat : atCoin v.qs idx = ordinaryCoin H (H kj) := at_coin_get v.qs idx hcoinj
      have hlen_pref : (pre' ++ [key, suffix d49 1, suffix d49 2]).length + 3 * idx.val =
          preparedSize stops + 3 + 3 * idx.val := by
        simp [hpre_len]
      rw [hlen_pref] at hreqj
      have hmem : 50 + idx.val ∈ rows := by simp [rows]; omega
      have hstage : stageOf (50 + idx.val) = (.finalRounds, idx.val) := by
        simp only [stageOf, show 50 + idx.val - 50 = idx.val by omega]
        split_ifs <;> first | omega | rfl
      have hsj := sameRow (50 + idx.val) hmem
      rw [hstage] at hsj
      have hab := request_value hreqj (p50 idx.val idx.isLt) hsj
      refine ⟨H kj, hat, ?_⟩
      change output (Refine.history (pin3H H) (pin3Ks ks))
        (script log (stageOf (50 + idx.val)).1 (stageOf (50 + idx.val)).2).pos = value (H kj)
      rw [habEq (50 + idx.val), hstage]
      exact hab

theorem source_log_absorbed {H : Bytes → Block} (h : SHA H)
    {pub o b s data} (inputs : PublicMatch pub o data)
    (ok : verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ())) :
    ∃ ps r, let ks := ps.map keyBytes
      Executes (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
        pub o b s) ps (.ok (.Ok ())) ∧
      ks = Requests pub o b s H ∧
      Source H pub o b s ks r ∧
      ∃ l log stops z, Reader H ks (bytes b.val) data r l log stops z ∧
        AbsorbedMatch H ks log b s r := by
  obtain ⟨ps,ev,eq⟩ := (verifier_execution H h pub o b s _ (.ok (.Ok ()))).mpr
    ⟨ok,by simp,rfl⟩
  have valid := verifier_format pub o b s ok
  have len := valid.1.1
  rw [bytes_length] at len
  obtain ⟨p,g,msg,claim,rhs,geo,cert,w,root,lines,pre,mid,order,prep,sampled,rel,trees,ce,fin⟩ :=
    accepted_log H h pub o b s ps ev
  have phases := prep_phases H h pub o b s _ _ p _ len prep
  have coins := prepared_coins h phases len
  have cp := prepared_canonical H h pub o b s _ g p pre valid coins.1 prep
  have cr := relation_canonical coins rel
  obtain ⟨u,v,arr,folds,final⟩ := fin cp coins.2.2.1 cr
  obtain ⟨_,_,_,cc,_⟩ := two_folds valid rel cp coins.2.2.1
  obtain ⟨_,z,rfl,_,c₀,c₁,finish⟩ := final_positions final cc cr _ ce _ _ _ order
  let r : Values := ⟨p,g,msg,claim,rhs,geo,cert,w,root,lines,u,v⟩
  have src : Source H pub o b s (ps.map keyBytes) r :=
    ⟨valid,coins,sampled,rel,⟨cp,cc,cr⟩,arr,folds,c₀,c₁,pre,mid,order,prep,final,trees⟩
  obtain ⟨sz,head⟩ := initial_match h inputs len prep
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,nm,_⟩ := final
  obtain ⟨init,tagged,last,rest,stops,heq,nt,chain,seg,np,evStops,pb⟩ := prepare_absorbed h valid phases
  change pre.length = preparedSize stops at np
  let ks := ps.map keyBytes
  let post := callsOf (Observed.merged_merkle_f5 b p root s) H
  have size : preparedSize stops + 21 ≤ ks.length := by
    change preparedSize stops + 21 ≤ (ps.map keyBytes).length
    rw [order,List.length_append,List.length_append,nm,np]; omega
  obtain ⟨j,pos,_⟩ := make_positions stops ks.reverse.length (by simpa using size)
    (fun _ _ => (0,0,[]))
  have save := pos
  obtain ⟨start,early,slots,f,r50⟩ := pos
  have head' : ks.head? = some init := by simp [ks, order, heq]
  have rows₁ := chain.steps r.claims stops ks [init] (rest ++ mid ++ post)
    (by simp [ks,order,heq,post]) j (fun i _ hi => early i hi)
  have rows₂ := seg r.claims ks (init :: tagged) (mid ++ post) (by simp [ks,order,heq,post]) j
    (by rw [List.length_cons,nt]; exact slots)
  rw [← np] at f r50
  have first : ks.head? = some (Pin3Wire.pin3Header ++ data ++ slice (bytes b.val) 16 32) := by
    simp [ks, order, List.head?_append, head]
  have parsed := parse_rows H (bytes b.val) r.claims ks stops j init last p.state z valid head'
    start rows₁ rows₂ (finish stops j f r50) data sz (Option.some.inj (head'.symm.trans first))
  rw [Pin3Wire.pin3ParseProof_eq_parseProof, mapTrace_history] at parsed
  have hlenEq : ks.reverse.length = (pin3Ks ks).reverse.length := by simp [pin3Ks]
  let j' : Script (pin3Ks ks).reverse.length := castScript hlenEq j
  have parsed' : parseProof (Refine.history (pin3H H) (pin3Ks ks)) j'
      (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data = some z := by
    rw [castScript_parseProof]; exact parsed
  obtain ⟨l,log,short,same,okParse⟩ := recorded_parse (e := basisF) parsed'
  let sk : Script (pin3Ks ks).reverse.length := script log
  let k0 : Script ks.reverse.length := castScript hlenEq.symm sk
  have same0 : ∀ q ∈ (.copy,0)::rows.map stageOf,
      input (Refine.history H ks) (k0 q.1 q.2).pos =
      input (Refine.history H ks) (j q.1 q.2).pos := by
    intro q hq
    have hq' : input (Refine.history (pin3H H) (pin3Ks ks)) (sk q.1 q.2).pos =
        input (Refine.history (pin3H H) (pin3Ks ks)) (j' q.1 q.2).pos := same q hq
    rw [← mapTrace_history, ← castScript_input hlenEq.symm _ sk,
        castScript_input hlenEq _ j] at hq'
    exact input_eq_of_mapTrace hq'
  obtain ⟨validStops0, scanTest0⟩ := stops_at evStops (order.trans (List.append_assoc ..)) save same0
  have validStops : StopsValid basisF (Refine.history (pin3H H) (pin3Ks ks)) sk stops := by
    rw [← mapTrace_history, ← castScript_stopsValid hlenEq.symm]
    exact stopsValid_mapTrace validStops0
  have scanTest : ScanTest (Refine.history (pin3H H) (pin3Ks ks))
      (absorbed (Refine.history (pin3H H) (pin3Ks ks)) sk 34) stops.scan p.queries := by
    rw [← mapTrace_history, ← castScript_absorbed hlenEq.symm, absorbed_mapTrace]
    exact scanTest_mapTrace scanTest0
  have ab := absorbed_at order np nm arr pb save same (r := r)
  exact ⟨ps, r, ev, eq, src, l, log, stops, z, ⟨short, okParse, validStops, scanTest⟩, ab⟩

theorem emitted_reads_coins {D : Geometry M F G} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {data : Bytes}
    (h : SHA H) (inputs : PublicMatch pub o data)
    (trace : TraceConditions (Refine.history (pin3H H) (pin3Ks (Requests pub o b s H)))
      (pin3Ks (Requests pub o b s H)).reverse.length)
    (ok : verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ())) :
    ∃ ps r, let ks := ps.map keyBytes
      Executes (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
        pub o b s) ps (.ok (.Ok ())) ∧
      ks = Requests pub o b s H ∧ Source H pub o b s ks r ∧
      ∃ l log stops z, Reader H ks (bytes b.val) data r l log stops z ∧
        ∃ success : ∀ i, (Online.readCoins basisF D (v2Packing D)
            (Refine.history (pin3H H) (pin3Ks ks)) log i).isSome,
          ∀ leaves, SourceCoins D H b s ks r log success leaves := by
  obtain ⟨ps, r, ev, eq, src, l, log, stops, z, reader, ab⟩ := source_log_absorbed h inputs ok
  change ps.map keyBytes = Requests pub o b s H at eq
  rw [← eq] at trace
  have ord := ordered_history trace
  have success := reservations_read ord trace.unique reader.parsed reader.valid D (v2Packing D)
  refine ⟨ps, r, ev, eq, src, l, log, stops, z, reader, success, fun leaves =>
    coins_from_absorbed ord trace.unique reader.parsed reader.valid ab success leaves⟩

#print axioms prepare_absorbed
#print axioms absorbed_at
#print axioms source_log_absorbed
#print axioms emitted_reads_coins
end
end V2.Refine.OnlineProof
