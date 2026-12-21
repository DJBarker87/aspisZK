import extract5.Checks

/-!
# Independent adversarial referee probe for `EXTRACT5.md`

Demonstrates:
1. A canonical (`< 2^31 - 1`) forged `Capture 2517` for `offers 0` (transfer)
   sharing `pos = 0`, `root = tRoot1`, and all 2,268 opened base words
   (`C1.agrees`) passes `Capture.matchesRoot` and causes `extractFromAirOpt`
   to return a spend entry with `inputValue = 1001` that differs from
   `proverEntry 0` and violates `Spend` (conservation `1001 ≠ 600 + 363 + 37`).
2. `Joint3Wired.replayAt` hardcodes `chain.commits` (private captures of the
   two static fixtures), and `Joint3Wired.Binding` forces every `Used` view
   in the campaign to share `v.1 = tr` and submit the fixed pair `offers`.
3. `exactRoute` sets `gap = 0` by strengthening the premise from `Route ... gap`
   to `D1Route.Model`; `Joint3.limit` with `gap = 1` remains vacuous (`≥ 1`),
   and `Hist.noUniversalLaw` rules out deriving `D1Route.Model` from the types.
4. `Joint3.costed` bounds `operational g P z = (Pin3.runBatch (P.trace ...) ...).cost.total`,
   which excludes `memWrite` and `publicBytes` serialisation from `CostM` and is
   not linked to `replayEntries` (which runs `extractFromAirOpt` on `chain.commits`).
5. `completeAirB3` now uses `rowsB3`, `sumsB3`, and `differenceB3`.
-/

noncomputable section
namespace Extract5RefProbe
open V2Model V2Model.B3 V2Model.B3.Hist V2Model.B3.Joint3
open V2Model.B3Replay V2Model.B3Replay.Joint3Wired V2Model.Redirect3 V2Model.FG
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.Geom
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Run
open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2
open V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Canonical (`< 2^31 - 1`) replacement for column 6 of `Transfer.capture`:
adds 1 at coefficient index 800 (row 44, `inputValue`: 1000 -> 1001) and a
21-term compensation at rows 560..819 (disjoint from `readRows`) so all 21
opened fibres evaluate identically. -/
def forgedCol6 : ℕ :=
  0x2edcb6c65007930b26c7a818118298a72253e92f49d309601200ab753edc940749849e3f684c0e970fa9e80c2be6933667bd395313134c8600ed58b0278590764cfef03c0a134c2877b90a4121c7e0b64b6b870d357fecd220f0642f097050145a8b320e5dabb0b5611fdefd149723c7761abb112edbb72e070c5d4941a8c6395e1dec8222246aec6297ba15760f1835500f866d5775cc967a2a9dcf3d3b692b5575212464ad337109ca52b535a6a8d60552a47069139da4726a6d0a5e06a7097e90424c529b8d6a38361aea3decf96732233e741d49d27b3fcf8312620a148022a24a1200414bdf53c99ca32d79f25e0f2092f35df26c716223818575b5eee1000000007b1e30f53c5e0dc732efef586d861997770963ee3e461907360857781b96aae7015d7d744102c0284a892d9c668a8d7b6d789b2c635474f433263d0e3e26bbb55e5764047e62e64810d1109a5ed4a8ab0fde50e73d51626a5f462cc444f6bc435c569a3869cbca404ddcc35252081bbe26351ac305829c586e75b12f484a11ef6a7aae6e51db4b224cea28487b2dda6c79afc1056c5e41a47150280348a8196646686c4e5732b3c208f0f8850f1dcd7215d374537a3482cd45d972d8544d27ae56354a2f57c066b85c70bffd55b10628447fd4703868164c3a55d8b91b7997280b9309fe7a656891334d4a657342a8ac4cdeede912404e9508a4bb87712288645b84cd8f51526cef472105d93497986862cb1747331645e36f5333ed54b624704da9b6bc158297142acec7450a12b95b3e6e130f61c481d6219832fe6aeab10e416c657a0851e9114c7a493b23cd52822efcef2048ce922662e341ca2daa308713c97d9d60a567bf23d2331c18207e0427e1ce6b5bcae3a436569e510fd040820b3b612c6a6a52c244183ca40114519b21a4de8105edfb3365486131350029b53a36000b4eaeb14468c5a5c6078cc1c27275bdd66a59ed9c70d09ec16cfd8f49581ebc5b2b97f66918ae04380cbe90bb03bb35e26670bc8c1b28e7164a6c04a6051a45c42e3920bd015ab9695e089701450e3e0c376771b05842213800000000419ee7774cf21b6d399287e82f73a831329dd2722b0da58f2e43e7d20000016b715a9ebd484a11ef544d27ae7b1e30f55e5764046a7aae6e000000007f1008263f667c715da55a3e648760f23327c3db16079ef8438c901c62324f924ab7d588000000003b520daf7668a42b0c755b9e3206795e3df45e6d000003e920d6cae266e141437cab17f9037fa26445076dc365e9dc54082551354137a2340000000048fdc17945c565b41254e171092256e67e3663fc76bb0bb84ab7d58811f30ca13e26bbb545a7b59c28bad87074dca6053d3f38d475a421ab000000000000025837de76da1827ee12458b48472f0e41a2588a3de0607b778f48fdc1796c34219b770f47753e26bbb545a7b59c28bad87074dca6053d3f38d475a421ab209ea5fd02847b9637de76da1827ee12458b48472f0e41a2588a3de026caaeee5acad1a675e5200a4cf21b6d399287e82f73a831329dd2722b0da58f2e43e7d23e4fd5dd06f2bacf484a11ef544d27ae7b1e30f55e5764046a7aae6e607b778f7879b6d36a501070393e25ea648760f23327c3db16079ef8438c901c27e7c0d61b077d8c381a58073b520daf7668a42b0c755b9e3206795e3df45e6d222d20f97983fb027c99ef0e7cab17f9037fa26445076dc365e9dc54082551352b36419b4137a2345da55a3e45c565b41254e171092256e67e3663fc76bb0bb84ab7d588000000000c755b9e4ad9b511022352af5cb0bfa43ed09931779df5290856935c208b8d2359f6d2f13f134b99221e16b905125ec666cf621f24432b7a2416322e4cf21b6d3206795e095b3e425a28aa1f67fe34e46586db655345f68715b9b7b93dfdc22758bc03dd442d26f4714b16391e7a8f95219bfcd30a9c04bb15046fad3b520daf3df45e6d7292b1e04238e03319ad1a6f1012090d7cd9f75c5cf0661330bb049c0eb57fc46c6e1f536d7682a24ab63388531e87934e689f58745667d67668a42b7ee810e364a2ae4163b7537551d94d9e547b31467bddf4c51b08a8b20c29841b451f74492feb0c272e0666c221853a7a087207db6ceb09fc568a3e95000000003a49c62565908ca93e5bab1e71c73335430b71f53630cdc060d93ba1627320804ce7491961f22d064898dc674478567936442c284de30aae165086216c764b8563a76f85329aa54417f6e54b54a3fd1433e533512ba7d0e74c97438915c32c2b3c3bbd884dbae4b6487a46b7633321501660760a185aebdd2491047a4a60f7a17f36b976201d5f0d02ddabaf4563a131352326ee77ec081a03e1bc694c20fc164693c3186ce39a5e242864d779e64e9d2fee55f043603cdb64217b7e4dfb45a456ad185d5bce280433a0459c7d6da8377a0f07275a93e59e00e4cff576988f78010f7bc16ed5ff1f3c3d543a432c9ffa4d0ebb9732a320bb2068123400000000093fb0d504b16cec32d3cb8439255080229daf0d59eebf1b5273fc524d414ff112b99f0d5f3a0de658202b890f4388611064a8327651ddb20489c16018b91a0530ef3e5b135286df13472abc1fd716f937809f5c4db5db19620548c72ced002d658868d462f2064d3038156a3cb6b19d1c30a36a23de02be066a4ed457cd24ef32936bb155ea21e52af9f2f76888c15177ad65c57dc4d5e4289f290b3e1282216a015d8d3be583596e62b857389c95890f68111633cffe2634949f7f1edc79672a713c012e0f41c675dabf5409a4804600fdd17c27e31f5d1f00a57a525beb8a547d458b5ae8ecc01fc65d6a54f96b60263d7d563d16825455af9c3d000000001ad35f20180949da454711995f93e59b10173d167d0ed0b42cbe61672768425f3ee9e9e41517ce2a6785038803336e561a6b307e1450106e4fe1d1435146b6ba2d2f67f909752e90022d807417dbc7f24bec9d5e2b171f0460267b6158d2be5d529a149132c063be6257c1a569f1e1e10b1ae56965466e4f0e4662807e22378e50862ad87188b11c3cf1b63a0814702726fbfd966eafcc6f7036e56e7f5b316d5c569fe2332b880e60791ab8642ef3645be793a8700dfee40a75058b529a95dd0bc7d1f473f4055878bc429952a1838c2d46e4203ea46a5633a3b78a2ff8920b0cda1b21642842c0224423725e10f7833a79b8c572a35a9b49972f0900000000092256e67e0e4cf16a59ca2b091daf3666d39329062cfd8424d7fd4011118f2913a225f41489446f16a06f252a08389f4cd0789a75056c15001e15c45da55a3e7e3663fc4082a766357eded51263588b78dcf8797d41c6264e0e295b36288e791763413b450a0d1021cc24925dec0a8979397b395decf7a063aa800a45c565b476bb0bb85debe7f026cd275306f191e34fea2b1d6e969db069253cb739da99b05c4ae86507a2bfbe7589dd6e23b43f0c7f2a1b8f387a212f7242f7bd1254e171292f7cec69b3dac232076fc508d8fee810c324d2260bb41501e6e6695318ecad7b0213522103eec239922f32022bc6896019c28370d179771db921fb00000000791a5b2e5f2b300b6c58819761834c850b7337527fc1bae84f9c80935bfbe18c06a8ec2f284a4f2347de0a587519005d7cff88f217eb2699005b2d561dd3f4bd5fc2391e33749d080b1b2ba2389c5dd027a1372051d8874646a3de20689001776f4872e2230da4397d30e7fc62a62f1a2b133c7e7b5ad52d764819116ac489f71ad426575e31eb2c01a6778978ef156e0ea958716a4d4f1427d641786e176bec725e700634cbd98f1c40261d3f12147733e811467fd971661dfd1e6036567bdf68444324077e70ec3b9bc8b96fe0af7f2f5f115664078aff726cde665bd69f772b7b013817ec63bb1c21e1a901e6c1301c2753e75775bce3346ef5a000000001709bdec31dd351b40a4be9b57defc0cd171877f46fba441732e467cf6cce22e114ee18cd75b39687662a6293163fc3b372ac452530c22e3d14f695d706a5697b2472b9791e8128a07119c5d05d6d8a8f1994a2a8069d8f050b0bdebb34ae997f18f56c7046eb00f23b1a6c4c02ef86eb36daeb04076daf4c577763c748dd16290e6551aa14867fff06f4878d77353c951e0455e548a260a86a6a4b9d20321ebb619c0f087cdaa7c83df354f83e42d18c21ef3aba2348535d3506c76911f10b28130cb8e0488be8ad36a0ccaf1fead8d92019e96b003e729d0dcaa5e02900b42f58b2ace3636982f22ff56e2b29ef7ce767bd83c311eca79f1c51649d0000000075ade3925bdd1136572f1fb844ffc6166cc08b1f2bccfa0920e266ab63ffdf983b1780cc62226c15199ebc1c5b56a9b0464b264a3f0d7acd189b4eff1be4cd76578005135ef734b43d2f1426294e2fec02cbefbd01ea8b12788cbd63601fd9014956b26b7a672a7e3267ae5c00fa7a2912007325383f3e0533878cd0723f28d239d8126c0cb8d0b5410d7a99061609b1660cfc6c1ff0c7c95a2b99873661823174206a3834108ce4288a61027a3fd64f64e04eaf1a4ab6a75594732948ea6aff7691c36d3fe9a18f26228ea9095c33b2156e23fb6132a86111fd045f036531c3121616611f98cf6d31866ca6554224310a6b864c05e9fe64618193d9000000012f0e41a23917842f5918cb5e35152fa9669188157712620e40b34f68637db1a074e286015f422212077509eb336ac0a84740c0ce6b129ab022215ede37de76da588a3de0051d74e67d1ae0d845bf295006f21e027442d72d5dd665d159de3e8c7c94e166274db3d473c8408d7a55625c42ab85a416448b0e0ae79b0e1827ee12607b778f31f4783f05657a431627a5f91331777403f8e58a055fbcd2678c914d520caa5a7d80dfdd7475ce3933a3df8914333f822f9b1b2372ff29d1458b484705cac7186be23fb367746b242a34219f44b2693f4f104e9b735f82d2796fd5a3344669c376161c6934997f3d1913217f070830b6703729880b371c3100000000499c297b0883989621d317484dc2e5b96bb9db0c74dd4af0096c5a2e0c73105a614726a04131b1482a2af7993ec272fc6d487da50ab8c823270be3bd1b439e49614ebcfe177631925d4ec2d33eb6088872a948335bfcadbb1196b2d6615ed52a447a44e036853fba5bddd6597269410517e34bd941444d793452dd9f448558df2178a81a1b969ccb10af29a470333ffd29e55d023119f1451e18e0f0275146b227132b9b6609ab1d28b101a2087adbcb6b970e983f8da4741f5747383688975a448f66d008b81df174c81ad2384048f646b5b75955e56c72112dfc844c7d0d6f4bd1ad253ee836a26c842974163e760e7195748a1d5c7deb2b6be9f70000000100e653e00000000074e8ada100000000000000000000000045d6a34d3e4fd5dd000000000000000000000000000000000000000000000000000000001d2cf2e11a8acf02000000003ca222d00000000000000000000000000000000000000000381a58070000000000000000000000000000000000000000222d20f933356e51615eef4c0000000011d7571d0000000000000000000000000000000006f2bacf00000000000000000000000000000000000000000000000000000000141f349300000000000000002a61685700000000000000000000000006f2bacf02847b9600000000000000000000000000000000000000000000000000000000

def forgedTransfer : Capture 2517 :=
  { Transfer.capture with columns := Transfer.capture.columns.set! 6 forgedCol6 }

private def transferQueries : List ℕ :=
  [1643537, 1564598, 156416, 2014486, 195144, 1233703, 1207691, 1072789, 433122, 1384616, 338517, 1801730, 1311211, 182774, 347377, 1886394, 1892638, 1229653, 288149, 887609, 1348226]

private theorem forgedCol6_canonical :
    (List.range 1024).all (fun r => (forgedCol6 >>> (32 * r)) % 4294967296 < C1.prime) = true := by
  decide +kernel

private theorem forgedCol6_same_values :
    transferQueries.all (fun q =>
      let pt := C1.xy q
      let w := C1.weights pt.1
      C1.values pt.1 pt.2 w forgedCol6 ==
        C1.values pt.1 pt.2 w (Transfer.capture.columns[6]?.getD 0)) = true := by
  decide +kernel

private theorem forged_order_eq :
    ∀ i : Fin 21, 4 * ((offers 0).order i).1.val + ((offers 0).order i).2.val =
      transferQueries.getD i.val 0 := by
  intro i
  fin_cases i <;> decide +kernel

private theorem forged_agrees : C1.agrees forgedTransfer.columns (offers 0) := by
  intro i
  have horig := Transfer.agrees i
  have hq := forgedCol6_same_values
  unfold C1.atQuery C1.check at horig ⊢
  dsimp only at horig ⊢
  have hcol_eq : forgedTransfer.columns.toList =
      Transfer.capture.columns.toList.set 6 forgedCol6 := by
    simp [forgedTransfer]
  have hval :
      C1.values (C1.xy (4 * ((offers 0).order i).1.val + ((offers 0).order i).2.val)).1
        (C1.xy (4 * ((offers 0).order i).1.val + ((offers 0).order i).2.val)).2
        (C1.weights (C1.xy (4 * ((offers 0).order i).1.val + ((offers 0).order i).2.val)).1)
        forgedCol6 =
      C1.values (C1.xy (4 * ((offers 0).order i).1.val + ((offers 0).order i).2.val)).1
        (C1.xy (4 * ((offers 0).order i).1.val + ((offers 0).order i).2.val)).2
        (C1.weights (C1.xy (4 * ((offers 0).order i).1.val + ((offers 0).order i).2.val)).1)
        (Transfer.capture.columns[6]?.getD 0) := by
    rw [forged_order_eq i]
    have hmem : transferQueries.getD i.val 0 ∈ transferQueries := by
      have hi : i.val < transferQueries.length := by simp [transferQueries]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem_mem]
    have h := (List.all_eq_true.mp hq) _ hmem
    exact beq_iff_eq.mp h
  have hmap : forgedTransfer.columns.toList.map
      (C1.values (C1.xy (4 * ((offers 0).order i).1.val + ((offers 0).order i).2.val)).1
        (C1.xy (4 * ((offers 0).order i).1.val + ((offers 0).order i).2.val)).2
        (C1.weights (C1.xy (4 * ((offers 0).order i).1.val + ((offers 0).order i).2.val)).1)) =
      Transfer.capture.columns.toList.map
      (C1.values (C1.xy (4 * ((offers 0).order i).1.val + ((offers 0).order i).2.val)).1
        (C1.xy (4 * ((offers 0).order i).1.val + ((offers 0).order i).2.val)).2
        (C1.weights (C1.xy (4 * ((offers 0).order i).1.val + ((offers 0).order i).2.val)).1)) := by
    rw [hcol_eq, List.map_set, hval]
    have hsz : 6 < Transfer.capture.columns.toList.length := by decide +kernel
    have hget : Transfer.capture.columns.toList[6]'hsz = Transfer.capture.columns[6]?.getD 0 := by
      simp [Transfer.capture.columns.getElem?_eq_getElem (by decide +kernel : 6 < Transfer.capture.columns.size)]
    rw [← hget, ← List.map_set, List.set_getElem_self]
  rw [hmap]
  exact horig

theorem probe_forged_capture_matches_root :
    forgedTransfer.pos = Transfer.capture.pos ∧
    forgedTransfer.root = Transfer.capture.root ∧
    forgedTransfer.matchesRoot tr (offers 0) := by
  refine ⟨rfl, rfl, ?_⟩
  refine ⟨transferHit.1, transferHit.2.1, ?_, forged_agrees⟩
  simpa [forgedTransfer] using transferHit.2.2.1

theorem probe_forged_capture_canonical :
    ∀ r : Fin 1024, (forgedCol6 >>> (32 * r.val)) % 4294967296 < C1.prime := by
  intro r
  exact of_decide_eq_true
    ((List.all_eq_true.mp forgedCol6_canonical) r.val (List.mem_range.mpr r.isLt))

theorem probe_forged_capture_smuggles_invalid_spend :
    ∃ e : SpendEntryB3,
      extractFromAirOpt 2517 ⟨tr, [forgedTransfer]⟩ (offers 0) = some e ∧
      e ≠ proverEntry 0 ∧
      e.wit.inputValue.val = 1001 ∧
      ¬ Spend e.pub e.wit := by
  have hrows : replayRows ⟨tr, [forgedTransfer]⟩ (offers 0) = some forgedTransfer.decode := by
    simp only [replayRows, List.find?_cons, probe_forged_capture_matches_root.2.2,
      decide_true, Option.map_some]
  refine ⟨_, projection tAccepts hrows, ?_, ?_, ?_⟩
  · intro heq
    have hval : (B3.readRows (offers 0).pay.toStatement forgedTransfer.decode).inputValue.val =
        (proverEntry 0).wit.inputValue.val :=
      congrArg (fun x => x.wit.inputValue.val) heq
    have h1001 : (B3.readRows (offers 0).pay.toStatement forgedTransfer.decode).inputValue.val = 1001 := by
      simp only [B3.readRows, Capture.cell, forgedTransfer]
      decide +kernel
    have h1000 : (proverEntry 0).wit.inputValue.val = 1000 := by decide +kernel
    omega
  · simp only [B3.readRows, Capture.cell, forgedTransfer]
    decide +kernel
  · intro hspend
    have hcons : (B3.readRows (offers 0).pay.toStatement forgedTransfer.decode).inputValue.val =
        (B3.readRows (offers 0).pay.toStatement forgedTransfer.decode).outputValue.val +
        (B3.readRows (offers 0).pay.toStatement forgedTransfer.decode).changeValue.val +
        (publicPaymentOfValidated (offers 0).pay (offers 0).pay.toStatement
          ((Payment.validated _ _).mpr ⟨tAccepts.1, rfl⟩)).feeAmount.val := by
      exact hspend.1.balanceEq
    have hin : (B3.readRows (offers 0).pay.toStatement forgedTransfer.decode).inputValue.val = 1001 := by
      simp only [B3.readRows, Capture.cell, forgedTransfer]
      decide +kernel
    have hout : (B3.readRows (offers 0).pay.toStatement forgedTransfer.decode).outputValue.val = 600 := by
      simp only [B3.readRows, Capture.cell, forgedTransfer]
      decide +kernel
    have hchg : (B3.readRows (offers 0).pay.toStatement forgedTransfer.decode).changeValue.val = 363 := by
      simp only [B3.readRows, Capture.cell, forgedTransfer]
      decide +kernel
    have hfee : (publicPaymentOfValidated (offers 0).pay (offers 0).pay.toStatement
        ((Payment.validated _ _).mpr ⟨tAccepts.1, rfl⟩)).feeAmount.val = 37 := by
      decide +kernel
    omega

/-- `Joint3Wired.replayAt` hardcodes `chain.commits` rather than reading an
oracle log from `v`. -/
theorem probe_replayAt_hardcodes_chain_commits {I V : Type} (v : View (I × Option V)) :
    (replayAt v).commits = [Transfer.capture, Withdrawal.capture] := rfl

/-- `exactRoute` sets `gap = 0` by assuming the stronger exact equality law
`D1Route.Model.law`; `Joint3.limit` with `gap = 1` remains vacuous (`≥ 1`),
and `Hist.noUniversalLaw` rules out deriving `D1Route.Model` from the types. -/
theorem probe_gap_zero_and_one_status {S O : Type} [Fintype S] {h n r k t m : ℕ}
    (μ : PMF (V2Model.Redirect3.Sample h n r)) (out : V2Model.Redirect3.Sample h n r → Answers k)
    (d : D1Route.Model μ out S O m t)
    (level : ℕ) (u reserve : ℕ) :
    (exactRoute μ out d).compare =
      (by rw [d.law, add_zero] :
        V2.Campaign.mass μ (fun z => V2Model.Redirect3.Ideal.matchKey (D1.part ∘ z.1)
          (fun i => (out z i).map (D1.part ∘ keyPart))) ≤
        (∑ s, d.coins.weight s * V2Model.FG.Routed.projected (d.route s) (d.guess s) V2Model.Redirect3.Ideal.matchKey) + 0) ∧
    1 ≤ V2Model.B3.Joint3.limit level h n r k t u m reserve 1 ∧
    ∀ law : PMF (V2Model.Redirect3.Sample 1 n r),
      ¬ Nonempty (D1Route.Model law (Hist.privateInput (n := n) (r := r)) S O 1 100) := by
  refine ⟨rfl, ?_, fun law => Hist.noUniversalLaw law⟩
  open V2Model.B3.Together V2Model.B3.Hist in
  unfold V2Model.B3.Joint3.limit
  have hD : (0 : ℝ) ≤ D n r := (sampling_nn n).trans (sampling_le n r)
  have hDQ : (0 : ℝ) ≤ D n t := (sampling_nn n).trans (sampling_le n t)
  have hA : (0 : ℝ) ≤ error n t := add_nonneg hDQ (overhead_nn n t)
  have hK : (0 : ℝ) ≤ keyCost (h + 5 * m) h k (t + (u + reserve)) 6 := by
    unfold keyCost FG.Capacity.exclusions; positivity
  have hwc : ∀ l v, (0 : ℝ) ≤ V2Model.B3.Together.cappedWork l v := fun l v => by
    unfold V2Model.B3.Together.cappedWork V2Model.B3.Together.workCurve
    split_ifs <;> positivity
  have hcur : ∀ l v, (0 : ℝ) ≤ V2Model.B3.Together.workCurve l v := fun l v => by
    unfold V2Model.B3.Together.workCurve; positivity
  have hS : (0 : ℝ) ≤ V2Model.B3.Together.searches (V2Model.B3.Together.workDesign level) (t + (u + reserve)) := by
    unfold V2Model.B3.Together.searches V2Model.B3.Together.workDesign; dsimp only
    linarith [hcur level (t + (u + reserve) + 4), hcur level (t + (u + reserve) + 6)]
  have hT : (0 : ℝ) ≤ V2Model.B3.Joint3.treeCostLinear level (t + (u + reserve)) := by
    unfold V2Model.B3.Joint3.treeCostLinear
    exact add_nonneg (hwc _ _) (add_nonneg (hwc _ _) (hwc _ _))
  have hge1 : (1 : ℝ) ≤ error n t + keyCost (h + 5 * m) h k (t + (u + reserve)) 6 +
      V2Model.B3.Together.searches (V2Model.B3.Together.workDesign level) (t + (u + reserve)) + 1 +
      V2Model.B3.Joint3.treeCostLinear level (t + (u + reserve)) := by linarith
  rw [min_eq_left hge1]
  linarith

/-- `completeAirB3` now uses Option B3 predicates `rowsB3`, `sumsB3`, and `differenceB3`. -/
theorem probe_completeAirB3_uses_b3_fields (s : Statement) (D : Geometry M F G) :
    (completeAirB3 s D).rows = rowsB3 s ∧
    (completeAirB3 s D).sums = sumsB3 ∧
    (completeAirB3 s D).link = differenceB3 s :=
  ⟨rfl, rfl, rfl⟩

/-- `operational` equates batch cost to `Pin3.runBatch`'s `OpCost.total` (excluding
`memWrite` and `publicBytes` serialisation from `CostM`). -/
theorem probe_operational_is_opcost {I V : Type} {h n r k : ℕ}
    (g : Redirect3.Game d1 I V h n r k) (P : ReplayLog I V n r k)
    (z : V2Model.Redirect3.Sample h n r) :
    operational g P z =
      (V2.Campaign.Pin3.runBatch (P.trace (plan g z.1) z.2)
        ((plan g z.1).submit (P.observe (plan g z.1) z.2))).cost.total := rfl

#print axioms probe_forged_capture_matches_root
#print axioms probe_forged_capture_canonical
#print axioms probe_forged_capture_smuggles_invalid_spend
#print axioms probe_replayAt_hardcodes_chain_commits
#print axioms probe_gap_zero_and_one_status
#print axioms probe_completeAirB3_uses_b3_fields
#print axioms probe_operational_is_opcost
end Extract5RefProbe
