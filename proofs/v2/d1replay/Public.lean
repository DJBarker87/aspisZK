import d1replay.ReplayCore

/-!
# Linked PIN-4 public statements, offers, and `Payment.validate` proofs
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Concrete V2.Campaign
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048

private theorem encodeWords_getElem? {m : ℕ} (a : Fin m → M) (k : ℕ) (hk : k < m * 4) :
    (Run.encodeWords a)[k]? =
      (le32 (a ⟨k / 4, by omega⟩).val)[k % 4]? := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    rw [Run.encodeWords, List.ofFn_succ, List.flatten_cons]
    by_cases hk4 : k < 4
    · rw [List.getElem?_append_left (by simp [le32]; exact hk4)]
      have hq : k / 4 = 0 := by omega
      have hr : k % 4 = k := by omega
      simp only [hq, hr]
      rfl
    · rw [List.getElem?_append_right (by simp [le32]; omega)]
      have hle : (le32 (a 0).val).length = 4 := rfl
      rw [hle]
      have hrec := ih (fun j => a j.succ) (k - 4) (by omega)
      rw [Run.encodeWords] at hrec
      rw [hrec]
      have h1 : (⟨(k - 4) / 4, by omega⟩ : Fin m).succ = ⟨k / 4, by omega⟩ := Fin.ext (by dsimp; omega)
      have h2 : (k - 4) % 4 = k % 4 := by omega
      rw [h1, h2]

private theorem encodeWords200_eq (f : ℕ → Payment.Digest) :
    Run.encodeWords (fun i : Fin (20 * 10) =>
      let j := (finProdFinEquiv (m := 20) (n := 10)).symm i
      f j.1.val j.2) =
    (List.ofFn fun b : Fin 20 => Run.encodeWords (f b.val)).flatten := by
  have h1 : ∀ (n : ℕ) (g : ℕ → Payment.Digest),
      Run.encodeWords (fun i : Fin (n * 10) =>
        let j := (finProdFinEquiv (m := n) (n := 10)).symm i
        g j.1.val j.2) =
      (List.ofFn fun b : Fin n => Run.encodeWords (g b.val)).flatten := by
    intro n
    induction n with
    | zero => intro g; rfl
    | succ n ih =>
      intro g
      rw [List.ofFn_succ, List.flatten_cons]
      simp only [Fin.val_zero, Fin.val_succ]
      have hlen : (Run.encodeWords (g 0)).length = 40 := Run.encodedLength (g 0)
      have htail : (List.ofFn fun i : Fin n => Run.encodeWords (g (i.val + 1))).flatten =
          Run.encodeWords (fun i : Fin (n * 10) =>
            let j := (finProdFinEquiv (m := n) (n := 10)).symm i
            g (j.1.val + 1) j.2) := (ih (fun k => g (k + 1))).symm
      rw [htail]
      apply List.ext_getElem?
      intro i
      by_cases hi : i < (n + 1) * 10 * 4
      · rw [encodeWords_getElem? _ i hi]
        by_cases hi40 : i < 40
        · rw [List.getElem?_append_left (by rw [hlen]; exact hi40), encodeWords_getElem? _ i hi40]
          have hfst : ((finProdFinEquiv (m := n + 1) (n := 10)).symm ⟨i / 4, by omega⟩).1.val = 0 := by
            change (i / 4) / 10 = 0; omega
          have hsnd : ((finProdFinEquiv (m := n + 1) (n := 10)).symm ⟨i / 4, by omega⟩).2 =
              ⟨i / 4, by omega⟩ := Fin.ext (by change (i / 4) % 10 = i / 4; omega)
          rw [hfst, hsnd]
        · rw [List.getElem?_append_right (by rw [hlen]; omega), hlen,
            encodeWords_getElem? _ (i - 40) (by omega)]
          have hfst1 : ((finProdFinEquiv (m := n + 1) (n := 10)).symm ⟨i / 4, by omega⟩).1.val =
              ((finProdFinEquiv (m := n) (n := 10)).symm ⟨(i - 40) / 4, by omega⟩).1.val + 1 := by
            change (i / 4) / 10 = ((i - 40) / 4) / 10 + 1; omega
          have hsnd1 : ((finProdFinEquiv (m := n + 1) (n := 10)).symm ⟨i / 4, by omega⟩).2 =
              ((finProdFinEquiv (m := n) (n := 10)).symm ⟨(i - 40) / 4, by omega⟩).2 := by
            apply Fin.ext; change (i / 4) % 10 = ((i - 40) / 4) % 10; omega
          have hmod : i % 4 = (i - 40) % 4 := by omega
          rw [hfst1, hsnd1, hmod]
      · rw [List.getElem?_eq_none (by rw [Run.encodedLength]; omega),
          List.getElem?_eq_none (by rw [List.length_append, hlen, Run.encodedLength]; omega)]
  exact h1 20 f

private theorem emptyAt_packed_0 : Run.encodeWords (Payment.emptyAt 0) = (D1Inst.T.packed 40 0x0).data :=
  eq_packed_of_check _ 40 0x0 rfl rfl
private theorem emptyAt_packed_1 : Run.encodeWords (Payment.emptyAt 1) = (D1Inst.T.packed 40 0x5e8c9dad4148ebef218cbae73ae518586ecd74596bd241841076bae43f7895bf52e5e07c7f94c6b0).data :=
  eq_packed_of_check _ 40 0x5e8c9dad4148ebef218cbae73ae518586ecd74596bd241841076bae43f7895bf52e5e07c7f94c6b0 rfl rfl
private theorem emptyAt_packed_2 : Run.encodeWords (Payment.emptyAt 2) = (D1Inst.T.packed 40 0x41d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a).data :=
  eq_packed_of_check _ 40 0x41d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a rfl rfl
private theorem emptyAt_packed_3 : Run.encodeWords (Payment.emptyAt 3) = (D1Inst.T.packed 40 0x4420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f338ec518).data :=
  eq_packed_of_check _ 40 0x4420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f338ec518 rfl rfl
private theorem emptyAt_packed_4 : Run.encodeWords (Payment.emptyAt 4) = (D1Inst.T.packed 40 0x44775cb403d82eb749d122a829cb7a4f21211acf253007882845962335ec4f04288db4346ab9cee7).data :=
  eq_packed_of_check _ 40 0x44775cb403d82eb749d122a829cb7a4f21211acf253007882845962335ec4f04288db4346ab9cee7 rfl rfl
private theorem emptyAt_packed_5 : Run.encodeWords (Payment.emptyAt 5) = (D1Inst.T.packed 40 0x1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b44).data :=
  eq_packed_of_check _ 40 0x1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b44 rfl rfl
private theorem emptyAt_packed_6 : Run.encodeWords (Payment.emptyAt 6) = (D1Inst.T.packed 40 0x140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f7ffc51676b71e2683b279e).data :=
  eq_packed_of_check _ 40 0x140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f7ffc51676b71e2683b279e rfl rfl
private theorem emptyAt_packed_7 : Run.encodeWords (Payment.emptyAt 7) = (D1Inst.T.packed 40 0x2367156406f794b568900ea0583138f603c01c464aade215235d48c208c21ada1a6c14d006ceaf6a).data :=
  eq_packed_of_check _ 40 0x2367156406f794b568900ea0583138f603c01c464aade215235d48c208c21ada1a6c14d006ceaf6a rfl rfl
private theorem emptyAt_packed_8 : Run.encodeWords (Payment.emptyAt 8) = (D1Inst.T.packed 40 0x765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a).data :=
  eq_packed_of_check _ 40 0x765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a rfl rfl
private theorem emptyAt_packed_9 : Run.encodeWords (Payment.emptyAt 9) = (D1Inst.T.packed 40 0x30b204e35fd56257213c9b1d0bd2f9342832c61169d63e2e1ba3c33a4f58703831f77ce3611027b0).data :=
  eq_packed_of_check _ 40 0x30b204e35fd56257213c9b1d0bd2f9342832c61169d63e2e1ba3c33a4f58703831f77ce3611027b0 rfl rfl
private theorem emptyAt_packed_10 : Run.encodeWords (Payment.emptyAt 10) = (D1Inst.T.packed 40 0x5178e1e914266148793e00de3448be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b37).data :=
  eq_packed_of_check _ 40 0x5178e1e914266148793e00de3448be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b37 rfl rfl
private theorem emptyAt_packed_11 : Run.encodeWords (Payment.emptyAt 11) = (D1Inst.T.packed 40 0x5ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d).data :=
  eq_packed_of_check _ 40 0x5ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d rfl rfl
private theorem emptyAt_packed_12 : Run.encodeWords (Payment.emptyAt 12) = (D1Inst.T.packed 40 0x29693d621473a7ad32c9665060f81e0f6c183f550904883e34f18f8e77dfa1c41852babc3d48f3e8).data :=
  eq_packed_of_check _ 40 0x29693d621473a7ad32c9665060f81e0f6c183f550904883e34f18f8e77dfa1c41852babc3d48f3e8 rfl rfl
private theorem emptyAt_packed_13 : Run.encodeWords (Payment.emptyAt 13) = (D1Inst.T.packed 40 0x70a7d716d261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac3).data :=
  eq_packed_of_check _ 40 0x70a7d716d261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac3 rfl rfl
private theorem emptyAt_packed_14 : Run.encodeWords (Payment.emptyAt 14) = (D1Inst.T.packed 40 0x6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66).data :=
  eq_packed_of_check _ 40 0x6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66 rfl rfl
private theorem emptyAt_packed_15 : Run.encodeWords (Payment.emptyAt 15) = (D1Inst.T.packed 40 0x301ed3511a1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb).data :=
  eq_packed_of_check _ 40 0x301ed3511a1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb rfl rfl
private theorem emptyAt_packed_16 : Run.encodeWords (Payment.emptyAt 16) = (D1Inst.T.packed 40 0x9d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca).data :=
  eq_packed_of_check _ 40 0x9d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca rfl rfl
private theorem emptyAt_packed_17 : Run.encodeWords (Payment.emptyAt 17) = (D1Inst.T.packed 40 0x3f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2abede4f).data :=
  eq_packed_of_check _ 40 0x3f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2abede4f rfl rfl
private theorem emptyAt_packed_18 : Run.encodeWords (Payment.emptyAt 18) = (D1Inst.T.packed 40 0xf38c8dc209548ee4553926f57433d984c1c7c9f54b4ed343ac5fb0f24ab8fcf30955916540b53e4).data :=
  eq_packed_of_check _ 40 0xf38c8dc209548ee4553926f57433d984c1c7c9f54b4ed343ac5fb0f24ab8fcf30955916540b53e4 rfl rfl
private theorem emptyAt_packed_19 : Run.encodeWords (Payment.emptyAt 19) = (D1Inst.T.packed 40 0x4498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a529a38).data :=
  eq_packed_of_check _ 40 0x4498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a529a38 rfl rfl

private def transferPoolArr : Array Nat := #[34, 8, 198, 55, 61, 211, 19, 178, 242, 118, 165, 45, 20, 254, 147, 25, 55, 157, 211, 124, 152, 170, 59, 88, 182, 77, 252, 152, 45, 26, 82, 63]
def transferPool : Payment.Address := fun i => ⟨transferPoolArr[i.val]?.getD 0 % 256, Nat.mod_lt _ (by decide)⟩

private def transferDomainArr : Array Nat := #[85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85]
def transferDomain : Payment.Address := fun i => ⟨transferDomainArr[i.val]?.getD 0 % 256, Nat.mod_lt _ (by decide)⟩

private def transferPayoutArr : Array Nat := #[9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9]
def transferPayout : Payment.Address := fun i => ⟨transferPayoutArr[i.val]?.getD 0 % 256, Nat.mod_lt _ (by decide)⟩

private def transferDestArr : Array Nat := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def transferDest : Payment.Address := fun i => ⟨transferDestArr[i.val]?.getD 0 % 256, Nat.mod_lt _ (by decide)⟩

private def transferDeliveryArr : Array Nat := #[236, 103, 138, 244, 235, 124, 241, 56, 148, 130, 55, 224, 154, 9, 54, 10, 143, 2, 108, 81, 142, 138, 69, 118, 94, 160, 136, 149, 36, 129, 128, 219]
def transferDelivery : Payment.Address := fun i => ⟨transferDeliveryArr[i.val]?.getD 0 % 256, Nat.mod_lt _ (by decide)⟩

private def transferAnchorArr : Array Nat := #[2048380161, 904334118, 1991504253, 11965049, 1770815200, 1417414679, 804514436, 1765339380, 583464976, 1677307814]
def transferAnchor : Payment.Digest := fun i => (transferAnchorArr[i.val]?.getD 0 : M)

private def transferNullifierArr : Array Nat := #[821423474, 183995397, 1693776816, 73916174, 1755092409, 269884605, 116570831, 2037139245, 117972768, 853681794]
def transferNullifier : Payment.Digest := fun i => (transferNullifierArr[i.val]?.getD 0 : M)

private def transferRecipientArr : Array Nat := #[1546171868, 2066613918, 1528135764, 714936133, 936456733, 880859190, 1094165044, 1982106936, 373671903, 878246822]
def transferRecipient : Payment.Digest := fun i => (transferRecipientArr[i.val]?.getD 0 : M)

private def transferChangeArr : Array Nat := #[1334270033, 663536347, 436101967, 1824117618, 1983328064, 166187245, 547268093, 1246732706, 2017003254, 1698500941]
def transferChange : Payment.Digest := fun i => (transferChangeArr[i.val]?.getD 0 : M)

private def transferCurrentArr : Array Nat := #[1982820958, 2101851237, 996152103, 2018163857, 265953734, 757024984, 1642795058, 365293910, 527909842, 1356399218]
def transferCurrent : Payment.Digest := fun i => (transferCurrentArr[i.val]?.getD 0 : M)

private def transferNextRootArr : Array Nat := #[914345514, 95708866, 1885111318, 794623097, 520934356, 2127716106, 1383049530, 1274844544, 139947364, 233426349]
def transferNextRoot : Payment.Digest := fun i => (transferNextRootArr[i.val]?.getD 0 : M)

private def transferFront0Arr : Array Nat := #[1776136617, 994651165, 1895844273, 1073339661, 1820253463, 1161469088, 1408696452, 1930422353, 855959806, 373022656]
def transferFront0 : Payment.Digest := fun i => (transferFront0Arr[i.val]?.getD 0 : M)

private def transferAfter1Arr : Array Nat := #[678947459, 134774218, 279169487, 263926740, 593941665, 1059834787, 392698798, 541302649, 1278589374, 1347088973]
def transferAfter1 : Payment.Digest := fun i => (transferAfter1Arr[i.val]?.getD 0 : M)

def transferFrontier (j : ℕ) : Payment.Digest :=
  if j = 0 then transferFront0 else Payment.emptyAt j

def transferAfter (j : ℕ) : Payment.Digest :=
  if j = 1 then transferAfter1 else Payment.emptyAt j

def transferPay : Payment.Public where
  transfer := true
  asset := 77
  fee := 37
  amount := 0
  anchor := transferAnchor
  nullifier := transferNullifier
  recipient := transferRecipient
  change := transferChange
  nextRoot := transferNextRoot
  appendIndex := 1
  frontier := transferFrontier
  after := transferAfter
  pool := transferPool
  domain := transferDomain
  payout := transferPayout
  destination := transferDest
  livePool := transferPool
  liveDomain := transferDomain
  sequenceNumber := 1
  next := 2
  current := transferCurrent

def transferEnv : Run.Envelope where
  anchorSequence := ⟨0, by norm_num⟩
  delivery := transferDelivery
  expiry := ⟨0, by norm_num⟩

def transferClaims : Bytes := (D1Inst.T.packed 80 0x79b7fb0280b54e7821a2165114816f1d0b0c222ee9f9c5553b5cee523627072f3ce98907f7932727ab96da4db4930f0216edd33580b8f65175a9ec626763bb3191c4874260a60751cc747a7a608f70).data

private def transferOrdArr : Array Nat := #[1124385, 1379781, 1500705, 1989123, 748935, 338175, 933420, 625914, 1736343, 32493, 717558, 1465780, 613103, 519083, 2040131, 457451, 350367, 454615, 2094647, 1490543, 1553304]
def transferOrd : Fin 21 → Line₁ := fun j =>
  let u := transferOrdArr[j.val]?.getD 0
  (⟨(u / 4) % 2 ^ 19, Nat.mod_lt _ (by decide)⟩, ⟨u % 4, Nat.mod_lt _ (by decide)⟩)

private def withdrawalPoolArr : Array Nat := #[34, 8, 198, 55, 61, 211, 19, 178, 242, 118, 165, 45, 20, 254, 147, 25, 55, 157, 211, 124, 152, 170, 59, 88, 182, 77, 252, 152, 45, 26, 82, 63]
def withdrawalPool : Payment.Address := fun i => ⟨withdrawalPoolArr[i.val]?.getD 0 % 256, Nat.mod_lt _ (by decide)⟩

private def withdrawalDomainArr : Array Nat := #[85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85]
def withdrawalDomain : Payment.Address := fun i => ⟨withdrawalDomainArr[i.val]?.getD 0 % 256, Nat.mod_lt _ (by decide)⟩

private def withdrawalPayoutArr : Array Nat := #[9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9]
def withdrawalPayout : Payment.Address := fun i => ⟨withdrawalPayoutArr[i.val]?.getD 0 % 256, Nat.mod_lt _ (by decide)⟩

private def withdrawalDestArr : Array Nat := #[6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]
def withdrawalDest : Payment.Address := fun i => ⟨withdrawalDestArr[i.val]?.getD 0 % 256, Nat.mod_lt _ (by decide)⟩

private def withdrawalDeliveryArr : Array Nat := #[236, 103, 138, 244, 235, 124, 241, 56, 148, 130, 55, 224, 154, 9, 54, 10, 143, 2, 108, 81, 142, 138, 69, 118, 94, 160, 136, 149, 36, 129, 128, 219]
def withdrawalDelivery : Payment.Address := fun i => ⟨withdrawalDeliveryArr[i.val]?.getD 0 % 256, Nat.mod_lt _ (by decide)⟩

private def withdrawalAnchorArr : Array Nat := #[1480285012, 586427358, 1710899626, 820325573, 1982511883, 1589606465, 1669988051, 639859644, 932383001, 1248723387]
def withdrawalAnchor : Payment.Digest := fun i => (withdrawalAnchorArr[i.val]?.getD 0 : M)

private def withdrawalNullifierArr : Array Nat := #[2109873211, 1770811761, 1621636347, 618674612, 1245085490, 409619220, 714386981, 404772555, 1217861253, 159915420]
def withdrawalNullifier : Payment.Digest := fun i => (withdrawalNullifierArr[i.val]?.getD 0 : M)

private def withdrawalRecipientArr : Array Nat := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def withdrawalRecipient : Payment.Digest := fun i => (withdrawalRecipientArr[i.val]?.getD 0 : M)

private def withdrawalChangeArr : Array Nat := #[755707217, 291165954, 1477653664, 2068787840, 1263323882, 551920462, 431640296, 598255273, 1520660683, 477582924]
def withdrawalChange : Payment.Digest := fun i => (withdrawalChangeArr[i.val]?.getD 0 : M)

private def withdrawalCurrentArr : Array Nat := #[1104111433, 305906222, 1045047104, 1002661026, 97672848, 1746435739, 336041424, 1032218117, 961990010, 101468402]
def withdrawalCurrent : Payment.Digest := fun i => (withdrawalCurrentArr[i.val]?.getD 0 : M)

private def withdrawalNextRootArr : Array Nat := #[125695568, 405975777, 1587422950, 1722066846, 2049162462, 594275756, 476668195, 1476205737, 317642057, 1465456704]
def withdrawalNextRoot : Payment.Digest := fun i => (withdrawalNextRootArr[i.val]?.getD 0 : M)

private def withdrawalFront0Arr : Array Nat := #[1504192287, 286234174, 1310541603, 1974918832, 1928411919, 1052675887, 631704832, 1360957288, 422139197, 986380434]
def withdrawalFront0 : Payment.Digest := fun i => (withdrawalFront0Arr[i.val]?.getD 0 : M)

private def withdrawalAfter1Arr : Array Nat := #[1507862160, 1222455402, 1622501792, 43674142, 1706808415, 1557176395, 426565290, 55438254, 128044279, 569018781]
def withdrawalAfter1 : Payment.Digest := fun i => (withdrawalAfter1Arr[i.val]?.getD 0 : M)

def withdrawalFrontier (j : ℕ) : Payment.Digest :=
  if j = 0 then withdrawalFront0 else Payment.emptyAt j

def withdrawalAfter (j : ℕ) : Payment.Digest :=
  if j = 1 then withdrawalAfter1 else Payment.emptyAt j

def withdrawalPay : Payment.Public where
  transfer := false
  asset := 77
  fee := 37
  amount := 250
  anchor := withdrawalAnchor
  nullifier := withdrawalNullifier
  recipient := withdrawalRecipient
  change := withdrawalChange
  nextRoot := withdrawalNextRoot
  appendIndex := 1
  frontier := withdrawalFrontier
  after := withdrawalAfter
  pool := withdrawalPool
  domain := withdrawalDomain
  payout := withdrawalPayout
  destination := withdrawalDest
  livePool := withdrawalPool
  liveDomain := withdrawalDomain
  sequenceNumber := 1
  next := 2
  current := withdrawalCurrent

def withdrawalEnv : Run.Envelope where
  anchorSequence := ⟨1, by norm_num⟩
  delivery := withdrawalDelivery
  expiry := ⟨0, by norm_num⟩

def withdrawalClaims : Bytes := (D1Inst.T.packed 80 0x4e5a99c3658d951841e0aaea68a05e5b5d11133a08175adf079f739276c4d4194745ef6c0aaf755c038b328e022cf47f6c9d9b807fee84b64534aa00702fdde05f10cdd7497a7ad668331df51969d1af).data

private def withdrawalOrdArr : Array Nat := #[2065716, 1206646, 684638, 418827, 111804, 1001700, 283334, 1071422, 406143, 2003285, 908421, 940756, 259970, 57505, 876126, 503931, 255057, 687164, 1690002, 1428706, 588225]
def withdrawalOrd : Fin 21 → Line₁ := fun j =>
  let u := withdrawalOrdArr[j.val]?.getD 0
  (⟨(u / 4) % 2 ^ 19, Nat.mod_lt _ (by decide)⟩, ⟨u % 4, Nat.mod_lt _ (by decide)⟩)

theorem transfer_publicBytes_eq :
    Run.publicBytes transferPay transferEnv = V2Model.D1Route.Linked.transferStatement.data := by
  have h1 : Run.publicBytes transferPay transferEnv =
      "ASF24V01".toUTF8.data.toList ++ ("ASP24PT1").toUTF8.data.toList ++ Run.addr transferPool ++ Run.addr transferDomain ++ Run.u64 0 ++ le32 (transferPay.asset).val ++ Run.encodeWords transferAnchor ++ Run.encodeWords transferNullifier ++ Run.encodeWords transferRecipient ++ Run.encodeWords transferChange ++ le32 (transferPay.fee).val ++ Run.addr transferPayout ++ Run.addr transferDelivery ++ le32 0 ++ [(transferNullifier 0).val.toUInt8 &&& 7] ++ Run.u64 0 ++ Run.u64 1 ++ Run.u64 1 ++ Run.encodeWords transferCurrent ++ Run.encodeWords (transferFrontier 0) ++ Run.encodeWords (transferFrontier 1) ++ Run.encodeWords (transferFrontier 2) ++ Run.encodeWords (transferFrontier 3) ++ Run.encodeWords (transferFrontier 4) ++ Run.encodeWords (transferFrontier 5) ++ Run.encodeWords (transferFrontier 6) ++ Run.encodeWords (transferFrontier 7) ++ Run.encodeWords (transferFrontier 8) ++ Run.encodeWords (transferFrontier 9) ++ Run.encodeWords (transferFrontier 10) ++ Run.encodeWords (transferFrontier 11) ++ Run.encodeWords (transferFrontier 12) ++ Run.encodeWords (transferFrontier 13) ++ Run.encodeWords (transferFrontier 14) ++ Run.encodeWords (transferFrontier 15) ++ Run.encodeWords (transferFrontier 16) ++ Run.encodeWords (transferFrontier 17) ++ Run.encodeWords (transferFrontier 18) ++ Run.encodeWords (transferFrontier 19) ++ Run.u64 2 ++ Run.encodeWords transferNextRoot ++ Run.encodeWords (transferAfter 0) ++ Run.encodeWords (transferAfter 1) ++ Run.encodeWords (transferAfter 2) ++ Run.encodeWords (transferAfter 3) ++ Run.encodeWords (transferAfter 4) ++ Run.encodeWords (transferAfter 5) ++ Run.encodeWords (transferAfter 6) ++ Run.encodeWords (transferAfter 7) ++ Run.encodeWords (transferAfter 8) ++ Run.encodeWords (transferAfter 9) ++ Run.encodeWords (transferAfter 10) ++ Run.encodeWords (transferAfter 11) ++ Run.encodeWords (transferAfter 12) ++ Run.encodeWords (transferAfter 13) ++ Run.encodeWords (transferAfter 14) ++ Run.encodeWords (transferAfter 15) ++ Run.encodeWords (transferAfter 16) ++ Run.encodeWords (transferAfter 17) ++ Run.encodeWords (transferAfter 18) ++ Run.encodeWords (transferAfter 19) := by
    unfold Run.publicBytes Run.payment Run.state
    simp only [transferPay, transferEnv, ↓reduceIte, encodeWords200_eq,
      List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil,
      Fin.val_zero, Fin.val_succ, List.append_assoc]
  have hp0 : "ASF24V01".toUTF8.data.toList = (D1Inst.T.packed 8 0x3130563432465341).data := eq_packed_of_check _ 8 0x3130563432465341 rfl rfl
  have hp1 : ("ASP24PT1").toUTF8.data.toList = (D1Inst.T.packed 8 0x3154503432505341).data := eq_packed_of_check _ 8 0x3154503432505341 rfl rfl
  have hp2 : Run.addr transferPool = (D1Inst.T.packed 32 0x3f521a2d98fc4db6583baa987cd39d371993fe142da576f2b213d33d37c60822).data := eq_packed_of_check _ 32 0x3f521a2d98fc4db6583baa987cd39d371993fe142da576f2b213d33d37c60822 rfl rfl
  have hp3 : Run.addr transferDomain = (D1Inst.T.packed 32 0x5555555555555555555555555555555555555555555555555555555555555555).data := eq_packed_of_check _ 32 0x5555555555555555555555555555555555555555555555555555555555555555 rfl rfl
  have hp4 : Run.u64 0 = (D1Inst.T.packed 8 0x0).data := eq_packed_of_check _ 8 0x0 rfl rfl
  have hp5 : le32 (transferPay.asset).val = (D1Inst.T.packed 4 0x4d).data := eq_packed_of_check _ 4 0x4d rfl rfl
  have hp6 : Run.encodeWords transferAnchor = (D1Inst.T.packed 40 0x63f9afa622c6f8106938f0f42ff3ea84547c0817698c7ee000b6927976b3f17d35e70b267a17cd01).data := eq_packed_of_check _ 40 0x63f9afa622c6f8106938f0f42ff3ea84547c0817698c7ee000b6927976b3f17d35e70b267a17cd01 rfl rfl
  have hp7 : Run.encodeWords transferNullifier = (D1Inst.T.packed 40 0x32e2268207081f20796c472d06f2bacf10161cbd689c95b90467df0e64f4fbb00af78c0530f5ed72).data := eq_packed_of_check _ 40 0x32e2268207081f20796c472d06f2bacf10161cbd689c95b90467df0e64f4fbb00af78c0530f5ed72 rfl rfl
  have hp8 : Run.encodeWords transferRecipient = (D1Inst.T.packed 40 0x3458fba61645c7df76248d384137a2343480d83637d1321d2a9d0f455b1580547b2e069e5c28b5dc).data := eq_packed_of_check _ 40 0x3458fba61645c7df76248d384137a2343480d83637d1321d2a9d0f455b1580547b2e069e5c28b5dc rfl rfl
  have hp9 : Run.encodeWords transferChange = (D1Inst.T.packed 40 0x653d114d783906f64a4fa1a2209ea5fd09e7d0ed76372f406cb9d37219fe634f278cc2db4f875851).data := eq_packed_of_check _ 40 0x653d114d783906f64a4fa1a2209ea5fd09e7d0ed76372f406cb9d37219fe634f278cc2db4f875851 rfl rfl
  have hp10 : le32 (transferPay.fee).val = (D1Inst.T.packed 4 0x25).data := eq_packed_of_check _ 4 0x25 rfl rfl
  have hp11 : Run.addr transferPayout = (D1Inst.T.packed 32 0x909090909090909090909090909090909090909090909090909090909090909).data := eq_packed_of_check _ 32 0x909090909090909090909090909090909090909090909090909090909090909 rfl rfl
  have hp12 : Run.addr transferDelivery = (D1Inst.T.packed 32 0xdb8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec).data := eq_packed_of_check _ 32 0xdb8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec rfl rfl
  have hp13 : le32 0 = (D1Inst.T.packed 4 0x0).data := eq_packed_of_check _ 4 0x0 rfl rfl
  have hp14 : [(transferNullifier 0).val.toUInt8 &&& 7] = (D1Inst.T.packed 1 0x2).data := eq_packed_of_check _ 1 0x2 rfl rfl
  have hp16 : Run.u64 1 = (D1Inst.T.packed 8 0x1).data := eq_packed_of_check _ 8 0x1 rfl rfl
  have hp18 : Run.encodeWords transferCurrent = (D1Inst.T.packed 40 0x50d902721f7743d215c5f15661eb10322d1f48d80fda21c6784abc913b6013277d47b465762f725e).data := eq_packed_of_check _ 40 0x50d902721f7743d215c5f15661eb10322d1f48d80fda21c6784abc913b6013277d47b465762f725e rfl rfl
  have hp19 : Run.encodeWords (transferFrontier 0) = (D1Inst.T.packed 40 0x163bdfc03304e8fe730fe85153f70084453a9ca06c7edd173ff9dd0d710049b13b492c1d69ddb1a9).data := eq_packed_of_check _ 40 0x163bdfc03304e8fe730fe85153f70084453a9ca06c7edd173ff9dd0d710049b13b492c1d69ddb1a9 rfl rfl
  have hp20 : Run.encodeWords (transferFrontier 1) = (D1Inst.T.packed 40 0x5e8c9dad4148ebef218cbae73ae518586ecd74596bd241841076bae43f7895bf52e5e07c7f94c6b0).data := emptyAt_packed_1
  have hp21 : Run.encodeWords (transferFrontier 2) = (D1Inst.T.packed 40 0x41d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a).data := emptyAt_packed_2
  have hp22 : Run.encodeWords (transferFrontier 3) = (D1Inst.T.packed 40 0x4420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f338ec518).data := emptyAt_packed_3
  have hp23 : Run.encodeWords (transferFrontier 4) = (D1Inst.T.packed 40 0x44775cb403d82eb749d122a829cb7a4f21211acf253007882845962335ec4f04288db4346ab9cee7).data := emptyAt_packed_4
  have hp24 : Run.encodeWords (transferFrontier 5) = (D1Inst.T.packed 40 0x1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b44).data := emptyAt_packed_5
  have hp25 : Run.encodeWords (transferFrontier 6) = (D1Inst.T.packed 40 0x140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f7ffc51676b71e2683b279e).data := emptyAt_packed_6
  have hp26 : Run.encodeWords (transferFrontier 7) = (D1Inst.T.packed 40 0x2367156406f794b568900ea0583138f603c01c464aade215235d48c208c21ada1a6c14d006ceaf6a).data := emptyAt_packed_7
  have hp27 : Run.encodeWords (transferFrontier 8) = (D1Inst.T.packed 40 0x765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a).data := emptyAt_packed_8
  have hp28 : Run.encodeWords (transferFrontier 9) = (D1Inst.T.packed 40 0x30b204e35fd56257213c9b1d0bd2f9342832c61169d63e2e1ba3c33a4f58703831f77ce3611027b0).data := emptyAt_packed_9
  have hp29 : Run.encodeWords (transferFrontier 10) = (D1Inst.T.packed 40 0x5178e1e914266148793e00de3448be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b37).data := emptyAt_packed_10
  have hp30 : Run.encodeWords (transferFrontier 11) = (D1Inst.T.packed 40 0x5ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d).data := emptyAt_packed_11
  have hp31 : Run.encodeWords (transferFrontier 12) = (D1Inst.T.packed 40 0x29693d621473a7ad32c9665060f81e0f6c183f550904883e34f18f8e77dfa1c41852babc3d48f3e8).data := emptyAt_packed_12
  have hp32 : Run.encodeWords (transferFrontier 13) = (D1Inst.T.packed 40 0x70a7d716d261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac3).data := emptyAt_packed_13
  have hp33 : Run.encodeWords (transferFrontier 14) = (D1Inst.T.packed 40 0x6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66).data := emptyAt_packed_14
  have hp34 : Run.encodeWords (transferFrontier 15) = (D1Inst.T.packed 40 0x301ed3511a1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb).data := emptyAt_packed_15
  have hp35 : Run.encodeWords (transferFrontier 16) = (D1Inst.T.packed 40 0x9d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca).data := emptyAt_packed_16
  have hp36 : Run.encodeWords (transferFrontier 17) = (D1Inst.T.packed 40 0x3f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2abede4f).data := emptyAt_packed_17
  have hp37 : Run.encodeWords (transferFrontier 18) = (D1Inst.T.packed 40 0xf38c8dc209548ee4553926f57433d984c1c7c9f54b4ed343ac5fb0f24ab8fcf30955916540b53e4).data := emptyAt_packed_18
  have hp38 : Run.encodeWords (transferFrontier 19) = (D1Inst.T.packed 40 0x4498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a529a38).data := emptyAt_packed_19
  have hp39 : Run.u64 2 = (D1Inst.T.packed 8 0x2).data := eq_packed_of_check _ 8 0x2 rfl rfl
  have hp40 : Run.encodeWords transferNextRoot = (D1Inst.T.packed 40 0xde9cdad08576d644bfc9580526fa93a7ed25f0a1f0cd3d42f5cfc79705c841605b466c2367fce2a).data := eq_packed_of_check _ 40 0xde9cdad08576d644bfc9580526fa93a7ed25f0a1f0cd3d42f5cfc79705c841605b466c2367fce2a rfl rfl
  have hp41 : Run.encodeWords (transferAfter 0) = (D1Inst.T.packed 40 0x0).data := emptyAt_packed_0
  have hp42 : Run.encodeWords (transferAfter 1) = (D1Inst.T.packed 40 0x504af24d4c35b9be20439f7917681bae3f2bcba32366d4a10fbb33d410a3c9cf08087dca2877ea83).data := eq_packed_of_check _ 40 0x504af24d4c35b9be20439f7917681bae3f2bcba32366d4a10fbb33d410a3c9cf08087dca2877ea83 rfl rfl
  have hp43 : Run.encodeWords (transferAfter 2) = (D1Inst.T.packed 40 0x41d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a).data := emptyAt_packed_2
  have hp44 : Run.encodeWords (transferAfter 3) = (D1Inst.T.packed 40 0x4420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f338ec518).data := emptyAt_packed_3
  have hp45 : Run.encodeWords (transferAfter 4) = (D1Inst.T.packed 40 0x44775cb403d82eb749d122a829cb7a4f21211acf253007882845962335ec4f04288db4346ab9cee7).data := emptyAt_packed_4
  have hp46 : Run.encodeWords (transferAfter 5) = (D1Inst.T.packed 40 0x1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b44).data := emptyAt_packed_5
  have hp47 : Run.encodeWords (transferAfter 6) = (D1Inst.T.packed 40 0x140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f7ffc51676b71e2683b279e).data := emptyAt_packed_6
  have hp48 : Run.encodeWords (transferAfter 7) = (D1Inst.T.packed 40 0x2367156406f794b568900ea0583138f603c01c464aade215235d48c208c21ada1a6c14d006ceaf6a).data := emptyAt_packed_7
  have hp49 : Run.encodeWords (transferAfter 8) = (D1Inst.T.packed 40 0x765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a).data := emptyAt_packed_8
  have hp50 : Run.encodeWords (transferAfter 9) = (D1Inst.T.packed 40 0x30b204e35fd56257213c9b1d0bd2f9342832c61169d63e2e1ba3c33a4f58703831f77ce3611027b0).data := emptyAt_packed_9
  have hp51 : Run.encodeWords (transferAfter 10) = (D1Inst.T.packed 40 0x5178e1e914266148793e00de3448be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b37).data := emptyAt_packed_10
  have hp52 : Run.encodeWords (transferAfter 11) = (D1Inst.T.packed 40 0x5ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d).data := emptyAt_packed_11
  have hp53 : Run.encodeWords (transferAfter 12) = (D1Inst.T.packed 40 0x29693d621473a7ad32c9665060f81e0f6c183f550904883e34f18f8e77dfa1c41852babc3d48f3e8).data := emptyAt_packed_12
  have hp54 : Run.encodeWords (transferAfter 13) = (D1Inst.T.packed 40 0x70a7d716d261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac3).data := emptyAt_packed_13
  have hp55 : Run.encodeWords (transferAfter 14) = (D1Inst.T.packed 40 0x6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66).data := emptyAt_packed_14
  have hp56 : Run.encodeWords (transferAfter 15) = (D1Inst.T.packed 40 0x301ed3511a1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb).data := emptyAt_packed_15
  have hp57 : Run.encodeWords (transferAfter 16) = (D1Inst.T.packed 40 0x9d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca).data := emptyAt_packed_16
  have hp58 : Run.encodeWords (transferAfter 17) = (D1Inst.T.packed 40 0x3f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2abede4f).data := emptyAt_packed_17
  have hp59 : Run.encodeWords (transferAfter 18) = (D1Inst.T.packed 40 0xf38c8dc209548ee4553926f57433d984c1c7c9f54b4ed343ac5fb0f24ab8fcf30955916540b53e4).data := emptyAt_packed_18
  have hp60 : Run.encodeWords (transferAfter 19) = (D1Inst.T.packed 40 0x4498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a529a38).data := emptyAt_packed_19
  rw [h1, hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13, hp14, hp16, hp18, hp19, hp20, hp21, hp22, hp23, hp24, hp25, hp26, hp27, hp28, hp29, hp30, hp31, hp32, hp33, hp34, hp35, hp36, hp37, hp38, hp39, hp40, hp41, hp42, hp43, hp44, hp45, hp46, hp47, hp48, hp49, hp50, hp51, hp52, hp53, hp54, hp55, hp56, hp57, hp58, hp59, hp60]
  have hrhs : V2Model.D1Route.Linked.transferStatement.data =
      ((D1Inst.T.packed 128 0x22c6f8106938f0f42ff3ea84547c0817698c7ee000b6927976b3f17d35e70b267a17cd010000004d000000000000000055555555555555555555555555555555555555555555555555555555555555553f521a2d98fc4db6583baa987cd39d371993fe142da576f2b213d33d37c6082231545034325053413130563432465341).data ++ ((D1Inst.T.packed 128 0x25653d114d783906f64a4fa1a2209ea5fd09e7d0ed76372f406cb9d37219fe634f278cc2db4f8758513458fba61645c7df76248d384137a2343480d83637d1321d2a9d0f455b1580547b2e069e5c28b5dc32e2268207081f20796c472d06f2bacf10161cbd689c95b90467df0e64f4fbb00af78c0530f5ed7263f9afa6).data ++ ((D1Inst.T.packed 128 0x7743d215c5f15661eb10322d1f48d80fda21c6784abc913b6013277d47b465762f725e0000000000000001000000000000000100000000000000000200000000db8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec0909090909090909090909090909090909090909090909090909090909090909).data ++ ((D1Inst.T.packed 128 0x8ec51841d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a5e8c9dad4148ebef218cbae73ae518586ecd74596bd241841076bae43f7895bf52e5e07c7f94c6b0163bdfc03304e8fe730fe85153f70084453a9ca06c7edd173ff9dd0d710049b13b492c1d69ddb1a950d902721f).data ++ ((D1Inst.T.packed 128 0x7ffc51676b71e2683b279e1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b4444775cb403d82eb749d122a829cb7a4f21211acf253007882845962335ec4f04288db4346ab9cee74420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f33).data ++ ((D1Inst.T.packed 128 0xd63e2e1ba3c33a4f58703831f77ce3611027b0765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a2367156406f794b568900ea0583138f603c01c464aade215235d48c208c21ada1a6c14d006ceaf6a140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f).data ++ ((D1Inst.T.packed 128 0xf81e0f6c183f550904883e34f18f8e77dfa1c41852babc3d48f3e85ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d5178e1e914266148793e00de3448be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b3730b204e35fd56257213c9b1d0bd2f9342832c61169).data ++ ((D1Inst.T.packed 128 0x1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66070a7d716d261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac329693d621473a7ad32c9665060).data ++ ((D1Inst.T.packed 128 0x529a380f38c8dc209548ee4553926f57433d984c1c7c9f54b4ed343ac5fb0f24ab8fcf30955916540b53e43f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2abede4f09d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca301ed3511a).data ++ ((D1Inst.T.packed 128 0x77ea83000000000000000000000000000000000000000000000000000000000000000000000000000000000de9cdad08576d644bfc9580526fa93a7ed25f0a1f0cd3d42f5cfc79705c841605b466c2367fce2a00000000000000024498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a).data ++ ((D1Inst.T.packed 128 0xec4f04288db4346ab9cee74420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f338ec51841d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a504af24d4c35b9be20439f7917681bae3f2bcba32366d4a10fbb33d410a3c9cf08087dca28).data ++ ((D1Inst.T.packed 128 0xade215235d48c208c21ada1a6c14d006ceaf6a140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f7ffc51676b71e2683b279e1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b4444775cb403d82eb749d122a829cb7a4f21211acf253007882845962335).data ++ ((D1Inst.T.packed 128 0x48be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b3730b204e35fd56257213c9b1d0bd2f9342832c61169d63e2e1ba3c33a4f58703831f77ce3611027b0765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a2367156406f794b568900ea0583138f603c01c464a).data ++ ((D1Inst.T.packed 128 0x261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac329693d621473a7ad32c9665060f81e0f6c183f550904883e34f18f8e77dfa1c41852babc3d48f3e85ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d5178e1e914266148793e00de34).data ++ ((D1Inst.T.packed 128 0xbede4f09d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca301ed3511a1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66070a7d716d).data ++ (D1Inst.T.packed 117 0x4498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a529a380f38c8dc209548ee4553926f57433d984c1c7c9f54b4ed343ac5fb0f24ab8fcf30955916540b53e43f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2a).data))))))))))))))) := by
    unfold V2Model.D1Route.Linked.transferStatement
    simp only [blob_data_cat, List.append_assoc]
  rw [hrhs]
  simp only [List.append_assoc]
  refine (packed_append_head (m := 8) (n := 8) (k := 16) (x := 0x3130563432465341) (y := 0x3154503432505341) (z := 0x31545034325053413130563432465341) rfl rfl).trans ?_
  refine (packed_append_head (m := 16) (n := 32) (k := 48) (x := 0x31545034325053413130563432465341) (y := 0x3f521a2d98fc4db6583baa987cd39d371993fe142da576f2b213d33d37c60822) (z := 0x3f521a2d98fc4db6583baa987cd39d371993fe142da576f2b213d33d37c6082231545034325053413130563432465341) rfl rfl).trans ?_
  refine (packed_append_head (m := 48) (n := 32) (k := 80) (x := 0x3f521a2d98fc4db6583baa987cd39d371993fe142da576f2b213d33d37c6082231545034325053413130563432465341) (y := 0x5555555555555555555555555555555555555555555555555555555555555555) (z := 0x55555555555555555555555555555555555555555555555555555555555555553f521a2d98fc4db6583baa987cd39d371993fe142da576f2b213d33d37c6082231545034325053413130563432465341) rfl rfl).trans ?_
  refine (packed_append_head (m := 80) (n := 8) (k := 88) (x := 0x55555555555555555555555555555555555555555555555555555555555555553f521a2d98fc4db6583baa987cd39d371993fe142da576f2b213d33d37c6082231545034325053413130563432465341) (y := 0x0) (z := 0x55555555555555555555555555555555555555555555555555555555555555553f521a2d98fc4db6583baa987cd39d371993fe142da576f2b213d33d37c6082231545034325053413130563432465341) rfl rfl).trans ?_
  refine (packed_append_head (m := 88) (n := 4) (k := 92) (x := 0x55555555555555555555555555555555555555555555555555555555555555553f521a2d98fc4db6583baa987cd39d371993fe142da576f2b213d33d37c6082231545034325053413130563432465341) (y := 0x4d) (z := 0x4d000000000000000055555555555555555555555555555555555555555555555555555555555555553f521a2d98fc4db6583baa987cd39d371993fe142da576f2b213d33d37c6082231545034325053413130563432465341) rfl rfl).trans ?_
  refine (packed_split_snd (m := 36) (n := 4) (k := 40) (x := 0x63f9afa622c6f8106938f0f42ff3ea84547c0817698c7ee000b6927976b3f17d35e70b267a17cd01) (lo := 0x22c6f8106938f0f42ff3ea84547c0817698c7ee000b6927976b3f17d35e70b267a17cd01) (hi := 0x63f9afa6) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 92) (n := 36) (k := 128) (x := 0x4d000000000000000055555555555555555555555555555555555555555555555555555555555555553f521a2d98fc4db6583baa987cd39d371993fe142da576f2b213d33d37c6082231545034325053413130563432465341) (y := 0x22c6f8106938f0f42ff3ea84547c0817698c7ee000b6927976b3f17d35e70b267a17cd01) (z := 0x22c6f8106938f0f42ff3ea84547c0817698c7ee000b6927976b3f17d35e70b267a17cd010000004d000000000000000055555555555555555555555555555555555555555555555555555555555555553f521a2d98fc4db6583baa987cd39d371993fe142da576f2b213d33d37c6082231545034325053413130563432465341) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 4) (n := 40) (k := 44) (x := 0x63f9afa6) (y := 0x32e2268207081f20796c472d06f2bacf10161cbd689c95b90467df0e64f4fbb00af78c0530f5ed72) (z := 0x32e2268207081f20796c472d06f2bacf10161cbd689c95b90467df0e64f4fbb00af78c0530f5ed7263f9afa6) rfl rfl).trans ?_
  refine (packed_append_head (m := 44) (n := 40) (k := 84) (x := 0x32e2268207081f20796c472d06f2bacf10161cbd689c95b90467df0e64f4fbb00af78c0530f5ed7263f9afa6) (y := 0x3458fba61645c7df76248d384137a2343480d83637d1321d2a9d0f455b1580547b2e069e5c28b5dc) (z := 0x3458fba61645c7df76248d384137a2343480d83637d1321d2a9d0f455b1580547b2e069e5c28b5dc32e2268207081f20796c472d06f2bacf10161cbd689c95b90467df0e64f4fbb00af78c0530f5ed7263f9afa6) rfl rfl).trans ?_
  refine (packed_append_head (m := 84) (n := 40) (k := 124) (x := 0x3458fba61645c7df76248d384137a2343480d83637d1321d2a9d0f455b1580547b2e069e5c28b5dc32e2268207081f20796c472d06f2bacf10161cbd689c95b90467df0e64f4fbb00af78c0530f5ed7263f9afa6) (y := 0x653d114d783906f64a4fa1a2209ea5fd09e7d0ed76372f406cb9d37219fe634f278cc2db4f875851) (z := 0x653d114d783906f64a4fa1a2209ea5fd09e7d0ed76372f406cb9d37219fe634f278cc2db4f8758513458fba61645c7df76248d384137a2343480d83637d1321d2a9d0f455b1580547b2e069e5c28b5dc32e2268207081f20796c472d06f2bacf10161cbd689c95b90467df0e64f4fbb00af78c0530f5ed7263f9afa6) rfl rfl).trans ?_
  refine (packed_append_head (m := 124) (n := 4) (k := 128) (x := 0x653d114d783906f64a4fa1a2209ea5fd09e7d0ed76372f406cb9d37219fe634f278cc2db4f8758513458fba61645c7df76248d384137a2343480d83637d1321d2a9d0f455b1580547b2e069e5c28b5dc32e2268207081f20796c472d06f2bacf10161cbd689c95b90467df0e64f4fbb00af78c0530f5ed7263f9afa6) (y := 0x25) (z := 0x25653d114d783906f64a4fa1a2209ea5fd09e7d0ed76372f406cb9d37219fe634f278cc2db4f8758513458fba61645c7df76248d384137a2343480d83637d1321d2a9d0f455b1580547b2e069e5c28b5dc32e2268207081f20796c472d06f2bacf10161cbd689c95b90467df0e64f4fbb00af78c0530f5ed7263f9afa6) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 32) (n := 32) (k := 64) (x := 0x909090909090909090909090909090909090909090909090909090909090909) (y := 0xdb8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec) (z := 0xdb8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec0909090909090909090909090909090909090909090909090909090909090909) rfl rfl).trans ?_
  refine (packed_append_head (m := 64) (n := 4) (k := 68) (x := 0xdb8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec0909090909090909090909090909090909090909090909090909090909090909) (y := 0x0) (z := 0xdb8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec0909090909090909090909090909090909090909090909090909090909090909) rfl rfl).trans ?_
  refine (packed_append_head (m := 68) (n := 1) (k := 69) (x := 0xdb8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec0909090909090909090909090909090909090909090909090909090909090909) (y := 0x2) (z := 0x200000000db8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec0909090909090909090909090909090909090909090909090909090909090909) rfl rfl).trans ?_
  refine (packed_append_head (m := 69) (n := 8) (k := 77) (x := 0x200000000db8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec0909090909090909090909090909090909090909090909090909090909090909) (y := 0x0) (z := 0x200000000db8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec0909090909090909090909090909090909090909090909090909090909090909) rfl rfl).trans ?_
  refine (packed_append_head (m := 77) (n := 8) (k := 85) (x := 0x200000000db8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec0909090909090909090909090909090909090909090909090909090909090909) (y := 0x1) (z := 0x100000000000000000200000000db8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec0909090909090909090909090909090909090909090909090909090909090909) rfl rfl).trans ?_
  refine (packed_append_head (m := 85) (n := 8) (k := 93) (x := 0x100000000000000000200000000db8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec0909090909090909090909090909090909090909090909090909090909090909) (y := 0x1) (z := 0x1000000000000000100000000000000000200000000db8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec0909090909090909090909090909090909090909090909090909090909090909) rfl rfl).trans ?_
  refine (packed_split_snd (m := 35) (n := 5) (k := 40) (x := 0x50d902721f7743d215c5f15661eb10322d1f48d80fda21c6784abc913b6013277d47b465762f725e) (lo := 0x7743d215c5f15661eb10322d1f48d80fda21c6784abc913b6013277d47b465762f725e) (hi := 0x50d902721f) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 93) (n := 35) (k := 128) (x := 0x1000000000000000100000000000000000200000000db8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec0909090909090909090909090909090909090909090909090909090909090909) (y := 0x7743d215c5f15661eb10322d1f48d80fda21c6784abc913b6013277d47b465762f725e) (z := 0x7743d215c5f15661eb10322d1f48d80fda21c6784abc913b6013277d47b465762f725e0000000000000001000000000000000100000000000000000200000000db8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec0909090909090909090909090909090909090909090909090909090909090909) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 5) (n := 40) (k := 45) (x := 0x50d902721f) (y := 0x163bdfc03304e8fe730fe85153f70084453a9ca06c7edd173ff9dd0d710049b13b492c1d69ddb1a9) (z := 0x163bdfc03304e8fe730fe85153f70084453a9ca06c7edd173ff9dd0d710049b13b492c1d69ddb1a950d902721f) rfl rfl).trans ?_
  refine (packed_append_head (m := 45) (n := 40) (k := 85) (x := 0x163bdfc03304e8fe730fe85153f70084453a9ca06c7edd173ff9dd0d710049b13b492c1d69ddb1a950d902721f) (y := 0x5e8c9dad4148ebef218cbae73ae518586ecd74596bd241841076bae43f7895bf52e5e07c7f94c6b0) (z := 0x5e8c9dad4148ebef218cbae73ae518586ecd74596bd241841076bae43f7895bf52e5e07c7f94c6b0163bdfc03304e8fe730fe85153f70084453a9ca06c7edd173ff9dd0d710049b13b492c1d69ddb1a950d902721f) rfl rfl).trans ?_
  refine (packed_append_head (m := 85) (n := 40) (k := 125) (x := 0x5e8c9dad4148ebef218cbae73ae518586ecd74596bd241841076bae43f7895bf52e5e07c7f94c6b0163bdfc03304e8fe730fe85153f70084453a9ca06c7edd173ff9dd0d710049b13b492c1d69ddb1a950d902721f) (y := 0x41d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a) (z := 0x41d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a5e8c9dad4148ebef218cbae73ae518586ecd74596bd241841076bae43f7895bf52e5e07c7f94c6b0163bdfc03304e8fe730fe85153f70084453a9ca06c7edd173ff9dd0d710049b13b492c1d69ddb1a950d902721f) rfl rfl).trans ?_
  refine (packed_split_snd (m := 3) (n := 37) (k := 40) (x := 0x4420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f338ec518) (lo := 0x8ec518) (hi := 0x4420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f33) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 125) (n := 3) (k := 128) (x := 0x41d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a5e8c9dad4148ebef218cbae73ae518586ecd74596bd241841076bae43f7895bf52e5e07c7f94c6b0163bdfc03304e8fe730fe85153f70084453a9ca06c7edd173ff9dd0d710049b13b492c1d69ddb1a950d902721f) (y := 0x8ec518) (z := 0x8ec51841d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a5e8c9dad4148ebef218cbae73ae518586ecd74596bd241841076bae43f7895bf52e5e07c7f94c6b0163bdfc03304e8fe730fe85153f70084453a9ca06c7edd173ff9dd0d710049b13b492c1d69ddb1a950d902721f) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 37) (n := 40) (k := 77) (x := 0x4420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f33) (y := 0x44775cb403d82eb749d122a829cb7a4f21211acf253007882845962335ec4f04288db4346ab9cee7) (z := 0x44775cb403d82eb749d122a829cb7a4f21211acf253007882845962335ec4f04288db4346ab9cee74420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f33) rfl rfl).trans ?_
  refine (packed_append_head (m := 77) (n := 40) (k := 117) (x := 0x44775cb403d82eb749d122a829cb7a4f21211acf253007882845962335ec4f04288db4346ab9cee74420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f33) (y := 0x1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b44) (z := 0x1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b4444775cb403d82eb749d122a829cb7a4f21211acf253007882845962335ec4f04288db4346ab9cee74420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f33) rfl rfl).trans ?_
  refine (packed_split_snd (m := 11) (n := 29) (k := 40) (x := 0x140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f7ffc51676b71e2683b279e) (lo := 0x7ffc51676b71e2683b279e) (hi := 0x140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 117) (n := 11) (k := 128) (x := 0x1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b4444775cb403d82eb749d122a829cb7a4f21211acf253007882845962335ec4f04288db4346ab9cee74420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f33) (y := 0x7ffc51676b71e2683b279e) (z := 0x7ffc51676b71e2683b279e1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b4444775cb403d82eb749d122a829cb7a4f21211acf253007882845962335ec4f04288db4346ab9cee74420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f33) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 29) (n := 40) (k := 69) (x := 0x140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f) (y := 0x2367156406f794b568900ea0583138f603c01c464aade215235d48c208c21ada1a6c14d006ceaf6a) (z := 0x2367156406f794b568900ea0583138f603c01c464aade215235d48c208c21ada1a6c14d006ceaf6a140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f) rfl rfl).trans ?_
  refine (packed_append_head (m := 69) (n := 40) (k := 109) (x := 0x2367156406f794b568900ea0583138f603c01c464aade215235d48c208c21ada1a6c14d006ceaf6a140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f) (y := 0x765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a) (z := 0x765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a2367156406f794b568900ea0583138f603c01c464aade215235d48c208c21ada1a6c14d006ceaf6a140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f) rfl rfl).trans ?_
  refine (packed_split_snd (m := 19) (n := 21) (k := 40) (x := 0x30b204e35fd56257213c9b1d0bd2f9342832c61169d63e2e1ba3c33a4f58703831f77ce3611027b0) (lo := 0xd63e2e1ba3c33a4f58703831f77ce3611027b0) (hi := 0x30b204e35fd56257213c9b1d0bd2f9342832c61169) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 109) (n := 19) (k := 128) (x := 0x765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a2367156406f794b568900ea0583138f603c01c464aade215235d48c208c21ada1a6c14d006ceaf6a140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f) (y := 0xd63e2e1ba3c33a4f58703831f77ce3611027b0) (z := 0xd63e2e1ba3c33a4f58703831f77ce3611027b0765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a2367156406f794b568900ea0583138f603c01c464aade215235d48c208c21ada1a6c14d006ceaf6a140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 21) (n := 40) (k := 61) (x := 0x30b204e35fd56257213c9b1d0bd2f9342832c61169) (y := 0x5178e1e914266148793e00de3448be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b37) (z := 0x5178e1e914266148793e00de3448be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b3730b204e35fd56257213c9b1d0bd2f9342832c61169) rfl rfl).trans ?_
  refine (packed_append_head (m := 61) (n := 40) (k := 101) (x := 0x5178e1e914266148793e00de3448be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b3730b204e35fd56257213c9b1d0bd2f9342832c61169) (y := 0x5ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d) (z := 0x5ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d5178e1e914266148793e00de3448be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b3730b204e35fd56257213c9b1d0bd2f9342832c61169) rfl rfl).trans ?_
  refine (packed_split_snd (m := 27) (n := 13) (k := 40) (x := 0x29693d621473a7ad32c9665060f81e0f6c183f550904883e34f18f8e77dfa1c41852babc3d48f3e8) (lo := 0xf81e0f6c183f550904883e34f18f8e77dfa1c41852babc3d48f3e8) (hi := 0x29693d621473a7ad32c9665060) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 101) (n := 27) (k := 128) (x := 0x5ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d5178e1e914266148793e00de3448be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b3730b204e35fd56257213c9b1d0bd2f9342832c61169) (y := 0xf81e0f6c183f550904883e34f18f8e77dfa1c41852babc3d48f3e8) (z := 0xf81e0f6c183f550904883e34f18f8e77dfa1c41852babc3d48f3e85ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d5178e1e914266148793e00de3448be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b3730b204e35fd56257213c9b1d0bd2f9342832c61169) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 13) (n := 40) (k := 53) (x := 0x29693d621473a7ad32c9665060) (y := 0x70a7d716d261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac3) (z := 0x70a7d716d261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac329693d621473a7ad32c9665060) rfl rfl).trans ?_
  refine (packed_append_head (m := 53) (n := 40) (k := 93) (x := 0x70a7d716d261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac329693d621473a7ad32c9665060) (y := 0x6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66) (z := 0x6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66070a7d716d261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac329693d621473a7ad32c9665060) rfl rfl).trans ?_
  refine (packed_split_snd (m := 35) (n := 5) (k := 40) (x := 0x301ed3511a1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb) (lo := 0x1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb) (hi := 0x301ed3511a) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 93) (n := 35) (k := 128) (x := 0x6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66070a7d716d261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac329693d621473a7ad32c9665060) (y := 0x1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb) (z := 0x1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66070a7d716d261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac329693d621473a7ad32c9665060) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 5) (n := 40) (k := 45) (x := 0x301ed3511a) (y := 0x9d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca) (z := 0x9d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca301ed3511a) rfl rfl).trans ?_
  refine (packed_append_head (m := 45) (n := 40) (k := 85) (x := 0x9d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca301ed3511a) (y := 0x3f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2abede4f) (z := 0x3f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2abede4f09d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca301ed3511a) rfl rfl).trans ?_
  refine (packed_append_head (m := 85) (n := 40) (k := 125) (x := 0x3f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2abede4f09d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca301ed3511a) (y := 0xf38c8dc209548ee4553926f57433d984c1c7c9f54b4ed343ac5fb0f24ab8fcf30955916540b53e4) (z := 0xf38c8dc209548ee4553926f57433d984c1c7c9f54b4ed343ac5fb0f24ab8fcf30955916540b53e43f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2abede4f09d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca301ed3511a) rfl rfl).trans ?_
  refine (packed_split_snd (m := 3) (n := 37) (k := 40) (x := 0x4498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a529a38) (lo := 0x529a38) (hi := 0x4498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 125) (n := 3) (k := 128) (x := 0xf38c8dc209548ee4553926f57433d984c1c7c9f54b4ed343ac5fb0f24ab8fcf30955916540b53e43f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2abede4f09d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca301ed3511a) (y := 0x529a38) (z := 0x529a380f38c8dc209548ee4553926f57433d984c1c7c9f54b4ed343ac5fb0f24ab8fcf30955916540b53e43f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2abede4f09d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca301ed3511a) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 37) (n := 8) (k := 45) (x := 0x4498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a) (y := 0x2) (z := 0x24498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a) rfl rfl).trans ?_
  refine (packed_append_head (m := 45) (n := 40) (k := 85) (x := 0x24498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a) (y := 0xde9cdad08576d644bfc9580526fa93a7ed25f0a1f0cd3d42f5cfc79705c841605b466c2367fce2a) (z := 0xde9cdad08576d644bfc9580526fa93a7ed25f0a1f0cd3d42f5cfc79705c841605b466c2367fce2a00000000000000024498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a) rfl rfl).trans ?_
  refine (packed_append_head (m := 85) (n := 40) (k := 125) (x := 0xde9cdad08576d644bfc9580526fa93a7ed25f0a1f0cd3d42f5cfc79705c841605b466c2367fce2a00000000000000024498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a) (y := 0x0) (z := 0xde9cdad08576d644bfc9580526fa93a7ed25f0a1f0cd3d42f5cfc79705c841605b466c2367fce2a00000000000000024498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a) rfl rfl).trans ?_
  refine (packed_split_snd (m := 3) (n := 37) (k := 40) (x := 0x504af24d4c35b9be20439f7917681bae3f2bcba32366d4a10fbb33d410a3c9cf08087dca2877ea83) (lo := 0x77ea83) (hi := 0x504af24d4c35b9be20439f7917681bae3f2bcba32366d4a10fbb33d410a3c9cf08087dca28) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 125) (n := 3) (k := 128) (x := 0xde9cdad08576d644bfc9580526fa93a7ed25f0a1f0cd3d42f5cfc79705c841605b466c2367fce2a00000000000000024498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a) (y := 0x77ea83) (z := 0x77ea83000000000000000000000000000000000000000000000000000000000000000000000000000000000de9cdad08576d644bfc9580526fa93a7ed25f0a1f0cd3d42f5cfc79705c841605b466c2367fce2a00000000000000024498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 37) (n := 40) (k := 77) (x := 0x504af24d4c35b9be20439f7917681bae3f2bcba32366d4a10fbb33d410a3c9cf08087dca28) (y := 0x41d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a) (z := 0x41d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a504af24d4c35b9be20439f7917681bae3f2bcba32366d4a10fbb33d410a3c9cf08087dca28) rfl rfl).trans ?_
  refine (packed_append_head (m := 77) (n := 40) (k := 117) (x := 0x41d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a504af24d4c35b9be20439f7917681bae3f2bcba32366d4a10fbb33d410a3c9cf08087dca28) (y := 0x4420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f338ec518) (z := 0x4420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f338ec51841d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a504af24d4c35b9be20439f7917681bae3f2bcba32366d4a10fbb33d410a3c9cf08087dca28) rfl rfl).trans ?_
  refine (packed_split_snd (m := 11) (n := 29) (k := 40) (x := 0x44775cb403d82eb749d122a829cb7a4f21211acf253007882845962335ec4f04288db4346ab9cee7) (lo := 0xec4f04288db4346ab9cee7) (hi := 0x44775cb403d82eb749d122a829cb7a4f21211acf253007882845962335) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 117) (n := 11) (k := 128) (x := 0x4420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f338ec51841d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a504af24d4c35b9be20439f7917681bae3f2bcba32366d4a10fbb33d410a3c9cf08087dca28) (y := 0xec4f04288db4346ab9cee7) (z := 0xec4f04288db4346ab9cee74420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f338ec51841d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a504af24d4c35b9be20439f7917681bae3f2bcba32366d4a10fbb33d410a3c9cf08087dca28) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 29) (n := 40) (k := 69) (x := 0x44775cb403d82eb749d122a829cb7a4f21211acf253007882845962335) (y := 0x1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b44) (z := 0x1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b4444775cb403d82eb749d122a829cb7a4f21211acf253007882845962335) rfl rfl).trans ?_
  refine (packed_append_head (m := 69) (n := 40) (k := 109) (x := 0x1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b4444775cb403d82eb749d122a829cb7a4f21211acf253007882845962335) (y := 0x140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f7ffc51676b71e2683b279e) (z := 0x140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f7ffc51676b71e2683b279e1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b4444775cb403d82eb749d122a829cb7a4f21211acf253007882845962335) rfl rfl).trans ?_
  refine (packed_split_snd (m := 19) (n := 21) (k := 40) (x := 0x2367156406f794b568900ea0583138f603c01c464aade215235d48c208c21ada1a6c14d006ceaf6a) (lo := 0xade215235d48c208c21ada1a6c14d006ceaf6a) (hi := 0x2367156406f794b568900ea0583138f603c01c464a) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 109) (n := 19) (k := 128) (x := 0x140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f7ffc51676b71e2683b279e1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b4444775cb403d82eb749d122a829cb7a4f21211acf253007882845962335) (y := 0xade215235d48c208c21ada1a6c14d006ceaf6a) (z := 0xade215235d48c208c21ada1a6c14d006ceaf6a140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f7ffc51676b71e2683b279e1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b4444775cb403d82eb749d122a829cb7a4f21211acf253007882845962335) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 21) (n := 40) (k := 61) (x := 0x2367156406f794b568900ea0583138f603c01c464a) (y := 0x765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a) (z := 0x765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a2367156406f794b568900ea0583138f603c01c464a) rfl rfl).trans ?_
  refine (packed_append_head (m := 61) (n := 40) (k := 101) (x := 0x765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a2367156406f794b568900ea0583138f603c01c464a) (y := 0x30b204e35fd56257213c9b1d0bd2f9342832c61169d63e2e1ba3c33a4f58703831f77ce3611027b0) (z := 0x30b204e35fd56257213c9b1d0bd2f9342832c61169d63e2e1ba3c33a4f58703831f77ce3611027b0765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a2367156406f794b568900ea0583138f603c01c464a) rfl rfl).trans ?_
  refine (packed_split_snd (m := 27) (n := 13) (k := 40) (x := 0x5178e1e914266148793e00de3448be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b37) (lo := 0x48be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b37) (hi := 0x5178e1e914266148793e00de34) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 101) (n := 27) (k := 128) (x := 0x30b204e35fd56257213c9b1d0bd2f9342832c61169d63e2e1ba3c33a4f58703831f77ce3611027b0765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a2367156406f794b568900ea0583138f603c01c464a) (y := 0x48be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b37) (z := 0x48be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b3730b204e35fd56257213c9b1d0bd2f9342832c61169d63e2e1ba3c33a4f58703831f77ce3611027b0765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a2367156406f794b568900ea0583138f603c01c464a) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 13) (n := 40) (k := 53) (x := 0x5178e1e914266148793e00de34) (y := 0x5ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d) (z := 0x5ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d5178e1e914266148793e00de34) rfl rfl).trans ?_
  refine (packed_append_head (m := 53) (n := 40) (k := 93) (x := 0x5ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d5178e1e914266148793e00de34) (y := 0x29693d621473a7ad32c9665060f81e0f6c183f550904883e34f18f8e77dfa1c41852babc3d48f3e8) (z := 0x29693d621473a7ad32c9665060f81e0f6c183f550904883e34f18f8e77dfa1c41852babc3d48f3e85ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d5178e1e914266148793e00de34) rfl rfl).trans ?_
  refine (packed_split_snd (m := 35) (n := 5) (k := 40) (x := 0x70a7d716d261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac3) (lo := 0x261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac3) (hi := 0x70a7d716d) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 93) (n := 35) (k := 128) (x := 0x29693d621473a7ad32c9665060f81e0f6c183f550904883e34f18f8e77dfa1c41852babc3d48f3e85ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d5178e1e914266148793e00de34) (y := 0x261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac3) (z := 0x261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac329693d621473a7ad32c9665060f81e0f6c183f550904883e34f18f8e77dfa1c41852babc3d48f3e85ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d5178e1e914266148793e00de34) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 5) (n := 40) (k := 45) (x := 0x70a7d716d) (y := 0x6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66) (z := 0x6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66070a7d716d) rfl rfl).trans ?_
  refine (packed_append_head (m := 45) (n := 40) (k := 85) (x := 0x6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66070a7d716d) (y := 0x301ed3511a1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb) (z := 0x301ed3511a1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66070a7d716d) rfl rfl).trans ?_
  refine (packed_append_head (m := 85) (n := 40) (k := 125) (x := 0x301ed3511a1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66070a7d716d) (y := 0x9d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca) (z := 0x9d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca301ed3511a1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66070a7d716d) rfl rfl).trans ?_
  refine (packed_split_snd (m := 3) (n := 37) (k := 40) (x := 0x3f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2abede4f) (lo := 0xbede4f) (hi := 0x3f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2a) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 125) (n := 3) (k := 128) (x := 0x9d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca301ed3511a1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66070a7d716d) (y := 0xbede4f) (z := 0xbede4f09d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca301ed3511a1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66070a7d716d) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 37) (n := 40) (k := 77) (x := 0x3f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2a) (y := 0xf38c8dc209548ee4553926f57433d984c1c7c9f54b4ed343ac5fb0f24ab8fcf30955916540b53e4) (z := 0xf38c8dc209548ee4553926f57433d984c1c7c9f54b4ed343ac5fb0f24ab8fcf30955916540b53e43f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2a) rfl rfl).trans ?_
  refine (packed_append_k (m := 77) (n := 40) (k := 117) (x := 0xf38c8dc209548ee4553926f57433d984c1c7c9f54b4ed343ac5fb0f24ab8fcf30955916540b53e43f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2a) (y := 0x4498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a529a38) (z := 0x4498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a529a380f38c8dc209548ee4553926f57433d984c1c7c9f54b4ed343ac5fb0f24ab8fcf30955916540b53e43f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2a) rfl rfl).trans ?_
  rfl

theorem withdrawal_publicBytes_eq :
    Run.publicBytes withdrawalPay withdrawalEnv = V2Model.D1Route.Linked.withdrawalStatement.data := by
  have h1 : Run.publicBytes withdrawalPay withdrawalEnv =
      "ASF24V01".toUTF8.data.toList ++ ("ASP24WD1").toUTF8.data.toList ++ Run.addr withdrawalPool ++ Run.addr withdrawalDomain ++ Run.u64 1 ++ le32 (withdrawalPay.asset).val ++ Run.encodeWords withdrawalAnchor ++ Run.encodeWords withdrawalNullifier ++ le32 (withdrawalPay.amount).val ++ Run.addr withdrawalDest ++ le32 0 ++ Run.encodeWords withdrawalChange ++ le32 (withdrawalPay.fee).val ++ Run.addr withdrawalPayout ++ Run.addr withdrawalDelivery ++ le32 0 ++ [(withdrawalNullifier 0).val.toUInt8 &&& 7] ++ Run.u64 1 ++ Run.u64 1 ++ Run.u64 1 ++ Run.encodeWords withdrawalCurrent ++ Run.encodeWords (withdrawalFrontier 0) ++ Run.encodeWords (withdrawalFrontier 1) ++ Run.encodeWords (withdrawalFrontier 2) ++ Run.encodeWords (withdrawalFrontier 3) ++ Run.encodeWords (withdrawalFrontier 4) ++ Run.encodeWords (withdrawalFrontier 5) ++ Run.encodeWords (withdrawalFrontier 6) ++ Run.encodeWords (withdrawalFrontier 7) ++ Run.encodeWords (withdrawalFrontier 8) ++ Run.encodeWords (withdrawalFrontier 9) ++ Run.encodeWords (withdrawalFrontier 10) ++ Run.encodeWords (withdrawalFrontier 11) ++ Run.encodeWords (withdrawalFrontier 12) ++ Run.encodeWords (withdrawalFrontier 13) ++ Run.encodeWords (withdrawalFrontier 14) ++ Run.encodeWords (withdrawalFrontier 15) ++ Run.encodeWords (withdrawalFrontier 16) ++ Run.encodeWords (withdrawalFrontier 17) ++ Run.encodeWords (withdrawalFrontier 18) ++ Run.encodeWords (withdrawalFrontier 19) ++ Run.u64 2 ++ Run.encodeWords withdrawalNextRoot ++ Run.encodeWords (withdrawalAfter 0) ++ Run.encodeWords (withdrawalAfter 1) ++ Run.encodeWords (withdrawalAfter 2) ++ Run.encodeWords (withdrawalAfter 3) ++ Run.encodeWords (withdrawalAfter 4) ++ Run.encodeWords (withdrawalAfter 5) ++ Run.encodeWords (withdrawalAfter 6) ++ Run.encodeWords (withdrawalAfter 7) ++ Run.encodeWords (withdrawalAfter 8) ++ Run.encodeWords (withdrawalAfter 9) ++ Run.encodeWords (withdrawalAfter 10) ++ Run.encodeWords (withdrawalAfter 11) ++ Run.encodeWords (withdrawalAfter 12) ++ Run.encodeWords (withdrawalAfter 13) ++ Run.encodeWords (withdrawalAfter 14) ++ Run.encodeWords (withdrawalAfter 15) ++ Run.encodeWords (withdrawalAfter 16) ++ Run.encodeWords (withdrawalAfter 17) ++ Run.encodeWords (withdrawalAfter 18) ++ Run.encodeWords (withdrawalAfter 19) := by
    unfold Run.publicBytes Run.payment Run.state
    simp only [withdrawalPay, withdrawalEnv, ↓reduceIte, Bool.false_eq_true, encodeWords200_eq,
      List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil,
      Fin.val_zero, Fin.val_succ, List.append_assoc]
  have hp0 : "ASF24V01".toUTF8.data.toList = (D1Inst.T.packed 8 0x3130563432465341).data := eq_packed_of_check _ 8 0x3130563432465341 rfl rfl
  have hp1 : ("ASP24WD1").toUTF8.data.toList = (D1Inst.T.packed 8 0x3144573432505341).data := eq_packed_of_check _ 8 0x3144573432505341 rfl rfl
  have hp2 : Run.addr withdrawalPool = (D1Inst.T.packed 32 0x3f521a2d98fc4db6583baa987cd39d371993fe142da576f2b213d33d37c60822).data := eq_packed_of_check _ 32 0x3f521a2d98fc4db6583baa987cd39d371993fe142da576f2b213d33d37c60822 rfl rfl
  have hp3 : Run.addr withdrawalDomain = (D1Inst.T.packed 32 0x5555555555555555555555555555555555555555555555555555555555555555).data := eq_packed_of_check _ 32 0x5555555555555555555555555555555555555555555555555555555555555555 rfl rfl
  have hp4 : Run.u64 1 = (D1Inst.T.packed 8 0x1).data := eq_packed_of_check _ 8 0x1 rfl rfl
  have hp5 : le32 (withdrawalPay.asset).val = (D1Inst.T.packed 4 0x4d).data := eq_packed_of_check _ 4 0x4d rfl rfl
  have hp6 : Run.encodeWords withdrawalAnchor = (D1Inst.T.packed 40 0x4a6e01bb3793091926237bbc6389fed35ebf7841762abb0b30e52cc565fa41aa22f42bde583b5b54).data := eq_packed_of_check _ 40 0x4a6e01bb3793091926237bbc6389fed35ebf7841762abb0b30e52cc565fa41aa22f42bde583b5b54 rfl rfl
  have hp7 : Run.encodeWords withdrawalNullifier = (D1Inst.T.packed 40 0x9881d9c48971685182056cb2a94ae25186a4b144a367f3224e039b460a834fb698c71717dc21c3b).data := eq_packed_of_check _ 40 0x9881d9c48971685182056cb2a94ae25186a4b144a367f3224e039b460a834fb698c71717dc21c3b rfl rfl
  have hp8 : le32 (withdrawalPay.amount).val = (D1Inst.T.packed 4 0xfa).data := eq_packed_of_check _ 4 0xfa rfl rfl
  have hp9 : Run.addr withdrawalDest = (D1Inst.T.packed 32 0x606060606060606060606060606060606060606060606060606060606060606).data := eq_packed_of_check _ 32 0x606060606060606060606060606060606060606060606060606060606060606 rfl rfl
  have hp10 : le32 0 = (D1Inst.T.packed 4 0x0).data := eq_packed_of_check _ 4 0x0 rfl rfl
  have hp11 : Run.encodeWords withdrawalChange = (D1Inst.T.packed 40 0x1c77564c5aa370cb23a8a6a919ba4ee820e5a34e4b4ccaea7b4f3280581334a0115ad7022d0b2d51).data := eq_packed_of_check _ 40 0x1c77564c5aa370cb23a8a6a919ba4ee820e5a34e4b4ccaea7b4f3280581334a0115ad7022d0b2d51 rfl rfl
  have hp12 : le32 (withdrawalPay.fee).val = (D1Inst.T.packed 4 0x25).data := eq_packed_of_check _ 4 0x25 rfl rfl
  have hp13 : Run.addr withdrawalPayout = (D1Inst.T.packed 32 0x909090909090909090909090909090909090909090909090909090909090909).data := eq_packed_of_check _ 32 0x909090909090909090909090909090909090909090909090909090909090909 rfl rfl
  have hp14 : Run.addr withdrawalDelivery = (D1Inst.T.packed 32 0xdb8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec).data := eq_packed_of_check _ 32 0xdb8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec rfl rfl
  have hp16 : [(withdrawalNullifier 0).val.toUInt8 &&& 7] = (D1Inst.T.packed 1 0x3).data := eq_packed_of_check _ 1 0x3 rfl rfl
  have hp20 : Run.encodeWords withdrawalCurrent = (D1Inst.T.packed 40 0x60c48f23956cd7a3d866605140795d068187e9b05d25e903bc364a23e4a2740123bc22e41cf6749).data := eq_packed_of_check _ 40 0x60c48f23956cd7a3d866605140795d068187e9b05d25e903bc364a23e4a2740123bc22e41cf6749 rfl rfl
  have hp21 : Run.encodeWords (withdrawalFrontier 0) = (D1Inst.T.packed 40 0x3acaf8921929553d511e8f6825a70d003ebe8f2f72f13b0f75b6deb04e1d4723110f963e59a8271f).data := eq_packed_of_check _ 40 0x3acaf8921929553d511e8f6825a70d003ebe8f2f72f13b0f75b6deb04e1d4723110f963e59a8271f rfl rfl
  have hp22 : Run.encodeWords (withdrawalFrontier 1) = (D1Inst.T.packed 40 0x5e8c9dad4148ebef218cbae73ae518586ecd74596bd241841076bae43f7895bf52e5e07c7f94c6b0).data := emptyAt_packed_1
  have hp23 : Run.encodeWords (withdrawalFrontier 2) = (D1Inst.T.packed 40 0x41d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a).data := emptyAt_packed_2
  have hp24 : Run.encodeWords (withdrawalFrontier 3) = (D1Inst.T.packed 40 0x4420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f338ec518).data := emptyAt_packed_3
  have hp25 : Run.encodeWords (withdrawalFrontier 4) = (D1Inst.T.packed 40 0x44775cb403d82eb749d122a829cb7a4f21211acf253007882845962335ec4f04288db4346ab9cee7).data := emptyAt_packed_4
  have hp26 : Run.encodeWords (withdrawalFrontier 5) = (D1Inst.T.packed 40 0x1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b44).data := emptyAt_packed_5
  have hp27 : Run.encodeWords (withdrawalFrontier 6) = (D1Inst.T.packed 40 0x140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f7ffc51676b71e2683b279e).data := emptyAt_packed_6
  have hp28 : Run.encodeWords (withdrawalFrontier 7) = (D1Inst.T.packed 40 0x2367156406f794b568900ea0583138f603c01c464aade215235d48c208c21ada1a6c14d006ceaf6a).data := emptyAt_packed_7
  have hp29 : Run.encodeWords (withdrawalFrontier 8) = (D1Inst.T.packed 40 0x765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a).data := emptyAt_packed_8
  have hp30 : Run.encodeWords (withdrawalFrontier 9) = (D1Inst.T.packed 40 0x30b204e35fd56257213c9b1d0bd2f9342832c61169d63e2e1ba3c33a4f58703831f77ce3611027b0).data := emptyAt_packed_9
  have hp31 : Run.encodeWords (withdrawalFrontier 10) = (D1Inst.T.packed 40 0x5178e1e914266148793e00de3448be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b37).data := emptyAt_packed_10
  have hp32 : Run.encodeWords (withdrawalFrontier 11) = (D1Inst.T.packed 40 0x5ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d).data := emptyAt_packed_11
  have hp33 : Run.encodeWords (withdrawalFrontier 12) = (D1Inst.T.packed 40 0x29693d621473a7ad32c9665060f81e0f6c183f550904883e34f18f8e77dfa1c41852babc3d48f3e8).data := emptyAt_packed_12
  have hp34 : Run.encodeWords (withdrawalFrontier 13) = (D1Inst.T.packed 40 0x70a7d716d261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac3).data := emptyAt_packed_13
  have hp35 : Run.encodeWords (withdrawalFrontier 14) = (D1Inst.T.packed 40 0x6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66).data := emptyAt_packed_14
  have hp36 : Run.encodeWords (withdrawalFrontier 15) = (D1Inst.T.packed 40 0x301ed3511a1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb).data := emptyAt_packed_15
  have hp37 : Run.encodeWords (withdrawalFrontier 16) = (D1Inst.T.packed 40 0x9d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca).data := emptyAt_packed_16
  have hp38 : Run.encodeWords (withdrawalFrontier 17) = (D1Inst.T.packed 40 0x3f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2abede4f).data := emptyAt_packed_17
  have hp39 : Run.encodeWords (withdrawalFrontier 18) = (D1Inst.T.packed 40 0xf38c8dc209548ee4553926f57433d984c1c7c9f54b4ed343ac5fb0f24ab8fcf30955916540b53e4).data := emptyAt_packed_18
  have hp40 : Run.encodeWords (withdrawalFrontier 19) = (D1Inst.T.packed 40 0x4498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a529a38).data := emptyAt_packed_19
  have hp41 : Run.u64 2 = (D1Inst.T.packed 8 0x2).data := eq_packed_of_check _ 8 0x2 rfl rfl
  have hp42 : Run.encodeWords withdrawalNextRoot = (D1Inst.T.packed 40 0x5759184012eed54957fd1ca91c696123236bedac7a23bcde66a4a79e5e9e26e61832b2e1077df650).data := eq_packed_of_check _ 40 0x5759184012eed54957fd1ca91c696123236bedac7a23bcde66a4a79e5e9e26e61832b2e1077df650 rfl rfl
  have hp43 : Run.encodeWords (withdrawalAfter 0) = (D1Inst.T.packed 40 0x0).data := emptyAt_packed_0
  have hp44 : Run.encodeWords (withdrawalAfter 1) = (D1Inst.T.packed 40 0x21ea899d07a1ccf7034debae196cdeaa5cd0a04b65bbd45f029a6a1e60b569a048dd306a59e02690).data := eq_packed_of_check _ 40 0x21ea899d07a1ccf7034debae196cdeaa5cd0a04b65bbd45f029a6a1e60b569a048dd306a59e02690 rfl rfl
  have hp45 : Run.encodeWords (withdrawalAfter 2) = (D1Inst.T.packed 40 0x41d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a).data := emptyAt_packed_2
  have hp46 : Run.encodeWords (withdrawalAfter 3) = (D1Inst.T.packed 40 0x4420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f338ec518).data := emptyAt_packed_3
  have hp47 : Run.encodeWords (withdrawalAfter 4) = (D1Inst.T.packed 40 0x44775cb403d82eb749d122a829cb7a4f21211acf253007882845962335ec4f04288db4346ab9cee7).data := emptyAt_packed_4
  have hp48 : Run.encodeWords (withdrawalAfter 5) = (D1Inst.T.packed 40 0x1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b44).data := emptyAt_packed_5
  have hp49 : Run.encodeWords (withdrawalAfter 6) = (D1Inst.T.packed 40 0x140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f7ffc51676b71e2683b279e).data := emptyAt_packed_6
  have hp50 : Run.encodeWords (withdrawalAfter 7) = (D1Inst.T.packed 40 0x2367156406f794b568900ea0583138f603c01c464aade215235d48c208c21ada1a6c14d006ceaf6a).data := emptyAt_packed_7
  have hp51 : Run.encodeWords (withdrawalAfter 8) = (D1Inst.T.packed 40 0x765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a).data := emptyAt_packed_8
  have hp52 : Run.encodeWords (withdrawalAfter 9) = (D1Inst.T.packed 40 0x30b204e35fd56257213c9b1d0bd2f9342832c61169d63e2e1ba3c33a4f58703831f77ce3611027b0).data := emptyAt_packed_9
  have hp53 : Run.encodeWords (withdrawalAfter 10) = (D1Inst.T.packed 40 0x5178e1e914266148793e00de3448be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b37).data := emptyAt_packed_10
  have hp54 : Run.encodeWords (withdrawalAfter 11) = (D1Inst.T.packed 40 0x5ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d).data := emptyAt_packed_11
  have hp55 : Run.encodeWords (withdrawalAfter 12) = (D1Inst.T.packed 40 0x29693d621473a7ad32c9665060f81e0f6c183f550904883e34f18f8e77dfa1c41852babc3d48f3e8).data := emptyAt_packed_12
  have hp56 : Run.encodeWords (withdrawalAfter 13) = (D1Inst.T.packed 40 0x70a7d716d261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac3).data := emptyAt_packed_13
  have hp57 : Run.encodeWords (withdrawalAfter 14) = (D1Inst.T.packed 40 0x6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66).data := emptyAt_packed_14
  have hp58 : Run.encodeWords (withdrawalAfter 15) = (D1Inst.T.packed 40 0x301ed3511a1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb).data := emptyAt_packed_15
  have hp59 : Run.encodeWords (withdrawalAfter 16) = (D1Inst.T.packed 40 0x9d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca).data := emptyAt_packed_16
  have hp60 : Run.encodeWords (withdrawalAfter 17) = (D1Inst.T.packed 40 0x3f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2abede4f).data := emptyAt_packed_17
  have hp61 : Run.encodeWords (withdrawalAfter 18) = (D1Inst.T.packed 40 0xf38c8dc209548ee4553926f57433d984c1c7c9f54b4ed343ac5fb0f24ab8fcf30955916540b53e4).data := emptyAt_packed_18
  have hp62 : Run.encodeWords (withdrawalAfter 19) = (D1Inst.T.packed 40 0x4498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a529a38).data := emptyAt_packed_19
  rw [h1, hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13, hp14, hp16, hp20, hp21, hp22, hp23, hp24, hp25, hp26, hp27, hp28, hp29, hp30, hp31, hp32, hp33, hp34, hp35, hp36, hp37, hp38, hp39, hp40, hp41, hp42, hp43, hp44, hp45, hp46, hp47, hp48, hp49, hp50, hp51, hp52, hp53, hp54, hp55, hp56, hp57, hp58, hp59, hp60, hp61, hp62]
  have hrhs : V2Model.D1Route.Linked.withdrawalStatement.data =
      ((D1Inst.T.packed 128 0x3793091926237bbc6389fed35ebf7841762abb0b30e52cc565fa41aa22f42bde583b5b540000004d000000000000000155555555555555555555555555555555555555555555555555555555555555553f521a2d98fc4db6583baa987cd39d371993fe142da576f2b213d33d37c6082231445734325053413130563432465341).data ++ ((D1Inst.T.packed 128 0x251c77564c5aa370cb23a8a6a919ba4ee820e5a34e4b4ccaea7b4f3280581334a0115ad7022d0b2d51000000000606060606060606060606060606060606060606060606060606060606060606000000fa09881d9c48971685182056cb2a94ae25186a4b144a367f3224e039b460a834fb698c71717dc21c3b4a6e01bb).data ++ ((D1Inst.T.packed 128 0x56cd7a3d866605140795d068187e9b05d25e903bc364a23e4a2740123bc22e41cf67490000000000000001000000000000000100000000000000010300000000db8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec0909090909090909090909090909090909090909090909090909090909090909).data ++ ((D1Inst.T.packed 128 0x8ec51841d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a5e8c9dad4148ebef218cbae73ae518586ecd74596bd241841076bae43f7895bf52e5e07c7f94c6b03acaf8921929553d511e8f6825a70d003ebe8f2f72f13b0f75b6deb04e1d4723110f963e59a8271f060c48f239).data ++ ((D1Inst.T.packed 128 0x7ffc51676b71e2683b279e1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b4444775cb403d82eb749d122a829cb7a4f21211acf253007882845962335ec4f04288db4346ab9cee74420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f33).data ++ ((D1Inst.T.packed 128 0xd63e2e1ba3c33a4f58703831f77ce3611027b0765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a2367156406f794b568900ea0583138f603c01c464aade215235d48c208c21ada1a6c14d006ceaf6a140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f).data ++ ((D1Inst.T.packed 128 0xf81e0f6c183f550904883e34f18f8e77dfa1c41852babc3d48f3e85ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d5178e1e914266148793e00de3448be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b3730b204e35fd56257213c9b1d0bd2f9342832c61169).data ++ ((D1Inst.T.packed 128 0x1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66070a7d716d261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac329693d621473a7ad32c9665060).data ++ ((D1Inst.T.packed 128 0x529a380f38c8dc209548ee4553926f57433d984c1c7c9f54b4ed343ac5fb0f24ab8fcf30955916540b53e43f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2abede4f09d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca301ed3511a).data ++ ((D1Inst.T.packed 128 0xe02690000000000000000000000000000000000000000000000000000000000000000000000000000000005759184012eed54957fd1ca91c696123236bedac7a23bcde66a4a79e5e9e26e61832b2e1077df65000000000000000024498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a).data ++ ((D1Inst.T.packed 128 0xec4f04288db4346ab9cee74420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f338ec51841d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a21ea899d07a1ccf7034debae196cdeaa5cd0a04b65bbd45f029a6a1e60b569a048dd306a59).data ++ ((D1Inst.T.packed 128 0xade215235d48c208c21ada1a6c14d006ceaf6a140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f7ffc51676b71e2683b279e1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b4444775cb403d82eb749d122a829cb7a4f21211acf253007882845962335).data ++ ((D1Inst.T.packed 128 0x48be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b3730b204e35fd56257213c9b1d0bd2f9342832c61169d63e2e1ba3c33a4f58703831f77ce3611027b0765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a2367156406f794b568900ea0583138f603c01c464a).data ++ ((D1Inst.T.packed 128 0x261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac329693d621473a7ad32c9665060f81e0f6c183f550904883e34f18f8e77dfa1c41852babc3d48f3e85ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d5178e1e914266148793e00de34).data ++ ((D1Inst.T.packed 128 0xbede4f09d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca301ed3511a1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66070a7d716d).data ++ (D1Inst.T.packed 117 0x4498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a529a380f38c8dc209548ee4553926f57433d984c1c7c9f54b4ed343ac5fb0f24ab8fcf30955916540b53e43f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2a).data))))))))))))))) := by
    unfold V2Model.D1Route.Linked.withdrawalStatement
    simp only [blob_data_cat, List.append_assoc]
  rw [hrhs]
  simp only [List.append_assoc]
  refine (packed_append_head (m := 8) (n := 8) (k := 16) (x := 0x3130563432465341) (y := 0x3144573432505341) (z := 0x31445734325053413130563432465341) rfl rfl).trans ?_
  refine (packed_append_head (m := 16) (n := 32) (k := 48) (x := 0x31445734325053413130563432465341) (y := 0x3f521a2d98fc4db6583baa987cd39d371993fe142da576f2b213d33d37c60822) (z := 0x3f521a2d98fc4db6583baa987cd39d371993fe142da576f2b213d33d37c6082231445734325053413130563432465341) rfl rfl).trans ?_
  refine (packed_append_head (m := 48) (n := 32) (k := 80) (x := 0x3f521a2d98fc4db6583baa987cd39d371993fe142da576f2b213d33d37c6082231445734325053413130563432465341) (y := 0x5555555555555555555555555555555555555555555555555555555555555555) (z := 0x55555555555555555555555555555555555555555555555555555555555555553f521a2d98fc4db6583baa987cd39d371993fe142da576f2b213d33d37c6082231445734325053413130563432465341) rfl rfl).trans ?_
  refine (packed_append_head (m := 80) (n := 8) (k := 88) (x := 0x55555555555555555555555555555555555555555555555555555555555555553f521a2d98fc4db6583baa987cd39d371993fe142da576f2b213d33d37c6082231445734325053413130563432465341) (y := 0x1) (z := 0x155555555555555555555555555555555555555555555555555555555555555553f521a2d98fc4db6583baa987cd39d371993fe142da576f2b213d33d37c6082231445734325053413130563432465341) rfl rfl).trans ?_
  refine (packed_append_head (m := 88) (n := 4) (k := 92) (x := 0x155555555555555555555555555555555555555555555555555555555555555553f521a2d98fc4db6583baa987cd39d371993fe142da576f2b213d33d37c6082231445734325053413130563432465341) (y := 0x4d) (z := 0x4d000000000000000155555555555555555555555555555555555555555555555555555555555555553f521a2d98fc4db6583baa987cd39d371993fe142da576f2b213d33d37c6082231445734325053413130563432465341) rfl rfl).trans ?_
  refine (packed_split_snd (m := 36) (n := 4) (k := 40) (x := 0x4a6e01bb3793091926237bbc6389fed35ebf7841762abb0b30e52cc565fa41aa22f42bde583b5b54) (lo := 0x3793091926237bbc6389fed35ebf7841762abb0b30e52cc565fa41aa22f42bde583b5b54) (hi := 0x4a6e01bb) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 92) (n := 36) (k := 128) (x := 0x4d000000000000000155555555555555555555555555555555555555555555555555555555555555553f521a2d98fc4db6583baa987cd39d371993fe142da576f2b213d33d37c6082231445734325053413130563432465341) (y := 0x3793091926237bbc6389fed35ebf7841762abb0b30e52cc565fa41aa22f42bde583b5b54) (z := 0x3793091926237bbc6389fed35ebf7841762abb0b30e52cc565fa41aa22f42bde583b5b540000004d000000000000000155555555555555555555555555555555555555555555555555555555555555553f521a2d98fc4db6583baa987cd39d371993fe142da576f2b213d33d37c6082231445734325053413130563432465341) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 4) (n := 40) (k := 44) (x := 0x4a6e01bb) (y := 0x9881d9c48971685182056cb2a94ae25186a4b144a367f3224e039b460a834fb698c71717dc21c3b) (z := 0x9881d9c48971685182056cb2a94ae25186a4b144a367f3224e039b460a834fb698c71717dc21c3b4a6e01bb) rfl rfl).trans ?_
  refine (packed_append_head (m := 44) (n := 4) (k := 48) (x := 0x9881d9c48971685182056cb2a94ae25186a4b144a367f3224e039b460a834fb698c71717dc21c3b4a6e01bb) (y := 0xfa) (z := 0xfa09881d9c48971685182056cb2a94ae25186a4b144a367f3224e039b460a834fb698c71717dc21c3b4a6e01bb) rfl rfl).trans ?_
  refine (packed_append_head (m := 48) (n := 32) (k := 80) (x := 0xfa09881d9c48971685182056cb2a94ae25186a4b144a367f3224e039b460a834fb698c71717dc21c3b4a6e01bb) (y := 0x606060606060606060606060606060606060606060606060606060606060606) (z := 0x606060606060606060606060606060606060606060606060606060606060606000000fa09881d9c48971685182056cb2a94ae25186a4b144a367f3224e039b460a834fb698c71717dc21c3b4a6e01bb) rfl rfl).trans ?_
  refine (packed_append_head (m := 80) (n := 4) (k := 84) (x := 0x606060606060606060606060606060606060606060606060606060606060606000000fa09881d9c48971685182056cb2a94ae25186a4b144a367f3224e039b460a834fb698c71717dc21c3b4a6e01bb) (y := 0x0) (z := 0x606060606060606060606060606060606060606060606060606060606060606000000fa09881d9c48971685182056cb2a94ae25186a4b144a367f3224e039b460a834fb698c71717dc21c3b4a6e01bb) rfl rfl).trans ?_
  refine (packed_append_head (m := 84) (n := 40) (k := 124) (x := 0x606060606060606060606060606060606060606060606060606060606060606000000fa09881d9c48971685182056cb2a94ae25186a4b144a367f3224e039b460a834fb698c71717dc21c3b4a6e01bb) (y := 0x1c77564c5aa370cb23a8a6a919ba4ee820e5a34e4b4ccaea7b4f3280581334a0115ad7022d0b2d51) (z := 0x1c77564c5aa370cb23a8a6a919ba4ee820e5a34e4b4ccaea7b4f3280581334a0115ad7022d0b2d51000000000606060606060606060606060606060606060606060606060606060606060606000000fa09881d9c48971685182056cb2a94ae25186a4b144a367f3224e039b460a834fb698c71717dc21c3b4a6e01bb) rfl rfl).trans ?_
  refine (packed_append_head (m := 124) (n := 4) (k := 128) (x := 0x1c77564c5aa370cb23a8a6a919ba4ee820e5a34e4b4ccaea7b4f3280581334a0115ad7022d0b2d51000000000606060606060606060606060606060606060606060606060606060606060606000000fa09881d9c48971685182056cb2a94ae25186a4b144a367f3224e039b460a834fb698c71717dc21c3b4a6e01bb) (y := 0x25) (z := 0x251c77564c5aa370cb23a8a6a919ba4ee820e5a34e4b4ccaea7b4f3280581334a0115ad7022d0b2d51000000000606060606060606060606060606060606060606060606060606060606060606000000fa09881d9c48971685182056cb2a94ae25186a4b144a367f3224e039b460a834fb698c71717dc21c3b4a6e01bb) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 32) (n := 32) (k := 64) (x := 0x909090909090909090909090909090909090909090909090909090909090909) (y := 0xdb8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec) (z := 0xdb8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec0909090909090909090909090909090909090909090909090909090909090909) rfl rfl).trans ?_
  refine (packed_append_head (m := 64) (n := 4) (k := 68) (x := 0xdb8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec0909090909090909090909090909090909090909090909090909090909090909) (y := 0x0) (z := 0xdb8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec0909090909090909090909090909090909090909090909090909090909090909) rfl rfl).trans ?_
  refine (packed_append_head (m := 68) (n := 1) (k := 69) (x := 0xdb8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec0909090909090909090909090909090909090909090909090909090909090909) (y := 0x3) (z := 0x300000000db8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec0909090909090909090909090909090909090909090909090909090909090909) rfl rfl).trans ?_
  refine (packed_append_head (m := 69) (n := 8) (k := 77) (x := 0x300000000db8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec0909090909090909090909090909090909090909090909090909090909090909) (y := 0x1) (z := 0x10300000000db8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec0909090909090909090909090909090909090909090909090909090909090909) rfl rfl).trans ?_
  refine (packed_append_head (m := 77) (n := 8) (k := 85) (x := 0x10300000000db8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec0909090909090909090909090909090909090909090909090909090909090909) (y := 0x1) (z := 0x100000000000000010300000000db8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec0909090909090909090909090909090909090909090909090909090909090909) rfl rfl).trans ?_
  refine (packed_append_head (m := 85) (n := 8) (k := 93) (x := 0x100000000000000010300000000db8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec0909090909090909090909090909090909090909090909090909090909090909) (y := 0x1) (z := 0x1000000000000000100000000000000010300000000db8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec0909090909090909090909090909090909090909090909090909090909090909) rfl rfl).trans ?_
  refine (packed_split_snd (m := 35) (n := 5) (k := 40) (x := 0x60c48f23956cd7a3d866605140795d068187e9b05d25e903bc364a23e4a2740123bc22e41cf6749) (lo := 0x56cd7a3d866605140795d068187e9b05d25e903bc364a23e4a2740123bc22e41cf6749) (hi := 0x60c48f239) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 93) (n := 35) (k := 128) (x := 0x1000000000000000100000000000000010300000000db8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec0909090909090909090909090909090909090909090909090909090909090909) (y := 0x56cd7a3d866605140795d068187e9b05d25e903bc364a23e4a2740123bc22e41cf6749) (z := 0x56cd7a3d866605140795d068187e9b05d25e903bc364a23e4a2740123bc22e41cf67490000000000000001000000000000000100000000000000010300000000db8081249588a05e76458a8e516c028f0a36099ae037829438f17cebf48a67ec0909090909090909090909090909090909090909090909090909090909090909) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 5) (n := 40) (k := 45) (x := 0x60c48f239) (y := 0x3acaf8921929553d511e8f6825a70d003ebe8f2f72f13b0f75b6deb04e1d4723110f963e59a8271f) (z := 0x3acaf8921929553d511e8f6825a70d003ebe8f2f72f13b0f75b6deb04e1d4723110f963e59a8271f060c48f239) rfl rfl).trans ?_
  refine (packed_append_head (m := 45) (n := 40) (k := 85) (x := 0x3acaf8921929553d511e8f6825a70d003ebe8f2f72f13b0f75b6deb04e1d4723110f963e59a8271f060c48f239) (y := 0x5e8c9dad4148ebef218cbae73ae518586ecd74596bd241841076bae43f7895bf52e5e07c7f94c6b0) (z := 0x5e8c9dad4148ebef218cbae73ae518586ecd74596bd241841076bae43f7895bf52e5e07c7f94c6b03acaf8921929553d511e8f6825a70d003ebe8f2f72f13b0f75b6deb04e1d4723110f963e59a8271f060c48f239) rfl rfl).trans ?_
  refine (packed_append_head (m := 85) (n := 40) (k := 125) (x := 0x5e8c9dad4148ebef218cbae73ae518586ecd74596bd241841076bae43f7895bf52e5e07c7f94c6b03acaf8921929553d511e8f6825a70d003ebe8f2f72f13b0f75b6deb04e1d4723110f963e59a8271f060c48f239) (y := 0x41d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a) (z := 0x41d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a5e8c9dad4148ebef218cbae73ae518586ecd74596bd241841076bae43f7895bf52e5e07c7f94c6b03acaf8921929553d511e8f6825a70d003ebe8f2f72f13b0f75b6deb04e1d4723110f963e59a8271f060c48f239) rfl rfl).trans ?_
  refine (packed_split_snd (m := 3) (n := 37) (k := 40) (x := 0x4420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f338ec518) (lo := 0x8ec518) (hi := 0x4420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f33) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 125) (n := 3) (k := 128) (x := 0x41d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a5e8c9dad4148ebef218cbae73ae518586ecd74596bd241841076bae43f7895bf52e5e07c7f94c6b03acaf8921929553d511e8f6825a70d003ebe8f2f72f13b0f75b6deb04e1d4723110f963e59a8271f060c48f239) (y := 0x8ec518) (z := 0x8ec51841d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a5e8c9dad4148ebef218cbae73ae518586ecd74596bd241841076bae43f7895bf52e5e07c7f94c6b03acaf8921929553d511e8f6825a70d003ebe8f2f72f13b0f75b6deb04e1d4723110f963e59a8271f060c48f239) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 37) (n := 40) (k := 77) (x := 0x4420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f33) (y := 0x44775cb403d82eb749d122a829cb7a4f21211acf253007882845962335ec4f04288db4346ab9cee7) (z := 0x44775cb403d82eb749d122a829cb7a4f21211acf253007882845962335ec4f04288db4346ab9cee74420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f33) rfl rfl).trans ?_
  refine (packed_append_head (m := 77) (n := 40) (k := 117) (x := 0x44775cb403d82eb749d122a829cb7a4f21211acf253007882845962335ec4f04288db4346ab9cee74420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f33) (y := 0x1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b44) (z := 0x1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b4444775cb403d82eb749d122a829cb7a4f21211acf253007882845962335ec4f04288db4346ab9cee74420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f33) rfl rfl).trans ?_
  refine (packed_split_snd (m := 11) (n := 29) (k := 40) (x := 0x140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f7ffc51676b71e2683b279e) (lo := 0x7ffc51676b71e2683b279e) (hi := 0x140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 117) (n := 11) (k := 128) (x := 0x1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b4444775cb403d82eb749d122a829cb7a4f21211acf253007882845962335ec4f04288db4346ab9cee74420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f33) (y := 0x7ffc51676b71e2683b279e) (z := 0x7ffc51676b71e2683b279e1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b4444775cb403d82eb749d122a829cb7a4f21211acf253007882845962335ec4f04288db4346ab9cee74420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f33) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 29) (n := 40) (k := 69) (x := 0x140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f) (y := 0x2367156406f794b568900ea0583138f603c01c464aade215235d48c208c21ada1a6c14d006ceaf6a) (z := 0x2367156406f794b568900ea0583138f603c01c464aade215235d48c208c21ada1a6c14d006ceaf6a140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f) rfl rfl).trans ?_
  refine (packed_append_head (m := 69) (n := 40) (k := 109) (x := 0x2367156406f794b568900ea0583138f603c01c464aade215235d48c208c21ada1a6c14d006ceaf6a140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f) (y := 0x765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a) (z := 0x765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a2367156406f794b568900ea0583138f603c01c464aade215235d48c208c21ada1a6c14d006ceaf6a140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f) rfl rfl).trans ?_
  refine (packed_split_snd (m := 19) (n := 21) (k := 40) (x := 0x30b204e35fd56257213c9b1d0bd2f9342832c61169d63e2e1ba3c33a4f58703831f77ce3611027b0) (lo := 0xd63e2e1ba3c33a4f58703831f77ce3611027b0) (hi := 0x30b204e35fd56257213c9b1d0bd2f9342832c61169) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 109) (n := 19) (k := 128) (x := 0x765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a2367156406f794b568900ea0583138f603c01c464aade215235d48c208c21ada1a6c14d006ceaf6a140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f) (y := 0xd63e2e1ba3c33a4f58703831f77ce3611027b0) (z := 0xd63e2e1ba3c33a4f58703831f77ce3611027b0765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a2367156406f794b568900ea0583138f603c01c464aade215235d48c208c21ada1a6c14d006ceaf6a140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 21) (n := 40) (k := 61) (x := 0x30b204e35fd56257213c9b1d0bd2f9342832c61169) (y := 0x5178e1e914266148793e00de3448be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b37) (z := 0x5178e1e914266148793e00de3448be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b3730b204e35fd56257213c9b1d0bd2f9342832c61169) rfl rfl).trans ?_
  refine (packed_append_head (m := 61) (n := 40) (k := 101) (x := 0x5178e1e914266148793e00de3448be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b3730b204e35fd56257213c9b1d0bd2f9342832c61169) (y := 0x5ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d) (z := 0x5ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d5178e1e914266148793e00de3448be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b3730b204e35fd56257213c9b1d0bd2f9342832c61169) rfl rfl).trans ?_
  refine (packed_split_snd (m := 27) (n := 13) (k := 40) (x := 0x29693d621473a7ad32c9665060f81e0f6c183f550904883e34f18f8e77dfa1c41852babc3d48f3e8) (lo := 0xf81e0f6c183f550904883e34f18f8e77dfa1c41852babc3d48f3e8) (hi := 0x29693d621473a7ad32c9665060) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 101) (n := 27) (k := 128) (x := 0x5ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d5178e1e914266148793e00de3448be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b3730b204e35fd56257213c9b1d0bd2f9342832c61169) (y := 0xf81e0f6c183f550904883e34f18f8e77dfa1c41852babc3d48f3e8) (z := 0xf81e0f6c183f550904883e34f18f8e77dfa1c41852babc3d48f3e85ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d5178e1e914266148793e00de3448be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b3730b204e35fd56257213c9b1d0bd2f9342832c61169) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 13) (n := 40) (k := 53) (x := 0x29693d621473a7ad32c9665060) (y := 0x70a7d716d261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac3) (z := 0x70a7d716d261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac329693d621473a7ad32c9665060) rfl rfl).trans ?_
  refine (packed_append_head (m := 53) (n := 40) (k := 93) (x := 0x70a7d716d261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac329693d621473a7ad32c9665060) (y := 0x6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66) (z := 0x6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66070a7d716d261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac329693d621473a7ad32c9665060) rfl rfl).trans ?_
  refine (packed_split_snd (m := 35) (n := 5) (k := 40) (x := 0x301ed3511a1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb) (lo := 0x1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb) (hi := 0x301ed3511a) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 93) (n := 35) (k := 128) (x := 0x6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66070a7d716d261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac329693d621473a7ad32c9665060) (y := 0x1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb) (z := 0x1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66070a7d716d261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac329693d621473a7ad32c9665060) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 5) (n := 40) (k := 45) (x := 0x301ed3511a) (y := 0x9d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca) (z := 0x9d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca301ed3511a) rfl rfl).trans ?_
  refine (packed_append_head (m := 45) (n := 40) (k := 85) (x := 0x9d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca301ed3511a) (y := 0x3f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2abede4f) (z := 0x3f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2abede4f09d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca301ed3511a) rfl rfl).trans ?_
  refine (packed_append_head (m := 85) (n := 40) (k := 125) (x := 0x3f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2abede4f09d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca301ed3511a) (y := 0xf38c8dc209548ee4553926f57433d984c1c7c9f54b4ed343ac5fb0f24ab8fcf30955916540b53e4) (z := 0xf38c8dc209548ee4553926f57433d984c1c7c9f54b4ed343ac5fb0f24ab8fcf30955916540b53e43f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2abede4f09d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca301ed3511a) rfl rfl).trans ?_
  refine (packed_split_snd (m := 3) (n := 37) (k := 40) (x := 0x4498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a529a38) (lo := 0x529a38) (hi := 0x4498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 125) (n := 3) (k := 128) (x := 0xf38c8dc209548ee4553926f57433d984c1c7c9f54b4ed343ac5fb0f24ab8fcf30955916540b53e43f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2abede4f09d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca301ed3511a) (y := 0x529a38) (z := 0x529a380f38c8dc209548ee4553926f57433d984c1c7c9f54b4ed343ac5fb0f24ab8fcf30955916540b53e43f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2abede4f09d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca301ed3511a) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 37) (n := 8) (k := 45) (x := 0x4498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a) (y := 0x2) (z := 0x24498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a) rfl rfl).trans ?_
  refine (packed_append_head (m := 45) (n := 40) (k := 85) (x := 0x24498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a) (y := 0x5759184012eed54957fd1ca91c696123236bedac7a23bcde66a4a79e5e9e26e61832b2e1077df650) (z := 0x5759184012eed54957fd1ca91c696123236bedac7a23bcde66a4a79e5e9e26e61832b2e1077df65000000000000000024498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a) rfl rfl).trans ?_
  refine (packed_append_head (m := 85) (n := 40) (k := 125) (x := 0x5759184012eed54957fd1ca91c696123236bedac7a23bcde66a4a79e5e9e26e61832b2e1077df65000000000000000024498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a) (y := 0x0) (z := 0x5759184012eed54957fd1ca91c696123236bedac7a23bcde66a4a79e5e9e26e61832b2e1077df65000000000000000024498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a) rfl rfl).trans ?_
  refine (packed_split_snd (m := 3) (n := 37) (k := 40) (x := 0x21ea899d07a1ccf7034debae196cdeaa5cd0a04b65bbd45f029a6a1e60b569a048dd306a59e02690) (lo := 0xe02690) (hi := 0x21ea899d07a1ccf7034debae196cdeaa5cd0a04b65bbd45f029a6a1e60b569a048dd306a59) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 125) (n := 3) (k := 128) (x := 0x5759184012eed54957fd1ca91c696123236bedac7a23bcde66a4a79e5e9e26e61832b2e1077df65000000000000000024498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a) (y := 0xe02690) (z := 0xe02690000000000000000000000000000000000000000000000000000000000000000000000000000000005759184012eed54957fd1ca91c696123236bedac7a23bcde66a4a79e5e9e26e61832b2e1077df65000000000000000024498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 37) (n := 40) (k := 77) (x := 0x21ea899d07a1ccf7034debae196cdeaa5cd0a04b65bbd45f029a6a1e60b569a048dd306a59) (y := 0x41d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a) (z := 0x41d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a21ea899d07a1ccf7034debae196cdeaa5cd0a04b65bbd45f029a6a1e60b569a048dd306a59) rfl rfl).trans ?_
  refine (packed_append_head (m := 77) (n := 40) (k := 117) (x := 0x41d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a21ea899d07a1ccf7034debae196cdeaa5cd0a04b65bbd45f029a6a1e60b569a048dd306a59) (y := 0x4420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f338ec518) (z := 0x4420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f338ec51841d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a21ea899d07a1ccf7034debae196cdeaa5cd0a04b65bbd45f029a6a1e60b569a048dd306a59) rfl rfl).trans ?_
  refine (packed_split_snd (m := 11) (n := 29) (k := 40) (x := 0x44775cb403d82eb749d122a829cb7a4f21211acf253007882845962335ec4f04288db4346ab9cee7) (lo := 0xec4f04288db4346ab9cee7) (hi := 0x44775cb403d82eb749d122a829cb7a4f21211acf253007882845962335) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 117) (n := 11) (k := 128) (x := 0x4420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f338ec51841d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a21ea899d07a1ccf7034debae196cdeaa5cd0a04b65bbd45f029a6a1e60b569a048dd306a59) (y := 0xec4f04288db4346ab9cee7) (z := 0xec4f04288db4346ab9cee74420388439a67b814c5a23ea1349d93b6d5a9c37724e3266021a16410cf8f8cf785f437f338ec51841d25e7a7eb4536c0b22c0c65124bf11688aa1a72b8b7cb5393a8cd90dc2810f0bcf5de84156000a21ea899d07a1ccf7034debae196cdeaa5cd0a04b65bbd45f029a6a1e60b569a048dd306a59) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 29) (n := 40) (k := 69) (x := 0x44775cb403d82eb749d122a829cb7a4f21211acf253007882845962335) (y := 0x1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b44) (z := 0x1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b4444775cb403d82eb749d122a829cb7a4f21211acf253007882845962335) rfl rfl).trans ?_
  refine (packed_append_head (m := 69) (n := 40) (k := 109) (x := 0x1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b4444775cb403d82eb749d122a829cb7a4f21211acf253007882845962335) (y := 0x140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f7ffc51676b71e2683b279e) (z := 0x140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f7ffc51676b71e2683b279e1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b4444775cb403d82eb749d122a829cb7a4f21211acf253007882845962335) rfl rfl).trans ?_
  refine (packed_split_snd (m := 19) (n := 21) (k := 40) (x := 0x2367156406f794b568900ea0583138f603c01c464aade215235d48c208c21ada1a6c14d006ceaf6a) (lo := 0xade215235d48c208c21ada1a6c14d006ceaf6a) (hi := 0x2367156406f794b568900ea0583138f603c01c464a) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 109) (n := 19) (k := 128) (x := 0x140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f7ffc51676b71e2683b279e1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b4444775cb403d82eb749d122a829cb7a4f21211acf253007882845962335) (y := 0xade215235d48c208c21ada1a6c14d006ceaf6a) (z := 0xade215235d48c208c21ada1a6c14d006ceaf6a140a243b30cbe3e82d52da544fa85cca58c73cc25cac72f525b46a256f7ffc51676b71e2683b279e1e86d46842f8cc7b2d413c361d34b12817c207340d35f1fc1d88955a7bc483c4245bbf7167ef1b4444775cb403d82eb749d122a829cb7a4f21211acf253007882845962335) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 21) (n := 40) (k := 61) (x := 0x2367156406f794b568900ea0583138f603c01c464a) (y := 0x765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a) (z := 0x765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a2367156406f794b568900ea0583138f603c01c464a) rfl rfl).trans ?_
  refine (packed_append_head (m := 61) (n := 40) (k := 101) (x := 0x765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a2367156406f794b568900ea0583138f603c01c464a) (y := 0x30b204e35fd56257213c9b1d0bd2f9342832c61169d63e2e1ba3c33a4f58703831f77ce3611027b0) (z := 0x30b204e35fd56257213c9b1d0bd2f9342832c61169d63e2e1ba3c33a4f58703831f77ce3611027b0765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a2367156406f794b568900ea0583138f603c01c464a) rfl rfl).trans ?_
  refine (packed_split_snd (m := 27) (n := 13) (k := 40) (x := 0x5178e1e914266148793e00de3448be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b37) (lo := 0x48be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b37) (hi := 0x5178e1e914266148793e00de34) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 101) (n := 27) (k := 128) (x := 0x30b204e35fd56257213c9b1d0bd2f9342832c61169d63e2e1ba3c33a4f58703831f77ce3611027b0765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a2367156406f794b568900ea0583138f603c01c464a) (y := 0x48be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b37) (z := 0x48be5e73b93f4f114dc2a02eba12471f4278c370f819615a2c9b3730b204e35fd56257213c9b1d0bd2f9342832c61169d63e2e1ba3c33a4f58703831f77ce3611027b0765dce9b773c73825eb4d250529a9a945f81b5945bef95403d977d654f9c44a24a8e69507aa7176a2367156406f794b568900ea0583138f603c01c464a) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 13) (n := 40) (k := 53) (x := 0x5178e1e914266148793e00de34) (y := 0x5ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d) (z := 0x5ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d5178e1e914266148793e00de34) rfl rfl).trans ?_
  refine (packed_append_head (m := 53) (n := 40) (k := 93) (x := 0x5ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d5178e1e914266148793e00de34) (y := 0x29693d621473a7ad32c9665060f81e0f6c183f550904883e34f18f8e77dfa1c41852babc3d48f3e8) (z := 0x29693d621473a7ad32c9665060f81e0f6c183f550904883e34f18f8e77dfa1c41852babc3d48f3e85ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d5178e1e914266148793e00de34) rfl rfl).trans ?_
  refine (packed_split_snd (m := 35) (n := 5) (k := 40) (x := 0x70a7d716d261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac3) (lo := 0x261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac3) (hi := 0x70a7d716d) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 93) (n := 35) (k := 128) (x := 0x29693d621473a7ad32c9665060f81e0f6c183f550904883e34f18f8e77dfa1c41852babc3d48f3e85ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d5178e1e914266148793e00de34) (y := 0x261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac3) (z := 0x261d81172fbe2c1c8e16ea3337c1534b05c3de7ff2fea715c610e048223e603c3f8ac329693d621473a7ad32c9665060f81e0f6c183f550904883e34f18f8e77dfa1c41852babc3d48f3e85ac0594b7113d180008d52d24ad42062578635cc453193d11c55fc3756da9c3e66611eec43c1c94d5178e1e914266148793e00de34) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 5) (n := 40) (k := 45) (x := 0x70a7d716d) (y := 0x6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66) (z := 0x6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66070a7d716d) rfl rfl).trans ?_
  refine (packed_append_head (m := 45) (n := 40) (k := 85) (x := 0x6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66070a7d716d) (y := 0x301ed3511a1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb) (z := 0x301ed3511a1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66070a7d716d) rfl rfl).trans ?_
  refine (packed_append_head (m := 85) (n := 40) (k := 125) (x := 0x301ed3511a1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66070a7d716d) (y := 0x9d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca) (z := 0x9d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca301ed3511a1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66070a7d716d) rfl rfl).trans ?_
  refine (packed_split_snd (m := 3) (n := 37) (k := 40) (x := 0x3f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2abede4f) (lo := 0xbede4f) (hi := 0x3f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2a) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 125) (n := 3) (k := 128) (x := 0x9d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca301ed3511a1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66070a7d716d) (y := 0xbede4f) (z := 0xbede4f09d2c9c461e90baf2d912e23467a48e30db154533e6fb5fa4942339c5b0e70881e1f4ea00f1ff5ca301ed3511a1b85f67ce27f4f276d64fe54f35fcb5a23232613c6276f7d903fdc19794c7c3e7657fb6a604a2b460a276b280b3a0d5fb654e10a5b6b1b4d4dbd2836d0c87c18d2f4d862e2345f4db70f66070a7d716d) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_head (m := 37) (n := 40) (k := 77) (x := 0x3f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2a) (y := 0xf38c8dc209548ee4553926f57433d984c1c7c9f54b4ed343ac5fb0f24ab8fcf30955916540b53e4) (z := 0xf38c8dc209548ee4553926f57433d984c1c7c9f54b4ed343ac5fb0f24ab8fcf30955916540b53e43f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2a) rfl rfl).trans ?_
  refine (packed_append_k (m := 77) (n := 40) (k := 117) (x := 0xf38c8dc209548ee4553926f57433d984c1c7c9f54b4ed343ac5fb0f24ab8fcf30955916540b53e43f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2a) (y := 0x4498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a529a38) (z := 0x4498464612b9d5005e257cd46ebf6c064927eac81ae291381532b5583a881a5f49851e922a529a380f38c8dc209548ee4553926f57433d984c1c7c9f54b4ed343ac5fb0f24ab8fcf30955916540b53e43f5c733b5afd174d4981ca8a21a9fb8613a3cd877f2d04c82f5146497e3a80312ffc92bd2a) rfl rfl).trans ?_
  rfl

def transferOffer : Offer where
  pay := transferPay
  env := transferEnv
  proof := V2Model.D1Route.Linked.transferProof.data
  claims := transferClaims
  order := transferOrd
  counters := ⟨fun _ => 0, 2⟩

def withdrawalOffer : Offer where
  pay := withdrawalPay
  env := withdrawalEnv
  proof := V2Model.D1Route.Linked.withdrawalProof.data
  claims := withdrawalClaims
  order := withdrawalOrd
  counters := ⟨fun _ => 0, 2⟩

def offers : Fin 2 → Offer
  | ⟨0, _⟩ => transferOffer
  | ⟨1, _⟩ => withdrawalOffer

theorem transfer_validate : Payment.validate transferPay = some transferPay.toStatement := by
  rw [Payment.validated]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · refine ⟨?_, ?_, by decide, ?_, fun h => by cases h⟩
    · intro h; have := congrFun h 0; revert this; decide
    · intro h; have := congrFun h 0; revert this; decide
    · constructor
      · intro h; exact absurd h (by decide)
      · intro h; have := congrFun h 0; revert this; decide
  · refine ⟨rfl, rfl, rfl, by decide, rfl, ?_⟩
    intro j hj hne
    have hcarry : Payment.carry transferPay.toStatement = 1 := by
      unfold Payment.carry; decide
    rw [hcarry] at hne ⊢
    unfold transferPay transferAfter transferFrontier
    dsimp only
    rw [ite_eq_right hne]
    have hbit : (1 : ℕ).testBit j = false ↔ j ≠ 0 := by
      constructor
      · intro hb h0; subst h0; exact absurd hb (by decide)
      · intro h0
        have hlt : 1 < 2 ^ j := by
          have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ j)
          omega
        exact Nat.testBit_lt_two_pow hlt
    by_cases hj0 : j = 0
    · subst hj0; rw [ite_eq_left (Or.inl (by decide))]
    · rw [ite_eq_left (Or.inr (hbit.mpr hj0))]
  · refine ⟨by decide, fun h => absurd h (by decide), ?_⟩
    intro j hj hbit
    have hj0 : j ≠ 0 := fun h0 => by subst h0; exact absurd hbit (by decide)
    unfold transferPay transferFrontier; dsimp only; rw [ite_eq_right hj0]
  · refine ⟨by decide, fun h => absurd h (by decide), ?_⟩
    intro j hj hbit
    have hj1 : j ≠ 1 := fun h1 => by subst h1; exact absurd hbit (by decide)
    unfold transferPay transferAfter; dsimp only; rw [ite_eq_right hj1]

theorem withdrawal_validate : Payment.validate withdrawalPay = some withdrawalPay.toStatement := by
  rw [Payment.validated]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · refine ⟨?_, ?_, by decide, ?_, fun _ => ⟨by decide, by decide, ?_⟩⟩
    · intro h; have := congrFun h 0; revert this; decide
    · intro h; have := congrFun h 0; revert this; decide
    · constructor
      · intro h; exact absurd h (by decide)
      · intro h; have := congrFun h 0; revert this; decide
    · intro h; have := congrFun h 0; revert this; decide
  · refine ⟨rfl, rfl, rfl, by decide, rfl, ?_⟩
    intro j hj hne
    have hcarry : Payment.carry withdrawalPay.toStatement = 1 := by
      unfold Payment.carry; decide
    rw [hcarry] at hne ⊢
    unfold withdrawalPay withdrawalAfter withdrawalFrontier
    dsimp only
    rw [ite_eq_right hne]
    have hbit : (1 : ℕ).testBit j = false ↔ j ≠ 0 := by
      constructor
      · intro hb h0; subst h0; exact absurd hb (by decide)
      · intro h0
        have hlt : 1 < 2 ^ j := by
          have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ j)
          omega
        exact Nat.testBit_lt_two_pow hlt
    by_cases hj0 : j = 0
    · subst hj0; rw [ite_eq_left (Or.inl (by decide))]
    · rw [ite_eq_left (Or.inr (hbit.mpr hj0))]
  · refine ⟨by decide, fun h => absurd h (by decide), ?_⟩
    intro j hj hbit
    have hj0 : j ≠ 0 := fun h0 => by subst h0; exact absurd hbit (by decide)
    unfold withdrawalPay withdrawalFrontier; dsimp only; rw [ite_eq_right hj0]
  · refine ⟨by decide, fun h => absurd h (by decide), ?_⟩
    intro j hj hbit
    have hj1 : j ≠ 1 := fun h1 => by subst h1; exact absurd hbit (by decide)
    unfold withdrawalPay withdrawalAfter; dsimp only; rw [ite_eq_right hj1]

theorem transfer_change_sentinel : V2Model.NonEmptySentinel transferPay.change := by
  change (1698500941 : M) ≠ 0; decide

theorem transfer_recipient_sentinel : V2Model.NonEmptySentinel transferPay.recipient := by
  change (878246822 : M) ≠ 0; decide

theorem withdrawal_change_sentinel : V2Model.NonEmptySentinel withdrawalPay.change := by
  change (477582924 : M) ≠ 0; decide

theorem offers_serials : (offers 0).pay.nullifier ≠ (offers 1).pay.nullifier := by
  intro h
  have h0 : (821423474 : M) = (2109873211 : M) := congrFun h 0
  revert h0; decide

theorem frameBytes_of_parts (x cl body : Bytes) (r n : ℕ) (tag : Bytes)
    (hs : shape r = some (tag, n))
    (hp : Sequential.pieces x cl r n = body)
    (hh : r ≤ 27 → slice x (recordOffset r) 5 = tag ++ le32 n)
    (hl : body.length = n)
    (hw : r ≠ 4 → if r = 33 then wordsOK (body.drop 32) 240 else wordsOK body n) :
    frameBytes x cl r = some ([0, (160 + r).toUInt8] ++ (tag ++ le32 n) ++ body) := by
  unfold frameBytes
  rw [hs]
  dsimp only [Option.bind_eq_bind, Option.bind_some]
  rw [hp, ite_eq_left ⟨hh, hl, hw⟩]

#print axioms transfer_publicBytes_eq
#print axioms withdrawal_publicBytes_eq
#print axioms transfer_validate
#print axioms withdrawal_validate
#print axioms offers_serials
end V2Model.D1Replay
