import model4.Offer
noncomputable section
namespace V2Model.Withdrawal
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict
open V2.Sound.RO.Exchange.Strict.Sequential
open V2.ZK3.Campaign.Seeded.Online.Wire (headerBytes)
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096
set_option maxHeartbeats 350000

theorem chronological {n : ℕ} (t : Log n) (i : Fin n) :
    entry t.data.reverse i = t.data[i.val]? := by
  rw [entry,List.head?_drop]
  apply List.getElem?_reverse'
  rw [t.size]
  omega

theorem orderOfReads (i : Fin 1287) : entry view.1 i = frozenLog.data[i.val]? :=
  chronological frozenLog i

theorem rootSlice (x : Blob 32) {n : ℕ} (y : Blob n) (rest : Bytes) :
    slice (headerBytes ++ (cat x y).data ++ rest) 16 32 = x.data := by
  have len : headerBytes.length = 16 := by decide
  change slice (headerBytes ++ (x.data ++ y.data) ++ rest) 16 32 = _
  rw [slice,List.append_assoc,← len,List.drop_left,List.append_assoc]
  exact (show ∀ (a b : Bytes) (n : ℕ), a.length = n → (a++b).take n = a from
    fun a b _ e => e ▸ List.take_left) x.data _ 32 x.size

theorem initialBinding :
    Strict.input view.1 (0 : Fin 1287) =
      header ++ Run.publicBytes pay envelope ++ slice proofBytes 16 32 := by
  have binding : slice proofBytes 16 32 = rootBytes.data := by
    unfold proofBytes packet
    rw [List.append_assoc]
    exact rootSlice rootBytes _ _
  rw [Strict.input,orderOfReads,binding]
  rfl

#print axioms initialBinding
#print axioms orderOfReads
end V2Model.Withdrawal
