import Priv.P12.Entries
namespace V2.ZK.Packed.Eval
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
theorem terminal : check 319 D.lhs dCell 136 8 = true := by decide +kernel
theorem initial : check 319 D.lhs dCell 0 8 = true := by decide +kernel
theorem helper : check 209 Helper.lhs (fun i j => (hPair i j).1) 100 8 = true := by decide +kernel
#print axioms terminal
#print axioms initial
#print axioms helper
end V2.ZK.Packed.Eval
