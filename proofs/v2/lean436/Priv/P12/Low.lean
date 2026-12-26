import Priv.P12.Fast

namespace V2.ZK.Packed.Eval
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem LowTo8 : check 209 Helper.lhs (fun i j => (fastH i j).1) 0 8 = true := by decide +kernel
theorem LowAt8 : check 209 Helper.lhs (fun i j => (fastH i j).1) 8 32 = true := by decide +kernel
theorem LowTo40 : check 209 Helper.lhs (fun i j => (fastH i j).1) 0 40 = true :=
  append 209 Helper.lhs (fun i j => (fastH i j).1) 8 32 LowTo8 LowAt8
theorem LowAt40 : check 209 Helper.lhs (fun i j => (fastH i j).1) 40 33 = true := by decide +kernel
theorem LowTo73 : check 209 Helper.lhs (fun i j => (fastH i j).1) 0 73 = true :=
  append 209 Helper.lhs (fun i j => (fastH i j).1) 40 33 LowTo40 LowAt40
theorem LowAt73 : check 209 Helper.lhs (fun i j => (fastH i j).1) 73 27 = true := by decide +kernel
theorem LowTo100 : check 209 Helper.lhs (fun i j => (fastH i j).1) 0 100 = true :=
  append 209 Helper.lhs (fun i j => (fastH i j).1) 73 27 LowTo73 LowAt73
theorem LowAt100 : check 209 Helper.lhs (fun i j => (fastH i j).1) 100 8 = true := by rw [fastH_eq]; exact helper
theorem LowTo108 : check 209 Helper.lhs (fun i j => (fastH i j).1) 0 108 = true :=
  append 209 Helper.lhs (fun i j => (fastH i j).1) 100 8 LowTo100 LowAt100
theorem LowAt108 : check 209 Helper.lhs (fun i j => (fastH i j).1) 108 2 = true := by decide +kernel
theorem LowTo110 : check 209 Helper.lhs (fun i j => (fastH i j).1) 0 110 = true :=
  append 209 Helper.lhs (fun i j => (fastH i j).1) 108 2 LowTo108 LowAt108
theorem LowAt110 : check 209 Helper.lhs (fun i j => (fastH i j).1) 110 2 = true := by decide +kernel
theorem LowTo112 : check 209 Helper.lhs (fun i j => (fastH i j).1) 0 112 = true :=
  append 209 Helper.lhs (fun i j => (fastH i j).1) 110 2 LowTo110 LowAt110
theorem LowAt112 : check 209 Helper.lhs (fun i j => (fastH i j).1) 112 2 = true := by decide +kernel
theorem LowTo114 : check 209 Helper.lhs (fun i j => (fastH i j).1) 0 114 = true :=
  append 209 Helper.lhs (fun i j => (fastH i j).1) 112 2 LowTo112 LowAt112
theorem LowAt114 : check 209 Helper.lhs (fun i j => (fastH i j).1) 114 26 = true := by decide +kernel
theorem LowTo140 : check 209 Helper.lhs (fun i j => (fastH i j).1) 0 140 = true :=
  append 209 Helper.lhs (fun i j => (fastH i j).1) 114 26 LowTo114 LowAt114
theorem LowAt140 : check 209 Helper.lhs (fun i j => (fastH i j).1) 140 20 = true := by decide +kernel
theorem LowTo160 : check 209 Helper.lhs (fun i j => (fastH i j).1) 0 160 = true :=
  append 209 Helper.lhs (fun i j => (fastH i j).1) 140 20 LowTo140 LowAt140
theorem LowAt160 : check 209 Helper.lhs (fun i j => (fastH i j).1) 160 2 = true := by decide +kernel
theorem LowTo162 : check 209 Helper.lhs (fun i j => (fastH i j).1) 0 162 = true :=
  append 209 Helper.lhs (fun i j => (fastH i j).1) 160 2 LowTo160 LowAt160
theorem LowAt162 : check 209 Helper.lhs (fun i j => (fastH i j).1) 162 2 = true := by decide +kernel
theorem LowTo164 : check 209 Helper.lhs (fun i j => (fastH i j).1) 0 164 = true :=
  append 209 Helper.lhs (fun i j => (fastH i j).1) 162 2 LowTo162 LowAt162
theorem LowAt164 : check 209 Helper.lhs (fun i j => (fastH i j).1) 164 2 = true := by decide +kernel
theorem LowTo166 : check 209 Helper.lhs (fun i j => (fastH i j).1) 0 166 = true :=
  append 209 Helper.lhs (fun i j => (fastH i j).1) 164 2 LowTo164 LowAt164
theorem LowAt166 : check 209 Helper.lhs (fun i j => (fastH i j).1) 166 2 = true := by decide +kernel
theorem LowTo168 : check 209 Helper.lhs (fun i j => (fastH i j).1) 0 168 = true :=
  append 209 Helper.lhs (fun i j => (fastH i j).1) 166 2 LowTo166 LowAt166
theorem LowAt168 : check 209 Helper.lhs (fun i j => (fastH i j).1) 168 2 = true := by decide +kernel
theorem LowTo170 : check 209 Helper.lhs (fun i j => (fastH i j).1) 0 170 = true :=
  append 209 Helper.lhs (fun i j => (fastH i j).1) 168 2 LowTo168 LowAt168
theorem LowAt170 : check 209 Helper.lhs (fun i j => (fastH i j).1) 170 20 = true := by decide +kernel
theorem LowTo190 : check 209 Helper.lhs (fun i j => (fastH i j).1) 0 190 = true :=
  append 209 Helper.lhs (fun i j => (fastH i j).1) 170 20 LowTo170 LowAt170
theorem LowAt190 : check 209 Helper.lhs (fun i j => (fastH i j).1) 190 19 = true := by decide +kernel
theorem LowTo209 : check 209 Helper.lhs (fun i j => (fastH i j).1) 0 209 = true :=
  append 209 Helper.lhs (fun i j => (fastH i j).1) 190 19 LowTo190 LowAt190

#print axioms LowTo209
end V2.ZK.Packed.Eval
