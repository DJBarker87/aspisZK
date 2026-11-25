import EmptyRoots
import CoreReduce
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

theorem reduce_u62_return (x : U64) (z : M31)
    (h : aspis_core.field.M31.reduce_u62 x = ok z) : CanonM z := by
  obtain ⟨r, hr, hc⟩ := reduce_u64_canonical x
  simp only [aspis_core.field.M31.reduce_u62, hr, bind_ok] at h
  have he := Result.ok_injective h
  rwa [he] at hc

theorem parent_pow5_return (x z : M31)
    (h : aspis_statement.poseidon2.pow5 x = ok z) : CanonM z := by
  unfold aspis_statement.poseidon2.pow5 at h
  obtain ⟨a, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨b, _, h⟩ := bind_returns _ _ _ h
  exact field_mul_canonical _ _ _ h

theorem parent_internal_linear_lazy_return (a b : Array U32 16#usize) (ha : CanonArray a)
    (h : aspis_statement.poseidon2.internal_linear_lazy a = ok b) : CanonArray b := by
  unfold aspis_statement.poseidon2.internal_linear_lazy at h
  simp only [lift, bind_ok] at h
  obtain ⟨m, h0, h⟩ := bind_returns _ _ _ h
  obtain ⟨m1, h1, h⟩ := bind_returns _ _ _ h
  obtain ⟨m2, h2, h⟩ := bind_returns _ _ _ h
  obtain ⟨m3, h3, h⟩ := bind_returns _ _ _ h
  obtain ⟨m4, h4, h⟩ := bind_returns _ _ _ h
  obtain ⟨m5, h5, h⟩ := bind_returns _ _ _ h
  obtain ⟨m6, h6, h⟩ := bind_returns _ _ _ h
  obtain ⟨m7, h7, h⟩ := bind_returns _ _ _ h
  obtain ⟨m8, h8, h⟩ := bind_returns _ _ _ h
  obtain ⟨m9, h9, h⟩ := bind_returns _ _ _ h
  obtain ⟨m10, h10, h⟩ := bind_returns _ _ _ h
  obtain ⟨m11, h11, h⟩ := bind_returns _ _ _ h
  obtain ⟨m12, h12, h⟩ := bind_returns _ _ _ h
  obtain ⟨m13, h13, h⟩ := bind_returns _ _ _ h
  obtain ⟨m14, h14, h⟩ := bind_returns _ _ _ h
  obtain ⟨m15, h15, h⟩ := bind_returns _ _ _ h
  obtain ⟨m16, h16, h⟩ := bind_returns _ _ _ h
  have cm16 := reduce_u62_return _ m16 h16
  obtain ⟨state1, h17, h⟩ := bind_returns _ _ _ h
  have cstate1 := update_return_canonical _ _ ha _ _ cm16 h17
  obtain ⟨m17, h18, h⟩ := bind_returns _ _ _ h
  obtain ⟨i34, h19, h⟩ := bind_returns _ _ _ h
  obtain ⟨m18, h20, h⟩ := bind_returns _ _ _ h
  have cm18 := reduce_u62_return _ m18 h20
  obtain ⟨state2, h21, h⟩ := bind_returns _ _ _ h
  have cstate2 := update_return_canonical _ _ cstate1 _ _ cm18 h21
  obtain ⟨m19, h22, h⟩ := bind_returns _ _ _ h
  obtain ⟨i39, h23, h⟩ := bind_returns _ _ _ h
  obtain ⟨m20, h24, h⟩ := bind_returns _ _ _ h
  have cm20 := reduce_u62_return _ m20 h24
  obtain ⟨state3, h25, h⟩ := bind_returns _ _ _ h
  have cstate3 := update_return_canonical _ _ cstate2 _ _ cm20 h25
  obtain ⟨m21, h26, h⟩ := bind_returns _ _ _ h
  obtain ⟨i44, h27, h⟩ := bind_returns _ _ _ h
  obtain ⟨m22, h28, h⟩ := bind_returns _ _ _ h
  have cm22 := reduce_u62_return _ m22 h28
  obtain ⟨state4, h29, h⟩ := bind_returns _ _ _ h
  have cstate4 := update_return_canonical _ _ cstate3 _ _ cm22 h29
  obtain ⟨m23, h30, h⟩ := bind_returns _ _ _ h
  obtain ⟨i49, h31, h⟩ := bind_returns _ _ _ h
  obtain ⟨m24, h32, h⟩ := bind_returns _ _ _ h
  have cm24 := reduce_u62_return _ m24 h32
  obtain ⟨state5, h33, h⟩ := bind_returns _ _ _ h
  have cstate5 := update_return_canonical _ _ cstate4 _ _ cm24 h33
  obtain ⟨m25, h34, h⟩ := bind_returns _ _ _ h
  obtain ⟨i54, h35, h⟩ := bind_returns _ _ _ h
  obtain ⟨m26, h36, h⟩ := bind_returns _ _ _ h
  have cm26 := reduce_u62_return _ m26 h36
  obtain ⟨state6, h37, h⟩ := bind_returns _ _ _ h
  have cstate6 := update_return_canonical _ _ cstate5 _ _ cm26 h37
  obtain ⟨m27, h38, h⟩ := bind_returns _ _ _ h
  obtain ⟨i59, h39, h⟩ := bind_returns _ _ _ h
  obtain ⟨m28, h40, h⟩ := bind_returns _ _ _ h
  have cm28 := reduce_u62_return _ m28 h40
  obtain ⟨state7, h41, h⟩ := bind_returns _ _ _ h
  have cstate7 := update_return_canonical _ _ cstate6 _ _ cm28 h41
  obtain ⟨m29, h42, h⟩ := bind_returns _ _ _ h
  obtain ⟨i64, h43, h⟩ := bind_returns _ _ _ h
  obtain ⟨m30, h44, h⟩ := bind_returns _ _ _ h
  have cm30 := reduce_u62_return _ m30 h44
  obtain ⟨state8, h45, h⟩ := bind_returns _ _ _ h
  have cstate8 := update_return_canonical _ _ cstate7 _ _ cm30 h45
  obtain ⟨m31, h46, h⟩ := bind_returns _ _ _ h
  obtain ⟨i69, h47, h⟩ := bind_returns _ _ _ h
  obtain ⟨m32, h48, h⟩ := bind_returns _ _ _ h
  have cm32 := reduce_u62_return _ m32 h48
  obtain ⟨state9, h49, h⟩ := bind_returns _ _ _ h
  have cstate9 := update_return_canonical _ _ cstate8 _ _ cm32 h49
  obtain ⟨m33, h50, h⟩ := bind_returns _ _ _ h
  obtain ⟨i74, h51, h⟩ := bind_returns _ _ _ h
  obtain ⟨m34, h52, h⟩ := bind_returns _ _ _ h
  have cm34 := reduce_u62_return _ m34 h52
  obtain ⟨state10, h53, h⟩ := bind_returns _ _ _ h
  have cstate10 := update_return_canonical _ _ cstate9 _ _ cm34 h53
  obtain ⟨m35, h54, h⟩ := bind_returns _ _ _ h
  obtain ⟨i79, h55, h⟩ := bind_returns _ _ _ h
  obtain ⟨m36, h56, h⟩ := bind_returns _ _ _ h
  have cm36 := reduce_u62_return _ m36 h56
  obtain ⟨state11, h57, h⟩ := bind_returns _ _ _ h
  have cstate11 := update_return_canonical _ _ cstate10 _ _ cm36 h57
  obtain ⟨m37, h58, h⟩ := bind_returns _ _ _ h
  obtain ⟨i84, h59, h⟩ := bind_returns _ _ _ h
  obtain ⟨m38, h60, h⟩ := bind_returns _ _ _ h
  have cm38 := reduce_u62_return _ m38 h60
  obtain ⟨state12, h61, h⟩ := bind_returns _ _ _ h
  have cstate12 := update_return_canonical _ _ cstate11 _ _ cm38 h61
  obtain ⟨m39, h62, h⟩ := bind_returns _ _ _ h
  obtain ⟨i89, h63, h⟩ := bind_returns _ _ _ h
  obtain ⟨m40, h64, h⟩ := bind_returns _ _ _ h
  have cm40 := reduce_u62_return _ m40 h64
  obtain ⟨state13, h65, h⟩ := bind_returns _ _ _ h
  have cstate13 := update_return_canonical _ _ cstate12 _ _ cm40 h65
  obtain ⟨m41, h66, h⟩ := bind_returns _ _ _ h
  obtain ⟨i94, h67, h⟩ := bind_returns _ _ _ h
  obtain ⟨m42, h68, h⟩ := bind_returns _ _ _ h
  have cm42 := reduce_u62_return _ m42 h68
  obtain ⟨state14, h69, h⟩ := bind_returns _ _ _ h
  have cstate14 := update_return_canonical _ _ cstate13 _ _ cm42 h69
  obtain ⟨m43, h70, h⟩ := bind_returns _ _ _ h
  obtain ⟨i99, h71, h⟩ := bind_returns _ _ _ h
  obtain ⟨m44, h72, h⟩ := bind_returns _ _ _ h
  have cm44 := reduce_u62_return _ m44 h72
  obtain ⟨state15, h73, h⟩ := bind_returns _ _ _ h
  have cstate15 := update_return_canonical _ _ cstate14 _ _ cm44 h73
  obtain ⟨m45, h74, h⟩ := bind_returns _ _ _ h
  obtain ⟨i104, h75, h⟩ := bind_returns _ _ _ h
  obtain ⟨m46, h76, h⟩ := bind_returns _ _ _ h
  have cm46 := reduce_u62_return _ m46 h76
  exact update_return_canonical _ _ cstate15 _ _ cm46 h

theorem parent_external_linear_lazy_return (a b : Array U32 16#usize) (ha : CanonArray a)
    (h : aspis_statement.poseidon2.external_linear_lazy a = ok b) : CanonArray b := by
  unfold aspis_statement.poseidon2.external_linear_lazy at h
  simp only [lift, bind_ok] at h
  obtain ⟨m, h0, h⟩ := bind_returns _ _ _ h
  obtain ⟨m1, h1, h⟩ := bind_returns _ _ _ h
  obtain ⟨m2, h2, h⟩ := bind_returns _ _ _ h
  obtain ⟨m3, h3, h⟩ := bind_returns _ _ _ h
  obtain ⟨r0, h4, h⟩ := bind_returns _ _ _ h
  obtain ⟨m4, h5, h⟩ := bind_returns _ _ _ h
  obtain ⟨m5, h6, h⟩ := bind_returns _ _ _ h
  obtain ⟨m6, h7, h⟩ := bind_returns _ _ _ h
  obtain ⟨m7, h8, h⟩ := bind_returns _ _ _ h
  obtain ⟨r1, h9, h⟩ := bind_returns _ _ _ h
  obtain ⟨m8, h10, h⟩ := bind_returns _ _ _ h
  obtain ⟨m9, h11, h⟩ := bind_returns _ _ _ h
  obtain ⟨m10, h12, h⟩ := bind_returns _ _ _ h
  obtain ⟨m11, h13, h⟩ := bind_returns _ _ _ h
  obtain ⟨r2, h14, h⟩ := bind_returns _ _ _ h
  obtain ⟨m12, h15, h⟩ := bind_returns _ _ _ h
  obtain ⟨m13, h16, h⟩ := bind_returns _ _ _ h
  obtain ⟨m14, h17, h⟩ := bind_returns _ _ _ h
  obtain ⟨m15, h18, h⟩ := bind_returns _ _ _ h
  obtain ⟨r3, h19, h⟩ := bind_returns _ _ _ h
  obtain ⟨m16, h20, h⟩ := bind_returns _ _ _ h
  obtain ⟨m17, h21, h⟩ := bind_returns _ _ _ h
  obtain ⟨m18, h22, h⟩ := bind_returns _ _ _ h
  obtain ⟨m19, h23, h⟩ := bind_returns _ _ _ h
  obtain ⟨m20, h24, h⟩ := bind_returns _ _ _ h
  obtain ⟨m21, h25, h⟩ := bind_returns _ _ _ h
  obtain ⟨m22, h26, h⟩ := bind_returns _ _ _ h
  obtain ⟨m23, h27, h⟩ := bind_returns _ _ _ h
  obtain ⟨m24, h28, h⟩ := bind_returns _ _ _ h
  obtain ⟨m25, h29, h⟩ := bind_returns _ _ _ h
  obtain ⟨m26, h30, h⟩ := bind_returns _ _ _ h
  obtain ⟨m27, h31, h⟩ := bind_returns _ _ _ h
  obtain ⟨m28, h32, h⟩ := bind_returns _ _ _ h
  obtain ⟨m29, h33, h⟩ := bind_returns _ _ _ h
  obtain ⟨m30, h34, h⟩ := bind_returns _ _ _ h
  obtain ⟨m31, h35, h⟩ := bind_returns _ _ _ h
  obtain ⟨m32, h36, h⟩ := bind_returns _ _ _ h
  have cm32 := reduce_u62_return _ m32 h36
  obtain ⟨state1, h37, h⟩ := bind_returns _ _ _ h
  have cstate1 := update_return_canonical _ _ ha _ _ cm32 h37
  obtain ⟨m33, h38, h⟩ := bind_returns _ _ _ h
  have cm33 := reduce_u62_return _ m33 h38
  obtain ⟨state2, h39, h⟩ := bind_returns _ _ _ h
  have cstate2 := update_return_canonical _ _ cstate1 _ _ cm33 h39
  obtain ⟨m34, h40, h⟩ := bind_returns _ _ _ h
  have cm34 := reduce_u62_return _ m34 h40
  obtain ⟨state3, h41, h⟩ := bind_returns _ _ _ h
  have cstate3 := update_return_canonical _ _ cstate2 _ _ cm34 h41
  obtain ⟨m35, h42, h⟩ := bind_returns _ _ _ h
  have cm35 := reduce_u62_return _ m35 h42
  obtain ⟨state4, h43, h⟩ := bind_returns _ _ _ h
  have cstate4 := update_return_canonical _ _ cstate3 _ _ cm35 h43
  obtain ⟨m36, h44, h⟩ := bind_returns _ _ _ h
  have cm36 := reduce_u62_return _ m36 h44
  obtain ⟨state5, h45, h⟩ := bind_returns _ _ _ h
  have cstate5 := update_return_canonical _ _ cstate4 _ _ cm36 h45
  obtain ⟨m37, h46, h⟩ := bind_returns _ _ _ h
  have cm37 := reduce_u62_return _ m37 h46
  obtain ⟨state6, h47, h⟩ := bind_returns _ _ _ h
  have cstate6 := update_return_canonical _ _ cstate5 _ _ cm37 h47
  obtain ⟨m38, h48, h⟩ := bind_returns _ _ _ h
  have cm38 := reduce_u62_return _ m38 h48
  obtain ⟨state7, h49, h⟩ := bind_returns _ _ _ h
  have cstate7 := update_return_canonical _ _ cstate6 _ _ cm38 h49
  obtain ⟨m39, h50, h⟩ := bind_returns _ _ _ h
  have cm39 := reduce_u62_return _ m39 h50
  obtain ⟨state8, h51, h⟩ := bind_returns _ _ _ h
  have cstate8 := update_return_canonical _ _ cstate7 _ _ cm39 h51
  obtain ⟨m40, h52, h⟩ := bind_returns _ _ _ h
  have cm40 := reduce_u62_return _ m40 h52
  obtain ⟨state9, h53, h⟩ := bind_returns _ _ _ h
  have cstate9 := update_return_canonical _ _ cstate8 _ _ cm40 h53
  obtain ⟨m41, h54, h⟩ := bind_returns _ _ _ h
  have cm41 := reduce_u62_return _ m41 h54
  obtain ⟨state10, h55, h⟩ := bind_returns _ _ _ h
  have cstate10 := update_return_canonical _ _ cstate9 _ _ cm41 h55
  obtain ⟨m42, h56, h⟩ := bind_returns _ _ _ h
  have cm42 := reduce_u62_return _ m42 h56
  obtain ⟨state11, h57, h⟩ := bind_returns _ _ _ h
  have cstate11 := update_return_canonical _ _ cstate10 _ _ cm42 h57
  obtain ⟨m43, h58, h⟩ := bind_returns _ _ _ h
  have cm43 := reduce_u62_return _ m43 h58
  obtain ⟨state12, h59, h⟩ := bind_returns _ _ _ h
  have cstate12 := update_return_canonical _ _ cstate11 _ _ cm43 h59
  obtain ⟨m44, h60, h⟩ := bind_returns _ _ _ h
  have cm44 := reduce_u62_return _ m44 h60
  obtain ⟨state13, h61, h⟩ := bind_returns _ _ _ h
  have cstate13 := update_return_canonical _ _ cstate12 _ _ cm44 h61
  obtain ⟨m45, h62, h⟩ := bind_returns _ _ _ h
  have cm45 := reduce_u62_return _ m45 h62
  obtain ⟨state14, h63, h⟩ := bind_returns _ _ _ h
  have cstate14 := update_return_canonical _ _ cstate13 _ _ cm45 h63
  obtain ⟨m46, h64, h⟩ := bind_returns _ _ _ h
  have cm46 := reduce_u62_return _ m46 h64
  obtain ⟨state15, h65, h⟩ := bind_returns _ _ _ h
  have cstate15 := update_return_canonical _ _ cstate14 _ _ cm46 h65
  obtain ⟨m47, h66, h⟩ := bind_returns _ _ _ h
  have cm47 := reduce_u62_return _ m47 h66
  exact update_return_canonical _ _ cstate15 _ _ cm47 h

#print axioms reduce_u62_return
#print axioms parent_pow5_return
#print axioms parent_internal_linear_lazy_return
#print axioms parent_external_linear_lazy_return
end I1
