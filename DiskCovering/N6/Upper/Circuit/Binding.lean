module

public import DiskCovering.N6.Upper.Circuit.Signs

@[expose] public section

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace DiskCovering.N6.Upper.Circuit.UpperCircuit
open Root (a b exactRoot exactRoot_mem point1 point2 point5 pointA pointB pointC pointD)
open Geometry.Rod (orient)
open Geometry.Basic (cross vsub)
open Exact.Interval Root.RootCircuit Root.Derivatives.RootCircuit Root.Ranges.RootCircuit DiskCovering.N6.Upper.UpperInput
noncomputable section

theorem binding0 : u29 exactRoot = orient (vertices 0) (vertices 1) (vertices 2) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u5, u6, u11, u12, u21, u22, u23, u24, u25, u26, u27, u28, u29, hx2, hy2, vertices, point2,
    orient, cross, vsub, b, radius, Root.radius, Rat.cast_one, Rat.cast_zero]
  ring
theorem sign0 : 0 < orient (vertices 0) (vertices 1) (vertices 2) := by
  rw [← binding0]
  exact positive0 exactRoot exactRoot_mem

theorem binding1 : u32 exactRoot = orient (vertices 0) (vertices 7) (vertices 2) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u1, u5, u6, u11, u21, u23, u24, u25, u27, u28, u30, u31, u32, n1, hx2, hy2, vertices,
    pointB, point2, orient, cross, vsub, b, radius, Root.radius, Rat.cast_zero]
  ring
theorem sign1 : 0 < orient (vertices 0) (vertices 7) (vertices 2) := by
  rw [← binding1]
  exact positive1 exactRoot exactRoot_mem

theorem binding2 : u39 exactRoot = orient (vertices 7) (vertices 1) (vertices 2) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u1, u5, u6, u11, u12, u21, u23, u25, u33, u34, u35, u36, u37, u38, u39, n1, hx2, hy2,
    vertices, pointB, point2, orient, cross, vsub, b, radius, Root.radius, Rat.cast_one, Rat.cast_zero]
  ring
theorem sign2 : 0 < orient (vertices 7) (vertices 1) (vertices 2) := by
  rw [← binding2]
  exact positive2 exactRoot exactRoot_mem

theorem binding3 : u47 exactRoot = orient (vertices 5) (vertices 0) (vertices 4) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u3, u4, u11, u13, u21, u23, u40, u41, u42, u43, u44, u45, u46, u47, hx1, hy1, vertices,
    point1, orient, cross, vsub, a, radius, Root.radius, Rat.cast_zero]
  ring
theorem sign3 : 0 < orient (vertices 5) (vertices 0) (vertices 4) := by
  rw [← binding3]
  exact positive3 exactRoot exactRoot_mem

theorem binding4 : u50 exactRoot = orient (vertices 5) (vertices 6) (vertices 4) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u0, u3, u4, u11, u13, u14, u21, u23, u40, u42, u43, u45, u46, u48, u49, u50, n0, hx1, hy1,
    vertices, pointA, point1, orient, cross, vsub, a, radius, Root.radius, Rat.cast_zero]
  ring
theorem sign4 : 0 < orient (vertices 5) (vertices 6) (vertices 4) := by
  rw [← binding4]
  exact positive4 exactRoot exactRoot_mem

theorem binding5 : u57 exactRoot = orient (vertices 6) (vertices 0) (vertices 4) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u0, u3, u4, u11, u14, u21, u23, u43, u51, u52, u53, u54, u55, u56, u57, n0, hx1, hy1,
    vertices, pointA, point1, orient, cross, vsub, a, radius, Root.radius, Rat.cast_zero]
  ring
theorem sign5 : 0 < orient (vertices 6) (vertices 0) (vertices 4) := by
  rw [← binding5]
  exact positive5 exactRoot exactRoot_mem

theorem binding6 : u67 exactRoot = orient (vertices 3) (vertices 4) (vertices 0) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u3, u4, u9, u10, u11, u58, u59, u60, u61, u62, u63, u64, u65, u66, u67, hx1, hy1, hx5, hy5,
    vertices, point1, point5, orient, cross, vsub, a, radius, Root.radius, Rat.cast_zero]
  ring
theorem sign6 : 0 < orient (vertices 3) (vertices 4) (vertices 0) := by
  rw [← binding6]
  exact positive6 exactRoot exactRoot_mem

theorem binding7 : u73 exactRoot = orient (vertices 3) (vertices 9) (vertices 0) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u3, u4, u9, u10, u11, u15, u16, u17, u18, u19, u20, u58, u60, u62, u63, u68, u69, u70, u71,
    u72, u73, hx1, hy1, hx5, hy5, vertices, pointD, point5, orient, cross, vsub, a, radius, Root.radius,
    Rat.cast_ofNat, Rat.cast_zero, div_eq_mul_inv]
  ring
theorem sign7 : 0 < orient (vertices 3) (vertices 9) (vertices 0) := by
  rw [← binding7]
  exact positive7 exactRoot exactRoot_mem

theorem binding8 : u83 exactRoot = orient (vertices 9) (vertices 4) (vertices 0) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u3, u4, u9, u10, u11, u15, u16, u17, u18, u19, u20, u74, u75, u76, u77, u78, u79, u80, u81,
    u82, u83, hx1, hy1, hx5, hy5, vertices, pointD, point1, orient, cross, vsub, a, radius, Root.radius,
    Rat.cast_ofNat, Rat.cast_zero, div_eq_mul_inv]
  ring
theorem sign8 : 0 < orient (vertices 9) (vertices 4) (vertices 0) := by
  rw [← binding8]
  exact positive8 exactRoot exactRoot_mem

theorem binding9 : u89 exactRoot = orient (vertices 0) (vertices 2) (vertices 3) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u5, u6, u9, u10, u11, u21, u24, u25, u84, u85, u86, u87, u88, u89, hx2, hy2, hx5, hy5,
    vertices, point2, point5, orient, cross, vsub, a, b, radius, Root.radius, Rat.cast_zero]
  ring
theorem sign9 : 0 < orient (vertices 0) (vertices 2) (vertices 3) := by
  rw [← binding9]
  exact positive9 exactRoot exactRoot_mem

theorem binding10 : u95 exactRoot = orient (vertices 0) (vertices 2) (vertices 8) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u5, u6, u7, u8, u11, u21, u24, u25, u90, u91, u92, u93, u94, u95, hx2, hy2, hx4, hy4,
    vertices, pointC, point2, orient, cross, vsub, a, b, radius, Root.radius, Rat.cast_zero]
  ring
theorem sign10 : 0 < orient (vertices 0) (vertices 2) (vertices 8) := by
  rw [← binding10]
  exact positive10 exactRoot exactRoot_mem

theorem binding11 : u105 exactRoot = orient (vertices 2) (vertices 3) (vertices 8) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u5, u6, u7, u8, u9, u10, u96, u97, u98, u99, u100, u101, u102, u103, u104, u105, hx2, hy2,
    hx4, hy4, hx5, hy5, vertices, pointC, point2, point5, orient, cross, vsub, a, b, radius, Root.radius]
  ring
theorem sign11 : 0 < orient (vertices 2) (vertices 3) (vertices 8) := by
  rw [← binding11]
  exact positive11 exactRoot exactRoot_mem

theorem binding12 : u111 exactRoot = orient (vertices 3) (vertices 0) (vertices 8) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u7, u8, u9, u10, u11, u58, u60, u62, u63, u106, u107, u108, u109, u110, u111, hx4, hy4,
    hx5, hy5, vertices, pointC, point5, orient, cross, vsub, a, b, radius, Root.radius, Rat.cast_zero]
  ring
theorem sign12 : 0 < orient (vertices 3) (vertices 0) (vertices 8) := by
  rw [← binding12]
  exact positive12 exactRoot exactRoot_mem

theorem binding13 : u32 exactRoot = orient (vertices 0) (vertices 7) (vertices 2) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u1, u5, u6, u11, u21, u23, u24, u25, u27, u28, u30, u31, u32, n1, hx2, hy2, vertices,
    pointB, point2, orient, cross, vsub, b, radius, Root.radius, Rat.cast_zero]
  ring
theorem sign13 : 0 < orient (vertices 0) (vertices 7) (vertices 2) := by
  rw [← binding13]
  exact positive13 exactRoot exactRoot_mem

theorem binding14 : u95 exactRoot = orient (vertices 0) (vertices 2) (vertices 8) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u5, u6, u7, u8, u11, u21, u24, u25, u90, u91, u92, u93, u94, u95, hx2, hy2, hx4, hy4,
    vertices, pointC, point2, orient, cross, vsub, a, b, radius, Root.radius, Rat.cast_zero]
  ring
theorem sign14 : 0 < orient (vertices 0) (vertices 2) (vertices 8) := by
  rw [← binding14]
  exact positive14 exactRoot exactRoot_mem

theorem binding15 : u115 exactRoot = orient (vertices 0) (vertices 7) (vertices 8) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u1, u7, u8, u11, u21, u23, u30, u90, u91, u112, u113, u114, u115, n1, hx4, hy4, vertices,
    pointB, pointC, orient, cross, vsub, a, b, radius, Root.radius, Rat.cast_zero]
  ring
theorem sign15 : 0 < orient (vertices 0) (vertices 7) (vertices 8) := by
  rw [← binding15]
  exact positive15 exactRoot exactRoot_mem

theorem binding16 : u120 exactRoot = orient (vertices 7) (vertices 2) (vertices 8) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u1, u5, u6, u7, u8, u11, u21, u25, u33, u35, u91, u116, u117, u118, u119, u120, n1, hx2,
    hy2, hx4, hy4, vertices, pointB, pointC, point2, orient, cross, vsub, a, b, radius, Root.radius, Rat.cast_zero]
  ring
theorem sign16 : 0 < orient (vertices 7) (vertices 2) (vertices 8) := by
  rw [← binding16]
  exact positive16 exactRoot exactRoot_mem

theorem binding17 : u124 exactRoot = orient (vertices 0) (vertices 8) (vertices 3) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u7, u8, u9, u10, u11, u21, u84, u85, u90, u91, u121, u122, u123, u124, hx4, hy4, hx5, hy5,
    vertices, pointC, point5, orient, cross, vsub, a, b, radius, Root.radius, Rat.cast_zero]
  ring
theorem sign17 : 0 < orient (vertices 0) (vertices 8) (vertices 3) := by
  rw [← binding17]
  exact positive17 exactRoot exactRoot_mem

theorem binding18 : u130 exactRoot = orient (vertices 0) (vertices 3) (vertices 9) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u3, u4, u9, u10, u11, u15, u16, u17, u18, u19, u20, u21, u84, u85, u125, u126, u127, u128,
    u129, u130, hx1, hy1, hx5, hy5, vertices, pointD, point5, orient, cross, vsub, a, radius, Root.radius,
    Rat.cast_ofNat, Rat.cast_zero, div_eq_mul_inv]
  ring
theorem sign18 : 0 < orient (vertices 0) (vertices 3) (vertices 9) := by
  rw [← binding18]
  exact positive18 exactRoot exactRoot_mem

theorem binding19 : u134 exactRoot = orient (vertices 0) (vertices 8) (vertices 9) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u3, u4, u7, u8, u9, u10, u11, u15, u16, u17, u18, u19, u20, u21, u90, u91, u125, u126,
    u131, u132, u133, u134, hx1, hy1, hx4, hy4, hx5, hy5, vertices, pointC, pointD, orient, cross, vsub,
    a, b, radius, Root.radius, Rat.cast_ofNat, Rat.cast_zero, div_eq_mul_inv]
  ring
theorem sign19 : 0 < orient (vertices 0) (vertices 8) (vertices 9) := by
  rw [← binding19]
  exact positive19 exactRoot exactRoot_mem

theorem binding20 : u144 exactRoot = orient (vertices 8) (vertices 3) (vertices 9) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u3, u4, u7, u8, u9, u10, u15, u16, u17, u18, u19, u20, u135, u136, u137, u138, u139, u140,
    u141, u142, u143, u144, hx1, hy1, hx4, hy4, hx5, hy5, vertices, pointC, pointD, point5, orient,
    cross, vsub, a, b, radius, Root.radius, Rat.cast_ofNat, div_eq_mul_inv]
  ring
theorem sign20 : 0 < orient (vertices 8) (vertices 3) (vertices 9) := by
  rw [← binding20]
  exact positive20 exactRoot exactRoot_mem

theorem binding21 : u149 exactRoot = orient (vertices 0) (vertices 9) (vertices 4) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u3, u4, u9, u10, u11, u15, u16, u17, u18, u19, u20, u21, u43, u125, u126, u145, u146, u147,
    u148, u149, hx1, hy1, hx5, hy5, vertices, pointD, point1, orient, cross, vsub, a, radius, Root.radius,
    Rat.cast_ofNat, Rat.cast_zero, div_eq_mul_inv]
  ring
theorem sign21 : 0 < orient (vertices 0) (vertices 9) (vertices 4) := by
  rw [← binding21]
  exact positive21 exactRoot exactRoot_mem

theorem binding22 : u154 exactRoot = orient (vertices 0) (vertices 4) (vertices 6) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u0, u3, u4, u11, u14, u21, u23, u43, u145, u150, u151, u152, u153, u154, n0, hx1, hy1,
    vertices, pointA, point1, orient, cross, vsub, a, radius, Root.radius, Rat.cast_zero]
  ring
theorem sign22 : 0 < orient (vertices 0) (vertices 4) (vertices 6) := by
  rw [← binding22]
  exact positive22 exactRoot exactRoot_mem

theorem binding23 : u158 exactRoot = orient (vertices 0) (vertices 9) (vertices 6) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u0, u3, u4, u9, u10, u11, u14, u15, u16, u17, u18, u19, u20, u21, u23, u125, u126, u150,
    u155, u156, u157, u158, n0, hx1, hy1, hx5, hy5, vertices, pointA, pointD, orient, cross, vsub, a,
    radius, Root.radius, Rat.cast_ofNat, Rat.cast_zero, div_eq_mul_inv]
  ring
theorem sign23 : 0 < orient (vertices 0) (vertices 9) (vertices 6) := by
  rw [← binding23]
  exact positive23 exactRoot exactRoot_mem

theorem binding24 : u162 exactRoot = orient (vertices 9) (vertices 4) (vertices 6) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u0, u3, u4, u9, u10, u11, u14, u15, u16, u17, u18, u19, u20, u74, u75, u76, u77, u79, u80,
    u159, u160, u161, u162, n0, hx1, hy1, hx5, hy5, vertices, pointA, pointD, point1, orient, cross,
    vsub, a, radius, Root.radius, Rat.cast_ofNat, Rat.cast_zero, div_eq_mul_inv]
  ring
theorem sign24 : 0 < orient (vertices 9) (vertices 4) (vertices 6) := by
  rw [← binding24]
  exact positive24 exactRoot exactRoot_mem

theorem binding25 : u134 exactRoot = orient (vertices 0) (vertices 8) (vertices 9) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u3, u4, u7, u8, u9, u10, u11, u15, u16, u17, u18, u19, u20, u21, u90, u91, u125, u126,
    u131, u132, u133, u134, hx1, hy1, hx4, hy4, hx5, hy5, vertices, pointC, pointD, orient, cross, vsub,
    a, b, radius, Root.radius, Rat.cast_ofNat, Rat.cast_zero, div_eq_mul_inv]
  ring
theorem sign25 : 0 < orient (vertices 0) (vertices 8) (vertices 9) := by
  rw [← binding25]
  exact positive25 exactRoot exactRoot_mem

theorem binding26 : u158 exactRoot = orient (vertices 0) (vertices 9) (vertices 6) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u0, u3, u4, u9, u10, u11, u14, u15, u16, u17, u18, u19, u20, u21, u23, u125, u126, u150,
    u155, u156, u157, u158, n0, hx1, hy1, hx5, hy5, vertices, pointA, pointD, orient, cross, vsub, a,
    radius, Root.radius, Rat.cast_ofNat, Rat.cast_zero, div_eq_mul_inv]
  ring
theorem sign26 : 0 < orient (vertices 0) (vertices 9) (vertices 6) := by
  rw [← binding26]
  exact positive26 exactRoot exactRoot_mem

theorem binding27 : u166 exactRoot = orient (vertices 0) (vertices 8) (vertices 6) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u0, u7, u8, u11, u14, u21, u23, u90, u91, u150, u163, u164, u165, u166, n0, hx4, hy4,
    vertices, pointA, pointC, orient, cross, vsub, a, b, radius, Root.radius, Rat.cast_zero]
  ring
theorem sign27 : 0 < orient (vertices 0) (vertices 8) (vertices 6) := by
  rw [← binding27]
  exact positive27 exactRoot exactRoot_mem

theorem binding28 : u172 exactRoot = orient (vertices 8) (vertices 9) (vertices 6) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u0, u3, u4, u7, u8, u9, u10, u11, u14, u15, u16, u17, u18, u19, u20, u135, u137, u139,
    u140, u167, u168, u169, u170, u171, u172, n0, hx1, hy1, hx4, hy4, hx5, hy5, vertices, pointA,
    pointC, pointD, orient, cross, vsub, a, b, radius, Root.radius, Rat.cast_ofNat, Rat.cast_zero, div_eq_mul_inv]
  ring
theorem sign28 : 0 < orient (vertices 8) (vertices 9) (vertices 6) := by
  rw [← binding28]
  exact positive28 exactRoot exactRoot_mem

theorem binding29 : u178 exactRoot = orient (vertices 6) (vertices 7) (vertices 8) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u0, u1, u7, u8, u11, u14, u21, u23, u51, u91, u173, u174, u175, u176, u177, u178, n0, n1,
    hx4, hy4, vertices, pointA, pointB, pointC, orient, cross, vsub, a, b, radius, Root.radius, Rat.cast_zero]
  ring
theorem sign29 : 0 < orient (vertices 6) (vertices 7) (vertices 8) := by
  rw [← binding29]
  exact positive29 exactRoot exactRoot_mem

theorem binding30 : u180 exactRoot = orient (vertices 6) (vertices 0) (vertices 8) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u0, u7, u8, u11, u14, u21, u23, u51, u52, u91, u174, u176, u177, u179, u180, n0, hx4, hy4,
    vertices, pointA, pointC, orient, cross, vsub, a, b, radius, Root.radius, Rat.cast_zero]
  ring
theorem sign30 : 0 < orient (vertices 6) (vertices 0) (vertices 8) := by
  rw [← binding30]
  exact positive30 exactRoot exactRoot_mem

theorem binding31 : u115 exactRoot = orient (vertices 0) (vertices 7) (vertices 8) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u1, u7, u8, u11, u21, u23, u30, u90, u91, u112, u113, u114, u115, n1, hx4, hy4, vertices,
    pointB, pointC, orient, cross, vsub, a, b, radius, Root.radius, Rat.cast_zero]
  ring
theorem sign31 : 0 < orient (vertices 0) (vertices 7) (vertices 8) := by
  rw [← binding31]
  exact positive31 exactRoot exactRoot_mem

theorem binding32 : u29 exactRoot = orient (vertices 0) (vertices 1) (vertices 2) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u5, u6, u11, u12, u21, u22, u23, u24, u25, u26, u27, u28, u29, hx2, hy2, vertices, point2,
    orient, cross, vsub, b, radius, Root.radius, Rat.cast_one, Rat.cast_zero]
  ring
theorem sign32 : 0 < orient (vertices 0) (vertices 1) (vertices 2) := by
  rw [← binding32]
  exact positive32 exactRoot exactRoot_mem

theorem binding33 : u89 exactRoot = orient (vertices 0) (vertices 2) (vertices 3) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u5, u6, u9, u10, u11, u21, u24, u25, u84, u85, u86, u87, u88, u89, hx2, hy2, hx5, hy5,
    vertices, point2, point5, orient, cross, vsub, a, b, radius, Root.radius, Rat.cast_zero]
  ring
theorem sign33 : 0 < orient (vertices 0) (vertices 2) (vertices 3) := by
  rw [← binding33]
  exact positive33 exactRoot exactRoot_mem

theorem binding34 : u184 exactRoot = orient (vertices 0) (vertices 3) (vertices 4) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u3, u4, u9, u10, u11, u21, u43, u84, u85, u145, u181, u182, u183, u184, hx1, hy1, hx5, hy5,
    vertices, point1, point5, orient, cross, vsub, a, radius, Root.radius, Rat.cast_zero]
  ring
theorem sign34 : 0 < orient (vertices 0) (vertices 3) (vertices 4) := by
  rw [← binding34]
  exact positive34 exactRoot exactRoot_mem

theorem binding35 : u188 exactRoot = orient (vertices 0) (vertices 4) (vertices 5) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u3, u4, u11, u13, u21, u23, u43, u145, u151, u185, u186, u187, u188, hx1, hy1, vertices,
    point1, orient, cross, vsub, a, radius, Root.radius, Rat.cast_zero]
  ring
theorem sign35 : 0 < orient (vertices 0) (vertices 4) (vertices 5) := by
  rw [← binding35]
  exact positive35 exactRoot exactRoot_mem

theorem binding36 : u198 exactRoot = radius^2-sqDist slackWitness (pointA a) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u0, u2, u11, u14, u21, u51, u189, u190, u191, u192, u193, u194, u195, u196, u197, u198, n0,
    n2, slackWitness, pointA, sqDist, a, radius, Root.radius, Rat.cast_zero, pow_two, div_eq_mul_inv]
  ring
theorem sign36 : 0 < radius^2-sqDist slackWitness (pointA a) := by
  rw [← binding36]
  exact positive36 exactRoot exactRoot_mem

theorem binding37 : u205 exactRoot = radius^2-sqDist slackWitness (pointC a b radius) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u2, u7, u8, u135, u137, u189, u190, u191, u199, u200, u201, u202, u203, u204, u205, n2,
    hx4, hy4, slackWitness, pointC, sqDist, a, b, radius, Root.radius, pow_two, div_eq_mul_inv]
  ring
theorem sign37 : 0 < radius^2-sqDist slackWitness (pointC a b radius) := by
  rw [← binding37]
  exact positive37 exactRoot exactRoot_mem

theorem binding38 : u212 exactRoot = radius^2-sqDist slackWitness (pointD a radius) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u2, u3, u4, u9, u10, u15, u16, u17, u18, u19, u20, u74, u76, u189, u190, u191, u206, u207,
    u208, u209, u210, u211, u212, n2, hx1, hy1, hx5, hy5, slackWitness, pointD, sqDist, a, radius, Root.radius,
    Rat.cast_ofNat, pow_two, div_eq_mul_inv]
  ring
theorem sign38 : 0 < radius^2-sqDist slackWitness (pointD a radius) := by
  rw [← binding38]
  exact positive38 exactRoot exactRoot_mem

theorem binding39 : u218 exactRoot = radius^2-sqDist (-1,0) (pointA a) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u0, u2, u11, u13, u14, u21, u23, u51, u191, u213, u214, u215, u216, u217, u218, n0, n2,
    pointA, sqDist, a, radius, Root.radius, Rat.cast_zero, pow_two]
  ring
theorem sign39 : 0 < radius^2-sqDist (-1,0) (pointA a) := by
  rw [← binding39]
  exact positive39 exactRoot exactRoot_mem

theorem binding40 : u222 exactRoot = radius^2-sqDist (1,0) (pointB b) := by
  rcases coordinate_bindings exactRoot with ⟨hx1,hy1,hx2,hy2,hx4,hy4,hx5,hy5⟩
  simp only [u1, u2, u11, u12, u21, u23, u33, u34, u191, u215, u219, u220, u221, u222, n1, n2, pointB,
    sqDist, b, radius, Root.radius, Rat.cast_one, Rat.cast_zero, pow_two]
  ring
theorem sign40 : 0 < radius^2-sqDist (1,0) (pointB b) := by
  rw [← binding40]
  exact positive40 exactRoot exactRoot_mem

end
end DiskCovering.N6.Upper.Circuit.UpperCircuit
