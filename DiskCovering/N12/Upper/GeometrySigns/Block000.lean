module

public import DiskCovering.N12.Upper.Input
public import DiskCovering.N12.Upper.GeometryRanges.Block007

@[expose] public section

set_option maxHeartbeats 1000000

namespace DiskCovering.N12.Upper.GeometrySigns.GeometryBounds
open GeometryRanges.GeometryBounds (range104 range105 range145 range149 range164 range167 range177 range184 range202 range212 range218 range220 range225 range226 range237 range241 range243 range245 range251 range254 range54 range70 range74 range80)
open Root (Params RootBox activeWitnesses anchors centersAt)
open DiskCovering.N12.Upper.GeometryBounds (b104 b105 b145 b149 b164 b167 b177 b184 b202 b212 b218 b220 b225 b226 b237 b241 b243 b245 b251 b254 b54 b70 b74 b80 f1 f10 f100 f101 f102 f103 f104 f105 f106 f107 f108 f109 f11 f110 f111 f112 f113 f114 f115 f116 f117 f118 f119 f12 f120 f121 f122 f123 f124 f125 f126 f127 f128 f129 f13 f130 f131 f132 f133 f134 f135 f136 f137 f138 f139 f14 f140 f141 f142 f143 f144 f145 f146 f147 f148 f149 f15 f150 f151 f152 f153 f154 f155 f156 f157 f158 f159 f16 f160 f161 f162 f163 f164 f165 f166 f167 f168 f169 f17 f170 f171 f172 f173 f174 f175 f176 f177 f178 f179 f18 f180 f181 f182 f183 f184 f185 f186 f187 f188 f189 f19 f190 f191 f192 f193 f194 f195 f196 f197 f198 f199 f2 f20 f200 f201 f202 f203 f204 f205 f206 f207 f208 f209 f21 f210 f211 f212 f213 f214 f215 f216 f217 f218 f219 f22 f220 f221 f222 f223 f224 f225 f226 f227 f228 f229 f23 f230 f231 f232 f233 f234 f235 f236 f237 f238 f239 f24 f240 f241 f242 f243 f244 f245 f246 f247 f248 f249 f25 f250 f251 f252 f253 f254 f26 f27 f28 f29 f3 f30 f31 f32 f33 f34 f35 f36 f37 f38 f39 f4 f40 f41 f42 f43 f44 f45 f46 f47 f48 f49 f5 f50 f51 f52 f53 f54 f55 f56 f57 f58 f59 f6 f60 f61 f62 f63 f64 f65 f66 f67 f68 f69 f7 f70 f71 f72 f73 f74 f75 f76 f77 f78 f79 f8 f80 f81 f82 f83 f84 f85 f86 f87 f88 f89 f9 f90 f91 f92 f93 f94 f95 f96 f97 f98 f99)
open Geometry.Rod (orient)
open Geometry.Basic (cross vsub)
open Exact.Interval
noncomputable section

attribute [local simp] Exact.Certificate.vecCons_eq_fastVecCons Exact.Certificate.fastVecCons

theorem mesh_0_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 12) (vertices x 21) (vertices x 20) := by
  have hp : (0 : ℝ) < (b54.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b54.lo by decide +kernel)
  have h := hp.trans_le (range54 x hx).1
  have he : f54 x = orient (vertices x 12) (vertices x 21) (vertices x 20) := by
    simp only [f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_0_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 12) (vertices x 21) (vertices x 0) := by
  have hp : (0 : ℝ) < (b70.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b70.lo by decide +kernel)
  have h := hp.trans_le (range70 x hx).1
  have he : f70 x = orient (vertices x 12) (vertices x 21) (vertices x 0) := by
    simp only [f70, f69, f68, f67, f66, f65, f64, f63, f62, f61, f60, f59, f58, f57, f56, f55, f35, f19, f6, f5, f4, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_0_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 21) (vertices x 20) (vertices x 0) := by
  have hp : (0 : ℝ) < (b74.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b74.lo by decide +kernel)
  have h := hp.trans_le (range74 x hx).1
  have he : f74 x = orient (vertices x 21) (vertices x 20) (vertices x 0) := by
    simp only [f74, f73, f72, f71, f67, f66, f65, f60, f59, f58, f57, f56, f55, f35, f19, f6, f5, f4, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_0_3 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 20) (vertices x 12) (vertices x 0) := by
  have hp : (0 : ℝ) < (b80.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b80.lo by decide +kernel)
  have h := hp.trans_le (range80 x hx).1
  have he : f80 x = orient (vertices x 20) (vertices x 12) (vertices x 0) := by
    simp only [f80, f79, f78, f77, f76, f75, f71, f66, f65, f63, f62, f61, f60, f59, f57, f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_1_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 12) (vertices x 13) (vertices x 21) := by
  have hp : (0 : ℝ) < (b104.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b104.lo by decide +kernel)
  have h := hp.trans_le (range104 x hx).1
  have he : f104 x = orient (vertices x 12) (vertices x 13) (vertices x 21) := by
    simp only [f104, f103, f102, f101, f100, f99, f98, f97, f96, f95, f94, f93, f92, f91, f90, f89, f88, f87, f86, f85, f84, f83, f82, f81, f24, f16, f11, f7, f6, f5, f4]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_1_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 12) (vertices x 13) (vertices x 1) := by
  have hp : (0 : ℝ) < (b145.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b145.lo by decide +kernel)
  have h := hp.trans_le (range145 x hx).1
  have he : f145 x = orient (vertices x 12) (vertices x 13) (vertices x 1) := by
    simp only [f145, f144, f143, f142, f141, f140, f139, f138, f137, f136, f135, f134, f133, f132, f131, f130, f129, f128, f127, f126, f125, f124, f123, f122, f121, f120, f119, f118, f117, f116, f115, f114, f113, f112, f111, f110, f109, f108, f107, f106, f105, f104, f103, f102, f101, f100, f99, f98, f97, f96, f95, f94, f93, f92, f91, f90, f89, f88, f87, f86, f85, f84, f83, f82, f81, f24, f16, f11, f7, f6, f5, f4, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_1_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 13) (vertices x 21) (vertices x 1) := by
  have hp : (0 : ℝ) < (b149.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b149.lo by decide +kernel)
  have h := hp.trans_le (range149 x hx).1
  have he : f149 x = orient (vertices x 13) (vertices x 21) (vertices x 1) := by
    simp only [f149, f148, f147, f146, f108, f107, f105, f6, f5, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_1_3 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 21) (vertices x 12) (vertices x 1) := by
  have hp : (0 : ℝ) < (b164.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b164.lo by decide +kernel)
  have h := hp.trans_le (range164 x hx).1
  have he : f164 x = orient (vertices x 21) (vertices x 12) (vertices x 1) := by
    simp only [f164, f163, f162, f161, f160, f159, f158, f157, f156, f155, f154, f153, f152, f151, f150, f134, f133, f131, f130, f128, f127, f125, f124, f122, f121, f119, f118, f117, f116, f114, f113, f111, f110, f105, f95, f86, f82, f11, f6, f5, f4, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_2_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 13) (vertices x 14) (vertices x 21) := by
  have hp : (0 : ℝ) < (b167.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b167.lo by decide +kernel)
  have h := hp.trans_le (range167 x hx).1
  have he : f167 x = orient (vertices x 13) (vertices x 14) (vertices x 21) := by
    simp only [f167, f166, f165, f91, f90, f35, f16, f6, f5, f4]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_2_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 13) (vertices x 14) (vertices x 2) := by
  have hp : (0 : ℝ) < (b177.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b177.lo by decide +kernel)
  have h := hp.trans_le (range177 x hx).1
  have he : f177 x = orient (vertices x 13) (vertices x 14) (vertices x 2) := by
    simp only [f177, f176, f175, f174, f173, f172, f171, f170, f169, f168, f167, f166, f165, f128, f127, f125, f124, f116, f114, f113, f111, f110, f109, f108, f107, f106, f105, f91, f90, f88, f35, f16, f6, f5, f4, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_2_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 14) (vertices x 21) (vertices x 2) := by
  have hp : (0 : ℝ) < (b184.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b184.lo by decide +kernel)
  have h := hp.trans_le (range184 x hx).1
  have he : f184 x = orient (vertices x 14) (vertices x 21) (vertices x 2) := by
    simp only [f184, f183, f182, f181, f180, f179, f178, f146, f128, f127, f125, f124, f116, f114, f113, f111, f110, f105, f6, f5, f4, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_2_3 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 21) (vertices x 13) (vertices x 2) := by
  have hp : (0 : ℝ) < (b149.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b149.lo by decide +kernel)
  have h := hp.trans_le (range149 x hx).1
  have he : f149 x = orient (vertices x 21) (vertices x 13) (vertices x 2) := by
    simp only [f149, f148, f147, f146, f108, f107, f105, f6, f5, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_3_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 14) (vertices x 15) (vertices x 21) := by
  have hp : (0 : ℝ) < (b54.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b54.lo by decide +kernel)
  have h := hp.trans_le (range54 x hx).1
  have he : f54 x = orient (vertices x 14) (vertices x 15) (vertices x 21) := by
    simp only [f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_3_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 14) (vertices x 15) (vertices x 3) := by
  have hp : (0 : ℝ) < (b202.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b202.lo by decide +kernel)
  have h := hp.trans_le (range202 x hx).1
  have he : f202 x = orient (vertices x 14) (vertices x 15) (vertices x 3) := by
    simp only [f202, f201, f200, f199, f198, f197, f196, f195, f194, f193, f192, f191, f190, f189, f188, f187, f186, f185, f92, f88, f86, f66, f65, f63, f62, f60, f59, f57, f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_3_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 15) (vertices x 21) (vertices x 3) := by
  have hp : (0 : ℝ) < (b212.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b212.lo by decide +kernel)
  have h := hp.trans_le (range212 x hx).1
  have he : f212 x = orient (vertices x 15) (vertices x 21) (vertices x 3) := by
    simp only [f212, f211, f210, f209, f208, f207, f206, f205, f204, f203, f195, f194, f190, f188, f187, f88, f86, f66, f65, f63, f62, f60, f59, f57, f56, f55, f11, f6, f5, f4, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_3_3 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 21) (vertices x 14) (vertices x 3) := by
  have hp : (0 : ℝ) < (b70.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b70.lo by decide +kernel)
  have h := hp.trans_le (range70 x hx).1
  have he : f70 x = orient (vertices x 21) (vertices x 14) (vertices x 3) := by
    simp only [f70, f69, f68, f67, f66, f65, f64, f63, f62, f61, f60, f59, f58, f57, f56, f55, f35, f19, f6, f5, f4, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_4_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 15) (vertices x 16) (vertices x 21) := by
  have hp : (0 : ℝ) < (b167.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b167.lo by decide +kernel)
  have h := hp.trans_le (range167 x hx).1
  have he : f167 x = orient (vertices x 15) (vertices x 16) (vertices x 21) := by
    simp only [f167, f166, f165, f91, f90, f35, f16, f6, f5, f4]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_4_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 15) (vertices x 16) (vertices x 4) := by
  have hp : (0 : ℝ) < (b218.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b218.lo by decide +kernel)
  have h := hp.trans_le (range218 x hx).1
  have he : f218 x = orient (vertices x 15) (vertices x 16) (vertices x 4) := by
    simp only [f218, f217, f216, f215, f214, f213, f171, f170, f169, f168, f167, f166, f165, f128, f127, f125, f124, f116, f114, f113, f111, f110, f105, f91, f90, f88, f71, f35, f16, f6, f5, f4, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_4_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 16) (vertices x 21) (vertices x 4) := by
  have hp : (0 : ℝ) < (b105.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b105.lo by decide +kernel)
  have h := hp.trans_le (range105 x hx).1
  have he : f105 x = orient (vertices x 16) (vertices x 21) (vertices x 4) := by
    simp only [f105, f5, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]
  simpa only [he] using h

theorem mesh_4_3 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 21) (vertices x 15) (vertices x 4) := by
  have hp : (0 : ℝ) < (b184.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b184.lo by decide +kernel)
  have h := hp.trans_le (range184 x hx).1
  have he : f184 x = orient (vertices x 21) (vertices x 15) (vertices x 4) := by
    simp only [f184, f183, f182, f181, f180, f179, f178, f146, f128, f127, f125, f124, f116, f114, f113, f111, f110, f105, f6, f5, f4, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_5_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 16) (vertices x 17) (vertices x 21) := by
  have hp : (0 : ℝ) < (b220.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b220.lo by decide +kernel)
  have h := hp.trans_le (range220 x hx).1
  have he : f220 x = orient (vertices x 16) (vertices x 17) (vertices x 21) := by
    simp only [f220, f219, f16, f5, f4]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_5_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 16) (vertices x 17) (vertices x 5) := by
  have hp : (0 : ℝ) < (b225.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b225.lo by decide +kernel)
  have h := hp.trans_le (range225 x hx).1
  have he : f225 x = orient (vertices x 16) (vertices x 17) (vertices x 5) := by
    simp only [f225, f224, f223, f222, f221, f220, f219, f213, f125, f124, f116, f111, f110, f105, f71, f16, f5, f4, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_5_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 17) (vertices x 21) (vertices x 5) := by
  have hp : (0 : ℝ) < (b226.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b226.lo by decide +kernel)
  have h := hp.trans_le (range226 x hx).1
  have he : f226 x = orient (vertices x 17) (vertices x 21) (vertices x 5) := by
    simp only [f226, f125, f124, f116, f111, f110, f105, f5, f4, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_5_3 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 21) (vertices x 16) (vertices x 5) := by
  have hp : (0 : ℝ) < (b105.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b105.lo by decide +kernel)
  have h := hp.trans_le (range105 x hx).1
  have he : f105 x = orient (vertices x 21) (vertices x 16) (vertices x 5) := by
    simp only [f105, f5, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]
  simpa only [he] using h

theorem mesh_6_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 17) (vertices x 18) (vertices x 21) := by
  have hp : (0 : ℝ) < (b237.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b237.lo by decide +kernel)
  have h := hp.trans_le (range237 x hx).1
  have he : f237 x = orient (vertices x 17) (vertices x 18) (vertices x 21) := by
    simp only [f237, f236, f235, f234, f233, f232, f231, f230, f229, f228, f227, f219, f41, f40, f35, f34, f33, f27, f26, f25, f24, f18, f17, f16, f10, f9, f8, f7, f6, f5, f4]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_6_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 17) (vertices x 18) (vertices x 6) := by
  have hp : (0 : ℝ) < (b241.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b241.lo by decide +kernel)
  have h := hp.trans_le (range241 x hx).1
  have he : f241 x = orient (vertices x 17) (vertices x 18) (vertices x 6) := by
    simp only [f241, f240, f239, f238, f237, f236, f235, f234, f233, f232, f231, f230, f229, f228, f227, f219, f76, f75, f71, f66, f65, f63, f62, f61, f60, f59, f57, f56, f55, f41, f40, f35, f34, f33, f27, f26, f25, f24, f18, f17, f16, f10, f9, f8, f7, f6, f5, f4, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_6_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 18) (vertices x 21) (vertices x 6) := by
  have hp : (0 : ℝ) < (b70.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b70.lo by decide +kernel)
  have h := hp.trans_le (range70 x hx).1
  have he : f70 x = orient (vertices x 18) (vertices x 21) (vertices x 6) := by
    simp only [f70, f69, f68, f67, f66, f65, f64, f63, f62, f61, f60, f59, f58, f57, f56, f55, f35, f19, f6, f5, f4, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_6_3 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 21) (vertices x 17) (vertices x 6) := by
  have hp : (0 : ℝ) < (b74.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b74.lo by decide +kernel)
  have h := hp.trans_le (range74 x hx).1
  have he : f74 x = orient (vertices x 21) (vertices x 17) (vertices x 6) := by
    simp only [f74, f73, f72, f71, f67, f66, f65, f60, f59, f58, f57, f56, f55, f35, f19, f6, f5, f4, f2]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_7_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 18) (vertices x 19) (vertices x 21) := by
  have hp : (0 : ℝ) < (b167.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b167.lo by decide +kernel)
  have h := hp.trans_le (range167 x hx).1
  have he : f167 x = orient (vertices x 18) (vertices x 19) (vertices x 21) := by
    simp only [f167, f166, f165, f91, f90, f35, f16, f6, f5, f4]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_7_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 18) (vertices x 19) (vertices x 7) := by
  have hp : (0 : ℝ) < (b177.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b177.lo by decide +kernel)
  have h := hp.trans_le (range177 x hx).1
  have he : f177 x = orient (vertices x 18) (vertices x 19) (vertices x 7) := by
    simp only [f177, f176, f175, f174, f173, f172, f171, f170, f169, f168, f167, f166, f165, f128, f127, f125, f124, f116, f114, f113, f111, f110, f109, f108, f107, f106, f105, f91, f90, f88, f35, f16, f6, f5, f4, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_7_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 19) (vertices x 21) (vertices x 7) := by
  have hp : (0 : ℝ) < (b149.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b149.lo by decide +kernel)
  have h := hp.trans_le (range149 x hx).1
  have he : f149 x = orient (vertices x 19) (vertices x 21) (vertices x 7) := by
    simp only [f149, f148, f147, f146, f108, f107, f105, f6, f5, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_7_3 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 21) (vertices x 18) (vertices x 7) := by
  have hp : (0 : ℝ) < (b184.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b184.lo by decide +kernel)
  have h := hp.trans_le (range184 x hx).1
  have he : f184 x = orient (vertices x 21) (vertices x 18) (vertices x 7) := by
    simp only [f184, f183, f182, f181, f180, f179, f178, f146, f128, f127, f125, f124, f116, f114, f113, f111, f110, f105, f6, f5, f4, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_8_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 19) (vertices x 20) (vertices x 21) := by
  have hp : (0 : ℝ) < (b167.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b167.lo by decide +kernel)
  have h := hp.trans_le (range167 x hx).1
  have he : f167 x = orient (vertices x 19) (vertices x 20) (vertices x 21) := by
    simp only [f167, f166, f165, f91, f90, f35, f16, f6, f5, f4]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_8_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 19) (vertices x 20) (vertices x 8) := by
  have hp : (0 : ℝ) < (b177.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b177.lo by decide +kernel)
  have h := hp.trans_le (range177 x hx).1
  have he : f177 x = orient (vertices x 19) (vertices x 20) (vertices x 8) := by
    simp only [f177, f176, f175, f174, f173, f172, f171, f170, f169, f168, f167, f166, f165, f128, f127, f125, f124, f116, f114, f113, f111, f110, f109, f108, f107, f106, f105, f91, f90, f88, f35, f16, f6, f5, f4, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_8_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 20) (vertices x 21) (vertices x 8) := by
  have hp : (0 : ℝ) < (b184.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b184.lo by decide +kernel)
  have h := hp.trans_le (range184 x hx).1
  have he : f184 x = orient (vertices x 20) (vertices x 21) (vertices x 8) := by
    simp only [f184, f183, f182, f181, f180, f179, f178, f146, f128, f127, f125, f124, f116, f114, f113, f111, f110, f105, f6, f5, f4, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_8_3 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 21) (vertices x 19) (vertices x 8) := by
  have hp : (0 : ℝ) < (b149.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b149.lo by decide +kernel)
  have h := hp.trans_le (range149 x hx).1
  have he : f149 x = orient (vertices x 21) (vertices x 19) (vertices x 8) := by
    simp only [f149, f148, f147, f146, f108, f107, f105, f6, f5, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_9_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 16) (vertices x 21) (vertices x 4) := by
  have hp : (0 : ℝ) < (b105.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b105.lo by decide +kernel)
  have h := hp.trans_le (range105 x hx).1
  have he : f105 x = orient (vertices x 16) (vertices x 21) (vertices x 4) := by
    simp only [f105, f5, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]
  simpa only [he] using h

theorem mesh_9_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 16) (vertices x 9) (vertices x 4) := by
  have hp : (0 : ℝ) < (b245.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b245.lo by decide +kernel)
  have h := hp.trans_le (range245 x hx).1
  have he : f245 x = orient (vertices x 16) (vertices x 9) (vertices x 4) := by
    simp only [f245, f244, f243, f242, f105, f71, f5, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_9_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 9) (vertices x 21) (vertices x 4) := by
  have hp : (0 : ℝ) < (b243.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b243.lo by decide +kernel)
  have h := hp.trans_le (range243 x hx).1
  have he : f243 x = orient (vertices x 9) (vertices x 21) (vertices x 4) := by
    simp only [f243, f242, f5, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_10_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 21) (vertices x 16) (vertices x 5) := by
  have hp : (0 : ℝ) < (b105.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b105.lo by decide +kernel)
  have h := hp.trans_le (range105 x hx).1
  have he : f105 x = orient (vertices x 21) (vertices x 16) (vertices x 5) := by
    simp only [f105, f5, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]
  simpa only [he] using h

theorem mesh_10_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 21) (vertices x 9) (vertices x 5) := by
  have hp : (0 : ℝ) < (b243.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b243.lo by decide +kernel)
  have h := hp.trans_le (range243 x hx).1
  have he : f243 x = orient (vertices x 21) (vertices x 9) (vertices x 5) := by
    simp only [f243, f242, f5, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_10_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 9) (vertices x 16) (vertices x 5) := by
  have hp : (0 : ℝ) < (b245.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b245.lo by decide +kernel)
  have h := hp.trans_le (range245 x hx).1
  have he : f245 x = orient (vertices x 9) (vertices x 16) (vertices x 5) := by
    simp only [f245, f244, f243, f242, f105, f71, f5, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_11_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 19) (vertices x 21) (vertices x 7) := by
  have hp : (0 : ℝ) < (b149.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b149.lo by decide +kernel)
  have h := hp.trans_le (range149 x hx).1
  have he : f149 x = orient (vertices x 19) (vertices x 21) (vertices x 7) := by
    simp only [f149, f148, f147, f146, f108, f107, f105, f6, f5, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_11_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 19) (vertices x 10) (vertices x 7) := by
  have hp : (0 : ℝ) < (b251.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b251.lo by decide +kernel)
  have h := hp.trans_le (range251 x hx).1
  have he : f251 x = orient (vertices x 19) (vertices x 10) (vertices x 7) := by
    simp only [f251, f250, f249, f248, f247, f246, f243, f242, f149, f148, f147, f146, f108, f107, f105, f88, f6, f5, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_11_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 10) (vertices x 21) (vertices x 7) := by
  have hp : (0 : ℝ) < (b254.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b254.lo by decide +kernel)
  have h := hp.trans_le (range254 x hx).1
  have he : f254 x = orient (vertices x 10) (vertices x 21) (vertices x 7) := by
    simp only [f254, f253, f252, f248, f247, f243, f242, f146, f6, f5, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_12_0 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 21) (vertices x 19) (vertices x 8) := by
  have hp : (0 : ℝ) < (b149.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b149.lo by decide +kernel)
  have h := hp.trans_le (range149 x hx).1
  have he : f149 x = orient (vertices x 21) (vertices x 19) (vertices x 8) := by
    simp only [f149, f148, f147, f146, f108, f107, f105, f6, f5, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_12_1 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 21) (vertices x 10) (vertices x 8) := by
  have hp : (0 : ℝ) < (b254.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b254.lo by decide +kernel)
  have h := hp.trans_le (range254 x hx).1
  have he : f254 x = orient (vertices x 21) (vertices x 10) (vertices x 8) := by
    simp only [f254, f253, f252, f248, f247, f243, f242, f146, f6, f5, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h

theorem mesh_12_2 (x : Params) (hx : RootBox x) :
    0 < orient (vertices x 10) (vertices x 19) (vertices x 8) := by
  have hp : (0 : ℝ) < (b251.lo : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < b251.lo by decide +kernel)
  have h := hp.trans_le (range251 x hx).1
  have he : f251 x = orient (vertices x 10) (vertices x 19) (vertices x 8) := by
    simp only [f251, f250, f249, f248, f247, f246, f243, f242, f149, f148, f147, f146, f108, f107, f105, f88, f6, f5, f3, f1]
    norm_num [vertices, centersAt, anchors, coreWitnesses, activeWitnesses, orient, cross, vsub, sqDist]; ring
  simpa only [he] using h
end
end DiskCovering.N12.Upper.GeometrySigns.GeometryBounds
