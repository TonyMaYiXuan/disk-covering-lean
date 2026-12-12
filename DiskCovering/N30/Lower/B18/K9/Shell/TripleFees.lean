module

public import DiskCovering.N30.Lower.B18.K9.Shell.CornerPrice
meta import DiskCovering.N30.Lower.B18.K9.Shell.CornerPrice

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple
open Root (radius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open Ears.TwoEars.Fan TwoEars.Fan DiskCovering.Geometry.UnitDiskVoronoi B16.StarFaceGeometry

theorem verified_n223_0_220 : TwoEars.Fan.Zero.faceTree ((220/1000)-(-223/1000)) ((0/1000)-(-223/1000)) 0 0 (2025502/1000000) 29 true 0 3.1416 0 3.1416=true := by native_decide
theorem bound_n223_0_220 {n : Nat} {V : RadialStrictVoronoiCover n radius} (f : V.Face) {x y z : Fin V.m}
    (xf : x∈f.val) (yf : y∈f.val) (zf : z∈f.val) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    area f upperRadius+(220/1000:ℝ)*angleAt x f+(0/1000:ℝ)*angleAt y f+(-223/1000:ℝ)*angleAt z f≤(1324928/1000000:ℝ) := by
  have actual:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCornerPrice.triangle f xf yf zf xy xz yz (220/1000) (0/1000) (-223/1000) (2025502/1000000) (by norm_num) verified_n223_0_220
  push_cast at actual
  linarith only [actual,Real.pi_lt_d6,Real.pi_gt_d6]

theorem verified_n223_0_434 : TwoEars.Fan.Zero.faceTree ((434/1000)-(-223/1000)) ((0/1000)-(-223/1000)) 0 0 (2288225/1000000) 29 true 0 3.1416 0 3.1416=true := by native_decide
theorem bound_n223_0_434 {n : Nat} {V : RadialStrictVoronoiCover n radius} (f : V.Face) {x y z : Fin V.m}
    (xf : x∈f.val) (yf : y∈f.val) (zf : z∈f.val) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    area f upperRadius+(434/1000:ℝ)*angleAt x f+(0/1000:ℝ)*angleAt y f+(-223/1000:ℝ)*angleAt z f≤(1587651/1000000:ℝ) := by
  have actual:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCornerPrice.triangle f xf yf zf xy xz yz (434/1000) (0/1000) (-223/1000) (2288225/1000000) (by norm_num) verified_n223_0_434
  push_cast at actual
  linarith only [actual,Real.pi_lt_d6,Real.pi_gt_d6]

theorem verified_n223_220_434 : TwoEars.Fan.Zero.faceTree ((434/1000)-(-223/1000)) ((220/1000)-(-223/1000)) 0 0 (2515743/1000000) 30 true 0 3.1416 0 3.1416=true := by native_decide
theorem bound_n223_220_434 {n : Nat} {V : RadialStrictVoronoiCover n radius} (f : V.Face) {x y z : Fin V.m}
    (xf : x∈f.val) (yf : y∈f.val) (zf : z∈f.val) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    area f upperRadius+(434/1000:ℝ)*angleAt x f+(220/1000:ℝ)*angleAt y f+(-223/1000:ℝ)*angleAt z f≤(1815169/1000000:ℝ) := by
  have actual:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCornerPrice.triangle f xf yf zf xy xz yz (434/1000) (220/1000) (-223/1000) (2515743/1000000) (by norm_num) verified_n223_220_434
  push_cast at actual
  linarith only [actual,Real.pi_lt_d6,Real.pi_gt_d6]

theorem verified_n81_0_300 : TwoEars.Fan.Zero.faceTree ((300/1000)-(-81/1000)) ((0/1000)-(-81/1000)) 0 0 (1807252/1000000) 29 true 0 3.1416 0 3.1416=true := by native_decide
theorem bound_n81_0_300 {n : Nat} {V : RadialStrictVoronoiCover n radius} (f : V.Face) {x y z : Fin V.m}
    (xf : x∈f.val) (yf : y∈f.val) (zf : z∈f.val) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    area f upperRadius+(300/1000:ℝ)*angleAt x f+(0/1000:ℝ)*angleAt y f+(-81/1000:ℝ)*angleAt z f≤(1552784/1000000:ℝ) := by
  have actual:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCornerPrice.triangle f xf yf zf xy xz yz (300/1000) (0/1000) (-81/1000) (1807252/1000000) (by norm_num) verified_n81_0_300
  push_cast at actual
  linarith only [actual,Real.pi_lt_d6,Real.pi_gt_d6]

theorem verified_n81_0_624 : TwoEars.Fan.Zero.faceTree ((624/1000)-(-81/1000)) ((0/1000)-(-81/1000)) 0 0 (2215324/1000000) 28 true 0 3.1416 0 3.1416=true := by native_decide
theorem bound_n81_0_624 {n : Nat} {V : RadialStrictVoronoiCover n radius} (f : V.Face) {x y z : Fin V.m}
    (xf : x∈f.val) (yf : y∈f.val) (zf : z∈f.val) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    area f upperRadius+(624/1000:ℝ)*angleAt x f+(0/1000:ℝ)*angleAt y f+(-81/1000:ℝ)*angleAt z f≤(1960856/1000000:ℝ) := by
  have actual:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCornerPrice.triangle f xf yf zf xy xz yz (624/1000) (0/1000) (-81/1000) (2215324/1000000) (by norm_num) verified_n81_0_624
  push_cast at actual
  linarith only [actual,Real.pi_lt_d6,Real.pi_gt_d6]

theorem verified_n81_300_624 : TwoEars.Fan.Zero.faceTree ((624/1000)-(-81/1000)) ((300/1000)-(-81/1000)) 0 0 (2509623/1000000) 30 true 0 3.1416 0 3.1416=true := by native_decide
theorem bound_n81_300_624 {n : Nat} {V : RadialStrictVoronoiCover n radius} (f : V.Face) {x y z : Fin V.m}
    (xf : x∈f.val) (yf : y∈f.val) (zf : z∈f.val) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    area f upperRadius+(624/1000:ℝ)*angleAt x f+(300/1000:ℝ)*angleAt y f+(-81/1000:ℝ)*angleAt z f≤(2255155/1000000:ℝ) := by
  have actual:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCornerPrice.triangle f xf yf zf xy xz yz (624/1000) (300/1000) (-81/1000) (2509623/1000000) (by norm_num) verified_n81_300_624
  push_cast at actual
  linarith only [actual,Real.pi_lt_d6,Real.pi_gt_d6]

theorem verified_n35_0_434 : TwoEars.Fan.Zero.faceTree ((434/1000)-(-35/1000)) ((0/1000)-(-35/1000)) 0 0 (1868509/1000000) 29 true 0 3.1416 0 3.1416=true := by native_decide
theorem bound_n35_0_434 {n : Nat} {V : RadialStrictVoronoiCover n radius} (f : V.Face) {x y z : Fin V.m}
    (xf : x∈f.val) (yf : y∈f.val) (zf : z∈f.val) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    area f upperRadius+(434/1000:ℝ)*angleAt x f+(0/1000:ℝ)*angleAt y f+(-35/1000:ℝ)*angleAt z f≤(1758555/1000000:ℝ) := by
  have actual:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCornerPrice.triangle f xf yf zf xy xz yz (434/1000) (0/1000) (-35/1000) (1868509/1000000) (by norm_num) verified_n35_0_434
  push_cast at actual
  linarith only [actual,Real.pi_lt_d6,Real.pi_gt_d6]

theorem verified_n35_0_646 : TwoEars.Fan.Zero.faceTree ((646/1000)-(-35/1000)) ((0/1000)-(-35/1000)) 0 0 (2140900/1000000) 29 true 0 3.1416 0 3.1416=true := by native_decide
theorem bound_n35_0_646 {n : Nat} {V : RadialStrictVoronoiCover n radius} (f : V.Face) {x y z : Fin V.m}
    (xf : x∈f.val) (yf : y∈f.val) (zf : z∈f.val) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    area f upperRadius+(646/1000:ℝ)*angleAt x f+(0/1000:ℝ)*angleAt y f+(-35/1000:ℝ)*angleAt z f≤(2030946/1000000:ℝ) := by
  have actual:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCornerPrice.triangle f xf yf zf xy xz yz (646/1000) (0/1000) (-35/1000) (2140900/1000000) (by norm_num) verified_n35_0_646
  push_cast at actual
  linarith only [actual,Real.pi_lt_d6,Real.pi_gt_d6]

theorem verified_n35_434_646 : TwoEars.Fan.Zero.faceTree ((646/1000)-(-35/1000)) ((434/1000)-(-35/1000)) 0 0 (2573239/1000000) 30 true 0 3.1416 0 3.1416=true := by native_decide
theorem bound_n35_434_646 {n : Nat} {V : RadialStrictVoronoiCover n radius} (f : V.Face) {x y z : Fin V.m}
    (xf : x∈f.val) (yf : y∈f.val) (zf : z∈f.val) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    area f upperRadius+(646/1000:ℝ)*angleAt x f+(434/1000:ℝ)*angleAt y f+(-35/1000:ℝ)*angleAt z f≤(2463285/1000000:ℝ) := by
  have actual:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCornerPrice.triangle f xf yf zf xy xz yz (646/1000) (434/1000) (-35/1000) (2573239/1000000) (by norm_num) verified_n35_434_646
  push_cast at actual
  linarith only [actual,Real.pi_lt_d6,Real.pi_gt_d6]

theorem verified_0_117_369 : TwoEars.Fan.Zero.faceTree ((369/1000)-(0/1000)) ((117/1000)-(0/1000)) 0 0 (1829415/1000000) 29 true 0 3.1416 0 3.1416=true := by native_decide
theorem bound_0_117_369 {n : Nat} {V : RadialStrictVoronoiCover n radius} (f : V.Face) {x y z : Fin V.m}
    (xf : x∈f.val) (yf : y∈f.val) (zf : z∈f.val) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    area f upperRadius+(369/1000:ℝ)*angleAt x f+(117/1000:ℝ)*angleAt y f+(0/1000:ℝ)*angleAt z f≤(1829417/1000000:ℝ) := by
  have actual:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCornerPrice.triangle f xf yf zf xy xz yz (369/1000) (117/1000) (0/1000) (1829415/1000000) (by norm_num) verified_0_117_369
  push_cast at actual
  linarith only [actual,Real.pi_lt_d6,Real.pi_gt_d6]

theorem verified_0_117_724 : TwoEars.Fan.Zero.faceTree ((724/1000)-(0/1000)) ((117/1000)-(0/1000)) 0 0 (2275014/1000000) 26 true 0 3.1416 0 3.1416=true := by native_decide
theorem bound_0_117_724 {n : Nat} {V : RadialStrictVoronoiCover n radius} (f : V.Face) {x y z : Fin V.m}
    (xf : x∈f.val) (yf : y∈f.val) (zf : z∈f.val) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    area f upperRadius+(724/1000:ℝ)*angleAt x f+(117/1000:ℝ)*angleAt y f+(0/1000:ℝ)*angleAt z f≤(2275016/1000000:ℝ) := by
  have actual:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCornerPrice.triangle f xf yf zf xy xz yz (724/1000) (117/1000) (0/1000) (2275014/1000000) (by norm_num) verified_0_117_724
  push_cast at actual
  linarith only [actual,Real.pi_lt_d6,Real.pi_gt_d6]

theorem verified_0_220_434 : TwoEars.Fan.Zero.faceTree ((434/1000)-(0/1000)) ((220/1000)-(0/1000)) 0 0 (2011770/1000000) 29 true 0 3.1416 0 3.1416=true := by native_decide
theorem bound_0_220_434 {n : Nat} {V : RadialStrictVoronoiCover n radius} (f : V.Face) {x y z : Fin V.m}
    (xf : x∈f.val) (yf : y∈f.val) (zf : z∈f.val) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    area f upperRadius+(434/1000:ℝ)*angleAt x f+(220/1000:ℝ)*angleAt y f+(0/1000:ℝ)*angleAt z f≤(2011772/1000000:ℝ) := by
  have actual:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCornerPrice.triangle f xf yf zf xy xz yz (434/1000) (220/1000) (0/1000) (2011770/1000000) (by norm_num) verified_0_220_434
  push_cast at actual
  linarith only [actual,Real.pi_lt_d6,Real.pi_gt_d6]

theorem verified_0_300_624 : TwoEars.Fan.Zero.faceTree ((624/1000)-(0/1000)) ((300/1000)-(0/1000)) 0 0 (2324398/1000000) 29 true 0 3.1416 0 3.1416=true := by native_decide
theorem bound_0_300_624 {n : Nat} {V : RadialStrictVoronoiCover n radius} (f : V.Face) {x y z : Fin V.m}
    (xf : x∈f.val) (yf : y∈f.val) (zf : z∈f.val) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    area f upperRadius+(624/1000:ℝ)*angleAt x f+(300/1000:ℝ)*angleAt y f+(0/1000:ℝ)*angleAt z f≤(2324400/1000000:ℝ) := by
  have actual:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCornerPrice.triangle f xf yf zf xy xz yz (624/1000) (300/1000) (0/1000) (2324398/1000000) (by norm_num) verified_0_300_624
  push_cast at actual
  linarith only [actual,Real.pi_lt_d6,Real.pi_gt_d6]

theorem verified_0_369_724 : TwoEars.Fan.Zero.faceTree ((724/1000)-(0/1000)) ((369/1000)-(0/1000)) 0 0 (2521253/1000000) 30 true 0 3.1416 0 3.1416=true := by native_decide
theorem bound_0_369_724 {n : Nat} {V : RadialStrictVoronoiCover n radius} (f : V.Face) {x y z : Fin V.m}
    (xf : x∈f.val) (yf : y∈f.val) (zf : z∈f.val) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    area f upperRadius+(724/1000:ℝ)*angleAt x f+(369/1000:ℝ)*angleAt y f+(0/1000:ℝ)*angleAt z f≤(2521255/1000000:ℝ) := by
  have actual:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCornerPrice.triangle f xf yf zf xy xz yz (724/1000) (369/1000) (0/1000) (2521253/1000000) (by norm_num) verified_0_369_724
  push_cast at actual
  linarith only [actual,Real.pi_lt_d6,Real.pi_gt_d6]

theorem verified_0_434_646 : TwoEars.Fan.Zero.faceTree ((646/1000)-(0/1000)) ((434/1000)-(0/1000)) 0 0 (2492608/1000000) 30 true 0 3.1416 0 3.1416=true := by native_decide
theorem bound_0_434_646 {n : Nat} {V : RadialStrictVoronoiCover n radius} (f : V.Face) {x y z : Fin V.m}
    (xf : x∈f.val) (yf : y∈f.val) (zf : z∈f.val) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    area f upperRadius+(646/1000:ℝ)*angleAt x f+(434/1000:ℝ)*angleAt y f+(0/1000:ℝ)*angleAt z f≤(2492610/1000000:ℝ) := by
  have actual:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCornerPrice.triangle f xf yf zf xy xz yz (646/1000) (434/1000) (0/1000) (2492608/1000000) (by norm_num) verified_0_434_646
  push_cast at actual
  linarith only [actual,Real.pi_lt_d6,Real.pi_gt_d6]

theorem verified_117_369_724 : TwoEars.Fan.Zero.faceTree ((724/1000)-(117/1000)) ((369/1000)-(117/1000)) 0 0 (2254203/1000000) 29 true 0 3.1416 0 3.1416=true := by native_decide
theorem bound_117_369_724 {n : Nat} {V : RadialStrictVoronoiCover n radius} (f : V.Face) {x y z : Fin V.m}
    (xf : x∈f.val) (yf : y∈f.val) (zf : z∈f.val) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    area f upperRadius+(724/1000:ℝ)*angleAt x f+(369/1000:ℝ)*angleAt y f+(117/1000:ℝ)*angleAt z f≤(2621771/1000000:ℝ) := by
  have actual:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCornerPrice.triangle f xf yf zf xy xz yz (724/1000) (369/1000) (117/1000) (2254203/1000000) (by norm_num) verified_117_369_724
  push_cast at actual
  linarith only [actual,Real.pi_lt_d6,Real.pi_gt_d6]

end DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple
