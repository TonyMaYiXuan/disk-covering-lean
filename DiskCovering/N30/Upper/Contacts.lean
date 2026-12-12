module

import DiskCovering.N30.Configuration
import DiskCovering.N30.Root.Radius
public import DiskCovering.N30.Upper.Polynomial
public import DiskCovering.N30.Upper.RelationData
public import DiskCovering.N30.Upper.MeshFacts
public import DiskCovering.Geometry.Basic.GeneralPosition
meta import DiskCovering.N30.Upper.Polynomial
meta import DiskCovering.N30.Upper.RelationData
meta import DiskCovering.N30.Upper.MeshFacts
meta import DiskCovering.Geometry.Basic.GeneralPosition

@[expose] public section

namespace DiskCovering.N30.Upper
open Root (radius)
open Geometry.Basic (InTriangle PerturbationCurve circumcenter cross dot sqNorm vsmul vsub)
open Geometry.Rod (orient)

def faceMaster (a b c : PairExpr) : Formula :=
  (((distExpr b a).times (distExpr c a)).times (distExpr b c)).diff
    (((Formula.rat 4).times radiusExpr.square).times (orientExpr a b c).square)

def pairMaster (a b : PairExpr) : Formula :=
  let s := loadExpr a
  let t := loadExpr b
  let u := (s.times b.2).diff (t.times a.2)
  let v := (t.times a.1).diff (s.times b.1)
  (u.square.plus v.square).diff ((Formula.rat 4).times (crossExpr a b).square)

def actualFace (k : Fin 24) := siteFaces (positiveFace k)

theorem face_relations : ∀ k : Fin 24,
    Polynomial.relation (faceMaster (siteExpr (actualFace k).a) (siteExpr (actualFace k).b)
      (siteExpr (actualFace k).c)) (faceFactor k) (faceLevel k) = true := by
  native_decide

theorem pair_relations : ∀ k : Fin 16,
    Polynomial.relation (pairMaster (siteExpr (outerSite k)) (siteExpr (afterSite k)))
      (pairFactor k) (pairLevel k) = true := by
  native_decide

theorem determinants_checked : ∀ k : Fin 16,
    (crossExpr (siteExpr (outerSite k)) (siteExpr (afterSite k))).positive = true := by
  native_decide

theorem posFace_checked : ∀ k : Fin 24,
    (orientExpr (siteExpr (actualFace k).a) (siteExpr (actualFace k).b)
      (siteExpr (actualFace k).c)).positive = true := by
  native_decide

theorem dist_value (z : Root.VectorR) (a b : PairExpr) :
    (distExpr a b).val z = sqDist (pointAt z a) (pointAt z b) := by
  simp only [distExpr, subExpr, normExpr, Formula.diff, Formula.square, Formula.val,
    pointAt, sqDist, pow_two, sub_eq_add_neg]

theorem face_identity (k : Fin 24) :
    let f := actualFace k
    let a := centers f.a
    let b := centers f.b
    let c := centers f.c
    sqDist b a * sqDist c a * sqDist b c = 4*radius^2*(orient a b c)^2 := by
  have h := Polynomial.relation_sound Root.exactRoot_spec (face_relations k)
  apply sub_eq_zero.mp
  simpa only [faceMaster, Formula.diff, Formula.val, Formula.square, dist_value, orientation_value,
    site_binding, radiusExpr, Root.radius, pow_two, sub_eq_add_neg, Rat.cast_ofNat] using h

theorem circum_product (a b c : Point) (hd : orient a b c ≠ 0) :
    4*(orient a b c)^2 * sqDist (circumcenter a b c) a = sqDist b a * sqDist c a * sqDist b c := by
  have h2 : 2*orient a b c ≠ 0 := mul_ne_zero (by norm_num) hd
  dsimp [circumcenter, orient, cross, sqNorm, vsub, sqDist] at hd h2 ⊢
  field_simp [hd,h2] ; ring

theorem face_contact (k : Fin 24) :
    let f := actualFace k
    let w := circumcenter (centers f.a) (centers f.b) (centers f.c)
    ∀ j : Fin 3, sqDist w (centers (f.labels j)) = radius^2 := by
  let f := actualFace k
  let a := centers f.a
  let b := centers f.b
  let c := centers f.c
  have ho : 0 < orient a b c := by
    simpa only [a,b,c,f,orientation_value,site_binding] using
      Formula.positive_sound Root.exactRoot_spec (posFace_checked k)
  have hm := (circum_product a b c ho.ne').trans (face_identity k)
  have hc : 4*(orient a b c)^2 * sqDist (circumcenter a b c) a =
      4*(orient a b c)^2 * radius^2 := by
    calc
      _ = 4*radius^2*(orient a b c)^2 := hm
      _ = _ := by ring
  have ha : sqDist (circumcenter a b c) a = radius^2 :=
    mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero _ ho.ne')) hc
  have he := Geometry.Basic.PerturbationCurve.circum_equidistant a b c ho.ne'
  change ∀ j : Fin 3, sqDist (circumcenter a b c) (centers (f.labels j)) = radius^2
  intro j
  fin_cases j
  · exact ha
  · exact he.1.symm.trans ha
  · exact he.2.symm.trans ha

theorem positive_triangle_covered (k : Fin 24) {p : Point}
    (hp : InTriangle (centers (actualFace k).a) (centers (actualFace k).b)
      (centers (actualFace k).c) p) : ∃ i : Fin 30, sqDist p (centers i) ≤ radius^2 := by
  let f := actualFace k
  let w := circumcenter (centers f.a) (centers f.b) (centers f.c)
  have ha : sqDist w (centers f.a) ≤ radius^2 := (face_contact k 0).le
  have hb : sqDist w (centers f.b) ≤ radius^2 := (face_contact k 1).le
  have hc : sqDist w (centers f.c) ≤ radius^2 := (face_contact k 2).le
  rcases Geometry.Basic.QuadrilateralFiveDisks.triangle_common_witness ha hb hc hp with h | h | h
  · exact ⟨f.a, h⟩
  · exact ⟨f.b, h⟩
  · exact ⟨f.c, h⟩

def load (a : Point) (r : ℝ) : ℝ := 1+sqNorm a-r^2
def contactNumerator (a b : Point) (r : ℝ) : Point :=
  (load a r*b.2-load b r*a.2, load b r*a.1-load a r*b.1)

noncomputable def pairPoint (a b : Point) (r : ℝ) : Point :=
  vsmul (2*cross a b)⁻¹ (contactNumerator a b r)

theorem numerator_value (z : Root.VectorR) (a b : PairExpr) :
    (pairMaster a b).val z =
      sqNorm (contactNumerator (pointAt z a) (pointAt z b) (z 15)) -
        4*(cross (pointAt z a) (pointAt z b))^2 := by
  simp [pairMaster,loadExpr,load,contactNumerator,pointAt,crossExpr,cross,
    radiusExpr,normExpr,Formula.diff,Formula.square,Formula.val,sqNorm,pow_two,sub_eq_add_neg]

theorem pair_point_value (z : Root.VectorR) (a b : PairExpr) :
    pointAt z (contactExpr a b) = pairPoint (pointAt z a) (pointAt z b) (z 15) := by
  apply Prod.ext <;> simp [pointAt, contactExpr, pairPoint, vsmul, contactNumerator,
    loadExpr, load, sqNorm, normExpr, radiusExpr, cross, crossExpr, Formula.diff, Formula.val,
    Formula.square, pow_two, sub_eq_add_neg, mul_comm]

theorem cross_value (z : Root.VectorR) (a b : PairExpr) :
    (crossExpr a b).val z = cross (pointAt z a) (pointAt z b) := by
  simp [crossExpr,pointAt,Formula.diff,Formula.val,cross,sub_eq_add_neg]

theorem pair_metric (a b : Point) (r : ℝ) (hd : cross a b ≠ 0)
    (hm : sqNorm (contactNumerator a b r) = 4*(cross a b)^2) :
    let q := pairPoint a b r
    sqNorm q = 1 ∧ sqDist q a = r^2 ∧ sqDist q b = r^2 := by
  let q := pairPoint a b r
  have h2 : 2*cross a b ≠ 0 := mul_ne_zero (by norm_num) hd
  have hunit : sqNorm q = 1 := by
    have hscale : sqNorm q = ((2*cross a b)⁻¹)^2 * sqNorm (contactNumerator a b r) := by
      dsimp [q,pairPoint,vsmul,sqNorm]
      ring
    rw [hscale, hm]
    field_simp [hd,h2] ; ring
  have heqa : 2*dot q a = load a r := by
    dsimp [q, pairPoint, contactNumerator, vsmul, dot, cross] at hd h2 ⊢
    field_simp [hd,h2] ; ring
  have heqb : 2*dot q b = load b r := by
    dsimp [q, pairPoint, contactNumerator, vsmul, dot, cross] at hd h2 ⊢
    field_simp [hd,h2] ; ring
  have metric (p : Point) (h : 2*dot q p = load p r) : sqDist q p = r^2 := by
    have hh : sqDist q p = sqNorm q + sqNorm p - 2*dot q p := by
      dsimp [sqDist,sqNorm,dot]
      ring
    rw [hh,hunit,h,load]
    ring
  exact ⟨hunit,metric a heqa,metric b heqb⟩

theorem boundary_contact (i : Fin 16) :
    sqNorm (boundaryPointAt i) = 1 ∧ sqDist (boundaryPointAt i) (centers (outerSite i)) = radius^2 ∧
      sqDist (boundaryPointAt i) (centers (afterSite i)) = radius^2 := by
  have hd := Formula.positive_sound Root.exactRoot_spec (determinants_checked i)
  rw [cross_value, site_binding, site_binding] at hd
  have hm := Polynomial.relation_sound Root.exactRoot_spec (pair_relations i)
  rw [numerator_value, site_binding, site_binding] at hm
  have hu := pair_metric _ _ radius hd.ne' (sub_eq_zero.mp hm)
  simpa only [boundaryPointAt,boundaryExpr,pair_point_value,site_binding,Root.radius] using hu

end DiskCovering.N30.Upper
