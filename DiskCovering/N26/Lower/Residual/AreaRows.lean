module

public import DiskCovering.N26.Lower.Exact.Kernels.AreaPrice
public import DiskCovering.N26.Lower.Classification.FaceBudgets

@[expose] public section

namespace DiskCovering.N26.Lower.Residual
open DiskCovering.N26.Lower.Exact (workingUpper)
open Geometry.Basic (sqNorm)
open Geometry.Radial (RadialStrictVoronoiCover)

open Energy.Schur.Exact.HermitianSchur DiskCovering.N26.Lower.Exact.Kernels.AreaPrice DiskCovering.N26.Lower.Classification Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section

/-- A selected original face appears once in F, including when two rods originate
at the same vertex. An accepted row is charged against the whole diagram or its
literal complement. -/
structure AreaMap {R : ℝ} {n : ℕ} (D : RadialStrictVoronoiCover 26 R) (s : Source n) where
  z : Fin n → Point
  original : Finset (VoronoiFace D.center)
  owner_area : area z s.owners = ownerArea D
  selected_area : area z s.selected = ∑ f ∈ original, Geometry.UnitDiskVoronoi.VoronoiStarArea.area f
  total : s.totalCount = 50-D.B
  remaining : s.remainingCount = 50-D.B-original.card

def Serves {n : ℕ} (z : Fin n → Point) (r : ℝ) : Charge n → Prop
  | .rod i j => sqDist (z i) (z j) ≤ r^2
  | .pinUnit i _ => sqNorm (z i) = 1
  | .allFaces => True
  | .remainingFaces => True

theorem AreaMap.row_valid {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    {s : Source n} (T : AreaMap D s) (hm : D.m = 26) (hR : R ≤ workingUpper)
    (c : Charge n) (physical : Serves T.z D.rho c) :
    eval T.z (s.row c).terms ≤ ((s.row c).upper : ℝ) := by
  have hu : (u : ℝ) = workingUpper := by norm_num [u,workingUpper]
  have hc : (perFace : ℝ) = (1299038106:ℝ)/1000000000*workingUpper^2 := by
    unfold perFace
    push_cast
    rw [hu]
  cases c with
  | rod i j =>
    change sqDist (T.z i) (T.z j) ≤ D.rho^2 at physical
    simp only [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.Source.row, eval, Energy.Schur.Exact.HermitianSchur.Atom.eval, Rat.cast_one, one_mul, add_zero, Rat.cast_pow, hu]
    exact physical.trans (by simpa only [sq] using mul_self_le_mul_self D.radius_nonneg (D.rho_lt.trans_le hR).le)
  | pinUnit i neg =>
    change sqNorm (T.z i) = 1 at physical
    cases neg <;> simp [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.Source.row,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,physical]
  | allFaces =>
    have h := complement_budget D hm hR ∅
    simp only [Finset.card_empty, Nat.sub_zero, Finset.sum_empty, sub_zero] at h
    simpa only [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.Source.row,cycle_sound,T.owner_area,Rat.cast_mul,Rat.cast_natCast,T.total,hc,mul_assoc] using
      (show ownerArea D ≤ ((50-D.B : ℕ):ℝ)*((1299038106:ℝ)/1000000000*workingUpper^2) by linarith only [h])
  | remainingFaces =>
    have h := complement_budget D hm hR T.original
    rw [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.Source.row, DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_append, DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_scale, cycle_sound, cycle_sound, T.owner_area, T.selected_area]
    push_cast
    rw [T.remaining,hc]
    linarith only [h]

theorem fourteen_window_excludes {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    {s : Source n} (T : AreaMap D s) (hm : D.m = 26) (hR : R ≤ workingUpper)
    (hb : D.B = 14) (p : Prices n) (den : ℕ) (verified : check s den 1 (37304/10000) p = true)
    (rods : ∀ a ∈ p, Serves T.z D.rho a.2)
    (pins : area T.z s.pins+chordSum T.z s.pins = pinObjective D) : False := by
  refine sound s den 1 (37304/10000) p verified T.z (fun a ha => T.row_valid hm hR a.2 (rods a ha)) ?_
  push_cast
  rw [one_mul, pins]
  exact fourteen_floor D hR hb

end
end DiskCovering.N26.Lower.Residual
