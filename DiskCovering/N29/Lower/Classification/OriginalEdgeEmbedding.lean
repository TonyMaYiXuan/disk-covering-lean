module

public import DiskCovering.N29.Lower.Classification.OriginalEdges
public import DiskCovering.N29.Lower.Classification.OriginalOrientation
public import DiskCovering.Geometry.Basic.PlaneTriangleTopology

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.Basic (blend cross sqDist_pos)
open Geometry.Rod (orient orient_first orient_second)
open Geometry.UnitDiskVoronoi (VoronoiCell)
open Set Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.Basic.PlaneTriangleTopology
open scoped Classical
noncomputable section

/-- For crossing chords on two possibly different supporting circles, both
endpoints of the second chord must lie on the first circle. Squared distance
to any witness has the same strictly convex interpolation defect. -/
private theorem meeting_ties {n : ℕ} {d : Fin n→Point} {i j k l : Fin n} {z w : Point}
    (zi : VoronoiCell d i z) (zj : VoronoiCell d j z)
    (wk : VoronoiCell d k w) (wl : VoronoiCell d l w)
    {s t : ℝ} (hs : s∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1)
    (meet : blend s (d i) (d j)=blend t (d k) (d l)) :
    sqDist z (d i)=sqDist z (d k) ∧ sqDist z (d i)=sqDist z (d l) := by
  have variance (u a b : Point) (v : ℝ) :
      sqDist u (blend v a b) = v*sqDist u a+(1-v)*sqDist u b-v*(1-v)*sqDist a b := by
    dsimp [blend,sqDist]; ring
  have id (u : Point) :=
    congrArg (sqDist u) meet
  have hz := id z
  have hw := id w
  simp only [variance] at hz hw
  have zij := le_antisymm (zi.2 j) (zj.2 i)
  have wkl := le_antisymm (wk.2 l) (wl.2 k)
  rw [←zij] at hz
  rw [←wkl] at hw
  have wk₁ := mul_nonneg hs.1.le (sub_nonneg.mpr (wk.2 i))
  have wk₂ := mul_nonneg (sub_nonneg.mpr hs.2.le) (sub_nonneg.mpr (wk.2 j))
  have z₁ : 0≤sqDist z (d k)-sqDist z (d i) := sub_nonneg.mpr (zi.2 k)
  have z₂ : 0≤sqDist z (d l)-sqDist z (d i) := sub_nonneg.mpr (zi.2 l)
  have le : t*(sqDist z (d k)-sqDist z (d i))+
      (1-t)*(sqDist z (d l)-sqDist z (d i))≤0 := by
    nlinarith only [hz,hw,wk₁,wk₂]
  have h0 := mul_nonneg ht.1.le z₁
  have h1 := mul_nonneg (sub_nonneg.mpr ht.2.le) z₂
  constructor
  · by_contra bad
    have h := mul_pos ht.1 (sub_pos.mpr (lt_of_le_of_ne (zi.2 k) bad))
    linarith
  · by_contra bad
    have h := mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr (lt_of_le_of_ne (zi.2 l) bad))
    linarith

theorem Recurs.open_edges_meet {M n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {K : DiagramLabels n} (R : Recurs d mark r K) (L : CappedMinimum M n r d)
    {f g : Finset (Fin n)} (hf : f∈K.1) (hg : g∈K.1)
    {i j k l : Fin n} (ij : i≠j) (kl : k≠l)
    (fi : i∈f) (fj : j∈f) (gk : k∈g) (gl : l∈g)
    {s t : ℝ} (hs : s∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1)
    (meet : blend s (d i) (d j)=blend t (d k) (d l)) :
    ({i,j}:Finset (Fin n))={k,l} := by
  obtain ⟨_,z,hz,znear⟩ := R.face_incidences hf
  obtain ⟨_,w,hw,wnear⟩ := R.face_incidences hg
  have zi : VoronoiCell d i z := ⟨hz,znear i fi⟩
  have zj : VoronoiCell d j z := ⟨hz,znear j fj⟩
  have wk : VoronoiCell d k w := ⟨hw,wnear k gk⟩
  have wl : VoronoiCell d l w := ⟨hw,wnear l gl⟩
  obtain ⟨zk,zl⟩ := meeting_ties zi zj wk wl hs ht meet
  let a := orient (d i) (d j) (d k)
  let b := orient (d i) (d j) (d l)
  have affine : t*a+(1-t)*b=0 := by
    have h := congrArg (orient (d i) (d j)) meet
    simpa only [Geometry.Basic.PlaneTriangleTopology.orient_blend,orient_first,orient_second,mul_zero,add_zero] using h.symm
  have difference : a-b= -detSeg (d i) (d j) (d k) (d l) := by
    dsimp [a,b,orient,detSeg,cross,Geometry.Basic.vsub]; ring
  have ident (u : Fin n) (hu : sqDist z (d i)=sqDist z (d u)) (line : orient (d i) (d j) (d u)=0) :
      u=i ∨ u=j := by
    by_contra! neq
    have h := empty_circle_identity (le_antisymm (zi.2 j) (zj.2 i)) hu
    change 4*(orient (d i) (d j) (d u))^2*_=_ at h
    rw [line] at h
    have hpos := mul_pos (mul_pos (sqDist_pos (L.distinct.ne ij)) (sqDist_pos (L.distinct.ne neq.1.symm)))
      (sqDist_pos (L.distinct.ne neq.2.symm))
    linarith
  have Z : detSeg (d i) (d j) (d k) (d l)=0 := by
    by_contra bad
    have split : a≠b := by intro hab; rw [hab,sub_self] at difference; exact bad (by linarith)
    have nonzeroA : a≠0 := by
      intro h
      have q : (1-t)*b=0 := by simpa [h] using affine
      exact split (h.trans ((mul_eq_zero.mp q).resolve_left (sub_ne_zero.mpr (ne_of_gt ht.2))).symm)
    have nonzeroB : b≠0 := by
      intro h
      have q : t*a=0 := by simpa [h] using affine
      exact split (((mul_eq_zero.mp q).resolve_left ht.1.ne').trans h.symm)
    have avoid {u : Fin n} (h : orient (d i) (d j) (d u)≠0) : i≠u ∧ j≠u :=
      ⟨by rintro rfl; exact h (orient_first _ _),by rintro rfl; exact h (orient_second _ _)⟩
    obtain ⟨ik,jk⟩ := avoid (u:=k) nonzeroA
    obtain ⟨il,jl⟩ := avoid (u:=l) nonzeroB
    exact R.no_transverse_meeting hf hg fi fj gk gl ij ik il jk jl kl hs.1 hs.2 ht.1 ht.2 bad meet
  have eq : a=b := by linarith only [difference,Z]
  have za : a=0 := by rw [←eq] at affine; linarith
  have zb : b=0 := eq.symm.trans za
  rcases ident k zk za with hk|hk <;> rcases ident l zl zb with hl|hl
  · exact (kl (hk.trans hl.symm)).elim
  · simp [hk,hl]
  · simp [hk,hl,Finset.pair_comm]
  · exact (kl (hk.trans hl.symm)).elim

end
end DiskCovering.N29.Lower.Classification
