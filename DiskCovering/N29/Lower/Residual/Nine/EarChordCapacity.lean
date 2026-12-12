module

public import DiskCovering.N29.Lower.B17.CompoundGeometry
public import DiskCovering.N29.Lower.Classification.OriginalDirectedFace

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
open Geometry.Basic (cross dot sqNorm sqNorm_nonneg vsmul vsub)
open Geometry.Radial (sqDist_swap)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.K11.Classification.SeventeenEleven.Domain B17.Classification.SeventeenEleven.Domain Classification.OriginalArea
open scoped BigOperators Classical
noncomputable section

def capacity (z : ℝ) := Real.sqrt z/2+Real.sqrt (4*z-z^2)/4

/-- Original common unit disk bounds twice the area split at the midpoint of its side. -/
theorem chord (a b c w : Point) (aw : sqDist a w≤1) (bw : sqDist b w≤1) (cw : sqDist c w≤1) :
    let z:=sqDist a b
    0≤z ∧ z≤4 ∧ |orient a b c|/2≤capacity z := by
  let z:=sqDist a b
  let v:=vsub b a
  let m:Point:=((a.1+b.1)/2,(a.2+b.2)/2)
  let p:=vsub w m
  let u:=vsub c w
  have pos : 0≤z := by dsimp [z,sqDist];positivity
  have upper : sqNorm p≤1-z/4 := by dsimp [p,m,z,vsub,sqNorm,sqDist] at *;nlinarith only [aw,bw]
  have le4 : z≤4 := by have nn:=sqNorm_nonneg p;linarith only [upper,nn]
  have distance : sqNorm v=z := by dsimp [v,z,vsub,sqNorm,sqDist];ring
  have cp : (2*cross v p)^2≤4*z-z^2 := by
    have gram:=Geometry.Wheel.WheelTriangleGeometry.cross_sq_add_dot_sq v p
    rw [distance] at gram
    nlinarith only [gram,sq_nonneg (dot v p),mul_le_mul_of_nonneg_left upper pos]
  have cu : (cross v u)^2≤z := by
    have gram:=Geometry.Wheel.WheelTriangleGeometry.cross_sq_add_dot_sq v u
    rw [distance] at gram
    have limb : sqNorm u≤1 := by simpa [u,vsub,sqNorm,sqDist] using cw
    nlinarith only [gram,sq_nonneg (dot v u),mul_le_mul_of_nonneg_left limb pos]
  have id : orient a b c=cross v p+cross v u := by dsimp [orient,cross,v,u,p,m,vsub];ring
  have ca:=Real.abs_le_sqrt cp;have cb:=Real.abs_le_sqrt cu
  rw [abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))] at ca
  refine ⟨pos,le4,?_⟩;rw [id];dsimp [capacity]
  linarith only [abs_add_le (cross v p) (cross v u),ca,cb]

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}

/-- The physical common circumcenter is recovered from the labelled face, independently of its chosen orientation. -/
theorem physical (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (T : Orientation D.labels)
    {i j k : Fin n} (ne : i≠j) (nk : i≠k) (jk : j≠k) (face : ({i,j,k}:Finset (Fin n))∈D.labels.1) :
    let z:=sqDist (scaled d i) (scaled d j)
    0≤z ∧ z≤4 ∧ (B18.Classification.Eighteen.Chord.q:ℝ)^2*raw T d {i,j,k}≤capacity z := by
  obtain ⟨w,pi,pj,leg⟩:=circle M cap face (i:=i) (j:=j) (k:=k) (by simp) (by simp) (by simp) ne nk jk
  have h:=chord (scaled d i) (scaled d j) (scaled d k) w
    (by simpa only [sqDist_swap (scaled d i) w] using leg)
    (by simpa only [sqDist_swap (scaled d j) w,←pi] using leg)
    (by simpa only [sqDist_swap (scaled d k) w,←pj] using leg)
  obtain ⟨h0,h4,h⟩:=h
  refine ⟨h0,h4,?_⟩
  have ga:=Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows.either_dir T face ne (by simp) (by simp)
  have eq : (B18.Classification.Eighteen.Chord.q:ℝ)^2*orient (d i) (d j) (d k)=orient (scaled d i) (scaled d j) (scaled d k) := by dsimp [orient,scaled,vsmul,vsub,cross];ring
  rcases ga with ok|ok
  · have s:=Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows.raw_dir_pos (d:=d) T ne nk jk (show Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows.Directed T {i,j,k} false i j from ⟨face,ok⟩)
    rw [s];exact (by nlinarith only [eq,h,le_abs_self (orient (scaled d i) (scaled d j) (scaled d k))])
  · have s:=Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows.raw_dir (d:=d) T ne nk jk (show Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows.Directed T {i,j,k} true i j from ⟨face,ok⟩)
    simp only [ite_true] at s;rw [s];nlinarith only [eq,h,neg_le_abs (orient (scaled d i) (scaled d j) (scaled d k))]

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
