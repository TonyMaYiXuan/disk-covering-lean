module

public import DiskCovering.Geometry.Circle.EqualRadiusBisector
public import DiskCovering.N29.Lower.Classification.AnnularPhysical
public import DiskCovering.N29.Lower.B15.FullRoute

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePositive
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (Frame O Reading ownerAt slot slot_next)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim cycleNext positiveOwners switchPoint)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Measured side)
open Geometry.Basic (dot dot_le_length_mul length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm sqNorm_nonneg vsmul vsub)
open Geometry.Radial (length_vsmul_nonneg sqDist_vsmul)
open Geometry.Rod.TwoLayerBoundaryCount Geometry.Basic.VectorAngle Geometry.Circle.EqualRadiusBisector
open scoped BigOperators Classical
noncomputable section

abbrev q : ℚ := 3609/800

/-- The original midpoint modulus and the widest allowed distance from the
midpoint to either of the two equidistant witnesses. -/
def Admissible (s t : ℝ) : Prop := ∃ k m : ℝ,0≤k ∧ k≤1 ∧ (q:ℝ)-1-2*k≤s ∧
    (q:ℝ)-k≤m ∧ t≤Real.arccos ((m^2-(1-k^2))/(m^2+(1-k^2)))

theorem lower {s t : ℝ} (H : Admissible s t) : (q:ℝ)-3≤s := by
  obtain ⟨k,m,_,u,h,_,_⟩:=H
  linarith only [u,h]

/-- Both original witnesses lie above the midpoint of the very same chord.
The triangle inequality therefore controls even an obtuse SOO. -/
theorem face_radial {A B H W S : Point} (target : length H=(q:ℝ))
    (hit : sqDist H A≤1) (seam : sqDist H A=sqDist H B)
    (cap : sqDist W A≤1) (tie : sqDist W A=sqDist W B) (reach : sqDist W S≤1) :
    Admissible (length S) (angle A B) ∧
      (q:ℝ)-1-2*Real.sqrt (1-sqDist A B/4)≤length S := by
  let C:=middle A B
  let h:=sqDist A B/4
  let m:=length C
  have cost {X : Point} (t : sqDist X A=sqDist X B) : sqNorm (vsub X C)=sqDist X A-h := by
    have e:=(conservation t).1
    change 4*sqDist X A-sqDist A B=4*sqNorm (vsub X C) at e
    dsimp only [h];linarith only [e]
  have h0 : 0≤h:=div_nonneg (sqNorm_nonneg (vsub A B)) (by norm_num)
  have h1 : h≤1 := by linarith only [cost seam,sqNorm_nonneg (vsub H C),hit]
  let k:=Real.sqrt (1-h)
  have k0 : 0≤k:=Real.sqrt_nonneg _
  have ks : k^2=1-h:=Real.sq_sqrt (sub_nonneg.mpr h1)
  have k1 : k≤1 := by nlinarith only [ks,h0,sq_nonneg (k-1)]
  have lens {X : Point} (t : sqDist X A=sqDist X B) (p : sqDist X A≤1) : length (vsub X C)≤k := by
    apply (sq_le_sq₀ (length_nonneg _) k0).mp
    rw [length_sq,ks,cost t];linarith only [p]
  have hc:=lens seam hit
  have wc:=lens tie cap
  have leg:=length_le_radius_of_sqDist_le (by norm_num : 0≤(1:ℝ)) (by simpa using reach)
  have mh:=length_vsub_triangle H C (0,0)
  rw [length_vsub_zero,length_vsub_zero,target] at mh
  have mlo : (q:ℝ)-k≤m := by change _≤length C;linarith only [mh,hc]
  have hw:=length_vsub_triangle H C W
  rw [length_vsub_swap C W] at hw
  have hs:=length_vsub_triangle H W S
  have dist:=length_vsub_triangle H S (0,0)
  rw [length_vsub_zero,length_vsub_zero,target] at dist
  have shell : (q:ℝ)-1-2*k≤length S:=by linarith only [dist,hw,hs,leg,hc,wc]
  refine ⟨⟨k,m,k0,k1,shell,mlo,?_⟩,shell⟩
  have dot' : dot A B=m^2-h := by
    dsimp only [m];rw [length_sq];dsimp [C,middle,h,sqDist,sqNorm,vsub,dot];ring
  have midpoint : sqNorm A+sqNorm B=2*(m^2+h) := by
    dsimp only [m];rw [length_sq];dsimp [C,middle,h,sqDist,sqNorm,vsub];ring
  have modprod : length A*length B≤m^2+h := by
    nlinarith only [midpoint,length_sq A,length_sq B,sq_nonneg (length A-length B)]
  have m2 : 2≤m := by norm_num [q] at mlo;linarith only [k1,mlo]
  have dpos : 0<dot A B := by nlinarith only [dot',h1,sq_nonneg (m-2),m2]
  have prod : 0<length A*length B := by
    have ddot := dot_le_length_mul A B
    exact dpos.trans_le ddot
  rw [show 1-k^2=h by linarith only [ks]]
  unfold angle
  apply Real.arccos_le_arccos
  rw [←dot']
  exact div_le_div_of_nonneg_left dpos.le prod modprod

theorem face {A B H W S : Point} (target : length H=(q:ℝ))
    (hit : sqDist H A≤1) (seam : sqDist H A=sqDist H B)
    (cap : sqDist W A≤1) (tie : sqDist W A=sqDist W B) (reach : sqDist W S≤1) :
    Admissible (length S) (angle A B) :=
  (face_radial target hit seam cap tie reach).1

variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin m→Fin n}

/-- The turn, third vertex, switch and circumcenter are all read at one
original SOO incidence of the physical frame. -/
theorem original_radial (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    {hb : (positiveOwners d).card=15} {A : Full D Q v o} (physical : Measured A)
    {T : Frame m} (R : Reading A hb T) (i : O) :
    Admissible (length (DiskCovering.N29.Lower.Classification.OriginalArea.p d (v (T.side i))))
      (angle (DiskCovering.N29.Lower.Classification.OriginalArea.p d (ownerAt D hb i)) (DiskCovering.N29.Lower.Classification.OriginalArea.p d (ownerAt D hb (i+1)))) ∧
      (q:ℝ)-1-2*Real.sqrt (1-sqDist (DiskCovering.N29.Lower.Classification.OriginalArea.p d (ownerAt D hb i)) (DiskCovering.N29.Lower.Classification.OriginalArea.p d (ownerAt D hb (i+1)))/4)≤
        length (DiskCovering.N29.Lower.Classification.OriginalArea.p d (v (T.side i))) := by
  let slot_:=slot hb i
  let H:=switchPoint D.turns slot_
  obtain ⟨u,t,h⟩:=physical.anchor slot_
  obtain ⟨w,_,rods,eq⟩:=R.rim i
  let a:=ownerAt D hb i;let b:=ownerAt D hb (i+1);let s:=v (T.side i)
  let F : Finset (Fin n):={s,a,b}
  have aF : a∈F:=by simp [F]
  have bF : b∈F:=by simp [F]
  have sF : s∈F:=by simp [F]
  have small {x y : Point} (p : sqDist x y≤r^2) : sqDist (vsmul (q:ℝ) x) (vsmul (q:ℝ) y)≤1 := by
    rw [sqDist_vsmul]
    exact (mul_le_mul_of_nonneg_left (p.trans (pow_le_pow_left₀ M.covering.1 cap 2)) (sq_nonneg _)).trans
      (by norm_num [q,Root.cap])
  have same : sqDist H (d a)=sqDist H (d b) := by
    change sqDist H (d (D.owner (slot hb i)))=sqDist H (d (D.owner (slot hb (i+1))))
    have next : cycleNext slot_=slot hb (i+1) := slot_next hb i
    rw [next] at t
    exact t
  apply face_radial (H:=vsmul (q:ℝ) H) (W:=vsmul (q:ℝ) w)
  · rw [length_vsmul_nonneg _ _ (by norm_num [q])]
    simp [length,H,u]
  · exact small h
  · change sqDist (vsmul (q:ℝ) H) (vsmul (q:ℝ) (d a))=
        sqDist (vsmul (q:ℝ) H) (vsmul (q:ℝ) (d b))
    rw [sqDist_vsmul,sqDist_vsmul,same]
  · exact small (rods _ aF)
  · change sqDist (vsmul (q:ℝ) w) (vsmul (q:ℝ) (d a))=
        sqDist (vsmul (q:ℝ) w) (vsmul (q:ℝ) (d b))
    rw [sqDist_vsmul,sqDist_vsmul,eq _ aF _ bF]
  · exact small (rods _ sF)

theorem original (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    {hb : (positiveOwners d).card=15} {A : Full D Q v o} (physical : Measured A)
    {T : Frame m} (R : Reading A hb T) (i : O) :
    Admissible (length (DiskCovering.N29.Lower.Classification.OriginalArea.p d (v (T.side i))))
      (angle (DiskCovering.N29.Lower.Classification.OriginalArea.p d (ownerAt D hb i)) (DiskCovering.N29.Lower.Classification.OriginalArea.p d (ownerAt D hb (i+1)))) :=
  (original_radial M cap physical R i).1

end
end DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePositive
