module

public import DiskCovering.N29.Lower.Residual.Bridge.TwinTopology
public import DiskCovering.N29.Lower.Residual.Bridge.TwinPrice

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins
open Geometry.Radial (sqDist_swap)
open Geometry.Basic (cross sqDist_pos vsmul vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea B17.B17Unit22 B17.Fan.B17Unit22.FanScalar
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Wheel.WheelTriangleGeometry
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {t : Kind}
def faceSet (K : Diagram t D Q) (j : Face t) := (vertices t j).image K.label
def index (K : Diagram t D Q) (j : Face t) (h : Fin 3) := K.label (triple t j h)
def corner (K : Diagram t D Q) (j : Face t) (h : Fin 3) := DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (faceSet K j) (index K j h)
def points (K : Diagram t D Q) (u : Node t) := DiskCovering.N29.Lower.Classification.OriginalScaled.site r⁻¹ d (K.label u)
def sqSide (K : Diagram t D Q) (j : Face t) (h : Fin 3) :=
  sqDist (points K (endpoints t j h).1) (points K (endpoints t j h).2)

private theorem named {s : ℝ} (sp : 0<s) (M : CappedMinimum 29 n r d) (Y : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (Y.val f)) {g : Finset (Fin n)} (gm : g∈D.labels.1)
    {i j k : Fin n} (im : i∈g) (jm : j∈g) (km : k∈g) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    DiskCovering.N29.Lower.Classification.OriginalScaled.value s Y d g=triangleArea (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d i) (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d j) (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d k) ∧
    DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.corner (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d i) (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d j) (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d k)=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g i := by
  have same := B15.Classification.AnnularPrice.Cluster.pos_three gm im jm km ij ik jk
  let a := Y.val ⟨g,gm⟩
  obtain ⟨verts,ab,ac,bc⟩ := Y.property.1 ⟨g,gm⟩
  have id : ({a.1,a.2.1,a.2.2}:Finset (Fin n))={i,j,k} := verts.trans same.symm
  have sq := DiskCovering.N29.Lower.Classification.FifteenStar.reorder d (id ▸ Finset.mem_insert_self _ _)
    (id ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    (id ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    ab bc ac.symm
  have non : 0≤orient (d a.1) (d a.2.1) (d a.2.2) := (pos ⟨g,gm⟩).le
  have orientEq : orient (d a.1) (d a.2.1) (d a.2.2)=|orient (d i) (d j) (d k)| :=
    (sq_eq_sq₀ non (abs_nonneg _)).mp (by simpa only [sq_abs] using sq)
  have sc : orient (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d i) (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d j) (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d k)=s^2*orient (d i) (d j) (d k) := by
    dsimp [DiskCovering.N29.Lower.Classification.OriginalScaled.site,orient,vsmul,cross,vsub];ring
  have ar : DiskCovering.N29.Lower.Classification.OriginalScaled.value s Y d g=triangleArea (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d i) (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d j) (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d k) := by
    unfold DiskCovering.N29.Lower.Classification.OriginalScaled.value raw; rw [dite_eq_left gm]
    change s^2*(orient (d a.1) (d a.2.1) (d a.2.2)/2)=|orient (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d i) (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d j) (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d k)|/2
    rw [sc,abs_mul,abs_of_nonneg (sq_nonneg s),orientEq];ring
  have move (x y : Point) : vsub (vsmul s x) (vsmul s y)=vsmul s (vsub x y) := by
    apply Prod.ext <;> dsimp [vsmul,vsub] <;> ring
  have ang : DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.corner (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d i) (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d j) (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d k)=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g i := by
    rw [←same,DiskCovering.N29.Lower.Classification.OriginalAngles.corner_three d ij ik jk]
    simp only [DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.corner,DiskCovering.N29.Lower.Classification.OriginalScaled.site,move]
    exact Geometry.Wheel.RelativeLiftAngle.angle_smul sp sp (Real.sqrt_pos.mpr (sqDist_pos (M.distinct.ne ij.symm)))
      (Real.sqrt_pos.mpr (sqDist_pos (M.distinct.ne ik.symm)))
  exact ⟨ar,ang⟩

theorem chart (K : Diagram t D Q) (j : Face t) (M : CappedMinimum 29 n r d) (Y : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (Y.val f)) :
    (∀ h,corner K j h∈Set.Icc (0:ℝ) Real.pi) ∧ (∑ h,corner K j h)=Real.pi ∧
    ∃ R : ℝ,0≤R ∧ R≤1 ∧ (∀ h,sqSide K j h=4*R^2*(Real.sin (corner K j h))^2) ∧
      DiskCovering.N29.Lower.Classification.OriginalScaled.value r⁻¹ Y d (faceSet K j)=R^2*(∑ h,Real.sin (2*corner K j h))/2 := by
  let x := index K j
  let p := fun h => DiskCovering.N29.Lower.Classification.OriginalScaled.site r⁻¹ d (x h)
  have inj : Function.Injective x := K.label.injective.comp ((simple t).2.1 j)
  have gm : faceSet K j∈D.labels.1 := (Finset.mem_filter.mp (K.face j)).1
  have mem (h : Fin 3) : x h∈faceSet K j := Finset.mem_image_of_mem K.label (Finset.mem_image_of_mem (triple t j) (Finset.mem_univ _))
  have rp := cover_radius_pos M.covering
  obtain ⟨sum,R,R0,R1,z0,z1,z2,area⟩ := DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.actual_scaled M D.incidences.recurs
    (inv_pos.mpr rp) (show r⁻¹*r≤1 by simp [rp.ne']) gm (mem 0) (mem 1) (mem 2)
    (inj.ne (by decide : (0:Fin 3)≠1)) (inj.ne (by decide : (0:Fin 3)≠2)) (inj.ne (by decide : (1:Fin 3)≠2))
  have angleData (h : Fin 3) := named (inv_pos.mpr rp) M Y pos gm (mem h) (mem (h+1)) (mem (h+2))
    (inj.ne ((by decide : ∀ h : Fin 3,h≠h+1) h)) (inj.ne ((by decide : ∀ h : Fin 3,h≠h+2) h))
    (inj.ne ((by decide : ∀ h : Fin 3,h+1≠h+2) h))
  have phys (h : Fin 3) : DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.corner (p h) (p (h+1)) (p (h+2))=corner K j h := (angleData h).2
  have angular (h : Fin 3) : corner K j h∈Set.Icc (0:ℝ) Real.pi := phys h ▸ Geometry.Basic.VectorAngle.angle_mem_Icc _ _
  have third : ∑ h,corner K j h=Real.pi := by
    simp only [Fin.sum_univ_three,←phys];exact sum
  have side (h : Fin 3) : sqSide K j h=sqDist (p (h+1)) (p (h+2)) := by
    unfold sqSide endpoints
    dsimp only
    rcases le_total (triple t j (h+1)) (triple t j (h+2)) with l|l
    · simp only [min_eq_left l,max_eq_right l];rfl
    · simp only [min_eq_right l,max_eq_left l];exact sqDist_swap _ _
  refine ⟨angular,third,R,R0,R1,?_,?_⟩
  · intro h;rw [side,←phys];fin_cases h
    · exact z0
    · exact z1
    · exact z2
  · rw [(angleData 0).1,Fin.sum_univ_three,←phys,←phys,←phys];exact area

theorem paid_face (K : Diagram t D Q) (j : Face t) (paid : Price.checked t j=true) (M : CappedMinimum 29 n r d)
    (Y : Orientation D.labels) (pos : ∀ f,0<tripleArea d (Y.val f)) :
    DiskCovering.N29.Lower.Classification.OriginalScaled.value r⁻¹ Y d (faceSet K j)+(∑ h,(rate t j h:ℝ)*corner K j h)+
    (∑ h,(rod t j h:ℝ)*sqSide K j h)≤(limit t j:ℝ) := by
  let p := Price.row t j
  have ⟨D₀,sum,R,R0,R1,side,volume⟩ := chart K j M Y pos
  obtain ⟨atZero,atOne⟩ := Bool.and_eq_true_iff.mp paid
  have a := Price.zero_bound p (of_decide_eq_true atZero) (D₀ 0).1 (D₀ 1).1 (D₀ 2).1 (by simpa only [Fin.sum_univ_three] using sum)
  have b := Price.unit_bound p atOne (D₀ 0) (D₀ 1) (D₀ 2) (by simpa only [Fin.sum_univ_three] using sum)
  let angles := ∑ h,(rate t j h:ℝ)*corner K j h
  let distance := ∑ h,(rod t j h:ℝ)*4*(Real.sin (corner K j h))^2
  let surf := (∑ h,Real.sin (2*corner K j h))/2
  have zero : angles≤(limit t j:ℝ) := by
    dsimp only [p,Price.row] at a
    push_cast at a
    simp only [angles,Fin.sum_univ_three];linarith only [a]
  have one : angles+distance+surf≤(limit t j:ℝ) := by
    have cos (u : ℝ) : 1-Real.cos (2*u)=2*(Real.sin u)^2 := by rw [Real.cos_two_mul];nlinarith [Real.sin_sq_add_cos_sq u]
    dsimp only [p,Price.row,B17.Fan.B17Unit22.FanScalar.val] at b
    simp only [Rat.cast_zero,zero_mul,add_zero,Rat.cast_neg,neg_mul,sub_neg_eq_add,cos] at b
    simp only [angles,distance,surf,Fin.sum_univ_three];linarith only [b]
  have rwSides : (∑ h,(rod t j h:ℝ)*sqSide K j h)=R^2*distance := by
    simp only [Finset.mul_sum,distance,side];apply Finset.sum_congr rfl;intro h _;ring
  rw [rwSides,volume];change R^2*(∑ h,Real.sin (2*corner K j h))/2+angles+R^2*distance≤_
  have r2 : R^2≤1 := by simpa using pow_le_pow_left₀ R0 R1 2
  have hi := mul_le_mul_of_nonneg_left one (sq_nonneg R)
  have lo := mul_le_mul_of_nonneg_left zero (sub_nonneg.mpr r2)
  dsimp only [surf] at hi
  linarith only [hi,lo]

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins
