module

public import DiskCovering.N29.Lower.B15.Four.AngleGrid
public import DiskCovering.N29.Lower.Classification.OriginalScaledTariff

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim tripleArea)
open Geometry.Basic (cross sqDist_pos vsmul vsub)
open Geometry.Rod (orient)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.Classification.OriginalArea Geometry.Wheel.WheelTriangleGeometry DiskCovering.N29.Lower.Classification.FivePrice
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}

theorem scaled_corner {s : ℝ} (sp : 0<s) (M : CappedMinimum 29 n r d) {g : Finset (Fin n)}
    (gm : g∈D.labels.1) {i j k : Fin n} (im : i∈g) (jm : j∈g) (km : k∈g)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.corner (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d i) (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d j) (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d k)=
      DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g i := by
  have same:=DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster.pos_three gm im jm km ij ik jk
  have move (x y : Point) : vsub (vsmul s x) (vsmul s y)=vsmul s (vsub x y):=by
    apply Prod.ext <;> dsimp [vsmul,vsub] <;> ring
  rw [←same,DiskCovering.N29.Lower.Classification.OriginalAngles.corner_three d ij ik jk]
  simp only [DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.corner,DiskCovering.N29.Lower.Classification.OriginalScaled.site,move]
  exact Geometry.Wheel.RelativeLiftAngle.angle_smul sp sp (Real.sqrt_pos.mpr (sqDist_pos (M.distinct.ne ij.symm)))
    (Real.sqrt_pos.mpr (sqDist_pos (M.distinct.ne ik.symm)))

theorem scaled_area {s : ℝ} (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) {g : Finset (Fin n)}
    (gm : g∈D.labels.1) {i j k : Fin n} (im : i∈g) (jm : j∈g) (km : k∈g)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d g=triangleArea (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d i) (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d j)
      (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d k) := by
  let a:=T.val ⟨g,gm⟩
  obtain ⟨verts,ab,ac,bc⟩:=T.property.1 ⟨g,gm⟩
  have id : ({a.1,a.2.1,a.2.2}:Finset (Fin n))={i,j,k}:=verts.trans (DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster.pos_three gm im jm km ij ik jk).symm
  have sq:=DiskCovering.N29.Lower.Classification.FifteenStar.reorder d (id ▸ Finset.mem_insert_self _ _)
    (id ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    (id ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) ab bc ac.symm
  have non : 0≤orient (d a.1) (d a.2.1) (d a.2.2):=(pos ⟨g,gm⟩).le
  have eq : orient (d a.1) (d a.2.1) (d a.2.2)=|orient (d i) (d j) (d k)|:=
    (sq_eq_sq₀ non (abs_nonneg _)).mp (by simpa only [sq_abs] using sq)
  have sc : orient (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d i) (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d j) (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d k)=s^2*orient (d i) (d j) (d k):=by
    dsimp [DiskCovering.N29.Lower.Classification.OriginalScaled.site,orient,vsmul,cross,vsub];ring
  unfold DiskCovering.N29.Lower.Classification.OriginalScaled.value raw;rw [dite_eq_left gm]
  change s^2*(orient (d a.1) (d a.2.1) (d a.2.2)/2)=|orient _ _ _|/2
  rw [sc,abs_mul,abs_of_nonneg (sq_nonneg s),eq];ring

theorem charged_of (u v w : ℤ) (roof : ℝ)
    (accept : ∀ {a b c : ℝ},a∈Set.Icc 0 Real.pi → b∈Set.Icc 0 Real.pi → c∈Set.Icc 0 Real.pi → a+b+c=Real.pi →
      term u a+term v b+term w c≤roof) {s : ℝ} (sp : 0<s) (unit : s*r≤1) (M : CappedMinimum 29 n r d)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) {g : Finset (Fin n)}
    (gm : g∈D.labels.1) {i j k : Fin n} (im : i∈g) (jm : j∈g) (km : k∈g)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d g+
      (u:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g i/100+
      (v:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g j/100+
      (w:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g k/100≤roof := by
  let a:=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g i
  let b:=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g j
  let c:=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g k
  obtain ⟨sum,R,R0,R1,_,_,_,area⟩:=DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.actual_scaled M D.incidences.recurs sp unit gm im jm km ij ik jk
  have ea:=scaled_corner sp M gm im jm km ij ik jk
  have eb:=scaled_corner sp M gm jm km im jk ij.symm ik.symm
  have ec:=scaled_corner sp M gm km im jm ik.symm jk.symm ij
  change DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.corner _ _ _=a at ea
  change DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.corner _ _ _=b at eb
  change DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.corner _ _ _=c at ec
  unfold DiskCovering.N29.Lower.Classification.OriginalScaled.site at ea eb ec
  have scaled := scaled_area (s:=s) T pos gm im jm km ij ik jk
  unfold DiskCovering.N29.Lower.Classification.OriginalScaled.site at scaled
  rw [←scaled, ea, eb, ec] at area
  rw [ea,eb,ec] at sum
  have arA : a∈Set.Icc 0 Real.pi:=ea ▸ Geometry.Basic.VectorAngle.angle_mem_Icc _ _
  have arB : b∈Set.Icc 0 Real.pi:=eb ▸ Geometry.Basic.VectorAngle.angle_mem_Icc _ _
  have arC : c∈Set.Icc 0 Real.pi:=ec ▸ Geometry.Basic.VectorAngle.angle_mem_Icc _ _
  have sign : 0≤Real.sin (2*a)+Real.sin (2*b)+Real.sin (2*c):=by
    rw [DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.sine_identity sum]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi arA.1 arA.2))
      (Real.sin_nonneg_of_nonneg_of_le_pi arB.1 arB.2)) (Real.sin_nonneg_of_nonneg_of_le_pi arC.1 arC.2)
  have small : R^2≤1:=by simpa using pow_le_pow_left₀ R0 R1 2
  have scale:=mul_le_mul_of_nonneg_right small sign
  have check:=accept arA arB arC sum
  dsimp only [term] at check
  change DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d g+_*a/100+_*b/100+_*c/100≤_
  linarith only [check,area,scale]

theorem charged (p : Fin 7) {s : ℝ} (sp : 0<s) (unit : s*r≤1) (M : CappedMinimum 29 n r d)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) {g : Finset (Fin n)}
    (gm : g∈D.labels.1) {i j k : Fin n} (im : i∈g) (jm : j∈g) (km : k∈g)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    let w:=roles.get p
    DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d g+
      (w.1:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g i/100+
      (w.2.1:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g j/100+
      (w.2.2.1:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g k/100≤(w.2.2.2:ℝ)/640000000 := by
  let w:=roles.get p
  exact charged_of w.1 w.2.1 w.2.2.1 ((w.2.2.2:ℝ)/640000000) (fun ha hb hc sum=>triangle p ha hb hc sum)
    sp unit M T pos gm im jm km ij ik jk

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff
