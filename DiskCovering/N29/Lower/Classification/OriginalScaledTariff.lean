module

public import DiskCovering.N29.Lower.Classification.FivePhysicalPrice
public import DiskCovering.N29.Lower.Classification.OriginalRimOrientation

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.OriginalScaled
open Geometry.Basic (cross sqDist_pos vsmul vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification.B17Unit22 DiskCovering.N29.Lower.Classification.OriginalArea Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Wheel.WheelTriangleGeometry DiskCovering.N29.Lower.Classification.FivePrice
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}

def site (s : ℝ) (d : Fin n→Point) (i : Fin n) := vsmul s (d i)
def value (s : ℝ) (T : Orientation D.labels) (d : Fin n→Point) (g : Finset (Fin n)) := s^2*raw T d g

theorem cap {s : ℝ} (sp : 0<s) (unit : s*r≤1) (M : CappedMinimum 29 n r d)
    (T : Orientation D.labels) {g : Finset (Fin n)} (gm : g∈D.labels.1) : value s T d g≤(faceCap:ℝ) := by
  have h := raw_cap T M.covering gm
  have sq : (s*r)^2≤1 := by simpa using pow_le_pow_left₀ (mul_nonneg sp.le M.covering.1) unit 2
  have bound := mul_le_mul_of_nonneg_left h (sq_nonneg s)
  have final := mul_le_mul_of_nonneg_left sq (show (0:ℝ)≤faceCap by norm_num [faceCap])
  unfold value
  linarith only [bound,final]

theorem physical {s : ℝ} (sp : 0<s) (unit : s*r≤1) (M : CappedMinimum 29 n r d)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    {g : Finset (Fin n)} (gm : g∈D.labels.1) {i j k : Fin n} (im : i∈g) (jm : j∈g) (km : k∈g)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    Apex (DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g i) (value s T d g) (sqDist (site s d j) (site s d k)) := by
  have geom := B17Unit22.FanTriangle.actual_scaled M D.incidences.recurs sp unit gm im jm km ij ik jk
  have same := B15.Classification.AnnularPrice.Cluster.pos_three gm im jm km ij ik jk
  let a := T.val ⟨g,gm⟩
  obtain ⟨verts,ab,ac,bc⟩ := T.property.1 ⟨g,gm⟩
  have id : ({a.1,a.2.1,a.2.2}:Finset (Fin n))={i,j,k} := verts.trans same.symm
  have sq := DiskCovering.N29.Lower.Classification.FifteenStar.reorder d (id ▸ Finset.mem_insert_self _ _)
    (id ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    (id ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    ab bc ac.symm
  have non : 0≤orient (d a.1) (d a.2.1) (d a.2.2) := (pos ⟨g,gm⟩).le
  have orientEq : orient (d a.1) (d a.2.1) (d a.2.2)=|orient (d i) (d j) (d k)| :=
    (sq_eq_sq₀ non (abs_nonneg _)).mp (by simpa only [sq_abs] using sq)
  have sc : orient (site s d i) (site s d j) (site s d k)=s^2*orient (d i) (d j) (d k) := by
    dsimp [site,orient,vsmul,cross,vsub];ring
  have ar : value s T d g=triangleArea (site s d i) (site s d j) (site s d k) := by
    unfold value raw; rw [dite_eq_left gm]
    change s^2*(orient (d a.1) (d a.2.1) (d a.2.2)/2)=|orient (site s d i) (site s d j) (site s d k)|/2
    rw [sc,abs_mul,abs_of_nonneg (sq_nonneg s),orientEq];ring
  have move (x y : Point) : vsub (vsmul s x) (vsmul s y)=vsmul s (vsub x y) := by
    apply Prod.ext <;> dsimp [vsmul,vsub] <;> ring
  have ang : B17Unit22.FanTriangle.corner (site s d i) (site s d j) (site s d k)=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g i := by
    rw [←same,DiskCovering.N29.Lower.Classification.OriginalAngles.corner_three d ij ik jk]
    simp only [B17Unit22.FanTriangle.corner,site,move]
    exact Geometry.Wheel.RelativeLiftAngle.angle_smul sp sp (Real.sqrt_pos.mpr (sqDist_pos (M.distinct.ne ij.symm)))
      (Real.sqrt_pos.mpr (sqDist_pos (M.distinct.ne ik.symm)))
  obtain ⟨R,hR,h1,side,price⟩ := B17Unit22.FanOuter.apex_bound geom
  unfold Apex;rw [←ang,ar]
  exact ⟨Geometry.Basic.VectorAngle.angle_mem_Icc _ _,R,hR,h1,side,by simpa only [site,f,add_comm] using price⟩

theorem at_vertex {s : ℝ} (sp : 0<s) (unit : s*r≤1) (M : CappedMinimum 29 n r d)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    {g : Finset (Fin n)} (gm : g∈D.labels.1) {i : Fin n} (im : i∈g) :
    value s T d g+(rate:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g i≤(single:ℝ) := by
  have k2 : (g.erase i).card=2 := by rw [Finset.card_erase_of_mem im,(D.incidences.faces g gm).1]
  obtain ⟨a,b,ab,eq⟩ := Finset.card_eq_two.mp k2
  have am : a∈g.erase i := by rw [eq];simp
  have bm : b∈g.erase i := by rw [eq];simp
  have aa := Finset.mem_erase.mp am
  have bb := Finset.mem_erase.mp bm
  exact single_chart (physical sp unit M T pos gm im aa.2 bb.2 aa.1.symm bb.1.symm ab)

theorem across {s : ℝ} (sp : 0<s) (unit : s*r≤1) (M : CappedMinimum 29 n r d)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) {z : Fin n} {Q : Finset (Fin n)}
    (J : DiskCovering.N29.Lower.Classification.FiveLink.Ordered D.labels.1 z) (i : Fin 5) {g : Finset (Fin n)} (op : DiskCovering.N29.Lower.Classification.FiveLink.Opposite (Q:=Q) J i g) :
    value s T d (DiskCovering.N29.Lower.Classification.FiveLink.starFace J i)+value s T d g+(rate:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (DiskCovering.N29.Lower.Classification.FiveLink.starFace J i) z≤(pair:ℝ) := by
  let j := J.label i
  let k := J.label (i+1)
  have dif := DiskCovering.N29.Lower.Classification.FiveLink.edge_diff J i
  have st := physical sp unit M T pos (g:=DiskCovering.N29.Lower.Classification.FiveLink.starFace J i) (J.face i) (by simp [DiskCovering.N29.Lower.Classification.FiveLink.starFace])
    (by simp [DiskCovering.N29.Lower.Classification.FiveLink.starFace,DiskCovering.N29.Lower.Classification.FiveLink.edge]) (by simp [DiskCovering.N29.Lower.Classification.FiveLink.starFace,DiskCovering.N29.Lower.Classification.FiveLink.edge]) dif.1 dif.2.1 dif.2.2
  have gm := (Finset.mem_filter.mp op.1).1
  have misses : ¬g⊆DiskCovering.N29.Lower.Classification.FiveLink.edge J i := fun sub => by
    have count := Finset.card_le_card sub
    rw [(D.incidences.faces g gm).1,DiskCovering.N29.Lower.Classification.FiveLink.edge_card] at count;omega
  obtain ⟨x,xm,xe⟩ := Finset.not_subset.mp misses
  have xj : x≠j := by intro eq;apply xe;rw [eq];exact Finset.mem_insert_self _ _
  have xk : x≠k := by intro eq;apply xe;rw [eq];exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have opp := physical sp unit M T pos gm xm
    (op.2.1 (Finset.mem_insert_self _ _)) (op.2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    xj xk dif.2.2
  apply paired_chart st opp
  exact (cap sp unit M T gm).trans (by norm_num [faceCap])

end
end DiskCovering.N29.Lower.Classification.OriginalScaled
