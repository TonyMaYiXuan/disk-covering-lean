module

public import DiskCovering.N29.Lower.Classification.OriginalFaceArea
public import DiskCovering.N29.Lower.Classification.OriginalStarAngles
public import DiskCovering.N29.Lower.Classification.AnnularTriangle
public import DiskCovering.Geometry.Wheel.RelativeLiftAngle

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.OriginalArea
open Geometry.Basic (cross sqDist_pos vsmul vsub)
open Geometry.Radial (sqDist_swap)
open Geometry.Rod (orient)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteLinkEuler Geometry.Wheel.WheelTriangleGeometry Geometry.Basic.VectorAngle
open B17Unit22.OrdinaryFoot
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}

def p (d : Fin n→Point) (j : Fin n) := vsmul (q:ℝ) (d j)
def area {K : DiagramLabels n} (a : Orientation K) (d : Fin n→Point) (f : Finset (Fin n)) : ℝ :=
  if hf : f∈K.1 then tripleArea (p d) (a.val ⟨f,hf⟩)/2 else 0

theorem scaled_orient (a b c : Point) :
    orient (vsmul (q:ℝ) a) (vsmul (q:ℝ) b) (vsmul (q:ℝ) c)=(q:ℝ)^2*orient a b c := by
  dsimp [orient,cross,vsub,vsmul]; ring

theorem area_three {K : DiagramLabels n} (a : Orientation K) (pos : ∀ f,0<tripleArea d (a.val f))
    {i j k : Fin n} (hf : ({i,j,k}:Finset (Fin n))∈K.1) :
    area a d {i,j,k}=triangleArea (p d i) (p d j) (p d k) := by
  have scaledPos (f : ↥K.1) : 0<tripleArea (p d) (a.val f) := by
    let t := a.val f
    change 0<orient (p d t.1) (p d t.2.1) (p d t.2.2)
    rw [p,p,p,scaled_orient]
    exact mul_pos (by norm_num [q]) (pos f)
  exact raw_triangle a scaledPos hf

theorem stokes {K : DiagramLabels n} (a : Orientation K) (d : Fin n→Point) :
    ∑ f∈K.1,area a d f=∑ ij∈K.2,cross (p d ij.1) (p d ij.2)/2 := by
  let cost := fun e : Fin n×Fin n => cross (p d e.1) (p d e.2)/2
  have H := a.integral cost (fun e => by dsimp [cost,cross]; ring)
  rw [←H,←Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro f _
  let t := a.val f
  obtain ⟨_,ab,ac,bc⟩ := a.property.1 f
  have x : (t.1,t.2.1)≠(t.2.1,t.2.2) := fun h => ab (congrArg Prod.fst h)
  have y : (t.1,t.2.1)≠(t.2.2,t.1) := fun h => ac (congrArg Prod.fst h)
  have z : (t.2.1,t.2.2)≠(t.2.2,t.1) := fun h => bc (congrArg Prod.fst h)
  rw [area,dite_eq_left f.property]
  change orient (p d t.1) (p d t.2.1) (p d t.2.2)/2=
    ∑ ij∈({(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)}:Finset (Fin n×Fin n)),cost ij
  simp [cost,x,y,z,orient,cross,vsub]; ring

theorem absolute_cap (a : Orientation D.labels) (dpos : ∀ f,0<tripleArea d (a.val f))
    {M : ℕ} (least : CappedMinimum M n r d) (cap : r≤(Root.cap:ℝ)) {f : Finset (Fin n)}
    (hf : f∈D.labels.1) : area a d f≤13/10 := by
  obtain ⟨i,j,k,ij,ik,jk,eq⟩ := Finset.card_eq_three.mp (D.incidences.faces _ hf).1
  subst f
  obtain ⟨w,_,rods⟩ := D.face_rods least.covering hf
  have paid (s : Fin n) (hs : s∈({i,j,k}:Finset (Fin n))) :
      sqDist (vsmul (q:ℝ) w) (p d s)≤1^2 := by
    have scale : sqDist (vsmul (q:ℝ) w) (p d s)=(q:ℝ)^2*sqDist w (d s) := by dsimp [sqDist,p,vsmul]; ring
    rw [scale]
    have bound := (sqDist_swap w (d s)).trans_le (rods s hs).1
    have A := mul_le_mul_of_nonneg_left bound (sq_nonneg (q:ℝ))
    have R := pow_le_pow_left₀ least.covering.1 cap 2
    exact A.trans ((mul_le_mul_of_nonneg_left R (sq_nonneg (q:ℝ))).trans (by norm_num [q,Root.cap]))
  have A := triangle_shoelace_le (vsmul (q:ℝ) w) _ _ _ (paid i (by simp)) (paid j (by simp)) (paid k (by simp))
  have B := triangle_shoelace_le (vsmul (q:ℝ) w) _ _ _ (paid i (by simp)) (paid k (by simp)) (paid j (by simp))
  rw [area_three a dpos hf]
  dsimp only [triangleArea]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  rw [abs_le]
  dsimp only [cross,vsub] at A B ⊢
  constructor <;> nlinarith only [A,B]

/-- The scaled area of an actual face is bounded using one original corner
and the same circumcircle witness as the original diagram. -/
theorem corner_cap {m : ℕ} (a : Orientation D.labels) (pos : ∀ f,0<tripleArea d (a.val f))
    (M : CappedMinimum m n r d) (cap : r≤(Root.cap:ℝ))
    {f : Finset (Fin n)} (hf : f∈D.labels.1) {s : Fin n} (sm : s∈f) :
    let β := DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f s
    β∈Set.Icc (0:ℝ) Real.pi ∧ area a d f≤Real.sin (2*β)/2+Real.sin β := by
  have rm := Finset.card_erase_of_mem sm
  rw [(D.incidences.faces _ hf).1] at rm
  obtain ⟨j,k,jk,rest⟩ := Finset.card_eq_two.mp (show (f.erase s).card=2 by omega)
  have js : j∈f.erase s := rest.symm ▸ Finset.mem_insert_self _ _
  have ks : k∈f.erase s := rest.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨js,jf⟩ := Finset.mem_erase.mp js
  obtain ⟨ks,kf⟩ := Finset.mem_erase.mp ks
  have eq : f={s,j,k} := by rw [←rest,Finset.insert_erase sm]
  let β := DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f s
  have chart := B17Unit22.FanTriangle.actual M D.incidences.recurs cap hf sm jf kf js.symm ks.symm jk
  have ang : B17Unit22.FanTriangle.corner (p d s) (p d j) (p d k)=β := by
    rw [show β=angle (vsub (d j) (d s)) (vsub (d k) (d s)) by
      dsimp only [β];rw [eq,DiskCovering.N29.Lower.Classification.OriginalAngles.corner_three d js.symm ks.symm jk]]
    have move (x y : Point) : vsub (vsmul (q:ℝ) x) (vsmul (q:ℝ) y)=vsmul (q:ℝ) (vsub x y) := by
      apply Prod.ext <;> dsimp [vsub,vsmul] <;> ring
    unfold B17Unit22.FanTriangle.corner; simp only [p,move]
    exact Geometry.Wheel.RelativeLiftAngle.angle_smul (by norm_num [q]) (by norm_num [q])
      (Real.sqrt_pos.mpr (sqDist_pos (M.distinct.ne js))) (Real.sqrt_pos.mpr (sqDist_pos (M.distinct.ne ks)))
  obtain ⟨R,R0,R1,_,bound⟩ := B17Unit22.FanOuter.apex_bound chart
  change triangleArea (p d s) (p d j) (p d k) ≤ R^2 *
    (Real.sin (2*B17Unit22.FanTriangle.corner (p d s) (p d j) (p d k))/2 +
      Real.sin (B17Unit22.FanTriangle.corner (p d s) (p d j) (p d k))) at bound
  rw [ang] at bound
  have domain : β∈Set.Icc (0:ℝ) Real.pi := ang ▸ angle_mem_Icc _ _
  have trig : 0≤Real.sin (2*β)/2+Real.sin β := by
    have m := mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi domain.1 domain.2)
      (show 0≤1+Real.cos β by linarith only [Real.neg_one_le_cos β])
    rw [Real.sin_two_mul]; nlinarith only [m]
  have same : area a d f=triangleArea (p d s) (p d j) (p d k) := by
    rw [eq]; exact area_three a pos (eq ▸ hf)
  refine ⟨domain, ?_⟩
  rw [same]
  exact bound.trans (mul_le_of_le_one_left trig (by simpa using pow_le_pow_left₀ R0 R1 2))

end
end DiskCovering.N29.Lower.Classification.OriginalArea

namespace DiskCovering.N29.Lower.Classification.FifteenOuter

open scoped Classical BigOperators
noncomputable section

variable {n : ℕ}

def innerAngle (d : Fin n→Point) (f : Finset (Fin n)) : ℝ :=
  ∑ i∈f \ positiveOwners d,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f i

def ownerAngle (d : Fin n→Point) (f : Finset (Fin n)) : ℝ :=
  ∑ i∈f∩positiveOwners d,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f i

end
end DiskCovering.N29.Lower.Classification.FifteenOuter
