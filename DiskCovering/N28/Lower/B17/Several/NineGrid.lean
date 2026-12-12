module

public import DiskCovering.N28.Lower.B17.K10.Grid
import DiskCovering.Geometry.Rod.MeshCertificate
public import DiskCovering.N28.Lower.B17.Several.NineOrigin

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Several.Nine
open Root (upperRadius)
open Geometry.Basic (disk_contains_barycentric length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vadd vsmul vsub)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open K10.TenGrid (Triangle Parameter P Contains radiusAt center mid)
open K10.TenOrientation (Triple corners)
open scoped BigOperators Classical

def full : Triangle:=⟨(0,0),(1,0),(0,1)⟩
/-- The two vertex-centered children use the original source's cyclic order. -/
def child (T : Triangle) (i : Fin 4):Triangle:=
  let x:=mid T.a T.b
  let y:=mid T.b T.c
  let z:=mid T.c T.a
  ![⟨T.a,x,z⟩,⟨T.b,y,x⟩,⟨T.c,z,y⟩,⟨x,y,z⟩] i
def mesh (p : List (Fin 4)):=p.foldl child full
def sqRadius (p : List (Fin 4)):ℚ:=
  let T:=mesh p
  max (radiusAt (center T) T.a) (max (radiusAt (center T) T.b) (radiusAt (center T) T.c))

noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C} (M : Model A) (F : Origin M)

theorem start : Contains (mesh []) (F.weights 1) (F.weights 2):=by
  refine ⟨F.weights,F.nonneg,F.one,?_,?_⟩ <;> simp [mesh,full,P,Fin.sum_univ_succ]
theorem descend {u v : ℝ} (p : List (Fin 4)) (h : Contains (mesh p) u v) :
    ∃ q,Contains (mesh (p++[q])) u v:=by
  obtain ⟨q,hq⟩:=K10.TenGrid.descent h
  refine ⟨q,?_⟩
  simp only [mesh,List.foldl_append,List.foldl_cons,List.foldl_nil]
  fin_cases q
  · exact hq
  · exact Geometry.Rod.MeshCertificate.triangle_cycle.mp hq
  · exact Geometry.Rod.MeshCertificate.triangle_cycle.mpr hq
  · exact hq

private theorem add_len (a b : Point):length (vadd a b)≤length a+length b:=by
  have sum:=length_vsub_triangle (vadd a b) b (0,0)
  rw [length_vsub_zero,length_vsub_zero,show vsub (vadd a b) b=a by ext <;> simp [vsub,vadd]] at sum
  exact sum

private theorem scale_len (t : ℝ) (a : Point):length (vsmul t a)= |t| * length a:=by
  have e:length (vsmul t a)^2= (|t| * length a)^2:=by
    rw [length_sq,mul_pow,sq_abs,length_sq]
    unfold vsmul sqNorm
    ring
  nlinarith only [e,length_nonneg (vsmul t a),mul_nonneg (abs_nonneg t) (length_nonneg a)]

/-- Moving between parameter points uses the three rods to the *same* actual
witness, with the origin fixed. The L1 distance in barycentric parameters
therefore costs at most one original disk radius per unit. -/
private theorem move (hn : NormalizedCover d upperRadius) (m p : Parameter) :
    length (vsub (bary M F.triangle (P m)) (bary M F.triangle (P p)))≤(radiusAt m p:ℝ)*upperRadius:=by
  let W:=(physical M F.triangle F.member).witness
  let D:=vsub (d (M.T.node F.triangle.1)) W
  let X:=vsub (d (M.T.node F.triangle.2.1)) W
  let Y:=vsub (d (M.T.node F.triangle.2.2)) W
  let t:ℝ:=(P p).1+(P p).2-((P m).1+(P m).2)
  let u:ℝ:=(P m).1-(P p).1
  let v:ℝ:=(P m).2-(P p).2
  have near (i : Fin 28) (hi : i∈(physical M F.triangle F.member).val) : length (vsub (d i) W)≤upperRadius:=by
    rw [length_vsub_swap]
    exact length_le_radius_of_sqDist_le hn.covering.1
      (cell_distance_le hn.covering ((physical M F.triangle F.member).witness_mem hn.no_three_collinear i hi))
  have ds : length D ≤ upperRadius := near (M.T.node F.triangle.1) (by rw [vertices];simp)
  have xs : length X ≤ upperRadius := near (M.T.node F.triangle.2.1) (by rw [vertices];simp)
  have ys : length Y ≤ upperRadius := near (M.T.node F.triangle.2.2) (by rw [vertices];simp)
  have id : vsub (bary M F.triangle (P m)) (bary M F.triangle (P p))=
      vadd (vsmul t D) (vadd (vsmul u X) (vsmul v Y)):=by
    ext <;> dsimp [bary,vsub,vadd,vsmul,t,u,v,D,X,Y] <;> ring
  rw [id]
  have a:=add_len (vsmul t D) (vadd (vsmul u X) (vsmul v Y))
  have b:=add_len (vsmul u X) (vsmul v Y)
  rw [scale_len] at a
  rw [scale_len,scale_len] at b
  have idr : (radiusAt m p:ℝ)=|t|+|u|+|v|:=by
    simp only [radiusAt,t,u,v,Rat.cast_add,Rat.cast_sub,Rat.cast_abs]; rw [abs_sub_comm ((m.1:ℝ)+m.2)]
  rw [idr]
  linarith only [a,b,mul_le_mul_of_nonneg_left ds (abs_nonneg t),
    mul_le_mul_of_nonneg_left xs (abs_nonneg u),mul_le_mul_of_nonneg_left ys (abs_nonneg v)]

/-- Checked small cells give the precise physical centroid rod used in a
price. Uniform convexity of the disk transports the bound from its three
parameter vertices to every closed point of the cell. -/
private theorem centroid (hn : NormalizedCover d upperRadius) {T : Triangle} {R : ℚ}
    (contains : Contains T (F.weights 1) (F.weights 2))
    (rad : ∀ p∈[T.a,T.b,T.c],radiusAt (center T) p≤R) :
    sqNorm (bary M F.triangle (P (center T)))≤((R:ℝ)*upperRadius)^2:=by
  obtain ⟨w,nonneg,sum,x,y⟩:=contains
  let ps:Fin 3→Parameter:=![T.a,T.b,T.c]
  let z (i : Fin 3):=bary M F.triangle (P (ps i))
  have rep : (∑ i,w i*(z i).1)=0 ∧ (∑ i,w i*(z i).2)=0 :=by
    simp [Fin.sum_univ_succ,P] at x y sum
    have h0 : w 0=1-w 1-w 2:=by linarith
    have uu:=F.fst
    have vv:=F.snd
    have sumW:=F.one
    simp [Fin.sum_univ_succ,select] at uu vv sumW
    have w0:F.weights 0=1-F.weights 1-F.weights 2:=by linarith only [sumW]
    rw [w0] at uu vv
    rw [←x,←y,h0] at uu vv
    constructor <;> simp [Fin.sum_univ_succ,z,ps,bary,h0] <;> first | linear_combination uu | linear_combination vv
  have u0:=hn.covering.1
  have bound (i : Fin 3) : sqDist (z i) (bary M F.triangle (P (center T)))≤((R:ℝ)*upperRadius)^2:=by
    have h:=move M F hn (center T) (ps i)
    have m : ps i∈[T.a,T.b,T.c]:=by fin_cases i <;> simp [ps]
    have g : (radiusAt (center T) (ps i):ℝ)≤R:=by exact_mod_cast rad (ps i) m
    have le := h.trans (mul_le_mul_of_nonneg_right g u0)
    rw [length_vsub_swap] at le
    have hsq := pow_le_pow_left₀ (length_nonneg _) le 2
    rw [length_sq] at hsq
    exact hsq
  have h:=disk_contains_barycentric w z (0,0) (bary M F.triangle (P (center T))) ((R:ℝ)*upperRadius)
    nonneg sum rep.1 rep.2 bound
  simpa [sqDist,sqNorm] using h

theorem center_bound (hn : NormalizedCover d upperRadius) (p : List (Fin 4))
    (hit : Contains (mesh p) (F.weights 1) (F.weights 2)) :
    sqNorm (bary M F.triangle (P (center (mesh p))))≤((sqRadius p:ℝ)*upperRadius)^2:=by
  apply centroid M F hn hit
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

end
end DiskCovering.N28.Lower.B17.Several.Nine
