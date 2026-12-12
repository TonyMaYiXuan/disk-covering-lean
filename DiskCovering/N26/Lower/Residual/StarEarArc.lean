module

public import DiskCovering.N26.Lower.Residual.StarTerminalSum

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star.EarArc
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open Geometry.Basic (length length_vsub_triangle)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)

open DiskCovering.N26.Lower.Classification Geometry.UnitDiskVoronoi Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Geometry.Basic.VectorAngle Energy.Analytic.RadialEndpointCapacity DiskCovering.N26.Lower.Residual.Star.Envelope DiskCovering.N26.Lower.Residual.ShellTurns DiskCovering.N26.Lower.Residual.Star.RepeatArc Energy.SupportCapacity.AngleIncrement Geometry.Basic.AngleIncrement DiskCovering.N26.Lower.Residual.Star.GroupCircle
open scoped Classical BigOperators
noncomputable section

variable {D : RadialStrictVoronoiCover 26 workingUpper} (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D))

structure Chart (i : Fin C.cycle.length) where
  face : D.Face
  left : C.cycle.vertex ((finRotate _).symm i)∈face.val
  mid : C.cycle.vertex i∈face.val
  right : C.cycle.vertex (finRotate _ i)∈face.val

theorem actual (A : Classification.ActualCentral.Frame D.center D.rho D.boundary) (hm : D.m=26) (hb : D.B=17)
    {z : Fin D.m} (hz : deepSites D.center={z}) (h7 : (neighbors D.center z).card=7)
    (i : Fin C.cycle.length) (miss : nearFlag C z i=false) : Nonempty (Chart C i) := by
  have root : A.root.val=z := by
    have h : A.root.val∈deepSites D.center := Finset.mem_sdiff.mpr ⟨A.root.property,A.rootDeep⟩
    rwa [hz,Finset.mem_singleton] at h
  obtain ⟨_,_,total⟩ := seventeen_frame_size D le_rfl A C hm hb
  obtain ⟨f,p,q,r⟩ := missing_face C A total (Classification.ActualCentral.full_at_seventeen D A hb hm)
    (root.symm ▸ h7) i (root.symm ▸ miss)
  exact ⟨⟨f,p,q,r⟩⟩

variable {C} {i : Fin C.cycle.length} (T : Chart C i)

def Chart.angle (j : Fin C.cycle.length) := Geometry.Basic.VectorAngle.angle T.face.witness (site C j)

theorem Chart.rod (j : Fin C.cycle.length) (mem : C.cycle.vertex j∈T.face.val) :
    sqDist (site C j) T.face.witness≤workingUpper^2 := by
  rw [sqDist_swap]
  apply cell_distance_le (Geometry.Radial.RadialNormalization.covers_mono_radius D.covering D.rho_lt.le)
  exact T.face.witness_mem D.normalizedCover.no_three_collinear _ mem

private theorem high (j : Fin C.cycle.length) : workingUpper<length (site C j) := by
  have h := (original_shell_range C j).1
  change 126/100≤length (scaledSite D.center (C.cycle.vertex j)) at h
  rw [scaled_length] at h
  change workingUpper<length (D.center (C.cycle.vertex j))
  have bound := (mul_lt_mul_of_pos_right (by norm_num : (1:ℝ)<126/100) workingUpper_pos).trans_le
    ((le_div_iff₀ workingUpper_pos).mp h)
  simpa only [one_mul] using bound

theorem Chart.radial : workingUpper*(shellRadius C i-1)≤length T.face.witness := by
  have e := length_le_radius_of_sqDist_le workingUpper_pos.le (T.rod i T.mid)
  have t := length_vsub_triangle (site C i) T.face.witness (0,0)
  rw [length_vsub_zero,length_vsub_zero] at t
  change workingUpper*(length (scaledSite D.center (C.cycle.vertex i))-1)≤_
  rw [scaled_length]
  have u := workingUpper_pos.ne'
  have eq : workingUpper*(length (site C i)/workingUpper-1)=length (site C i)-workingUpper := by
    field_simp [u]
  change workingUpper*(length (site C i)/workingUpper-1)≤_
  rw [eq]
  linarith only [t,e]

private theorem Chart.pos : 0<length T.face.witness := by
  have e := T.radial
  have h := (original_shell_range C i).1
  nlinarith only [e,mul_pos workingUpper_pos (show 0<shellRadius C i-1 by linarith only [h])]

theorem Chart.cap (j : Fin C.cycle.length) (mem : C.cycle.vertex j∈T.face.val) :
    T.angle j≤Real.arcsin (1/shellRadius C j) := by
  have e := rod_angle_cap workingUpper_pos.le (high j) (sqDist_swap _ _ ▸ T.rod j mem)
  change Geometry.Basic.VectorAngle.angle T.face.witness (site C j)≤Real.arcsin (1/length (scaledSite D.center (C.cycle.vertex j)))
  rw [scaled_length,angle_symm]
  change _≤Real.arcsin (1/(length (site C j)/workingUpper))
  convert e using 1
  congr 1
  field_simp [workingUpper_pos.ne',(shell_positive C j).ne']

private theorem Chart.relative (j : Fin C.cycle.length) (mem : C.cycle.vertex j∈T.face.val) :
    |signedIncrement T.face.witness (site C j)|<Real.pi/2 := by
  rw [abs_signedIncrement T.pos (shell_positive C j),angle_symm]
  exact (rod_angle_cap workingUpper_pos.le (high j) (sqDist_swap _ _ ▸ T.rod j mem)).trans_lt
    (Real.arcsin_lt_pi_div_two.mpr ((div_lt_one (workingUpper_pos.trans (high j))).mpr (high j)))

private theorem Chart.adds (j k : Fin C.cycle.length) (a : C.cycle.vertex j∈T.face.val)
    (b : C.cycle.vertex k∈T.face.val) : signedIncrement (site C j) (site C k)=
      signedIncrement T.face.witness (site C k)-signedIncrement T.face.witness (site C j) := by
  obtain ⟨n,h⟩ := seam (shell_positive C j) (shell_positive C k) T.pos
  let x := signedIncrement T.face.witness (site C j)
  let y := signedIncrement T.face.witness (site C k)
  let s := signedIncrement (site C j) (site C k)
  have a0 := abs_lt.mp (T.relative j a)
  have b0 := abs_lt.mp (T.relative k b)
  have s0 : |s|≤Real.pi := Complex.abs_arg_le_pi _
  rcases lt_trichotomy n 0 with neg|zero|pos
  · have hn : (n:ℝ)≤-1 := by exact_mod_cast (show n≤-1 by omega)
    have hl := mul_le_mul_of_nonneg_right hn (by positivity : 0≤2*Real.pi)
    exfalso; linarith only [h,a0.1,b0.2,(abs_le.mp s0).1,hl]
  · simpa only [zero,Int.cast_zero,zero_mul,add_zero] using h
  · have hn : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
    have hl := mul_le_mul_of_nonneg_right hn (by positivity : 0≤2*Real.pi)
    exfalso; linarith only [h,a0.2,b0.1,(abs_le.mp s0).2,hl]

/-- The ear triangle admits a single physical angular lift through its own
circumcenter. Its two terminal angles alone pay the signed turn of its rim. -/
theorem Chart.winding (di : (finRotate _).symm i≠i) :
    2*Real.pi≤T.angle ((finRotate _).symm i)+T.angle (finRotate _ i)+
      ∑ j,if j=(finRotate _).symm i ∨ j=i then 0 else endpointTotal C j := by
  let r := finRotate C.cycle.length
  let p := r.symm i
  let δ := fun j => signedIncrement (site C j) (site C (r j))
  let W := T.face.witness
  have back : r p=i := r.apply_symm_apply i
  have l : δ p=signedIncrement W (site C i)-signedIncrement W (site C p) := by
    change signedIncrement (site C p) (site C (r p))=_; rw [back]; exact T.adds p i T.left T.mid
  have m : δ i=signedIncrement W (site C (r i))-signedIncrement W (site C i) :=
    T.adds i (r i) T.mid T.right
  have a : |signedIncrement W (site C p)|=T.angle p := abs_signedIncrement T.pos (shell_positive C p)
  have b : |signedIncrement W (site C (r i))|=T.angle (r i) := abs_signedIncrement T.pos (shell_positive C _)
  have pair : δ p+δ i≤T.angle p+T.angle (r i) := by
    linarith only [l,m,a,b,neg_abs_le (signedIncrement W (site C p)),le_abs_self (signedIncrement W (site C (r i)))]
  have wind := mul_le_mul_of_nonneg_right (DiskCovering.N26.Lower.Residual.ShellTurns.winding C) (by positivity : 0≤2*Real.pi)
  rw [one_mul,Finset.sum_mul] at wind
  simp_rw [←physical_delta C] at wind
  change 2*Real.pi≤∑ j,δ j at wind
  let U := (Finset.univ : Finset (Fin C.cycle.length)) \ {p,i}
  have dec : (∑ j∈U,δ j)+(δ p+δ i)=∑ j,δ j := by
    have ne : p≠i := di
    have absent : p∉({i}:Finset _) := fun h => ne (Finset.mem_singleton.mp h)
    simpa only [U,Finset.sum_insert absent,Finset.sum_singleton]
      using (Finset.sum_sdiff (f:=δ) (Finset.subset_univ ({p,i}:Finset _)))
  have rest := Finset.sum_le_sum (s:=U) (fun j _ => (le_abs_self (δ j)).trans (endpoint_bound C j))
  have trim : (∑ j,if j=p ∨ j=i then 0 else endpointTotal C j)=∑ j∈U,endpointTotal C j := by
    rw [show U=Finset.univ.filter (fun j => ¬(j=p ∨ j=i)) by ext; simp [U],Finset.sum_filter]
    simp only [ite_not]
  change _≤T.angle p+T.angle (r i)+_
  rw [trim]
  linarith only [wind,dec,pair,rest]

end
end DiskCovering.N26.Lower.Residual.Star.EarArc
