module

public import DiskCovering.N29.Lower.B17.ProviderProfilePrice
public import DiskCovering.Energy.Analytic.RadialEndpointCapacity

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.ProviderProfile
open Geometry.Basic (dot length length_nonneg length_sq length_vsub_triangle vsub)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea Classification.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter Geometry.Wheel.WheelTriangleGeometry Geometry.Basic.SignedAngle
open scoped BigOperators
private theorem swap_dist (x y : Point) : sqDist x y=sqDist y x := by dsimp [sqDist];ring
theorem radial_gap {u v : Point} (close : sqDist u v≤1) : length u-1≤length v := by
  have k : length u≤length (vsub u v)+length v := by simpa [vsub] using length_vsub_triangle u v (0,0)
  have h : length (vsub u v)≤1 := by
    apply (sq_le_sq₀ (length_nonneg _) (by norm_num)).mp
    rw [length_sq,one_pow]
    exact close
  linarith only [h,k]

theorem midpoint_rod {u v o : Point} (a : sqDist u o≤1) (b : sqDist v o≤1) : sqDist u v≤4 := by
  have h := same_ball (r:=1) (by simpa using a) (by simpa using b)
  norm_num at h;exact h
private theorem positive {u o : Point} (far : 1<length u) (near : sqDist u o≤1) : 0<dot o u :=
  Geometry.Basic.SignedAngle.dot_pos_of_common_disk (r:=1) (by norm_num) far (by rw [swap_dist];simpa using near)

theorem shell_add {s u v o : Point} (hu : 3<length u) (hv : 3<length v)
    (hs : sqDist s o≤1) (ua : sqDist u o≤1) (vb : sqDist v o≤1) :
    value s v-value s u=value u v := by
  have high := radial_gap ua
  have near := radial_gap (show sqDist o s≤1 by rwa [swap_dist])
  have h := value_add_of_halfPlane (positive (by linarith only [hu,high,near]) hs)
    (positive (by linarith) ua) (positive (by linarith) vb)
  linarith only [h]

theorem single_cost {s v u o : Point} (hu : 3<length u)
    (a : sqDist s o≤1) (b : sqDist v o≤1) (c : sqDist u o≤1) :
    value s u-value v u≤2*Real.arcsin (1/(length u-1)) := by
  have high := radial_gap c
  have ns := radial_gap (show sqDist o s≤1 by rwa [swap_dist])
  have nv := radial_gap (show sqDist o v≤1 by rwa [swap_dist])
  have h := value_add_of_halfPlane (positive (by linarith only [hu,high,ns]) a)
    (positive (by linarith only [hu,high,nv]) b) (positive (by linarith only [hu]) c)
  have bound := Geometry.Rod.AngularWitness.common_witness_angle (w:=o) (x:=s) (y:=v) (r:=1) (by norm_num) (by linarith only [hu,high])
    (by simpa using a) (by simpa using b)
  have c' := Real.arcsin_le_arcsin (one_div_le_one_div_of_le (by linarith : 0<length u-1) high)
  have mag := le_abs_self (value s v)
  rw [abs_value] at mag
  linarith only [h,mag,bound,c']

theorem multiple_cost {s t u : Point} (hu : 3<length u) (a : sqDist s u≤4) (b : sqDist t u≤4) :
    value s u-value t u≤2*Real.arcsin (2/length u) := by
  have m (x : Point) (h : sqDist x u≤4) : |value x u|≤Real.arcsin (2/length u) := by
    rw [abs_value,Geometry.Basic.VectorAngle.angle_symm]
    exact Energy.Analytic.RadialEndpointCapacity.rod_angle_cap (by norm_num) (by linarith) (by norm_num; exact h)
  linarith only [(abs_le.mp (m s a)).2,(abs_le.mp (m t b)).1]

theorem physical_radius {w : List Int} {p : Nat→Point} (D : Ring w p) (i : Fin 17) :
    (3609/800:ℝ)-1≤length (p i.val) ∧ length (p i.val)≤3609/800 := by
  obtain ⟨z,m,h,_⟩ := D.switches i
  have qlen : length z=(q:ℝ) := (sq_eq_sq₀ (length_nonneg _) (by norm_num [q])).mp ((length_sq _).trans m)
  have hi := radial_gap (show sqDist z (p i.val)≤1 by rwa [swap_dist])
  rw [qlen] at hi
  have upper := (D.radial i).2
  norm_num [q] at hi upper
  exact ⟨by linarith only [hi],upper⟩

theorem footprint_sum {w : List Int} {p : Nat→Point} (D : Ring w p) :
    Real.pi≤∑ i : Fin 17,foot (length (p i.val)) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (le_abs_self _).trans (handover D i))
  rw [D.winding,Finset.sum_add_distrib] at h
  have perm : (∑ i : Fin 17,foot (length (p ((i.val+1)%17))))=∑ i : Fin 17,foot (length (p i.val)) := by
    simp [Fin.sum_univ_succ]; ring
  rw [perm] at h;linarith only [h]
end DiskCovering.N29.Lower.B17.B17Unit22.ProviderProfile
