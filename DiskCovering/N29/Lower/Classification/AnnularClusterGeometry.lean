module

public import DiskCovering.N29.Lower.Classification.AnnularClusterRun
public import DiskCovering.N29.Lower.Classification.OriginalScaledFaceArea
public import DiskCovering.N29.Lower.Classification.AnnularApexEndpoints

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open Geometry.Basic (length length_sq length_vsub_swap sqDist_pos vsmul vsub)
open DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.B17Unit22 B17Unit22.OrdinaryFoot Geometry.Basic.VectorAngle Geometry.Wheel.WheelTriangleGeometry
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}

def halfChord (a b : Point) := Real.arcsin (length (vsub a b)/2)

theorem halfChord_comm (a b : Point) : halfChord a b=halfChord b a := by
  simp only [halfChord,length_vsub_swap a b]

structure EdgePrice (a b c : Point) : Prop where
  lo : 0≤halfChord b c
  hi : halfChord b c≤Real.pi/2
  side : 2*Real.sin (halfChord b c)=length (vsub b c)
  corner : halfChord b c≤B17Unit22.FanTriangle.corner a b c
  cost : triangleArea a b c≤g (halfChord b c)

/-- Every original face supplies its own circle. The comparison applies to
either neighbor of any given side, even if its opposite angle is obtuse. -/
theorem edge_price (a b c : Point) (H : B17Unit22.FanTriangle.Chart a b c) (dp : 0<length (vsub b c)) :
    EdgePrice a b c := by
  let φ := halfChord b c
  let δ := length (vsub b c)
  let β := B17Unit22.FanTriangle.corner a b c
  obtain ⟨R,R0,R1,sq,area⟩ := B17Unit22.FanOuter.apex_bound H
  have ang : β∈Set.Icc 0 Real.pi := angle_mem_Icc _ _
  have sinB := Real.sin_nonneg_of_nonneg_of_le_pi ang.1 ang.2
  have ds : δ^2=sqDist b c := length_sq _
  have side : δ=2*R*Real.sin β := (sq_eq_sq₀ dp.le
    (mul_nonneg (mul_nonneg (by norm_num) R0) sinB)).mp (by nlinarith only [ds,sq])
  have sb : 0<Real.sin β := by
    by_contra! z
    linarith only [side,dp,mul_nonpos_of_nonneg_of_nonpos (show 0≤2*R by linarith) z]
  have br : β∈Set.Ioo 0 Real.pi := ⟨lt_of_le_of_ne ang.1 (fun z => by rw [←z,Real.sin_zero] at sb;exact (lt_irrefl _ sb)),
    lt_of_le_of_ne ang.2 (fun z => by rw [z,Real.sin_pi] at sb;exact (lt_irrefl _ sb))⟩
  have dsin : δ/2≤Real.sin β := by nlinarith only [side,mul_le_mul_of_nonneg_right R1 sb.le]
  have z : 0≤δ/2 := div_nonneg dp.le (by norm_num)
  have lo : 0≤φ := by simpa [φ,halfChord,δ] using Real.arcsin_le_arcsin z
  have hi : φ≤Real.pi/2 := Real.arcsin_le_pi_div_two _
  have si : Real.sin φ=δ/2 := Real.sin_arcsin (by linarith only [z]) (dsin.trans (Real.sin_le_one _))
  have co := Real.cos_nonneg_of_mem_Icc (show φ∈Set.Icc (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith only [lo,Real.pi_pos],hi⟩)
  have cmp : φ≤β := by
    by_cases h : β≤Real.pi/2
    · have u := Real.arcsin_le_arcsin dsin
      rwa [Real.arcsin_sin (by linarith only [ang.1,Real.pi_pos]) h] at u
    · exact hi.trans (le_of_not_ge h)
  have bound := B17Unit22.FanOuter.endpoint_cap (k:=0) dp R0 R1 br side
  change R^2*(Real.sin (2*β)/2+Real.sin β)+0*β≤max (δ*(1+Real.cos φ)/2+0*φ)
    (δ*(1-Real.cos φ)/2+0*(Real.pi-φ)) at bound
  simp only [zero_mul,add_zero] at bound
  rw [max_eq_left (by nlinarith only [mul_nonneg dp.le co])] at bound
  refine ⟨lo,hi,by linarith only [si],cmp,?_⟩
  change triangleArea a b c≤g φ
  unfold g
  rw [Real.sin_two_mul,si]
  nlinarith only [area,bound]

theorem scaled_length_pos (M : CappedMinimum 29 n r d) {j k : Fin n} (neq : j≠k) :
    0<length (vsub (p d j) (p d k)) := by
  apply Real.sqrt_pos.mpr
  change 0<sqDist (p d j) (p d k)
  have scaled : sqDist (p d j) (p d k)=(q:ℝ)^2*sqDist (d j) (d k) := by
    dsimp [sqDist,p,vsmul];ring
  rw [scaled];exact mul_pos (by norm_num [q]) (sqDist_pos (M.distinct.ne neq))

theorem actual_edge (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    {f : Finset (Fin n)} (hf : f∈D.labels.1) {i j k : Fin n} (hi : i∈f) (hj : j∈f) (hk : k∈f)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) : EdgePrice (p d i) (p d j) (p d k) :=
  edge_price _ _ _ (B17Unit22.FanTriangle.actual M D.incidences.recurs hu hf hi hj hk ij ik jk) (scaled_length_pos M jk)

theorem g_pair {φ ψ : ℝ} (a : φ∈Set.Icc 0 (Real.pi/2)) (b : ψ∈Set.Icc 0 (Real.pi/2)) :
    g φ+g ψ≤2*g ((φ+ψ)/2) ∧ Real.sin φ*Real.sin ψ≤(Real.sin ((φ+ψ)/2))^2 := by
  let x := (φ+ψ)/2
  have sx := Real.sin_nonneg_of_nonneg_of_le_pi (x:=x) (by dsimp [x];linarith only [a.1,b.1])
    (by dsimp [x];linarith only [a.2,b.2,Real.pi_pos])
  have st := Real.sin_nonneg_of_nonneg_of_le_pi (x:=2*x) (by dsimp [x];linarith only [a.1,b.1])
    (by dsimp [x];linarith only [a.2,b.2])
  have pair (u v : ℝ) (non : 0≤Real.sin ((u+v)/2)) :
      Real.sin u+Real.sin v≤2*Real.sin ((u+v)/2) := by
    rw [Real.sin_add_sin]
    exact mul_le_of_le_one_right (by linarith) (Real.cos_le_one _)
  have double : (2*φ+2*ψ)/2=2*x := by dsimp [x];ring
  have g1 := pair φ ψ sx
  have g2 := pair (2*φ) (2*ψ) (by rwa [double])
  rw [double] at g2
  constructor
  · change _≤2*g x;dsimp only [g];linarith only [g1,g2]
  · have pr := Real.cos_sub φ ψ
    have ad := Real.cos_add φ ψ
    have di := Real.cos_two_mul x
    have unit := Real.sin_sq_add_cos_sq x
    have sum : φ+ψ=2*x := by dsimp [x];ring
    rw [sum,di] at ad
    change _≤(Real.sin x)^2
    nlinarith only [pr,ad,unit,Real.cos_le_one (φ-ψ)]

/-- The two marked sides meet at a. The opposite corner prices in this
same inner triangle bound its included angle and therefore its true area. -/
theorem two_area {a b c : Point} (h : B17Unit22.FanTriangle.Chart a b c)
    (pb : EdgePrice b c a) (pc : EdgePrice c a b) :
    let x := (halfChord c a+halfChord a b)/2
    triangleArea a b c≤2*(Real.sin x)^2*factor x := by
  let φ := halfChord c a
  let ψ := halfChord a b
  let x := (φ+ψ)/2
  let α := B17Unit22.FanTriangle.corner a b c
  have ang : α∈Set.Icc 0 Real.pi := angle_mem_Icc _ _
  have sum := h.1
  have am : α≤Real.pi-2*x := by
    dsimp only [x,φ,ψ,α]
    linarith only [sum,pb.corner,pc.corner]
  have beta : Real.sin α≤factor x := by
    unfold factor
    split
    next large =>
      have maxx : 2*x≤Real.pi := by dsimp [x,φ,ψ];linarith only [pb.hi,pc.hi]
      rw [←Real.sin_pi_sub (2*x)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ang.1,Real.pi_pos])
        (by linarith only [large]) am
    next _ => exact Real.sin_le_one _
  have sign := Real.sin_nonneg_of_nonneg_of_le_pi ang.1 ang.2
  have u := g_pair ⟨pb.lo,pb.hi⟩ ⟨pc.lo,pc.hi⟩
  have sb := Real.sin_nonneg_of_nonneg_of_le_pi pb.lo (pb.hi.trans (by linarith only [Real.pi_pos]))
  have sc := Real.sin_nonneg_of_nonneg_of_le_pi pc.lo (pc.hi.trans (by linarith only [Real.pi_pos]))
  have B := mul_le_mul u.2 beta sign (sq_nonneg _)
  have eq := triangleArea_eq_of_gram ang.1 ang.2 (Geometry.Basic.VectorAngle.gram (vsub b a) (vsub c a))
  rw [length_vsub_swap b a,←pc.side,←pb.side] at eq
  change triangleArea a b c≤2*(Real.sin x)^2*factor x
  nlinarith only [B,eq]

end
end DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
