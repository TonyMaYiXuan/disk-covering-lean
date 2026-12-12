module

public import DiskCovering.N29.Lower.B17.K10.OuterFaces

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross dot dot_le_length_mul length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqDist_pos sqNorm sqNorm_nonneg sqNorm_scale vsmul vsub)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

/-- Cartesian real and imaginary parts of the same complex quotient X/Y. -/
def ratio (X Y : Point) : Point := (dot X Y/sqNorm Y,cross Y X/sqNorm Y)

theorem gram (X Y : Point) : (dot X Y)^2+(cross Y X)^2=sqNorm X*sqNorm Y := by
  dsimp [dot,cross,sqNorm];ring

theorem chord_ratio {X Y : Point} (yp : 0<length Y) :
    sqDist X Y=sqNorm Y*((1-(ratio X Y).1)^2+(ratio X Y).2^2) := by
  have positive : 0<sqNorm Y := length_sq Y ▸ sq_pos_of_pos yp
  have e : sqDist X Y=sqNorm X+sqNorm Y-2*dot X Y := by dsimp [sqDist,sqNorm,dot];ring
  rw [e];unfold ratio
  dsimp only
  field_simp [positive.ne']
  have h := congrArg (fun z : ℝ => sqNorm Y*z) (gram X Y)
  nlinarith only [gram X Y,h]

/-- The inward radial witness on the actual covered central circle
strictly bounds the real projection onto the far center. -/
theorem inward_ratio {X Y : Point} (xy : X≠Y) (order : length X≤length Y)
    (cover : ∀ p : Point,length p≤(testR:ℝ) → sqDist p X<1 ∨ sqDist p Y<1) :
    0<length Y ∧ (ratio X Y).1≤1 ∧ (ratio X Y).1*length Y<(eccentricity:ℝ) := by
  let y := length Y
  have far0 : 0<y := by
    have dist : 0<length (vsub Y X) := Real.sqrt_pos.mpr (sqDist_pos xy.symm)
    have tri := length_vsub_triangle Y (0,0) X
    rw [length_vsub_zero,length_zero_vsub] at tri
    dsimp [y];linarith only [dist,order,tri]
  have sqy : y^2=sqNorm Y := length_sq Y
  have normpos : 0<sqNorm Y := sqy ▸ sq_pos_of_pos far0
  let u := vsmul (1/y) Y
  have un : sqNorm u=1 := by
    dsimp only [u]
    rw [sqNorm_scale,←sqy]
    field_simp [far0.ne']
  have len : length u=1 := by rw [length,un,Real.sqrt_one]
  have product (Z : Point) : dot Z u=dot Z Y/y := by
    dsimp [u,dot,vsmul];ring
  have dy : dot Y u=y := by
    rw [product,show dot Y Y=sqNorm Y by dsimp [dot,sqNorm];ring,←sqy];field_simp [far0.ne']
  have ratio_eq : (ratio X Y).1*y=dot X u := by
    rw [product];change dot X Y/sqNorm Y*y=_
    rw [←sqy];field_simp [far0.ne']
  let p := vsmul (-(testR:ℝ)) u
  have non : 0≤(testR:ℝ) := by norm_num [testR,B18.Classification.Eighteen.Chord.q]
  have plen : length p=(testR:ℝ) := by
    dsimp only [p]
    rw [length,sqNorm_scale,un,mul_one,Real.sqrt_sq_eq_abs,abs_neg,abs_of_nonneg non]
  have projbound (Z : Point) (hit : sqDist p Z<1) : (testR:ℝ)+dot Z u<1 := by
    have leg : length (vsub Z p)<1 := by
      rw [length_vsub_swap]
      have sq : length (vsub p Z)^2=sqDist p Z := length_sq _
      nlinarith only [sq,hit,length_nonneg (vsub p Z)]
    have cauchy := dot_le_length_mul (vsub Z p) u
    have expand : dot (vsub Z p) u=dot Z u+(testR:ℝ)*sqNorm u := by
      dsimp [p,vsub,vsmul,dot,sqNorm];ring
    simp only [expand,un,len,mul_one] at cauchy
    linarith only [leg,cauchy]
  have atX := dot_le_length_mul X u
  rw [len,mul_one] at atX
  have first : (ratio X Y).1≤1 := by
    apply le_of_mul_le_mul_right _ far0
    rw [ratio_eq,one_mul]
    exact atX.trans order
  have head : (testR:ℝ)+dot X u<1 := by
    rcases cover p plen.le with hit|hit
    · exact projbound X hit
    · have h := projbound Y hit;rw [dy] at h;linarith only [atX,order,h]
  refine ⟨far0,first,?_⟩
  change (ratio X Y).1*y<_
  rw [ratio_eq]
  norm_num [testR,eccentricity,B18.Classification.Eighteen.Chord.q] at head ⊢
  linarith only [head]

/-- The complete far-ratio sector on either side of the real axis:
real coordinate at least 1/2 and imaginary coordinate between -3/4
and 3/4. A single true inward ray suffices for the whole rectangle. -/
theorem short_ratio {X Y : Point} (xy : X≠Y) (order : length X≤length Y)
    (cover : ∀ p : Point,length p≤(testR:ℝ) → sqDist p X<1 ∨ sqDist p Y<1)
    (right : 1/2≤(ratio X Y).1) (height : |(ratio X Y).2|≤3/4) :
    length Y<391/400 ∧ length (vsub Y X)<9/10 := by
  obtain ⟨yp,re,proj⟩ := inward_ratio xy order cover
  have y := mul_le_mul_of_nonneg_right right yp.le
  norm_num [eccentricity,B18.Classification.Eighteen.Chord.q] at proj
  have low : length Y<391/400 := by linarith only [y,proj]
  have sqh := pow_le_pow_left₀ (abs_nonneg _) height 2
  rw [sq_abs] at sqh
  have sqw := pow_le_pow_left₀ (sub_nonneg.mpr re)
    (by linarith only [right] : 1-(ratio X Y).1≤1/2) 2
  have box : (1-(ratio X Y).1)^2+(ratio X Y).2^2≤13/16 := by linarith only [sqh,sqw]
  have chord := mul_le_mul_of_nonneg_left box (sqNorm_nonneg Y)
  rw [←chord_ratio yp,←length_sq Y] at chord
  have radius := pow_le_pow_left₀ yp.le low.le 2
  have equality : length (vsub Y X)^2=sqDist X Y := by rw [length_vsub_swap,length_sq];rfl
  refine ⟨low,?_⟩
  nlinarith only [equality,chord,radius,length_nonneg (vsub Y X)]

def RatioSector (_D : PhysicalDiagram d mark r) (x y : Fin n) : Prop :=
  let X := scaled d x
  let Y := scaled d y
  0<length Y ∧ (ratio X Y).1≤1 ∧ (ratio X Y).1*length Y<(eccentricity:ℝ) ∧
    (1/2≤(ratio X Y).1 → |(ratio X Y).2|≤3/4 → length Y<391/400 ∧ length (vsub Y X)<9/10)

theorem original_ratio {x y : Fin n} (M : CappedMinimum 29 n r d) (W : CountWindow d r) (cap : r≤(Root.cap:ℝ))
    (ne : x≠y) (full : Q=Finset.univ \ positiveOwners d) (deep : Q \ shell Q (positiveOwners d) D.labels.1={x,y})
    (pair : Pair d D.labels.1 x y) : RatioSector D x y := by
  have xy := (scaled_injective M).ne ne
  have cover := fun (p : Point) (hp : length p≤(testR:ℝ)) => inner_disk D M W cap full deep hp
  obtain ⟨a,b,c⟩ := inward_ratio xy pair.1 cover
  exact ⟨a,b,c,short_ratio xy pair.1 cover⟩

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
