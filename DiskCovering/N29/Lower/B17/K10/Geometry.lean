module

public import DiskCovering.N29.Lower.B17.K10.Pair

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow FaceSet PhysicalDiagram Rim cover_radius_pos positiveOwners)
open Geometry.Basic (cross length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm sqNorm_scale vadd vsmul vsub)
open Geometry.Radial (length_vsmul_nonneg sqDist_vsmul)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen K11.Classification.SeventeenEleven Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

theorem neighbors_cover (D : PhysicalDiagram d mark r) (hc : covers n d r) (cap : r≤(Root.cap:ℝ))
    {x : Fin n} (outside : x∉positiveOwners d) {u : Point} (unit : sqNorm u=1) :
    ∃ i∈neighbors D.labels.1 x,length (vsub (vadd (scaled d x) u) (scaled d i))≤1 := by
  let q : ℝ := B18.Classification.Eighteen.Chord.q
  have pos : 0<q := by norm_num [q,B18.Classification.Eighteen.Chord.q]
  have hr := cover_radius_pos hc
  have qr : q*r≤1 := ((lt_div_iff₀ hr).mp (B18.Classification.Eighteen.Chord.scaled_target hr cap)).le
  obtain ⟨i,hi,near⟩ := neighbor_circle D hr outside unit
  let z := vsmul q (vadd (d x) (vsmul r u))
  have off : vsub (vadd (scaled d x) u) z=vsmul (1-q*r) u := by
    ext <;> dsimp [scaled,z,vsub,vsmul,vadd,q] <;> ring
  have un : length u=1 := by rw [length,unit];norm_num
  have t := length_vsub_triangle (vadd (scaled d x) u) z (scaled d i)
  rw [off,length_vsmul_nonneg _ _ (sub_nonneg.mpr qr),un,mul_one] at t
  have rod : sqDist z (scaled d i)≤(q*r)^2 := by
    change sqDist (vsmul q _) (vsmul q _)≤_;rw [sqDist_vsmul,mul_pow]
    exact mul_le_mul_of_nonneg_left near (sq_nonneg _)
  exact ⟨i,hi,by linarith only [t,length_le_radius_of_sqDist_le (mul_nonneg pos.le hr.le) rod]⟩

def Pair {n : ℕ} (d : Fin n→Point) (F : FaceSet n) (x y : Fin n) : Prop :=
  let X := scaled d x
  let Y := scaled d y
  length X≤length Y ∧
    (length X)^2+2*(testR:ℝ)/length (vsub Y X)*|cross X Y|≤1-(testR:ℝ)^2 ∧
    length X<43/50 ∧
    ((eccentricity:ℝ)<length X → y∈neighbors F x ∧ length Y<(shellR:ℝ))

theorem physical_pair (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d)
    (W : CountWindow d r) (cap : r≤(Root.cap:ℝ)) {x y : Fin n} (xy : x≠y)
    (full : Q=Finset.univ \ positiveOwners d) (deep : Q \ shell Q (positiveOwners d) D.labels.1={x,y})
    (order : length (scaled d x)≤length (scaled d y)) : Pair d D.labels.1 x y := by
  let X := scaled d x
  let Y := scaled d y
  have xy' : X≠Y := (scaled_injective L).ne xy
  have disc := fun (p : Point) (hp : length p≤(testR:ℝ)) => inner_disk D L W cap full deep hp
  have observed := perpendicular xy' order (fun p hp => (disc p hp).imp le_of_lt le_of_lt)
  have rp : 0<(testR:ℝ) := by norm_num [testR,B18.Classification.Eighteen.Chord.q]
  have term : 0≤2*(testR:ℝ)/length (vsub Y X)*|cross X Y| :=
    mul_nonneg (div_nonneg (by positivity) (length_nonneg _)) (abs_nonneg _)
  have low : length X < 43/50 := by
    norm_num [testR,B18.Classification.Eighteen.Chord.q] at observed term
    nlinarith only [observed,term,length_nonneg X]
  refine ⟨order,observed,low,?_⟩
  intro large
  have ep : 0<(eccentricity:ℝ) := by norm_num [eccentricity,B18.Classification.Eighteen.Chord.q]
  have xp : 0<length X := ep.trans large
  let u := vsmul (-(length X)⁻¹) X
  have unit : sqNorm u=1 := by dsimp only [u]; rw [sqNorm_scale,←length_sq]; field_simp [xp.ne']
  have opposed (z : ℝ) (hz : 0≤z) : length (vsub (vsmul z u) X)=z+length X := by
    have e : vsub (vsmul z u) X=vsmul (-(z/length X+1)) X := by apply Prod.ext <;> dsimp [vsub,vsmul,u] <;> ring
    rw [e,length,sqNorm_scale,←length_sq X,←mul_pow,Real.sqrt_sq_eq_abs,abs_mul,abs_neg,
      abs_of_nonneg (show 0≤z/length X+1 by positivity),abs_of_nonneg xp.le]
    field_simp [xp.ne']
  have perp (z : ℝ) (nn : 0≤z) : length (vsmul z u)=z := by rw [length,sqNorm_scale,unit,mul_one,Real.sqrt_sq nn]
  have distY : length Y<(shellR:ℝ) := by
    rcases disc (vsmul (testR:ℝ) u) (perp _ rp.le).le with no|yes
    · have U : length (vsub (vsmul (testR:ℝ) u) X)≤1 := length_le_radius_of_sqDist_le (by norm_num) (by simpa using no.le)
      rw [opposed _ rp.le] at U
      norm_num [testR,eccentricity,B18.Classification.Eighteen.Chord.q] at U large;linarith
    · have U : length (vsub (vsmul (testR:ℝ) u) Y)<1 := (sq_lt_sq₀ (length_nonneg _) zero_le_one).mp
          (by simpa only [length_sq,one_pow,sqDist,sqNorm,vsub,Y] using yes)
      have tr := length_vsub_triangle Y (vsmul (testR:ℝ) u) (0,0)
      rw [length_vsub_zero,length_vsub_zero,length_vsub_swap Y _,perp _ rp.le] at tr
      norm_num [testR,shellR,B18.Classification.Eighteen.Chord.q] at U tr ⊢; linarith only [U,tr]
  have iq : x∈Q := (Finset.mem_sdiff.mp (deep.symm ▸ (by simp : x∈({x,y}:Finset (Fin n))))).1
  have notO : x∉positiveOwners d := (Finset.mem_sdiff.mp (full ▸ iq)).2
  have inner : length (vadd X u)<(testR:ℝ) := by
    have eq : vadd X u=vsmul (1-(length X)⁻¹) X := by ext <;> dsimp [vadd,vsmul,u] <;> ring
    rw [eq,length,sqNorm_scale,←length_sq X,←mul_pow,Real.sqrt_sq_eq_abs]
    have c : (1-(length X)⁻¹)*length X=length X-1 := by field_simp [xp.ne']
    rw [c,abs_of_neg (by linarith)]
    norm_num [testR,eccentricity,B18.Classification.Eighteen.Chord.q] at large ⊢;linarith
  obtain ⟨i,near,leg⟩ := neighbors_cover D L.covering cap notO unit
  have forced : i=y := by
    by_contra diff
    have nix : i≠x := fun e => not_self _ x (e ▸ near)
    have label : i∈shell Q (positiveOwners d) D.labels.1∪positiveOwners d := by
      by_cases own : i∈positiveOwners d
      · exact Finset.mem_union_right _ own
      · apply Finset.mem_union_left;by_contra out
        have iQ : i∈Q := full.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,own⟩
        have pair : i∈({x,y}:Finset (Fin n)) := deep ▸ Finset.mem_sdiff.mpr ⟨iQ,out⟩
        simp [nix,diff] at pair
    have rad := far D L W cap rfl i label
    have tr := length_vsub_triangle (scaled d i) (vadd X u) (0,0)
    rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (scaled d i) _] at tr
    change length (vsub (vadd X u) (scaled d i))≤1 at leg
    norm_num [testR,shellR,B18.Classification.Eighteen.Chord.q] at inner rad
    linarith only [tr,inner,rad,leg]
  exact ⟨forced ▸ near,distY⟩

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
