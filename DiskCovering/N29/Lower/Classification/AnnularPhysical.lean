module

public import DiskCovering.Geometry.Basic.SignedAngle
public import DiskCovering.Geometry.Wheel.RelativeLiftAngle
public import DiskCovering.Geometry.Rod.PositiveCycle
public import DiskCovering.N29.Lower.Classification.AnnularRimLeaf
meta import DiskCovering.N29.Lower.Classification.AnnularRimLeaf

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.AnnularPrice
open Geometry.Basic (cross dot length length_sq sqDist_pos sqNorm vsmul vsub)
open Geometry.Radial (sqDist_swap)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.Basic.VectorAngle DiskCovering.N29.Lower.Classification.OriginalArea Geometry.Wheel.WheelTriangleGeometry
open DiskCovering.N29.Lower.Classification.B17Unit22 B17Unit22.OrdinaryFoot Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial
open scoped Classical BigOperators
noncomputable section
variable {m n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}

def owners : Bounds := ⟨351125/100000,441631/100000⟩
def turns : Bounds := ⟨0,1/2⟩
private theorem qpos : (0:ℝ)<q := by norm_num [q]

theorem original_radius (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (hu : r≤(Root.cap:ℝ))
    {i : Fin n} (own : i∈positiveOwners d) : Contains owners (length (p d i)) := by
  have a := B15.Classification.FifteenOwner.owner_far M own
  have b := M.radial_wall i
  have k := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10/49) coarse 2
  rw [p,Geometry.Wheel.RelativeLiftAngle.length_smul qpos.le]
  norm_num [Root.cap] at hu
  constructor
  · norm_num [owners,q]; linarith
  · have h := length_sq (d i)
    norm_num [owners,q]
    nlinarith only [h,b,k,sq_nonneg (length (d i)-441631/451125)]

private theorem cap_foot {u w : Point} (qw : length w=(q:ℝ)) (pos : 0<length u)
    (rod : sqDist u w≤1) : angle u w≤beta q (length u) := by
  have d : sqDist u w=(length u)^2+(length w)^2-2*dot u w := by
    rw [length_sq,length_sq];dsimp [sqDist,sqNorm,dot];ring
  rw [d,qw] at rod
  unfold beta Geometry.Circle.CircleDiskCapacity.width angle
  rw [div_mul_cancel₀ _ Real.pi_ne_zero,qw]
  apply Real.arccos_le_arccos
  apply (div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) pos) qpos) (mul_pos pos qpos)).mpr
  have price := mul_le_mul_of_nonneg_right (show (q:ℝ)^2+length u^2-1≤2*dot u w by linarith only [rod])
    (mul_nonneg pos.le qpos.le)
  nlinarith only [price]

theorem common_foot {a b z : Point} (qz : length z=(q:ℝ))
    (ra : 1<length a) (rb : 1<length b) (az : sqDist a z≤1) (bz : sqDist b z≤1) :
    angle a b≤beta q (length a)+beta q (length b) := by
  have ap := Geometry.Basic.SignedAngle.dot_pos_of_common_disk (r:=1) (w:=z) (p:=a) (by norm_num) ra
    (by simpa only [one_pow,sqDist_swap z a] using az)
  have bp := Geometry.Basic.SignedAngle.dot_pos_of_common_disk (r:=1) (w:=z) (p:=b) (by norm_num) rb
    (by simpa only [one_pow,sqDist_swap z b] using bz)
  have zp : 0<dot z z := by
    rw [show dot z z=sqNorm z by dsimp [dot,sqNorm];ring,←length_sq,qz]
    exact sq_pos_of_pos qpos
  rw [←Geometry.Basic.SignedAngle.abs_value,←Geometry.Basic.SignedAngle.value_add_of_halfPlane ap zp bp]
  apply (abs_add_le _ _).trans
  rw [Geometry.Basic.SignedAngle.abs_value,Geometry.Basic.SignedAngle.abs_value,angle_symm z b]
  exact add_le_add (cap_foot qz (by linarith) az) (cap_foot qz (by linarith) bz)

theorem owner_turns (D : PhysicalDiagram d mark r) (M : CappedMinimum m n r d) (b : 2≤(positiveOwners d).card) :
    2*Real.pi≤∑ i,angle (p d (D.owner i)) (p d (D.owner (cycleNext i))) := by
  let B := (positiveOwners d).card
  have pos : 0<B := by dsimp [B];omega
  let j := fun k : ℕ => (⟨k%B,Nat.mod_lt _ pos⟩:Fin B)
  let u := fun k => p d (D.owner (j k))
  have next (k) : j (k+1)=cycleNext (j k) := by
    apply Fin.ext
    simp [j,cycleNext,Nat.mod_add_mod]
  have h (k) (_ : k<B) : 0<cross (u k) (u (k+1)) := by
    have ne : j k≠cycleNext (j k) := by
      intro eq
      have w := congrArg Fin.val eq
      change (j k).val=((j k).val+1)%B at w
      by_cases fit : (j k).val+1<B
      · rw [Nat.mod_eq_of_lt fit] at w;omega
      · have last : (j k).val+1=B := by have := (j k).isLt;omega
        rw [last,Nat.mod_self] at w;dsimp [B] at *;omega
    have orig := B17Unit22.FanAdvance.actual_cross M D.arcs (D.listed.1.ne ne)
    dsimp only [u];rw [next]
    change 0<cross (vsmul (q:ℝ) _) (vsmul (q:ℝ) _)
    have sm (x y : Point) : cross (vsmul (q:ℝ) x) (vsmul (q:ℝ) y)=(q:ℝ)^2*cross x y := by
      dsimp [cross,vsmul];ring
    rw [sm];exact mul_pos (sq_pos_of_pos qpos) orig
  have cl : u B=u 0 := by simp [u,j]
  have wind := Geometry.Rod.PositiveCycle.angle_sum_ge_two_pi pos u cl h
  unfold Geometry.Rod.PositiveCycle.total at wind
  rw [←Fin.sum_univ_eq_sum_range] at wind
  apply wind.trans_eq
  apply Finset.sum_congr rfl
  intro i _
  have eq : j i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  dsimp only [u];rw [next,eq]

/-- Geometry of any original triangle. No common outer handover between its
endpoints is needed for the circumcircle or the nonowner corner. -/
theorem original_apex (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    (a : Orientation D.labels) (pa : ∀ f,0<tripleArea d (a.val f)) {k i l : Fin n} (ki : k≠i) (kl : k≠l) (il : i≠l)
    (hf : ({k,i,l}:Finset (Fin n))∈D.labels.1) :
    let dd := length (vsub (p d i) (p d l))
    let β := DiskCovering.N29.Lower.Classification.OriginalAngles.corner d {k,i,l} k
    ∃ R : ℝ,0<dd ∧ 0≤R ∧ R≤1 ∧ β∈Set.Ioo 0 Real.pi ∧ dd=2*R*Real.sin β ∧
      area a d {k,i,l}≤R^2*(Real.sin (2*β)/2+Real.sin β) := by
  let f : Finset (Fin n) := {k,i,l}
  let x := p d i
  let y := p d l
  let β := DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f k
  have aβ : B17Unit22.FanTriangle.corner (p d k) x y=β := by
    rw [show β=angle (vsub (d i) (d k)) (vsub (d l) (d k)) from DiskCovering.N29.Lower.Classification.OriginalAngles.corner_three d ki kl il]
    have move (s h : Point) : vsub (vsmul (q:ℝ) s) (vsmul (q:ℝ) h)=vsmul (q:ℝ) (vsub s h) := by
      apply Prod.ext <;> dsimp [vsub,vsmul] <;> ring
    unfold B17Unit22.FanTriangle.corner; simp only [x,y,p,move]
    exact Geometry.Wheel.RelativeLiftAngle.angle_smul qpos qpos (Real.sqrt_pos.mpr (sqDist_pos (M.distinct.ne ki.symm)))
      (Real.sqrt_pos.mpr (sqDist_pos (M.distinct.ne kl.symm)))
  have chart := B17Unit22.FanTriangle.actual M D.incidences.recurs hu hf (i:=k) (j:=i) (k:=l)
      (by simp) (by simp) (by simp) ki kl il
  obtain ⟨R,R0,R1,ch,charge⟩ := B17Unit22.FanOuter.apex_bound chart
  change sqDist x y=4*R^2*(Real.sin (B17Unit22.FanTriangle.corner (p d k) x y))^2 at ch
  change triangleArea (p d k) x y≤
    R^2*(Real.sin (2*B17Unit22.FanTriangle.corner (p d k) x y)/2+
      Real.sin (B17Unit22.FanTriangle.corner (p d k) x y)) at charge
  rw [aβ] at ch charge
  let dd := length (vsub x y)
  have sq : dd^2=sqDist x y := length_sq _
  have sd : sqDist x y=(q:ℝ)^2*sqDist (d i) (d l) := by dsimp [x,y,p,vsmul,sqDist];ring
  have dp : 0<dd := by
    apply Real.sqrt_pos.mpr
    change 0<sqDist x y
    rw [sd];exact mul_pos (sq_pos_of_pos qpos) (sqDist_pos (M.distinct.ne il))
  have range : β∈Set.Icc 0 Real.pi := aβ ▸ angle_mem_Icc _ _
  have sb := Real.sin_nonneg_of_nonneg_of_le_pi range.1 range.2
  have side : dd=2*R*Real.sin β :=
    (sq_eq_sq₀ dp.le (mul_nonneg (by linarith) sb)).mp (by nlinarith only [sq,ch])
  have sinePos : 0<Real.sin β := by
    by_contra! neg
    have h:=mul_nonpos_of_nonneg_of_nonpos (show 0≤2*R by linarith) neg
    linarith only [h,side,dp]
  have br : β∈Set.Ioo 0 Real.pi := ⟨lt_of_le_of_ne range.1 (by intro h;rw [←h,Real.sin_zero] at sinePos;exact lt_irrefl _ sinePos),
    lt_of_le_of_ne range.2 (by intro h;rw [h,Real.sin_pi] at sinePos;exact lt_irrefl _ sinePos)⟩
  have age : area a d f=triangleArea (p d k) x y := area_three a pa hf
  exact ⟨R,dp,R0,R1,br,side,age.trans_le charge⟩

theorem sector_law (x y : Point) :
    (length (vsub x y))^2=(length x-length y)^2+4*length x*length y*(Real.sin (angle x y/2))^2 := by
  let t := angle x y
  have c := Geometry.Basic.VectorAngle.gram x y
  have cc : sqDist x y=length x^2+length y^2-2*dot x y := by rw [length_sq,length_sq];dsimp [sqDist,sqNorm,dot];ring
  have double : 1-Real.cos t=2*(Real.sin (t/2))^2 := by
    have C := Real.cos_two_mul (t/2)
    rw [show 2*(t/2)=t by ring] at C
    nlinarith only [C,Real.sin_sq_add_cos_sq (t/2)]
  change (length (vsub x y))^2=_
  rw [length_sq]
  change sqDist x y = _
  rw [cc,c]
  nlinarith only [congrArg (fun h : ℝ => length x*length y*h) double]

theorem original_local (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d)
    (coarse : 10/49≤r) (hu : r≤(Root.cap:ℝ)) (a : Orientation D.labels)
    (pa : ∀ f,0<tripleArea d (a.val f))
    (j : Fin (positiveOwners d).card) {k : Fin n}
    (kn : k∉positiveOwners d) (different : j≠cycleNext j)
    (hf : ({k,D.owner j,D.owner (cycleNext j)}:Finset (Fin n))∈D.labels.1) :
    let left := D.owner j
    let right := D.owner (cycleNext j)
    let v := length (p d left)
    let w := length (p d right)
    let t := angle (p d left) (p d right)
    let length' := length (vsub (p d left) (p d right))
    let f : Finset (Fin n) := {k,left,right}
    ∃ R : ℝ,Local v w t length' R (DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f k) (area a d f) ∧
      Contains owners v ∧ Contains owners w ∧ Contains turns t := by
  let i := D.owner j
  let l := D.owner (cycleNext j)
  let x := p d i
  let y := p d l
  let t := angle x y
  let f : Finset (Fin n) := {k,i,l}
  have ow (j) : D.owner j∈positiveOwners d := D.listed.2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have il : i≠l := D.listed.1.ne different
  have ki : k≠i := fun h => kn (h ▸ ow j)
  have kl : k≠l := fun h => kn (h ▸ ow (cycleNext j))
  have v := original_radius M coarse hu (ow j)
  have w := original_radius M coarse hu (ow (cycleNext j))
  change Contains owners (length x) at v
  change Contains owners (length y) at w
  have rl : 1<length x := by have h:=v.1;norm_num [owners] at h;linarith
  have rr : 1<length y := by have h:=w.1;norm_num [owners] at h;linarith
  let z := vsmul (q:ℝ) (switchPoint D.turns j)
  have zs : length z=(q:ℝ) := by
    rw [Geometry.Wheel.RelativeLiftAngle.length_smul qpos.le]
    simp [switchPoint,length,boundaryPoint_sqNorm]
  obtain ⟨_,tie,rz⟩ := D.arcs.closed_arcs.switch_incidence M.covering j
  have scaled (e : Fin n) (h : sqDist (switchPoint D.turns j) (d e)≤r^2) :
      sqDist (p d e) z≤1 := by
    have eq : sqDist (p d e) z=(q:ℝ)^2*sqDist (switchPoint D.turns j) (d e) := by dsimp [sqDist,p,z,vsmul];ring
    rw [eq]
    have sr := pow_le_pow_left₀ M.covering.1 hu 2
    exact (mul_le_mul_of_nonneg_left (h.trans sr) (sq_nonneg (q:ℝ))).trans (by norm_num [q,Root.cap])
  have foot := common_foot zs rl rr (scaled i rz) (scaled l (tie ▸ rz))
  have boxes : (angleRow owners q).check owners q=true ∧ (angleRow owners q).upper≤1/4 := by native_decide
  have va := (angleRow owners q).sound boxes.1 v
  have wa := (angleRow owners q).sound boxes.1 w
  have top : ((angleRow owners q).upper:ℝ)≤1/4 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr boxes.2
  obtain ⟨R,dp,R0,R1,br,side,charge⟩ := original_apex D M hu a pa ki kl il hf
  have law := sector_law x y
  refine ⟨R,⟨(angle_mem_Icc x y).1,(angle_mem_Icc x y).2,foot,dp,R0,R1,br,side,law,charge⟩,v,w,?_⟩
  constructor
  · simpa only [turns, Rat.cast_zero] using (angle_mem_Icc x y).1
  · change angle x y≤((1/2:ℚ):ℝ)
    push_cast
    linarith only [foot,va,wa,top]

end
end DiskCovering.N29.Lower.Classification.AnnularPrice
