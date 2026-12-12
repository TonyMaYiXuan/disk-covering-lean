module

public import DiskCovering.N29.Lower.B18.MarkedMass
public import DiskCovering.N29.Lower.B18.FanGeometry
public import DiskCovering.Geometry.Basic.SignedAngle
meta import DiskCovering.N29.Lower.B18.MarkedMass
meta import DiskCovering.N29.Lower.B18.FanGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked
open DiskCovering.N29.Lower.Classification.Eighteen (edge_length neighbors shell)
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim cover_radius_pos positiveOwners)
open Geometry.Basic (cross dot length length_sq length_vsub_swap length_vsub_triangle sqDist_eq unitDisk_iff vsmul)
open Geometry.Radial (length_vsmul_nonneg sqDist_swap sqDist_vsmul)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Wheel.PolarChordDistance
open scoped BigOperators Classical
noncomputable section

/-- The common positive-radius branch of radial soft thresholding. -/
def shift (e : ℝ) (p : Point) := vsmul ((length p-e)/length p) p

private theorem shift_length {p : Point} {e : ℝ} (pp : 0<length p) (hp : e≤length p) :
    length (shift e p)=length p-e := by
  rw [shift,length_vsmul_nonneg _ _ (div_nonneg (sub_nonneg.mpr hp) pp.le),div_mul_cancel₀ _ pp.ne']

private theorem scaleForms {p z : Point} {g h : ℝ} :
    dot (vsmul g p) (vsmul h z)=g*h*dot p z ∧ cross (vsmul g p) (vsmul h z)=g*h*cross p z := by
  constructor <;> dsimp [vsmul,dot,cross] <;> ring

private theorem shift_forms {p z : Point} {δ e : ℝ} (pp : 0<length p) (pz : 0<length z)
    (d : dot p z=length p*length z*Real.cos δ) (c : cross p z=length p*length z*Real.sin δ) :
    dot (shift e p) (shift e z)=(length p-e)*(length z-e)*Real.cos δ ∧
      cross (shift e p) (shift e z)=(length p-e)*(length z-e)*Real.sin δ := by
  unfold shift
  rw [scaleForms.1,scaleForms.2,d,c]
  constructor <;> field_simp [pp.ne',pz.ne']

theorem shift_contraction {p z : Point} {e : ℝ} (he : 0≤e) (pp : 0<length p) (pz : 0<length z)
    (hp : e≤length p) (hz : e≤length z) : sqDist (shift e p) (shift e z)≤sqDist p z := by
  let δ := Geometry.Basic.SignedAngle.value p z
  have hd := shift_forms (e:=e) pp pz (Geometry.Basic.SignedAngle.gram_value p z) (Geometry.Basic.SignedAngle.cross_value p z)
  rw [sqDist_eq,sqDist_eq,←length_sq,←length_sq,←length_sq,←length_sq,shift_length pp hp,shift_length pz hz,hd.1,
    Geometry.Basic.SignedAngle.gram_value]
  nlinarith only [mul_nonneg (mul_nonneg he (show 0≤length p+length z-e by linarith)) (sub_nonneg.mpr (Real.cos_le_one (Geometry.Basic.SignedAngle.value p z)))]

/-- Both endpoints and both possible witnesses keep their original angles.
The inner lens is required exactly on a doubly marked edge. -/
structure Edge (s t v δ : ℝ) (left right : Prop) : Prop where
  left_upper : left → s≤2+7/20
  right_upper : right → t≤2+7/20
  owner : 351/100≤v ∧ v≤451/100
  step : |δ|≤82/100
  physical : ∃ p z o wo : Point,length p=s ∧ length z=t ∧ length o=v ∧
    dot p z=s*t*Real.cos δ ∧ cross p z=s*t*Real.sin δ ∧
    sqDist p wo≤1 ∧ sqDist z wo≤1 ∧ sqDist o wo≤1 ∧
    (left → right →
      sqDist p z+(v-7/20-2)^2≤4 ∧
      ∃ wi : Point,0<length wi ∧ length wi≤1+7/20 ∧ sqDist p wi≤1 ∧ sqDist z wi≤1)

theorem original_edge {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} {x : Fin n}
    {v o : Fin 10→Fin n} {a : Lifts 10} (L : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (P : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (rad : ∀ i,151/100≤shellRadius r (d (v i)))
    (ecc : length (unitCenter d r x)<7/20) (i : Fin 10) :
    Edge (shellRadius r (d (v i))) (shellRadius r (d (v (finRotate 10 i))))
      (shellRadius r (d (o i))) (a i).val
      (v i∈neighbors D.labels.1 x) (v (finRotate 10 i)∈neighbors D.labels.1 x) := by
  let j := finRotate 10 i
  let S (k : Fin n) := shellRadius r (d k)
  let Z := unitCenter d r
  let q : ℝ := 1/r
  let e := q-(DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)
  let X := Z x
  have hr := cover_radius_pos L.covering
  have qp : 0<q := by dsimp [q]; positivity
  have ep : 0≤e := by
    dsimp [e, q]
    have h := physical_scale hr hu
    norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q, one_div] at h ⊢
    linarith only [h]
  have nz (k) : length (Z k)=S k+e := by
    dsimp [Z,unitCenter,S,e,q,shellRadius]; rw [length_vsmul_nonneg _ _ (by positivity),one_div_mul_eq_div]; ring
  have len (k) : S (v k)+e=q*length (d (v k)) := by rw [←nz]; exact length_vsmul_nonneg _ _ qp.le
  have pos (k) : 0<length (Z (v k)) := by rw [nz]; linarith [rad k]
  have orig (k) : 0<length (d (v k)) := by
    apply pos_of_mul_pos_right (a:=q) _ qp.le
    rw [←len,←nz]; exact pos k
  have orad : 351/100≤S (o i) ∧ S (o i)≤451/100 := by
    have lo := DiskCovering.N29.Lower.Classification.NineDisk.far hr.le (o i) (W.positive_touch (P.2.2.1 i))
    have hi : length (d (o i))≤1 := by nlinarith [length_sq (d (o i)),(unitDisk_iff _).mp (L.inside (o i))]
    have low := div_le_div_of_nonneg_right lo hr.le
    have upper := div_le_div_of_nonneg_right hi hr.le
    rw [show (1-r)/r=1/r-1 by field_simp [hr.ne']] at low
    dsimp [S,shellRadius]
    norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q, one_div] at low upper ⊢
    constructor <;> linarith only [low, upper]
  have normCut (k) (hk : 0<S k) : length (shift e (Z k))=S k := by
    rw [shift_length (by rw [nz]; linarith) (by rw [nz]; linarith),nz]; ring
  have upper (k : Fin 10) (adj : v k∈neighbors D.labels.1 x) : S (v k)≤2+7/20 := by
    have t := length_vsub_triangle (d (v k)) (d x) (0,0)
    rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (d (v k)) (d x)] at t
    have dist := edge_length D L.covering adj
    have sup : length (d (v k))/r≤length (d x)/r+2 := (div_le_iff₀ hr).mpr (by
      have id : length (d x)/r*r=length (d x) := div_mul_cancel₀ _ hr.ne'
      nlinarith only [t,dist,id])
    have ex : length (d x)/r<7/20 := by
      change length (vsmul (1/r) (d x)) < 7/20 at ecc
      rw [length_vsmul_nonneg _ _ qp.le, one_div_mul_eq_div] at ecc
      exact ecc
    change length (d (v k))/r-e≤_; linarith
  have edge := P.2.2.2 i
  obtain ⟨w,_,wf⟩ := D.face_rods L.covering edge
  let wo := vsmul q w
  have rod {w : Point} {k : Fin n} (h : sqDist (d k) w≤r^2) : sqDist (Z k) (vsmul q w)≤1 := by
    change sqDist (vsmul q (d k)) (vsmul q w)≤1
    rw [sqDist_vsmul]
    have eqn : q^2*r^2=1 := by rw [←mul_pow]; dsimp [q]; field_simp [hr.ne']
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg q)).trans_eq eqn
  have dist {p w : Point} (h : sqDist p w≤1) : length p≤length w+1 := by
    have h1 := length_le_radius_of_sqDist_le (show 0≤(1:ℝ) by norm_num) (by simpa only [one_pow] using h : sqDist p w≤(1:ℝ)^2)
    have h2 := length_vsub_triangle p w (0,0)
    rw [length_vsub_zero,length_vsub_zero] at h2; linarith
  have outRod (k) (h : k∈({v i,v j,o i}:Finset (Fin n))) : sqDist (Z k) wo≤1 := rod (wf k h).1
  have woPos : e<length wo := by have := dist (outRod (o i) (by simp)); rw [nz] at this; linarith [orad.1]
  have contract {k : Fin n} {w : Point} (sk : 0<S k) (wp : e<length w) (hw : sqDist (Z k) w≤1) :
      sqDist (shift e (Z k)) (shift e w)≤1 :=
    (shift_contraction ep (by rw [nz]; linarith) (ep.trans_lt wp) (by rw [nz]; linarith) wp.le).trans hw
  let δ := (a i).val
  have ud : dot (Z (v i)) (Z (v j))=length (Z (v i))*length (Z (v j))*Real.cos δ := by
    change dot (vsmul q _) (vsmul q _)=_
    rw [scaleForms.1,G.2.2 i,nz,nz,len,len]; ring
  have uc : cross (Z (v i)) (Z (v j))=length (Z (v i))*length (Z (v j))*Real.sin δ := by
    change cross (vsmul q _) (vsmul q _)=_
    rw [scaleForms.2,G.2.1 i,nz,nz,len,len]; ring
  have dform := shift_forms (e:=e) (pos i) (pos j) ud uc
  simp only [nz,add_sub_cancel_right] at dform
  refine ⟨upper i,upper j,orad,step_limit (D:=D) L W hu P G orig i,
    shift e (Z (v i)),shift e (Z (v j)),shift e (Z (o i)),shift e wo,
    normCut _ (by linarith [rad i]),normCut _ (by linarith [rad j]),normCut _ (by linarith [orad.1]),
    dform.1,dform.2,contract (by linarith [rad i]) woPos (outRod _ (by simp)),
    contract (by linarith [rad j]) woPos (outRod _ (by simp)),contract (by linarith [orad.1]) woPos (outRod _ (by simp)),?_⟩
  intro l h
  have notEq : v i≠v j := P.1.ne ((show ∀ k : Fin 10,k≠finRotate 10 k by native_decide) i)
  have inside := original_three D l (adjacent_of_face edge notEq (by simp) (by simp [j])) (neighbor_symm h)
  obtain ⟨w',_,fi⟩ := D.face_rods L.covering inside
  let wi := vsmul q w'
  have inRod (k) (h : k∈({x,v i,v j}:Finset (Fin n))) : sqDist (Z k) wi≤1 := rod (fi k h).1
  have wiPos : e<length wi := by have := dist (inRod (v i) (by simp)); rw [nz] at this; linarith [rad i]
  have wiHigh : length wi≤1+7/20 := by
    have h := dist (p:=wi) (w:=Z x) (by rw [sqDist_swap]; exact inRod _ (by simp))
    linarith
  have lens := DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.two_sided_lens (r:=1) (b:=7/20) (x:=X) (p:=Z (v i)) (z:=Z (v j)) (o:=Z (o i))
    (wi:=wi) (wo:=wo) (by norm_num) ecc.le (by rw [nz]; linarith [orad.1])
    (by rw [sqDist_swap]; simpa using inRod x (by simp)) (by rw [sqDist_swap]; simpa using inRod (v i) (by simp))
    (by rw [sqDist_swap]; simpa using inRod (v j) (by simp)) (by rw [sqDist_swap]; simpa using outRod (o i) (by simp))
    (by rw [sqDist_swap]; simpa using outRod (v i) (by simp)) (by rw [sqDist_swap]; simpa using outRod (v j) (by simp))
  have comp := shift_contraction ep (pos i) (pos j) (by rw [nz]; linarith [rad i]) (by rw [nz]; linarith [rad j])
  rw [nz] at lens
  have pw := pow_le_pow_left₀ (show 0≤S (o i)-7/20-2 by linarith [orad.1])
    (show S (o i)-7/20-2≤S (o i)+e-7/20-2 by linarith) 2
  refine ⟨by nlinarith only [lens,comp,pw],shift e wi,?_,?_,contract (by linarith [rad i]) wiPos (inRod _ (by simp)),
    contract (by linarith [rad j]) wiPos (inRod _ (by simp))⟩
  · rw [shift_length (ep.trans_lt wiPos) wiPos.le]; linarith
  · rw [shift_length (ep.trans_lt wiPos) wiPos.le]; linarith

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked
