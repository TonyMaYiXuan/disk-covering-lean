module

public import DiskCovering.N29.Lower.Classification.AnnularTriangle
public import DiskCovering.N29.Lower.B17.Fan.ScalarProbe
meta import DiskCovering.N29.Lower.B17.Fan.ScalarProbe
public import DiskCovering.N29.Lower.B17.Fan.Radii
meta import DiskCovering.N29.Lower.B17.Fan.Radii
public import DiskCovering.N29.Lower.Classification.OriginalOwnerAdvance
meta import DiskCovering.N29.Lower.Classification.OriginalOwnerAdvance
public import DiskCovering.N29.Lower.Classification.AnnularApexEndpoints
meta import DiskCovering.N29.Lower.Classification.AnnularApexEndpoints

@[expose] public section

section
section
section
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct

/-- Single open condition of this original gate-5 word after central-chart
pricing. Both endpoints of each charge below belong to its actual two
Voronoi owners and the nine fans use their original 16 SOO faces. -/
theorem contradiction_of_fan_prices {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n}
    (freq : Recurs d mark r K) (L : CappedMinimum 29 n r d) (coarse : (10/49:ℝ)≤r)
    (cap : r≤(Root.cap:ℝ)) (H : StrictArcFamily (rimOrder label) d t)
    (real : ∀ j : Fin 39, labelledTriangle label (fs word j.val) ∈ K.1)
    (localPrice : ∀ s∈steps,∀ a b, inBin a (length (scaled d label (owner s.first).val)) →
      inBin b (length (scaled d label (owner s.last).val)) →
      (value (matrix size tables s.table) a b:ℝ)≤(unit:ℝ)*charge word (scaled d label) s) : False :=
  (not_lt_of_ge (real_lower freq L coarse cap H real localPrice).le) (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanScalar.actual_central L freq cap real)

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample
end

/-! Every one of the sixteen real SOO terms is transported to the radial and
circumcircle scalar coordinates used by the ordinary and jump tables. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter
open Classification.B17Unit22.FanOuter (apex_bound)
open Geometry.Basic (cross dot length length_nonneg length_sq sqDist_pos sqNorm)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea Classification.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot Geometry.Wheel.WheelTriangleGeometry DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCentral Classification.B17Unit22.FanTriangle DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample

def rowFor (w : List Int) (j : Nat) : Payment := ⟨j,(fs w j).getD 0 0,(chord j).1,(chord j).2,0,0,0,0,0,0,0⟩
def row (j : Nat) := rowFor word j
def outerRows (w : List Int) := validFaces w && (1::ordinary).all fun j =>
  let E := rowFor w j
  E.valid w && decide (fs w j=[E.a,E.b,E.c])

theorem outerRows_checked : outerRows word=true := by native_decide

theorem read_row {w : List Int} (good : outerRows w=true) {j : Nat} (mem : j∈1::ordinary) :
    (rowFor w j).valid w=true ∧ fs w j=[(rowFor w j).a,(rowFor w j).b,(rowFor w j).c] := by
  obtain ⟨ok,shape⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).2 j mem)
  exact ⟨ok,of_decide_eq_true shape⟩

theorem checked : ∀ j∈1::ordinary, (row j).valid word=true ∧ fs word j=[(row j).a,(row j).b,(row j).c] := by
  native_decide

theorem signed_sine (a b : Point) :
    cross a b=length a*length b*Real.sin (Geometry.Basic.SignedAngle.value a b) := by
  by_cases pos : 0≤cross a b
  · simpa [Geometry.Basic.SignedAngle.value,pos] using Geometry.Basic.VectorAngle.cross_eq_of_nonneg pos
  · have inv : cross b a= -cross a b := by dsimp [cross];ring
    have t := Geometry.Basic.VectorAngle.cross_eq_of_nonneg (show 0≤cross b a by rw [inv];linarith only [lt_of_not_ge pos])
    rw [inv,Geometry.Basic.VectorAngle.angle_symm b a] at t
    simp only [Geometry.Basic.SignedAngle.value,pos,ite_false,Real.sin_neg]
    linarith only [t]

theorem cosine_distance (a b : Point) : sqDist a b=(length a-length b)^2+
    2*length a*length b*(1-Real.cos (Geometry.Basic.SignedAngle.value a b)) := by
  have sc : sqDist a b=sqNorm a+sqNorm b-2*dot a b := by dsimp [sqNorm,sqDist,dot];ring
  rw [sc,←length_sq,←length_sq,Geometry.Basic.VectorAngle.gram,Geometry.Basic.SignedAngle.cos_value];ring

theorem face_charge_of_word {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {w : List Int} (good : outerRows w=true) (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (cap : r≤(Root.cap:ℝ)) (real : ∀ j : Fin 39, labelledTriangle label (fs w j.val) ∈ K.1)
    {j : Nat} (index : j∈1::ordinary) : let p := scaled d label
    let a := p (chord j).1
    let b := p (chord j).2
    let β := DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.shellAngle w p j
    let δ := angle p j
    ∃ R, 0≤R ∧ R≤1 ∧ sqDist a b=4*R^2*(Real.sin β)^2 ∧
      sqDist a b=(length a-length b)^2+2*length a*length b*(1-Real.cos δ) ∧
      length a*length b*Real.sin δ/2-((DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.price:ℝ)-(DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.eta:ℝ))*δ-
        R^2*(Real.sin (2*β)/2+Real.sin β)-(DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.eta:ℝ)*β≤DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.net w p j := by
  let p := scaled d label
  obtain ⟨ok,shape⟩ := read_row good index
  have h := (rowFor w j).actual_chart L freq cap real ok
  obtain ⟨R,lo,hi,side,area⟩ := apex_bound h
  refine ⟨R,lo,hi,side,cosine_distance _ _,?_⟩
  have upper : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.face w p j≤triangleArea (p (rowFor w j).a) (p (rowFor w j).b) (p (rowFor w j).c) := by
    unfold DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.face
    rw [shape]
    exact (le_abs_self _).trans_eq (triangle_abs p _)
  have raw := upper.trans area
  change DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.face w p j≤R^2*(Real.sin (2*DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.shellAngle w p j)/2+
    Real.sin (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.shellAngle w p j)) at raw
  change _≤DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.sector p j-DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.face w p j-_-_
  unfold DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.sector edgeArea
  rw [signed_sine]
  change length (p (chord j).1)*length (p (chord j).2)*Real.sin (angle p j)/2-_-_-_ ≤
    length (p (chord j).1)*length (p (chord j).2)*Real.sin (angle p j)/2-_-_-_
  linarith only [raw]

theorem face_charge {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (cap : r≤(Root.cap:ℝ)) (real : ∀ j : Fin 39, labelledTriangle label (fs word j.val) ∈ K.1)
    {j : Nat} (index : j∈1::ordinary) : let p := scaled d label
    let a := p (chord j).1
    let b := p (chord j).2
    let β := DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.shellAngle word p j
    let δ := angle p j
    ∃ R, 0≤R ∧ R≤1 ∧ sqDist a b=4*R^2*(Real.sin β)^2 ∧
      sqDist a b=(length a-length b)^2+2*length a*length b*(1-Real.cos δ) ∧
      length a*length b*Real.sin δ/2-((DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.price:ℝ)-(DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.eta:ℝ))*δ-
        R^2*(Real.sin (2*β)/2+Real.sin β)-(DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.eta:ℝ)*β≤DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.net word p j :=
  face_charge_of_word outerRows_checked L freq cap real index

theorem apex_interior {a b : Point} {β R : ℝ} (different : a≠b)
    (br : β∈Set.Icc (0:ℝ) Real.pi) (sq : sqDist a b=4*R^2*(Real.sin β)^2) :
    β∈Set.Ioo (0:ℝ) Real.pi := by
  have d := sqDist_pos different
  have non : Real.sin β≠0 := by intro h;rw [h] at sq;nlinarith only [d,sq]
  exact ⟨lt_of_le_of_ne br.1 (fun h => non (by rw [←h,Real.sin_zero])),
    lt_of_le_of_ne br.2 (fun h => non (by rw [h,Real.sin_pi]))⟩

noncomputable def foot (u : ℝ) := Real.arccos (((q:ℝ)^2+u^2-1)/(2*(q:ℝ)*u))

theorem individual_foot {a z : Point} (zl : length z=(q:ℝ)) (positive : 0<length a)
    (near : sqDist a z≤1) : Geometry.Basic.VectorAngle.angle a z≤foot (length a) := by
  have q0 : (0:ℝ)<q := by norm_num [q]
  have d : sqDist a z=(length a)^2+(length z)^2-2*dot a z := by
    rw [length_sq,length_sq];dsimp [sqDist,sqNorm,dot];ring
  have den := mul_pos positive q0
  unfold Geometry.Basic.VectorAngle.angle foot
  apply Real.arccos_le_arccos
  rw [zl]
  apply (div_le_div_iff₀ (by positivity : 0<2*(q:ℝ)*length a) den).mpr
  have h : (q:ℝ)^2+(length a)^2-1≤2*dot a z := by rw [d,zl] at near;linarith only [near]
  nlinarith only [mul_le_mul_of_nonneg_right h den.le]

/-- The two radii in the original handover footprint both come from that
handover's actual circle point. -/
theorem handover {w : List Int} {p : Nat→Point} (D : Ring w p) (i : Fin 17) :
    |Geometry.Basic.SignedAngle.value (p i.val) (p ((i.val+1)%17))|≤foot (length (p i.val))+foot (length (p ((i.val+1)%17))) := by
  let a := p i.val
  let b := p ((i.val+1)%17)
  obtain ⟨z,norm,pa,pb⟩ := D.switches i
  have zl : length z=(q:ℝ) := (sq_eq_sq₀ (length_nonneg _) (by norm_num [q])).mp ((length_sq _).trans norm)
  let j : Fin 17 := ⟨(i.val+1)%17,Nat.mod_lt _ (by decide)⟩
  have ra : 1<length a := by linarith [(D.radial i).1]
  have rb : 1<length b := by linarith [(D.radial j).1]
  have flip (x y : Point) : sqDist x y=sqDist y x := by dsimp [sqDist];ring
  have ap := Geometry.Basic.SignedAngle.dot_pos_of_common_disk (r:=1) (w:=z) (p:=a) (by norm_num) ra (by simpa [flip z a] using pa)
  have bp := Geometry.Basic.SignedAngle.dot_pos_of_common_disk (r:=1) (w:=z) (p:=b) (by norm_num) rb (by simpa [flip z b] using pb)
  have zp : 0<dot z z := by rw [show dot z z=sqNorm z by dsimp [dot,sqNorm];ring,norm];norm_num [q]
  have eq := Geometry.Basic.SignedAngle.value_add_of_halfPlane ap zp bp
  change |Geometry.Basic.SignedAngle.value a b|≤_
  rw [←eq]
  have l := individual_foot zl (by linarith only [ra]) pa
  have r := individual_foot zl (by linarith only [rb]) pb
  exact (abs_add_le _ _).trans (by simpa only [Geometry.Basic.SignedAngle.abs_value,Geometry.Basic.VectorAngle.angle_symm z b] using add_le_add l r)

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter
end
end

/-! Branch-safe cancellation of the two angular potentials of one real SOO
fan. The positive/negative ordinate crossing is handled directly from the
two directed determinants. No arctangent winding integer is supplied. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter
open DiskCovering.N29.Lower.B17.B17Unit22 (advance)
open Geometry.Basic (cross dot length length_nonneg length_sq sqNorm vsub)
open Geometry.Basic.SignedAngle

def axis : Point := (1,0)
noncomputable def az (x : Point) := value axis x
noncomputable def potentialFor (e s : ℝ) (x : Point) :=
  s*x.2/2-e*az (vsub x (s,0))-((DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.price:ℝ)-(DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.eta:ℝ))*az x

noncomputable def potential (s : ℝ) (x : Point) := potentialFor (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.eta:ℝ) s x

private theorem same_above (a b : Point) (ha : 0<a.2) (hb : 0<b.2) :
    ∃ w : Point,0<w.1 ∧ 0<dot w a ∧ 0<dot w b := by
  let t := max ((1-a.1)/a.2) ((1-b.1)/b.2)
  have A := (div_le_iff₀ ha).mp (le_max_left ((1-a.1)/a.2) ((1-b.1)/b.2))
  have B := (div_le_iff₀ hb).mp (le_max_right ((1-a.1)/a.2) ((1-b.1)/b.2))
  exact ⟨(1,t),by norm_num,by dsimp [dot,t];linarith only [A],by dsimp [dot,t];linarith only [B]⟩

private theorem same_below (a b : Point) (ha : a.2<0) (hb : b.2<0) :
    ∃ w : Point,0<w.1 ∧ 0<dot w a ∧ 0<dot w b := by
  obtain ⟨w,up,p,q⟩ := same_above (a.1,-a.2) (b.1,-b.2) (neg_pos.mpr ha) (neg_pos.mpr hb)
  refine ⟨(w.1,-w.2),up,?_,?_⟩ <;> dsimp [dot] at p q ⊢ <;> linarith only [p,q]

private theorem common_branch {u v : Point} (crossPos : 0<cross u v)
    (order : u.2<0 ∨ 0<v.2) :
    ∃ w : Point,0<dot w axis ∧ 0<dot w u ∧ 0<dot w v := by
  have mixed (h : u.2<v.2) : ∃ w : Point,0<w.1 ∧ 0<dot w u ∧ 0<dot w v := by
    let w : Point := (v.2-u.2,u.1-v.1)
    exact ⟨w,sub_pos.mpr h,by dsimp [w,dot,cross] at crossPos ⊢;nlinarith only [crossPos],
      by dsimp [w,dot,cross] at crossPos ⊢;nlinarith only [crossPos]⟩
  have W : ∃ w : Point,0<w.1 ∧ 0<dot w u ∧ 0<dot w v := by
    by_cases up : 0<u.2
    · have vp : 0<v.2 := order.resolve_left (not_lt.mpr up.le)
      exact same_above _ _ up vp
    · by_cases down : v.2<0
      · have un : u.2<0 := order.resolve_right (not_lt.mpr down.le)
        exact same_below _ _ un down
      · exact mixed (by rcases order with h | h <;> linarith only [h,le_of_not_gt up,le_of_not_gt down])
  obtain ⟨w,p,a,b⟩ := W
  exact ⟨w,by simpa [dot,axis] using p,a,b⟩

/-- For each consecutive pair of a genuine forward fan, the principal shell
phases telescope even when their vertical coordinates change sign. -/
theorem endpoint_angle {s : ℝ} {a b : Point} (ax : 0<a.1) (bx : 0<b.1)
    (advance : 0<cross a b) (face : 0<cross (vsub a (s,0)) (vsub b (s,0))) :
    az (vsub b (s,0))-az (vsub a (s,0))=
      Geometry.Basic.VectorAngle.angle (vsub a (s,0)) (vsub b (s,0)) := by
  have order : a.2<0 ∨ 0<b.2 := by
    by_contra fail
    push Not at fail
    dsimp [cross] at advance
    linarith only [advance,mul_nonpos_of_nonneg_of_nonpos ax.le fail.2,
      mul_nonneg fail.1 bx.le]
  obtain ⟨w,wa,wl,wr⟩ := common_branch face (by simpa [vsub] using order)
  have chain := value_add_of_halfPlane wa wl wr
  change az (vsub b (s,0))-az (vsub a (s,0))=_
  have sign : value (vsub a (s,0)) (vsub b (s,0))=Geometry.Basic.VectorAngle.angle (vsub a (s,0)) (vsub b (s,0)) := by simp [value,face.le]
  rw [sign] at chain
  dsimp [az];linarith only [chain]

theorem endpoint_step_for (e s : ℝ) (a b : Point) (ax : 0<a.1) (bx : 0<b.1) (advance : 0<cross a b)
    (face : 0<cross (vsub a (s,0)) (vsub b (s,0))) :
    s*(b.2-a.2)/2-((DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.price:ℝ)-(DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.eta:ℝ))*value a b-
      e*Geometry.Basic.VectorAngle.angle (vsub a (s,0)) (vsub b (s,0))=
      potentialFor e s b-potentialFor e s a := by
  have chain := value_add_of_halfPlane (w:=axis) (p:=axis) (q:=a) (t:=b)
    (by norm_num [dot,axis]) (by simpa [dot,axis] using ax) (by simpa [dot,axis] using bx)
  have phase : value a b=az b-az a := by dsimp [az];linarith only [chain]
  rw [←endpoint_angle ax bx advance face,phase];unfold potentialFor;ring

theorem endpoint_step (s : ℝ) (a b : Point) (ax : 0<a.1) (bx : 0<b.1) (advance : 0<cross a b)
    (face : 0<cross (vsub a (s,0)) (vsub b (s,0))) :
    s*(b.2-a.2)/2-((DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.price:ℝ)-(DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.eta:ℝ))*value a b-
      (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.eta:ℝ)*Geometry.Basic.VectorAngle.angle (vsub a (s,0)) (vsub b (s,0))=
      potential s b-potential s a := endpoint_step_for (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.eta:ℝ) s a b ax bx advance face

/-- Whenever a physical endpoint has radius larger than the shell-owner
chord and the shell lies on the positive axis, its abscissa is positive. -/
theorem endpoint_right {s : ℝ} {a : Point} (sp : 0≤s) (lengthMin : 2<length a) (near : sqDist a (s,0)≤4) :
    0<a.1 := by
  have large := (sq_lt_sq₀ (by norm_num : (0:ℝ)≤2) (length_nonneg a)).mpr lengthMin
  rw [length_sq] at large
  by_contra fail
  dsimp only [sqNorm,sqDist] at near large
  nlinarith only [near,large,mul_nonpos_of_nonneg_of_nonpos sp (le_of_not_gt fail),sq_nonneg s]

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter
