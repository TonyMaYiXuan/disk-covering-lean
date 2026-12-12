module

public import DiskCovering.N29.Lower.B17.Fan.OrdinaryFrame
meta import DiskCovering.N29.Lower.B17.Fan.OrdinaryFrame

@[expose] public section

section
/-! Both legs of the true handover constrain its normal projection, giving a
single rational upper argument for the arctangent on the entire domain. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOrdinary
open Geometry.Basic (cross dot length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample Classification.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger

noncomputable def denom (s c N : ℝ) := max ((q:ℝ)^2-1-2*c*N) (N^2-s^2)

theorem normal_angle {a b : Point} {s c N : ℝ} (s0 : 0<s) (_s1 : s≤1) (_c0 : 0≤c) (cc : c^2=1-s^2)
    (np : 0<N) (nq : N≤(q:ℝ)) (v : cross a b=2*s*N) (low : (q:ℝ)^2-1-2*c*N≤dot a b)
    (perp : N^2-s^2≤dot a b) (turn0 : 0≤Geometry.Basic.SignedAngle.value a b) (short : Geometry.Basic.SignedAngle.value a b≤56/125) :
    0<denom s c N ∧ Geometry.Basic.SignedAngle.value a b≤Real.arctan (2*s*N/(denom s c N)) := by
  have c1 : c≤1 := by nlinarith only [cc,sq_nonneg s]
  have prod := (mul_le_mul_of_nonneg_right c1 np.le).trans (by simpa using nq : 1*N≤(q:ℝ))
  have first : 0<(q:ℝ)^2-1-2*c*N := by norm_num [q] at prod ⊢;linarith only [prod]
  have den := lt_of_lt_of_le first (le_max_left ((q:ℝ)^2-1-2*c*N) (N^2-s^2))
  have positive := first.trans_le low
  have tos : Geometry.Basic.SignedAngle.value a b<Real.pi/2 := by linarith only [short,Real.pi_gt_three]
  have co := Real.cos_pos_of_mem_Ioo (show Geometry.Basic.SignedAngle.value a b∈Set.Ioo (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith only [turn0,Real.pi_pos],tos⟩)
  have div : Real.tan (Geometry.Basic.SignedAngle.value a b)=cross a b/dot a b := by
    rw [Real.tan_eq_sin_div_cos]
    apply (div_eq_div_iff co.ne' positive.ne').mpr
    rw [Geometry.Basic.SignedAngle.gram_value,Geometry.Basic.SignedAngle.cross_value];ring
  have arg := div_le_div_of_nonneg_left (show 0≤2*s*N by positivity) den (max_le low perp)
  rw [←v,←div] at arg
  have result := Real.arctan_mono arg
  rw [Real.arctan_tan (by linarith only [turn0,Real.pi_pos]) tos] at result
  rw [v] at result
  exact ⟨den,result⟩

noncomputable def atanPoly (t : ℝ) := t-t^3/3+t^5/5-t^7/7+t^9/9

theorem arctan_upper {t : ℝ} (t0 : 0≤t) : Real.arctan t≤atanPoly t := by
  let f (z : ℝ) := atanPoly z-Real.arctan z
  have der (z : ℝ) : HasDerivAt f (z^10/(1+z^2)) z := by
    have p : HasDerivAt atanPoly (1-z^2+z^4-z^6+z^8) z := by
      unfold atanPoly
      convert (((((hasDerivAt_id z).sub (((hasDerivAt_id z).pow 3).div_const 3)).add
        (((hasDerivAt_id z).pow 5).div_const 5)).sub (((hasDerivAt_id z).pow 7).div_const 7)).add
        (((hasDerivAt_id z).pow 9).div_const 9)) using 1
      · funext y
        simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply,id_eq]
      · simp only [id_eq]
        ring
    have h := p.sub (Real.hasDerivAt_arctan z)
    convert h using 1
    field_simp [show (1+z^2:ℝ)≠0 by positivity]
    ring
  have mono : Monotone f := monotone_of_hasDerivAt_nonneg der (fun z => by positivity)
  have lower := mono t0
  simp [f,atanPoly] at lower ⊢
  linarith only [lower]

theorem reduction_of_word {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} {w : List Int} (good : outerRows w=true) (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ)) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t) (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1)
    (j : Nat) (jm : j∈ordinary) : let p := scaled d label
    ∃ x N : ℝ, x∈Set.Ioo (0:ℝ) Real.pi ∧ x≤Real.pi/2 ∧ N∈Set.Icc (0:ℝ) (441631/100000) ∧
      let s := Real.sin x
      let c := Real.cos x
      0<denom s c N ∧
      s*N-((price:ℝ)-(eta:ℝ))*Real.arctan (2*s*N/denom s c N)-
        max (s*(1+c)+(eta:ℝ)*x) (s*(1-c)+(eta:ℝ)*(Real.pi-x))≤net w p j := by
  let p := scaled d label
  let a := p (chord j).1
  let b := p (chord j).2
  obtain ⟨s,c,N,sp,su,cl,cc,np,na,square,area,low,shape⟩ := (frame_of_word (Bool.and_eq_true_iff.mp good).1 L freq cap order H real j jm).data
  have batch : j∈1::ordinary := List.mem_cons_of_mem 1 jm
  have D := from_original w freq L.covering cap H (Bool.and_eq_true_iff.mp good).1 real
  have crossPos := consecutive_cross D L order H batch
  have zero : 0≤angle p j := by
    change 0≤Geometry.Basic.SignedAngle.value a b
    change 0<cross a b at crossPos
    rw [Geometry.Basic.SignedAngle.value,ite_eq_left crossPos.le]
    exact (Geometry.Basic.VectorAngle.angle_mem_Icc a b).1
  have ordinary_ids : ∀ i∈ordinary,i≠1 := by native_decide
  have hi : angle p j≤56/125 := by simpa [delta,ordinary_ids j jm] using actual_turn D batch zero
  have nup := na.trans (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct.site_max (label:=label) L coarse (chord j).1)
  have nq : N≤(q:ℝ) := nup.trans (by norm_num [q])
  obtain ⟨dp,tight⟩ := normal_angle sp su cl cc np nq area low shape zero hi
  let x := Real.arcsin s
  have sn : Real.sin x=s := Real.sin_arcsin (by linarith only [sp]) su
  have cos : Real.cos x=c := by rw [Real.cos_arcsin,←cc,Real.sqrt_sq cl]
  have x0 : 0<x := by
    have non : 0≤x := by dsimp [x];simpa using Real.arcsin_le_arcsin sp.le
    apply lt_of_le_of_ne non
    intro h;rw [←h,Real.sin_zero] at sn;linarith only [sn,sp]
  have xh : x≤Real.pi/2 := Real.arcsin_le_pi_div_two _
  have bnd : x∈Set.Ioo (0:ℝ) Real.pi := ⟨x0,by linarith only [xh,Real.pi_pos]⟩
  refine ⟨x,N,bnd,xh,⟨np.le,nup⟩,?_⟩
  rw [sn,cos]
  refine ⟨dp,?_⟩
  let B := shellAngle w p j
  obtain ⟨R,rl,ru,base,_,bound⟩ := face_charge_of_word good L freq cap real batch
  have different : a≠b := by
    intro eq;change 0<cross a b at crossPos;rw [eq] at crossPos;dsimp [cross] at crossPos;nlinarith only [crossPos]
  have br : B∈Set.Ioo (0:ℝ) Real.pi := apex_interior different (Geometry.Basic.VectorAngle.angle_mem_Icc _ _) base
  have side : 2*s=2*R*Real.sin B := (sq_eq_sq₀ (by positivity)
      (mul_nonneg (by linarith only [rl]) (Real.sin_pos_of_pos_of_lt_pi br.1 br.2).le)).mp
      (by change sqDist a b=4*R^2*(Real.sin B)^2 at base;nlinarith only [square,base])
  have cost := endpoint_cap (k:=(eta:ℝ)) (by linarith only [sp]) rl ru br side
  rw [show 2*s/2=s by ring] at cost
  change R^2*(Real.sin (2*B)/2+Real.sin B)+(eta:ℝ)*B≤
    max (2*s*(1+Real.cos x)/2+(eta:ℝ)*x) (2*s*(1-Real.cos x)/2+(eta:ℝ)*(Real.pi-x)) at cost
  rw [cos] at cost
  have K : max ((2*s)*(1+c)/2+(eta:ℝ)*x) ((2*s)*(1-c)/2+(eta:ℝ)*(Real.pi-x))=
      max (s*(1+c)+(eta:ℝ)*x) (s*(1-c)+(eta:ℝ)*(Real.pi-x)) := by congr 1 <;> ring
  rw [K] at cost
  change Geometry.Basic.SignedAngle.value a b≤_ at tight
  change cross a b=2*s*N at area
  have co := Geometry.Basic.SignedAngle.cross_value a b
  change length a*length b*Real.sin (Geometry.Basic.SignedAngle.value a b)/2-
    ((price:ℝ)-(eta:ℝ))*Geometry.Basic.SignedAngle.value a b-
    R^2*(Real.sin (2*B)/2+Real.sin B)-(eta:ℝ)*B≤net w p j at bound
  rw [←co,area] at bound
  have weight : 0≤(price:ℝ)-(eta:ℝ) := by norm_num [price,eta]
  linarith only [cost,bound,mul_le_mul_of_nonneg_left tight weight]

theorem physical_reduction {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ)) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t) (real : ∀ j : Fin 39,labelledTriangle label (fs word j.val)∈K.1)
    (j : Nat) (jm : j∈ordinary) : let p := scaled d label
    ∃ x N : ℝ, x∈Set.Ioo (0:ℝ) Real.pi ∧ x≤Real.pi/2 ∧ N∈Set.Icc (0:ℝ) (441631/100000) ∧
      let s := Real.sin x
      let c := Real.cos x
      0<denom s c N ∧
      s*N-((price:ℝ)-(eta:ℝ))*Real.arctan (2*s*N/denom s c N)-
        max (s*(1+c)+(eta:ℝ)*x) (s*(1-c)+(eta:ℝ)*(Real.pi-x))≤net word p j :=
  reduction_of_word outerRows_checked L freq coarse cap order H real j jm

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOrdinary
end

/-! Linear recentering of the already checked dyadic sine and cosine
values.  Arbitrarily fine angular bisection needs no new trig arrays. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOrdinary
open Exact.Interval Exact.Interval.ScalarTrigInterval DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanScalar DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct

def scale : ℚ := 10000000
def roundUp (x : ℚ) : ℚ := (⌈x*scale⌉:Int)/scale
def roundDown (x : ℚ) : ℚ := (⌊x*scale⌋:Int)/scale
def unitRound (x : Bounds) : Bounds := ⟨max 0 (roundDown x.lo),min 1 (roundUp x.hi)⟩

theorem up (q : ℚ) : q≤roundUp q := (le_div_iff₀ (by norm_num [scale])).mpr (Int.le_ceil _)
theorem down (q : ℚ) : roundDown q≤q := (div_le_iff₀ (by norm_num [scale])).mpr (Int.floor_le _)

private theorem rounded {W : Bounds} {v : ℝ} (w : Contains W v) (r : v∈Set.Icc (0:ℝ) 1) : Contains (unitRound W) v := by
  have lo : (roundDown W.lo:ℝ)≤(W.lo:ℝ) := by exact_mod_cast down W.lo
  have hi : (W.hi:ℝ)≤(roundUp W.hi:ℝ) := by exact_mod_cast up W.hi
  change ((max 0 (roundDown W.lo):ℚ):ℝ)≤v ∧ v≤((min 1 (roundUp W.hi):ℚ):ℝ)
  push_cast
  exact ⟨max_le r.1 (lo.trans w.1),le_min r.2 (w.2.trans hi)⟩

def center (t : ℚ) : ℚ := ((min 512 (⌊512*t+1/2⌋:Int).toNat:Nat):ℚ)/(512:ℚ)
def shift (t : ℚ) := scaleBounds piBounds (t-center t)
def error (t : ℚ) := (piBounds.hi*|t-center t|)^2/2
def pad (t : ℚ) : Bounds := ⟨-error t,error t⟩
def atPoint (t : ℚ) : Trigs :=
  let w := read samples (center t/2)
  ⟨unitRound (addBounds (addBounds w.sin (mulBounds w.cos (shift t))) (pad t)),
   unitRound (addBounds (subBounds w.cos (mulBounds w.sin (shift t))) (pad t))⟩

theorem sample_sound {t : ℚ} (range : 0≤t ∧ t≤1/2) :
    Contains (atPoint t).sin (Real.sin (Real.pi*(t:ℝ))) ∧ Contains (atPoint t).cos (Real.cos (Real.pi*(t:ℝ))) := by
  have non : 0≤center t := by dsimp [center];positivity
  have hi : center t≤1 := by
    have h := Nat.min_le_left 512 (⌊512*t+1/2⌋:Int).toNat
    dsimp [center];apply (div_le_one (by norm_num : (0:ℚ)<512)).mpr;exact_mod_cast h
  have sel := FanScalar.Trigs.correct (read_ok (u:=center t/2) trig_checked (by constructor <;> linarith only [non,hi]))
  let m := Real.pi*(center t:ℝ)
  let z := Real.pi*((t:ℝ)-(center t:ℝ))
  have a : 2*Real.pi*((center t/2:ℚ):ℝ)=m := by dsimp [m];push_cast;ring
  rw [a] at sel
  have sc : Contains (shift t) z := by simpa [shift,z] using scaleBounds_contains pi_contains (t-center t)
  have bound : |z|≤(piBounds.hi:ℝ)*|(t:ℝ)-(center t:ℝ)| := by
    dsimp [z];rw [abs_mul,abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_right pi_contains.2 (abs_nonneg _)
  have sqb := (sq_le_sq₀ (abs_nonneg z) ((abs_nonneg z).trans bound)).mpr bound
  rw [sq_abs] at sqb
  have half : z^2/2≤(error t:ℝ) := by dsimp [error];push_cast;linarith only [sqb]
  have residual {v : ℝ} (h : |v|≤z^2/2) : Contains (pad t) v := by
    have h' := _root_.abs_le.mp (h.trans half)
    simpa only [pad,Contains,Rat.cast_neg] using h'
  have sine := addBounds_contains (addBounds_contains sel.1 (mulBounds_contains sel.2 sc)) (residual (sin_err m z))
  have cosine := addBounds_contains (subBounds_contains sel.2 (mulBounds_contains sel.1 sc)) (residual (cos_err m z))
  have sx : Real.sin m+Real.cos m*z+(Real.sin (m+z)-Real.sin m-Real.cos m*z)=Real.sin (Real.pi*(t:ℝ)) := by
    rw [show m+z=Real.pi*(t:ℝ) by dsimp [m,z];ring];ring
  have cx : Real.cos m-Real.sin m*z+(Real.cos (m+z)-Real.cos m+Real.sin m*z)=Real.cos (Real.pi*(t:ℝ)) := by
    rw [show m+z=Real.pi*(t:ℝ) by dsimp [m,z];ring];ring
  rw [sx] at sine;rw [cx] at cosine
  have phaseLo := mul_nonneg Real.pi_pos.le (show (0:ℝ)≤t by exact_mod_cast range.1)
  have top : (t:ℝ)≤1/2 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).2 range.2
  have maxR := mul_le_mul_of_nonneg_left top Real.pi_pos.le
  have si := Real.sin_nonneg_of_nonneg_of_le_pi phaseLo (by linarith only [maxR,Real.pi_pos])
  have co := Real.cos_nonneg_of_mem_Icc (show Real.pi*(t:ℝ)∈Set.Icc (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith only [phaseLo,Real.pi_pos],by linarith only [maxR]⟩)
  exact ⟨rounded sine ⟨si,Real.sin_le_one _⟩,rounded cosine ⟨co,Real.cos_le_one _⟩⟩

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOrdinary
