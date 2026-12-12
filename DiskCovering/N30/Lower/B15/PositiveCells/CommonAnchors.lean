module

public import DiskCovering.N30.Lower.B15.PositiveCells.OriginalCaps
public import DiskCovering.N30.Lower.B15.Annulus.AnchorFloor

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross sqNorm vsmul)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Circle (sqDist_scale)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance Classification.LimitDiagram
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

def originalPin (i : Fin (original M).val.B) : Point :=
  pin M.positions (idx (ownerCount (original M)) i)

def originalCenter (j : Fin (original M).val.m) : Point :=
  M.minimizer (Fin.cast (original M).property j)

def originalWitness (f : (original M).val.Face) : Point :=
  face M.positions (labels (original M) f)

theorem radius_bound : optimalRadius M.count<upperRadius := by
  have h : optimalRadius M.count≤(original M).val.rho:=
    csInf_le (feasible_bddBelow _) ⟨_,sites_cover (original M)⟩
  exact h.trans_lt ((original M).val.rho_lt.trans radius_lt_upperRadius)

theorem common_gap_bound (i : Fin (original M).val.B) :
    0≤2*assignedArc M i ∧ 2*assignedArc M i≤Real.pi*(139932284/10^9) := by
  let U:=upperRadius
  let c:=(Classification.OwnerWindows.maxTurn : ℝ)
  have s:= (Exact.Interval.RationalTrig50.checkSinPi_sound Classification.OwnerWindows.gap_sine).1
  norm_num only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] at s
  have us : U≤Real.sin (Real.pi*c) :=
    (show U≤(21803943380553/100000000000000 : ℝ) by norm_num [U,upperRadius,upperRadiusQ]).trans s
  have c0 : 0≤c := by norm_num [c,Classification.OwnerWindows.maxTurn]
  have cH : c≤1/2 := by norm_num [c,Classification.OwnerWindows.maxTurn]
  have h : Real.arcsin U≤Real.pi*c := (Real.arcsin_le_iff_le_sin
    (by constructor <;> norm_num [U,upperRadius,upperRadiusQ])
    (by constructor
        · linarith [Real.pi_pos,mul_nonneg Real.pi_pos.le c0]
        · linarith only [mul_le_mul_of_nonneg_left cH Real.pi_pos.le])).mpr us
  have hu:=((assigned_budget M).2 i).2.trans ((Real.arcsin_le_arcsin (radius_bound M).le).trans h)
  have cv : 2*(Real.pi*c)=Real.pi*(139932284/10^9) := by norm_num [c,Classification.OwnerWindows.maxTurn]; ring
  exact ⟨mul_nonneg (by norm_num) ((assigned_budget M).2 i).1,cv ▸ mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ)≤2)⟩

theorem pin_unit (i : Fin (original M).val.B) : sqNorm (originalPin M i)=1 :=
  (limit_switch M _ _ _ (original_switch M i)).1

theorem physical_face_rod (f : (original M).val.Face) (v : Vertex f) :
    sqDist (originalWitness M f) (originalCenter M v.val)≤(optimalRadius M.count)^2 := by
  have sc:=sub_nonpos.mp (rods M (.inl ⟨f,v⟩))
  change sqDist (vsmul (Q M) (originalWitness M f)) (vsmul (Q M) (originalCenter M v.val))≤1 at sc
  rw [sqDist_scale] at sc
  have hr : 0<optimalRadius M.count:=by linarith [M.above_fifth]
  have hQ : 0<Q M:=zero_lt_one.trans (admissible M).1
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hQ)).mp
  rw [show (Q M)^2*(optimalRadius M.count)^2=1 by
    rw [Q,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hr.ne')]]
  exact sc

theorem common_anchor_floor (hB : M.diagram.B=15) :
    (DiskCovering.N30.Lower.B15.Annulus.floorArea : ℝ)≤(1/2)*∑ i,cross (originalPin M i) (originalPin M ((original M).val.boundary.next i)) := by
  let b:=(original M).val.B
  have hb : b=15:=(congrArg DiskCovering.Geometry.Radial.RadialStrictVoronoiCover.B M.trace_initial).trans hB
  let e : Fin b≃Fin 15:=finCongr hb
  let g (i : Fin b):=2*assignedArc M i
  have sum : ∑ i,g i=2*Real.pi := by
    dsimp only [g]
    rw [←Finset.mul_sum,(assigned_budget M).1]
  have tr := DiskCovering.N30.Lower.B15.Annulus.sine_area_floor (fun j=>g (e.symm j)) (fun j=>common_gap_bound M _)
    (by rw [Equiv.sum_comp];exact sum)
  rw [Equiv.sum_comp e.symm (fun j=>Real.sin (g j))] at tr
  have wedge_eq (i : Fin b) :
      cross (originalPin M i) (originalPin M ((original M).val.boundary.next i))=Real.sin (g i) := by
    have h:=assigned_sine M hB i
    have sc (p q : Point) : cross (vsmul (Q M) p) (vsmul (Q M) q)=(Q M)^2*cross p q := by
      dsimp [cross,vsmul];ring
    change cross (vsmul (Q M) _) (vsmul (Q M) _)=(Q M)^2*Real.sin (g i) at h
    rw [sc] at h
    exact mul_left_cancel₀ (sq_pos_of_pos (zero_lt_one.trans (admissible M).1)).ne' h
  simpa only [wedge_eq] using tr

variable (hB : M.diagram.B=15) {w : Leg (original M).val→ℝ} (H : Balanced (scaled M) w)

include hB H in
theorem common_pin_rod (i : Fin (original M).val.B) (b : Bool) :
    sqDist (originalPin M i) (originalCenter M (site (.inr (i,b))))=(optimalRadius M.count)^2 := by
  obtain ⟨a,c,_⟩:=Sweep.all_original_endpoints M hB H i
  have h : sqDist ((scaled M).q i) ((scaled M).c (site (.inr (i,b))))=1 := by
    cases b with
    | false => exact a
    | true => exact c
  change sqDist (vsmul (Q M) (originalPin M i)) (vsmul (Q M) (originalCenter M (site (.inr (i,b)))))=1 at h
  rw [sqDist_scale] at h
  have hr : 0<optimalRadius M.count:=by linarith [M.above_fifth]
  apply mul_left_cancel₀ (sq_pos_of_pos (zero_lt_one.trans (admissible M).1)).ne'
  change (Q M)^2*_= (Q M)^2*(optimalRadius M.count)^2
  rw [h,Q,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hr.ne')]

include hB H in
theorem common_four_cap (i : Fin (original M).val.B) (f : (original M).val.Face)
    (x : Fin (original M).val.m) (ha : (original M).val.boundary.owner i∈f.val)
    (hb : (original M).val.boundary.owner ((original M).val.boundary.next i)∈f.val)
    (hx : x∈f.val) (xa : x≠(original M).val.boundary.owner i)
    (xb : x≠(original M).val.boundary.owner ((original M).val.boundary.next i)) :
    let a:=originalCenter M (site (.inr (i,false)))
    let b:=originalCenter M (site (.inr (i,true)))
    let p:=originalPin M i
    sqDist (originalCenter M x) (b.1+a.1-p.1,b.2+a.2-p.2)≤(optimalRadius M.count)^2 := by
  let a:=originalCenter M (site (.inr (i,false)))
  let b:=originalCenter M (site (.inr (i,true)))
  let p:=originalPin M i
  let y:Point:=(b.1+a.1-p.1,b.2+a.2-p.2)
  have h:=original_four_cap M hB H i f x ha hb hx xa xb
  have lin : (((vsmul (Q M) b).1+(vsmul (Q M) a).1-(vsmul (Q M) p).1),
       ((vsmul (Q M) b).2+(vsmul (Q M) a).2-(vsmul (Q M) p).2)) = vsmul (Q M) y := by
    apply Prod.ext <;> dsimp [vsmul,y] <;> ring
  change sqDist (vsmul (Q M) (originalCenter M x))
    (((vsmul (Q M) b).1+(vsmul (Q M) a).1-(vsmul (Q M) p).1),
     ((vsmul (Q M) b).2+(vsmul (Q M) a).2-(vsmul (Q M) p).2))≤1 at h
  rw [lin,sqDist_scale] at h
  have hr : 0<optimalRadius M.count:=by linarith [M.above_fifth]
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (zero_lt_one.trans (admissible M).1))).mp
  change (Q M)^2*sqDist (originalCenter M x) y≤(Q M)^2*(optimalRadius M.count)^2
  rw [show (Q M)^2*(optimalRadius M.count)^2=1 by rw [Q,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hr.ne')]]
  exact h

end
end DiskCovering.N30.Lower.B15.PositiveCells
