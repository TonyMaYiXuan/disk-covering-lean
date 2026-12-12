module

public import DiskCovering.N29.Lower.B17.K10.Single.EightAngles

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleWeighted
open DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOuter B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound
open Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide Exact.Interval
open scoped Classical

structure Scheme where
  rate : ℚ
  eta : ℚ
  sharp : ℚ
  target : ℚ
  roof : ℚ→ℚ→ℚ
  positive : 0≤rate ∧ 0≤eta
  segment {β R z A : ℝ} (light : 0≤β ∧ β≤Real.pi) (r0:0≤R) (r1:R≤1)
      (side:z=4*R^2*(Real.sin β)^2) (ar:A≤R^2*(Real.sin (2*β)/2+Real.sin β))
      {l h:ℚ} (sl:(l:ℝ)≤z) (sh:z≤(h:ℝ)) : A+(eta:ℝ)*β≤(roof l h:ℝ)
  regular {β R A h m x:ℝ} (E:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.Edge false h m x A) (light:0≤β ∧ β≤Real.pi)
      (r0:0≤R) (r1:R≤1) (side:4*h^2=4*R^2*(Real.sin β)^2) (ar:A≤R^2*(Real.sin (2*β)/2+Real.sin β)) :
      (rate:ℝ)*Real.arctan x-(m^2-h^2)*x/2+A+(eta:ℝ)*β<(sharp:ℝ)
variable (G:Scheme)

def wedgeFloor (a b : Fine) (l h : Nat) :=
  let v:=part l h;let t : Bounds:=⟨tick l,tick h⟩
  let k:=(rimCell a).lo*(rimCell b).lo/2
  (scaleBounds t (k-G.rate)).lo+k*(v.sine-v.h)

def bandPrice (a b : Fine) (l h : Nat) :=
  let z:=zz (rimCell a) (rimCell b) (part l h)
  wedgeFloor G a b l h-G.roof (max 0 z.lo) (min 4 z.hi)

def leaf (j : Bool) (a b : Fine) (n : ℤ) (l h : Nat) : Prop :=
  (j=false ∧ DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell a)+DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell b)<tick l) ∨
    4<(zz (rimCell a) (rimCell b) (part l h)).lo ∨ trunc n≤bandPrice G a b l h
instance (j a b n l h) : Decidable (leaf G j a b n l h) := by unfold leaf;infer_instance

def ranges (G : Scheme) (j : Bool) (a b : Fine) (n : ℤ) (l h : Nat) : Nat→Bool
  | 0=>decide (leaf G j a b n l h)
  | k+1=>decide (leaf G j a b n l h) || (ranges G j a b n l ((l+h)/2) k && ranges G j a b n ((l+h)/2) h k)

@[noinline] private def rimCellVec : Vector Bounds 512 := Vector.ofFn rimCell
@[noinline] private def rimAngleVec : Vector ℚ 512 :=
  Vector.ofFn fun a => DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell a)
@[noinline] private def tickVec : Vector ℚ 8193 := Vector.ofFn fun i => tick i.val

private def leafFast (G : Scheme) (j : Bool) (abDiff ab2 : Bounds) (k kMinusRate angSum needQ : ℚ)
    (l h : Nat) (hl : l ≤ 8192) (hh : h ≤ 8192) : Bool :=
  let tl := tickVec[l]
  if !j && decide (angSum < tl) then true
  else
    let pl := points[l]
    let ph := points[h]
    let zBox := addBounds abDiff (mulBounds ab2 ⟨1 - pl.2.1, 1 - ph.2.2⟩)
    if decide (4 < zBox.lo) then true
    else
      let th := tickVec[h]
      let wf := (scaleBounds ⟨tl, th⟩ kMinusRate).lo + k * (ph.1 - th)
      decide (needQ ≤ wf - G.roof (max 0 zBox.lo) (min 4 zBox.hi))

private theorem leafCore_eq (G : Scheme) (j : Bool) (ra rb : Bounds) (angSum needQ : ℚ) (v : Band) :
    let k := ra.lo * rb.lo / 2
    (if !j && decide (angSum < v.l) then true
     else
       let zBox := addBounds (mulBounds (gap ra rb) (gap ra rb)) (mulBounds (scaleBounds (mulBounds ra rb) 2) ⟨1 - v.cosL, 1 - v.cosH⟩)
       if decide (4 < zBox.lo) then true
       else
         let wf := (scaleBounds ⟨v.l, v.h⟩ (k - G.rate)).lo + k * (v.sine - v.h)
         decide (needQ ≤ wf - G.roof (max 0 zBox.lo) (min 4 zBox.hi))) = true ↔
    (j = false ∧ angSum < v.l) ∨
      4 < (zz ra rb v).lo ∨
      needQ ≤ ((scaleBounds ⟨v.l, v.h⟩ (ra.lo * rb.lo / 2 - G.rate)).lo + (ra.lo * rb.lo / 2) * (v.sine - v.h) -
        G.roof (max 0 (zz ra rb v).lo) (min 4 (zz ra rb v).hi)) := by
  dsimp only
  have hzz : zz ra rb v =
      addBounds (mulBounds (gap ra rb) (gap ra rb))
        (mulBounds (scaleBounds (mulBounds ra rb) 2) ⟨1 - v.cosL, 1 - v.cosH⟩) := rfl
  rw [hzz]
  by_cases h1 : (!j && decide (angSum < v.l)) = true
  · rw [ite_eq_left h1]
    obtain ⟨hj, ha⟩ := Bool.and_eq_true_iff.mp h1
    have hjf : j = false := by cases j <;> simp_all
    exact ⟨fun _ => Or.inl ⟨hjf, of_decide_eq_true ha⟩, fun _ => rfl⟩
  · rw [ite_eq_right h1]
    have h1p : ¬(j = false ∧ angSum < v.l) := by rintro ⟨rfl, ha⟩; exact h1 (by simp [ha])
    set zBox := addBounds (mulBounds (gap ra rb) (gap ra rb))
      (mulBounds (scaleBounds (mulBounds ra rb) 2) ⟨1 - v.cosL, 1 - v.cosH⟩)
    by_cases h2 : decide (4 < zBox.lo) = true
    · rw [ite_eq_left h2]
      exact ⟨fun _ => Or.inr (Or.inl (of_decide_eq_true h2)), fun _ => rfl⟩
    · rw [ite_eq_right h2]
      have h2p : ¬(4 < zBox.lo) := fun ha => h2 (decide_eq_true ha)
      simp only [h1p, h2p, false_or, decide_eq_true_eq]

private theorem leafFast_eq (G : Scheme) (j : Bool) (a b : Fine) (n : ℤ)
    (l h : Nat) (hl : l ≤ 8192) (hh : h ≤ 8192) :
    let ra := rimCell a
    let rb := rimCell b
    let k := ra.lo * rb.lo / 2
    leafFast G j (mulBounds (gap ra rb) (gap ra rb)) (scaleBounds (mulBounds ra rb) 2)
      k (k - G.rate)
      (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false ra +
        DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false rb)
      (trunc n) l h hl hh = decide (leaf G j a b n l h) := by
  dsimp only
  have htl : tickVec[l] = tick l := by simp only [tickVec, Vector.getElem_ofFn]
  have hth : tickVec[h] = tick h := by simp only [tickVec, Vector.getElem_ofFn]
  have hget (pts : Vector Triple 8193) (k : Nat) (hk : k < 8193) :
      pts[k] = pts.get ⟨k % 8193, Nat.mod_lt _ (by decide)⟩ := by
    have hm : k % 8193 = k := Nat.mod_eq_of_lt hk
    simp only [hm]
    rfl
  have hpl : points[l] = lookup l := hget points l (by omega)
  have hph : points[h] = lookup h := hget points h (by omega)
  have htl' : tickVec[l] = (part l h).l := htl
  have hth' : tickVec[h] = (part l h).h := hth
  have hml (a b c d e : ℚ) : (Band.mk a b c d e).l = a := rfl
  have hmh (a b c d e : ℚ) : (Band.mk a b c d e).h = b := rfl
  have hms (a b c d e : ℚ) : (Band.mk a b c d e).sine = c := rfl
  have hmcL (a b c d e : ℚ) : (Band.mk a b c d e).cosL = d := rfl
  have hmcH (a b c d e : ℚ) : (Band.mk a b c d e).cosH = e := rfl
  have hpl1 : (points[l]).2.1 = (part l h).cosL :=
    (congrArg (fun p : Triple => p.2.1) hpl).trans (hmcL _ _ _ _ _).symm
  have hph1 : (points[h]).1 = (part l h).sine :=
    (congrArg (fun p : Triple => p.1) hph).trans (hms _ _ _ _ _).symm
  have hph2 : (points[h]).2.2 = (part l h).cosH :=
    (congrArg (fun p : Triple => p.2.2) hph).trans (hmcH _ _ _ _ _).symm
  have ht1 : tick l = (part l h).l := (hml _ _ _ _ _).symm
  have ht2 : tick h = (part l h).h := (hmh _ _ _ _ _).symm
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  unfold leafFast leaf bandPrice wedgeFloor
  dsimp only
  rw [htl', hth', hpl1, hph1, hph2, ht1, ht2]
  exact leafCore_eq G j (rimCell a) (rimCell b)
    (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell a) +
      DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell b))
    (trunc n) (part l h)

private def rangesFastAux (G : Scheme) (j : Bool) (abDiff ab2 : Bounds) (k kMinusRate angSum needQ : ℚ)
    (l h : Nat) (hl : l ≤ 8192) (hh : h ≤ 8192) : Nat → Bool
  | 0 => leafFast G j abDiff ab2 k kMinusRate angSum needQ l h hl hh
  | d + 1 =>
    leafFast G j abDiff ab2 k kMinusRate angSum needQ l h hl hh ||
      (rangesFastAux G j abDiff ab2 k kMinusRate angSum needQ l ((l + h) / 2) hl (by omega) d &&
       rangesFastAux G j abDiff ab2 k kMinusRate angSum needQ ((l + h) / 2) h (by omega) hh d)

private theorem rangesFastAux_eq (G : Scheme) (j : Bool) (a b : Fine) (n : ℤ)
    (l h : Nat) (hl : l ≤ 8192) (hh : h ≤ 8192) (d : Nat) :
    let ra := rimCell a
    let rb := rimCell b
    let k := ra.lo * rb.lo / 2
    rangesFastAux G j (mulBounds (gap ra rb) (gap ra rb)) (scaleBounds (mulBounds ra rb) 2)
      k (k - G.rate)
      (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false ra +
        DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false rb)
      (trunc n) l h hl hh d = ranges G j a b n l h d := by
  induction d generalizing l h with
  | zero => exact leafFast_eq G j a b n l h hl hh
  | succ d ih =>
    dsimp only
    unfold rangesFastAux ranges
    rw [leafFast_eq G j a b n l h hl hh, ih l ((l + h) / 2) hl (by omega), ih ((l + h) / 2) h (by omega) hh]

@[no_expose] def rangesFast (G : Scheme) (j : Bool) (a b : Fine) (n : ℤ) (l h d : Nat) : Bool :=
  if hl : l ≤ 8192 then
    if hh : h ≤ 8192 then
      let ra := rimCellVec[a.val]
      let rb := rimCellVec[b.val]
      let k := ra.lo * rb.lo / 2
      rangesFastAux G j (mulBounds (gap ra rb) (gap ra rb)) (scaleBounds (mulBounds ra rb) 2)
        k (k - G.rate) (rimAngleVec[a.val] + rimAngleVec[b.val]) (trunc n) l h hl hh d
    else ranges G j a b n l h d
  else ranges G j a b n l h d

@[csimp] theorem ranges_eq_fast : @ranges = @rangesFast := by
  funext G j a b n l h d
  unfold rangesFast
  by_cases hl : l ≤ 8192
  · by_cases hh : h ≤ 8192
    · rw [dite_eq_left hl, dite_eq_left hh]
      simp only [rimCellVec, rimAngleVec, Vector.getElem_ofFn, Fin.eta]
      exact (rangesFastAux_eq G j a b n l h hl hh d).symm
    · simp [hl, hh]
  · simp [hl]

def priced (j : Bool) (a b : Fine) (n : ℤ) := (!j && decide (trunc n≤-G.sharp)) || ranges G j a b n 0 8192 13

noncomputable section

theorem amount {a b : Fine} {x y t : ℝ} {l h : Nat} (lx : Contains (rimCell a) x) (ly : Contains (rimCell b) y)
    (lh:l≤h) (hu:h≤8192) (rng:(tick l:ℝ)≤t ∧ t≤(tick h:ℝ)) :
    (wedgeFloor G a b l h:ℝ)≤x*y/2*Real.sin t-(G.rate:ℝ)*t := by
  let v:=part l h;let k:=(rimCell a).lo*(rimCell b).lo/2
  have o:=cutGood a;have u:=cutGood b
  have s:=of_decide_eq_true (validPart lh hu)
  have turnBounds : (v.l:ℝ)≤t ∧ t≤(v.h:ℝ) := rng
  have t0 : 0≤t := by
    have l0 : (0:ℝ)≤(v.l:ℝ) := by exact_mod_cast s.1
    exact l0.trans turnBounds.1
  have h1 : (v.h:ℝ)≤1:=by exact_mod_cast s.2.2.1
  have top : 0≤v.h:=s.1.trans s.2.1
  have cast : (v.sine:ℝ)≤Real.sin (v.h:ℝ):=
    (show (v.sine:ℝ)≤((Exact.Interval.RationalTrig.sinRadianBounds v.h).1:ℝ) by exact_mod_cast s.2.2.2.1).trans
      (Exact.Interval.RationalTrig.sinRadian_enclosed v.h (by rw [abs_of_nonneg top];linarith only [s.2.2.1])).1
  have lip:=Real.abs_sin_sub_sin_le (v.h:ℝ) t
  rw [abs_of_nonneg (sub_nonneg.mpr turnBounds.2)] at lip
  have pos : 0≤(k:ℝ):=by exact_mod_cast div_nonneg (mul_nonneg o.2.le u.2.le) (by norm_num)
  have shift:=mul_le_mul_of_nonneg_left (show (v.sine:ℝ)-(v.h:ℝ)≤Real.sin t-t by linarith only [cast,(le_abs_self _).trans lip]) pos
  have rect:=(scaleBounds_contains (a:=⟨tick l,tick h⟩) rng (k-G.rate)).1
  have mult : (k:ℝ)≤x*y/2 := by
    dsimp only [k]
    push_cast
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul lx.1 ly.1 (by exact_mod_cast u.2.le)
      ((show (0:ℝ)≤((rimCell a).lo:ℝ) by exact_mod_cast o.2.le).trans lx.1)
  have pay:=mul_le_mul_of_nonneg_right mult (Real.sin_nonneg_of_nonneg_of_le_pi t0 (by linarith only [turnBounds.2,h1,Real.pi_gt_three]))
  change (((scaleBounds ⟨tick l,tick h⟩ (k-G.rate)).lo+k*(v.sine-v.h):ℚ):ℝ)≤_
  push_cast at rect ⊢;linarith only [rect,shift,pay]

theorem paid_range {a b : Fine} {j : Bool} {w : ℤ} {x y t z β R A : ℝ}
    (lx : Contains (rimCell a) x) (ly : Contains (rimCell b) y)
    (turn : j=false → t≤DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.turnLimit false x+DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.turnLimit false y)
    (id : z=(x-y)^2+2*x*y*(1-Real.cos t)) (low : 0≤z) (high : z≤4)
    (br : 0≤β ∧ β≤Real.pi) (r0 : 0≤R) (r1 : R≤1)
    (side : z=4*R^2*(Real.sin β)^2) (ar : A≤R^2*(Real.sin (2*β)/2+Real.sin β))
    {l h : Nat} (lh : l≤h) (hu : h≤8192) (rng : (tick l:ℝ)≤t ∧ t≤(tick h:ℝ))
    (k : Nat) (ok : ranges G j a b w l h k=true) :
    (trunc w:ℝ)≤x*y/2*Real.sin t-(G.rate:ℝ)*t-(A+(G.eta:ℝ)*β) := by
  have one {l h : Nat} (lh : l≤h) (hu : h≤8192) (rng : (tick l:ℝ)≤t ∧ t≤(tick h:ℝ))
      (cert : leaf G j a b w l h) : (trunc w:ℝ)≤x*y/2*Real.sin t-(G.rate:ℝ)*t-(A+(G.eta:ℝ)*β) := by
    let I:=zz (rimCell a) (rimCell b) (part l h)
    have bounds:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOuter.enclosed lx ly rng lh hu id
    rcases cert with ⟨plain,empty⟩|impossible|bill
    · have angles:=add_le_add (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle_sound (cutGood a).1 (cutGood a).2 lx) (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle_sound (cutGood b).1 (cutGood b).2 ly)
      have bad : ((DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell a):ℝ)+(DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell b):ℝ))<(tick l:ℝ) := by exact_mod_cast empty
      exact (not_lt_of_ge ((rng.1.trans (turn plain)).trans angles) bad).elim
    · have bad : (4:ℝ)<(I.lo:ℝ):=by exact_mod_cast impossible
      exact (not_lt_of_ge (bounds.1.trans high) bad).elim
    · have ca:=G.segment br r0 r1 side ar (l:=max 0 I.lo) (h:=min 4 I.hi)
          (by push_cast;exact max_le low bounds.1) (by push_cast;exact le_min high bounds.2)
      have bill' : (trunc w:ℝ)≤(wedgeFloor G a b l h:ℝ)-(G.roof (max 0 I.lo) (min 4 I.hi):ℝ):=by exact_mod_cast bill
      linarith only [ca,bill',amount G lx ly lh hu rng]
  induction k generalizing l h with
  | zero=>exact one lh hu rng (of_decide_eq_true ok)
  | succ k ih=>
    rcases Bool.or_eq_true_iff.mp ok with yes|sub
    · exact one lh hu rng (of_decide_eq_true yes)
    obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp sub
    rcases le_total t (tick ((l+h)/2):ℝ) with lft|rgt
    · exact ih (by omega) (by omega) ⟨rng.1,lft⟩ left
    · exact ih (by omega) hu ⟨rgt,rng.2⟩ right
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleWeighted
