module

public import DiskCovering.N24.Lower.B15.Stride.RadiusBins
meta import DiskCovering.N24.Lower.B15.Stride.RadiusBins

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Stride.RadialCost
open DiskCovering.N24.Lower.B15.Stride.RadialCost.RadiusData

abbrev Corner := Fin nhull
def knot (j : Corner) := data.2.getD j.val default

def lineOK (p : Knot) (k : Bin) :=
  let x:=rawR k
  let y:=rawY k
  decide ((p.first=true → p.rad≤x) ∧ (if p.rad≤x then
    (y-p.arc)*p.ld≤p.l*(x-p.rad) else (y-p.arc)*p.ud≤p.u*(x-p.rad)))

def knotOK (p : Knot) := decide (0<p.ld ∧ 0<p.ud) && (List.finRange nbin).all (lineOK p)
set_option maxRecDepth 8192 in
theorem hull_valid : ∀ j : Corner,knotOK (knot j)=true := by native_decide

def px (p : Knot) : ℚ := (p.rad:ℚ)/10^7
def py (p : Knot) : ℚ := (p.arc:ℚ)/10^6
def lowSlope (p : Knot) : ℚ := (10:ℚ)*p.l/p.ld
def highSlope (p : Knot) : ℚ := (10:ℚ)*p.u/p.ud

def seek (h q : ℚ) : ℕ→ℕ→ℕ→Corner
  | 0,l,_=>⟨l % nhull,Nat.mod_lt _ (by decide)⟩
  | fuel+1,l,r=>
      if l < r then
        let k:=(l+r)/2
        if h<q*lowSlope (knot ⟨k % nhull,Nat.mod_lt _ (by decide)⟩) then seek h q fuel (k+1) r
        else seek h q fuel l k
      else ⟨l % nhull,Nat.mod_lt _ (by decide)⟩

def chosen (h q : ℚ) := knot (seek h q 16 0 (nhull-1))
def ticket (h q : ℚ) := if h < 0 then true else
  let p:=chosen h q
  decide (q*lowSlope p≤h ∧ (p.first=true ∨ h≤q*highSlope p))
def payment (h q : ℚ) :=
  if h < 0 then h*top-q*(78888/10^6) else let p:=chosen h q; h*px p-q*py p
def contact (h q : ℚ) := if h < 0 then top else px (chosen h q)

private theorem curve (j : Corner) (k : Bin) :
    let p:=knot j
    (p.first=true → px p≤floorR k) ∧
    (if px p≤floorR k then shareHi k-py p≤lowSlope p*(floorR k-px p)
    else shareHi k-py p≤highSlope p*(floorR k-px p)) := by
  let p:=knot j
  obtain ⟨ds,rows⟩:=Bool.and_eq_true_iff.mp (hull_valid j)
  obtain ⟨ld,ud⟩:=of_decide_eq_true ds
  obtain ⟨first,line⟩:=of_decide_eq_true (List.all_eq_true.mp rows k (List.mem_finRange k))
  change (if p.rad ≤ rawR k then (rawY k-p.arc)*p.ld ≤ p.l*(rawR k-p.rad)
    else (rawY k-p.arc)*p.ud ≤ p.u*(rawR k-p.rad)) at line
  change (p.first=true → _) ∧ _
  have ord : px p≤floorR k ↔ p.rad≤rawR k := by
    simp only [px,floorR,div_le_div_iff_of_pos_right (by norm_num : (0:ℚ)<10^7),Int.cast_le]
  refine ⟨fun h=>ord.mpr (first h),?_⟩
  by_cases ls : p.rad≤rawR k
  · rw [ite_eq_left (ord.mpr ls)]
    simp only [ite_eq_left ls] at line
    have z : (((rawY k:ℚ)-p.arc)*p.ld)≤p.l*((rawR k:ℚ)-p.rad) := by exact_mod_cast line
    dsimp only [shareHi,py,lowSlope,floorR,px]
    have d : (0:ℚ)<p.ld:=by exact_mod_cast ld
    field_simp [d.ne']
    nlinarith only [z]
  · rw [ite_eq_right (fun e=>ls (ord.mp e))]
    simp only [ite_eq_right ls] at line
    have z : (((rawY k:ℚ)-p.arc)*p.ud)≤p.u*((rawR k:ℚ)-p.rad) := by exact_mod_cast line
    dsimp only [shareHi,py,highSlope,floorR,px]
    have d : (0:ℚ)<p.ud:=by exact_mod_cast ud
    field_simp [d.ne']
    nlinarith only [z]

private theorem capGrid : ∀ k : Bin,shareHi k≤78888/10^6 := by native_decide

noncomputable section
theorem paid (h q : ℚ) (nonneg : 0≤q) (check : ticket h q=true)
    (k : Bin) {r a : ℝ} (rl : (floorR k:ℝ)≤r) (au : a≤(shareHi k:ℝ)) (ru : r≤(top:ℝ)) :
    (payment h q:ℝ)≤(h:ℝ)*r-(q:ℝ)*a := by
  have qr : 0≤(q:ℝ):=by exact_mod_cast nonneg
  by_cases neg : h<0
  · have cap:=capGrid k
    have tr : (h:ℝ)≤0:=by exact_mod_cast neg.le
    have topShare := (Rat.cast_le (K := ℝ)).mpr cap
    push_cast at topShare
    have qbound := mul_le_mul_of_nonneg_left (au.trans topShare) qr
    simpa [payment,neg] using sub_le_sub (mul_le_mul_of_nonpos_left ru tr) qbound
  · let p:=chosen h q
    unfold ticket at check
    rw [ite_eq_right neg] at check
    have checked : decide (q * lowSlope p ≤ h ∧ (p.first = true ∨ h ≤ q * highSlope p)) = true := check
    obtain ⟨low,high⟩ := of_decide_eq_true checked
    have laws:=curve (seek h q 16 0 (nhull-1)) k
    change (p.first = true → px p ≤ floorR k) ∧
      (if px p ≤ floorR k then shareHi k - py p ≤ lowSlope p * (floorR k - px p)
       else shareHi k - py p ≤ highSlope p * (floorR k - px p)) at laws
    have b : h*px p-q*py p≤h*floorR k-q*shareHi k := by
      by_cases order : px p≤floorR k
      · have line:=laws.2;rw [ite_eq_left order] at line
        have A:=mul_le_mul_of_nonneg_left line nonneg
        have B:=mul_le_mul_of_nonneg_right low (sub_nonneg.mpr order)
        nlinarith only [A,B]
      · have line:=laws.2;rw [ite_eq_right order] at line
        have nh : h≤q*highSlope p := high.resolve_left (fun yes=>order (laws.1 yes))
        have A:=mul_le_mul_of_nonneg_left line nonneg
        have B:=mul_le_mul_of_nonpos_right nh (sub_nonpos.mpr (le_of_not_ge order))
        nlinarith only [A,B]
    have b' : (payment h q:ℝ)≤(h:ℝ)*floorR k-(q:ℝ)*shareHi k := by
      simp only [payment,ite_eq_right neg];exact_mod_cast b
    exact b'.trans (sub_le_sub (mul_le_mul_of_nonneg_left rl (by exact_mod_cast le_of_not_gt neg))
      (mul_le_mul_of_nonneg_left au qr))
end
end DiskCovering.N24.Lower.B15.Stride.RadialCost
