module

public import DiskCovering.N29.Lower.Residual.ChordCutData
public import DiskCovering.N29.Lower.Classification.RadialGrid
meta import DiskCovering.N29.Lower.Residual.ChordCutData
meta import DiskCovering.N29.Lower.Classification.RadialGrid

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Cut
open DiskCovering.N29.Lower.Classification Exact.Interval Classification.TenInnerRadial
open scoped Classical
noncomputable section

abbrev Role := Fin 3
def stripe (j : Fin 64) : Bounds := ⟨Classification.EightPrice.q-1+(j.val:ℚ)/64,Classification.EightPrice.q-1+((j.val:ℚ)+1)/64⟩
def weight (T : Price) (t : Role) := T.full+T.cut*(2-(t.val:ℚ))
def jumpWeight (T : Price) (t : Role) := if t=1 then T.cut else 0
def base (T : Price) (t : Role) := if t=0 then T.outer else if t=1 then T.ends else T.omitted
def upper (j : Fin 64) (n : ℚ) := proposeAngle (lowerRoot (1-(n/(stripe j).lo)^2))
def rate (s : Bool) (j : Fin 64) : ℚ :=
  let a : ℕ := if s then 49 else 47
  let b : ℕ := if s then 26 else 28
  (price s).gain * (((a*64-b*j.val)/64:ℕ):ℚ)/64
def discount (s : Bool) (m : Fin 3) (j : Fin 64) := if m=2 then rate s j else 0
def localPrice (s : Bool) (t : Role) (m : Fin 3) (j : Fin 64) : Classification.EightPrice.Price :=
  let T := price s
  let p := weight T t
  let discountRate := discount s m j
  ⟨(m.val:ℚ)*(T.gain-discountRate)/(2*p),m.val/p,
    (base T t+(m.val:ℚ)*T.edge-jumpWeight T t*upper j 1-discountRate*upper j 2)/p⟩

def arithmetic (s : Bool) (t : Role) (m : Fin 3) (j : Fin 64) : Bool :=
  let T := price s
  let V := stripe j
  decide (0≤weight T t ∧ 0≤jumpWeight T t ∧ 0≤discount s m j ∧ discount s m j≤T.gain ∧ 1≤V.lo) &&
    Exact.Interval.InverseTrigUpper.asinCheck (1/V.lo) (upper j 1) &&
    Exact.Interval.InverseTrigUpper.asinCheck (2/V.lo) (upper j 2)

def evaluate (s : Bool) (t : Role) (m : Fin 3) (j : Fin 64) : Bool :=
  let T := price s
  let V := stripe j
  if s=false ∧ t=2 ∧ m≠0 then true else
  arithmetic s t m j && (if m=0 then
    (angleRow V Classification.EightPrice.q).check V Classification.EightPrice.q &&
      decide (weight T t*(angleRow V Classification.EightPrice.q).upper+jumpWeight T t*upper j 1≤base T t)
    else decide (0<weight T t) && Classification.EightPrice.run (localPrice s t m j) V ⟨0,41/50⟩ 24)

theorem representative_cut : evaluate true 2 2 17=true := by native_decide

def Checks := ∀ s t m j,evaluate s t m j=true

theorem stripe_cover {v : ℝ} (known : (Classification.EightPrice.q:ℝ)-1≤v ∧ v≤Classification.EightPrice.q) :
    ∃ j : Fin 64,Contains (stripe j) v := by
  obtain ⟨k,small,l,h⟩ := Classification.RadialGrid.exists_cell 63 (z:=64*(v-((Classification.EightPrice.q:ℝ)-1)))
    (by linarith only [known.1]) (by norm_num; linarith only [known.2])
  exact ⟨⟨k,by omega⟩,by dsimp [Contains,stripe]; push_cast; constructor <;> linarith only [l,h]⟩

private theorem flags (H : Checks) (s : Bool) (t : Role) (m : Fin 3) (j : Fin 64)
    (valid : s=true ∨ t≠2 ∨ m=0) :
    arithmetic s t m j=true ∧ (if m=0 then
      (angleRow (stripe j) Classification.EightPrice.q).check (stripe j) Classification.EightPrice.q &&
      decide (weight (price s) t*(angleRow (stripe j) Classification.EightPrice.q).upper+jumpWeight (price s) t*upper j 1≤base (price s) t)
    else decide (0<weight (price s) t) && Classification.EightPrice.run (localPrice s t m j) (stripe j) ⟨0,41/50⟩ 24)=true := by
  have h := H s t m j
  have good : ¬(s=false ∧ t=2 ∧ m≠0) := by
    rintro ⟨hs,ht,hm⟩
    rcases valid with v|v|v
    · simp [hs] at v
    · exact v ht
    · exact hm v
  rw [evaluate,ite_eq_right good] at h
  exact Bool.and_eq_true_iff.mp h

private theorem support {s : Bool} {t : Role} {m : Fin 3} {j : Fin 64} {v : ℝ}
    (H : arithmetic s t m j=true) (hv : Contains (stripe j) v) :
    0≤(weight (price s) t:ℝ) ∧ 0≤(jumpWeight (price s) t:ℝ) ∧ 0≤(discount s m j:ℝ) ∧
    (discount s m j:ℝ)≤(price s).gain ∧ Real.arcsin (1/v)≤(upper j 1:ℝ) ∧
    Real.arcsin (2/v)≤(upper j 2:ℝ) := by
  obtain ⟨h,cone⟩ := Bool.and_eq_true_iff.mp H
  obtain ⟨num,jump⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨w,jj,lo,hi,pos⟩ := of_decide_eq_true num
  have vp : 0<((stripe j).lo:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℚ)<1) pos)
  refine ⟨by exact_mod_cast w,by exact_mod_cast jj,by exact_mod_cast lo,by exact_mod_cast hi,
    Exact.Interval.InverseTrigUpper.asin_sound jump ?_,Exact.Interval.InverseTrigUpper.asin_sound cone ?_⟩ <;>
    push_cast <;> exact div_le_div_of_nonneg_left (by norm_num) vp hv.1

def ownerCharge (T : Price) (t : Role) (v : ℝ) : ℝ :=
  (weight T t:ℝ)*beta Classification.EightPrice.q v+(jumpWeight T t:ℝ)*Real.arcsin (1/v)

theorem unused (H : Checks) (s : Bool) (t : Role) {v : ℝ} (hv : (Classification.EightPrice.q:ℝ)-1≤v ∧ v≤Classification.EightPrice.q) :
    ownerCharge (price s) t v≤(base (price s) t:ℝ) := by
  obtain ⟨j,hj⟩ := stripe_cover hv
  obtain ⟨num,ck⟩ := flags H s t 0 j (Or.inr (Or.inr rfl))
  rw [ite_eq_left rfl] at ck
  obtain ⟨ang,hp⟩ := Bool.and_eq_true_iff.mp ck
  obtain ⟨w,p,_,_,jump,_⟩ := support num hj
  have price' : (weight (price s) t:ℝ)*((angleRow (stripe j) Classification.EightPrice.q).upper:ℝ)+
      (jumpWeight (price s) t:ℝ)*(upper j 1:ℝ)≤(base (price s) t:ℝ) := by exact_mod_cast (of_decide_eq_true hp)
  exact (add_le_add (mul_le_mul_of_nonneg_left ((angleRow _ _).sound ang hj) w)
    (mul_le_mul_of_nonneg_left jump p)).trans price'

theorem per_edge (H : Checks) (s : Bool) (t : Role) (m : Fin 3) (j : Fin 64)
    (valid : s=true ∨ t≠2) (nonzero : m≠0) {v δ x W : ℝ} (hv : Contains (stripe j) v)
    (ha : 0≤δ ∧ δ≤(41/50:ℝ)) (F : Classification.EightPrice.Face x W v δ) :
    ownerCharge (price s) t v+(discount s m j:ℝ)*Real.arcsin (2/v)+
      (m.val:ℝ)*((((price s).gain:ℝ)-discount s m j)*δ/2-x^2*Real.sin δ/2) ≤
      (base (price s) t:ℝ)+(m.val:ℝ)*(price s).edge := by
  obtain ⟨num,ck⟩ := flags H s t m j (valid.imp_right Or.inl)
  rw [ite_eq_right nonzero] at ck
  obtain ⟨wp,done⟩ := Bool.and_eq_true_iff.mp ck
  have wpos : (0:ℝ)<(weight (price s) t:ℝ) := by exact_mod_cast (of_decide_eq_true wp)
  obtain ⟨_,jp,lpos,lmax,jcut,jcone⟩ := support num hv
  have ha' : Contains (⟨0,41/50⟩ : Bounds) δ := by
    change ((0:ℚ):ℝ)≤δ ∧ δ≤((41/50:ℚ):ℝ)
    simpa only [Rat.cast_zero,Rat.cast_div,Rat.cast_ofNat] using ha
  have raw := Classification.EightPrice.run_sound (P:=localPrice s t m j)
    (by dsimp [localPrice]; have z : discount s m j≤(price s).gain := by exact_mod_cast lmax
        have p : 0<weight (price s) t := of_decide_eq_true wp
        exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr z)) (by positivity)) (by dsimp [localPrice]; have p : 0<weight (price s) t := of_decide_eq_true wp; positivity)
    24 done hv ha' F
  unfold Classification.EightPrice.Price.Charge at raw
  dsimp only [localPrice] at raw
  push_cast at raw
  let w := (weight (price s) t:ℝ)
  let g := ((price s).gain:ℝ)
  let discountRate := (discount s m j:ℝ)
  let m' := (m.val:ℝ)
  have a : (beta Classification.EightPrice.q v+m'*(g-discountRate)/(2*w)*δ-(m'/w)/2*x^2*Real.sin δ)*w =
      w*beta Classification.EightPrice.q v + m'*((g-discountRate)*δ/2-x^2*Real.sin δ/2) := by
    field_simp [show w≠0 from wpos.ne']; ring
  have h := (lt_div_iff₀ wpos).mp raw
  rw [a] at h
  have paidJump := mul_le_mul_of_nonneg_left jcut jp
  have y := mul_le_mul_of_nonneg_left jcone lpos
  unfold ownerCharge
  dsimp only [w,g,m',discountRate] at h
  linarith only [h,paidJump,y]

end
end DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Cut
