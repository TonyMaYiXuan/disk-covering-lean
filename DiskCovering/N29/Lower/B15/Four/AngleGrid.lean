module

public import DiskCovering.N29.Lower.B15.Four.AngleData
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.N29.Lower.B15.Four.AngleData
meta import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff
open Exact.Interval.RationalTrig

def midpoint (i : Fin 202) : ℚ := (2*(i.val:ℚ)+1)/64
def edge (u : ℤ) (i : Fin 202) : ℤ := i.val+(if 0≤u then 1 else 0)
def cost (u : ℤ) (i : Fin 202) : ℤ := sine.get i+u*edge u i*100000
def lastIndex (i j : Fin 202) (h : Fin 3) : Fin 202 := ⟨(199+h.val-i.val-j.val)%202,Nat.mod_lt _ (by decide)⟩

theorem rounding (i : Fin 202) : |midpoint i|≤7 ∧
    (sinRadianBounds (midpoint i)).2/2+1/128≤(sine.get i:ℚ)/640000000 := by
  exact (by native_decide : ∀ i : Fin 202,|midpoint i|≤7 ∧
    (sinRadianBounds (midpoint i)).2/2+1/128≤(sine.get i:ℚ)/640000000) i

theorem grid (p : Fin 7) (i j : Fin 202) (h : Fin 3) (inside : i.val+j.val≤199+h.val) :
    let w:=roles.get p
    cost w.1 i+cost w.2.1 j+cost w.2.2.1 (lastIndex i j h)≤w.2.2.2 := by
  exact (by native_decide : ∀ p : Fin 7,∀ i j : Fin 202,∀ h : Fin 3,i.val+j.val≤199+h.val →
    let w:=roles.get p
    cost w.1 i+cost w.2.1 j+cost w.2.2.1 (lastIndex i j h)≤w.2.2.2) p i j h inside

theorem locate {x : ℝ} (hx : x∈Set.Icc 0 Real.pi) :
    ∃ i : Fin 202,(i.val:ℝ)≤64*x ∧ 64*x<(i.val:ℝ)+1 := by
  have low:=Nat.floor_le (show 0≤64*x by linarith [hx.1])
  have high:=Nat.lt_floor_add_one (64*x)
  have bound : (⌊64*x⌋₊:ℝ)<202:=by linarith [hx.2,Real.pi_lt_d4]
  exact ⟨⟨⌊64*x⌋₊,by exact_mod_cast bound⟩,low,high⟩

noncomputable def term (u : ℤ) (x : ℝ):=Real.sin (2*x)/2+(u:ℝ)*x/100

theorem term_le (u : ℤ) (i : Fin 202) {x : ℝ} (lo : (i.val:ℝ)≤64*x) (hi : 64*x<(i.val:ℝ)+1) :
    term u x≤(cost u i:ℝ)/640000000 := by
  have q:=rounding i
  have S:=(sinRadian_enclosed (midpoint i) q.1).2
  have E : ((sinRadianBounds (midpoint i)).2:ℝ)/2+1/128≤(sine.get i:ℝ)/640000000:=by
    have h := (Rat.cast_le (K := ℝ)).2 q.2
    push_cast at h
    exact h
  have near : |2*x-(midpoint i:ℝ)|≤1/64:=by
    rw [abs_le];unfold midpoint;push_cast;constructor <;>linarith only [lo,hi]
  have lip:=(le_abs_self _).trans ((Real.abs_sin_sub_sin_le (2*x) (midpoint i:ℝ)).trans near)
  have base : Real.sin (2*x)/2≤(sine.get i:ℝ)/640000000:=by linarith only [lip,S,E]
  by_cases pos : 0≤u
  · have z : (0:ℝ)≤u:=by exact_mod_cast pos
    have line:=mul_le_mul_of_nonneg_left hi.le z
    simp only [term,cost,edge,ite_eq_left pos];push_cast
    nlinarith only [base,line]
  · have z : (u:ℝ)≤0:=by exact_mod_cast (le_of_not_ge pos)
    have line:=mul_le_mul_of_nonpos_left lo z
    simp only [term,cost,edge,ite_eq_right pos,add_zero];push_cast
    nlinarith only [base,line]

theorem triangle (p : Fin 7) {a b c : ℝ}
    (ha : a∈Set.Icc 0 Real.pi) (hb : b∈Set.Icc 0 Real.pi) (hc : c∈Set.Icc 0 Real.pi)
    (sum : a+b+c=Real.pi) :
    let w:=roles.get p
    term w.1 a+term w.2.1 b+term w.2.2.1 c≤(w.2.2.2:ℝ)/640000000 := by
  obtain ⟨i,il,iu⟩:=locate ha
  obtain ⟨j,jl,ju⟩:=locate hb
  obtain ⟨k,kl,ku⟩:=locate hc
  have lo : (198:ℝ)<(i.val:ℝ)+j.val+k.val:=by linarith only [sum,iu,ju,ku,Real.pi_gt_d4]
  have hi : (i.val:ℝ)+j.val+k.val<202:=by linarith only [sum,il,jl,kl,Real.pi_lt_d4]
  have nlo : 198 < i.val + j.val + k.val:=by exact_mod_cast lo
  have nhi : i.val+j.val+k.val<202:=by exact_mod_cast hi
  let h : Fin 3:=⟨i.val+j.val+k.val-199,by omega⟩
  have total : 199+h.val=i.val+j.val+k.val:=by dsimp [h];omega
  have id : lastIndex i j h=k:=by
    apply Fin.ext
    change (199+h.val-i.val-j.val)%202=k.val
    have eq : 199+h.val-i.val-j.val=k.val:=by omega
    rw [eq,Nat.mod_eq_of_lt k.isLt]
  have checked:=grid p i j h (by omega)
  simp only [id] at checked
  let w:=roles.get p
  change cost w.1 i+cost w.2.1 j+cost w.2.2.1 k≤w.2.2.2 at checked
  have cap : (cost w.1 i:ℝ)+cost w.2.1 j+cost w.2.2.1 k≤w.2.2.2:=by exact_mod_cast checked
  change term w.1 a+term w.2.1 b+term w.2.2.1 c≤_
  linarith only [term_le w.1 i il iu,term_le w.2.1 j jl ju,term_le w.2.2.1 k kl ku,cap]

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff
