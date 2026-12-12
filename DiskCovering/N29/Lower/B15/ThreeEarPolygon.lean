module

public import DiskCovering.N29.Lower.B15.SevenPolygon
public import DiskCovering.N29.Lower.B15.Four.EarRemoval
meta import DiskCovering.N29.Lower.B15.SevenPolygon
meta import DiskCovering.N29.Lower.B15.Four.EarRemoval

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.Four.ThreeEars
open Geometry.Basic (cross vsub)
open Geometry.Radial (sqDist_swap)
open DiskCovering.N29.Lower.Classification.B17Unit22 Geometry.Wheel.WheelTriangleGeometry
open scoped BigOperators

def tips (B : Finset (Fin 10)):=B.image (fun i=>i+1)
def ordinary (B : Finset (Fin 10)):=(Finset.univ \ (B∪tips B))
def keep (B : Finset (Fin 10)) (i : Fin 7) : Fin 10:=((List.finRange 10).filter fun j=>j∉tips B).getD i.val 0
def jump (B : Finset (Fin 10)) (i : Fin 10):=if i∈B then i+2 else i+1

def Pattern (B : Finset (Fin 10)):=B.card=3 ∧ ∀ i∈B,i+1∉B

theorem combinatorics (B : Finset (Fin 10)) (h : Pattern B) :
    Function.Injective (keep B) ∧ Finset.univ.image (keep B)=ordinary B∪B ∧
    (∀ i,keep B (i+1)=jump B (keep B i)) ∧ Disjoint (ordinary B) B ∧
    Disjoint (ordinary B∪B) (tips B) ∧ (ordinary B∪B)∪tips B=Finset.univ ∧ (ordinary B).card=4:=by
  exact (by native_decide : ∀ S : Finset (Fin 10),S.card=3 → (∀ i∈S,i+1∉S) →
    Function.Injective (keep S) ∧ Finset.univ.image (keep S)=ordinary S∪S ∧
    (∀ i,keep S (i+1)=jump S (keep S i)) ∧ Disjoint (ordinary S) S ∧
    Disjoint (ordinary S∪S) (tips S) ∧ (ordinary S∪S)∪tips S=Finset.univ ∧ (ordinary S).card=4) B h.1 h.2

theorem all_sum (B : Finset (Fin 10)) (h : Pattern B) (F : Fin 10→ℝ) :
    (∑ i,F i)=(∑ i∈ordinary B,F i)+(∑ i∈B,F i)+(∑ i∈B,F (i+1)):=by
  obtain ⟨_,_,_,d1,d2,all,_⟩:=combinatorics B h
  have inj : Function.Injective (fun i : Fin 10=>i+1):=fun _ _ eq=>add_right_cancel eq
  rw [←all,Finset.sum_union d2,Finset.sum_union d1,tips,Finset.sum_image inj.injOn]

theorem keep_sum (B : Finset (Fin 10)) (h : Pattern B) (F : Fin 10→Fin 10→ℝ) :
    (∑ i : Fin 7,F (keep B i) (keep B (i+1)))=(∑ i∈ordinary B,F i (i+1))+(∑ i∈B,F i (i+2)):=by
  obtain ⟨inj,cov,step,dis,_,_,_⟩:=combinatorics B h
  calc
    _ = ∑ j∈ordinary B∪B,F j (jump B j) :=by rw [←cov,Finset.sum_image inj.injOn];simp_rw [step]
    _ = _ :=by
      rw [Finset.sum_union dis]
      apply congrArg₂ (·+·)
      · apply Finset.sum_congr rfl
        intro i hi
        rw [jump,ite_eq_right (Finset.disjoint_left.mp dis hi)]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [jump,ite_eq_left hi]

noncomputable def slice (z : Fin 10→Point) (i : Fin 10):=
  (cross (z i) (z (i+1))+cross (z (i+1)) (z (i+2))-cross (z i) (z (i+2)))/2

theorem split (z : Fin 10→Point) (B : Finset (Fin 10)) (h : Pattern B) :
    (∑ i : Fin 10,cross (z i) (z (i+1)))/2=
    (∑ i : Fin 7,cross (z (keep B i)) (z (keep B (i+1))))/2+∑ i∈B,slice z i:=by
  rw [all_sum B h (fun i=>cross (z i) (z (i+1))),keep_sum B h (fun a b=>cross (z a) (z b))]
  have twice (i : Fin 10) : i + 1 + 1 = i + 2 := by
    rw [add_assoc]
    rfl
  simp_rw [twice]
  simp only [slice,←Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring

theorem ear_charge {a b c : Point} (chart : DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.Chart b c a) :
    (cross a b+cross b c-cross a c)/2+(13/25)*sqDist a c≤52/25+1+25/208 := by
  let θ:=DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.corner b c a
  obtain ⟨R,hR,h1,side,area⟩:=DiskCovering.N29.Lower.Classification.B17Unit22.FanOuter.apex_bound chart
  have A : (cross a b+cross b c-cross a c)/2≤triangleArea b c a:=by
    have ex : cross a b+cross b c-cross a c=cross (vsub c b) (vsub a b):=by dsimp [cross,vsub];ring
    rw [ex];exact div_le_div_of_nonneg_right (le_abs_self _) (by norm_num)
  change sqDist c a=4*R^2*(Real.sin θ)^2 at side
  change triangleArea b c a≤R^2*(Real.sin (2*θ)/2+Real.sin θ) at area
  rw [Real.sin_two_mul] at area
  have sq : R^2≤1:=by simpa using pow_le_pow_left₀ hR h1 2
  have trig:=Real.sin_sq_add_cos_sq θ
  have D : (R*Real.sin θ)^2+(R*Real.cos θ)^2≤1:=by
    calc _ = R^2*((Real.sin θ)^2+(Real.cos θ)^2):=by ring
         _ ≤ 1:=by rw [trig,mul_one];exact sq
  have sc:=mul_le_mul_of_nonneg_left (Real.sin_le_one θ) (sq_nonneg R)
  have cut:=sq_nonneg (R*Real.sin θ-(104/25)*(R*Real.cos θ))
  rw [sqDist_swap a c,side]
  nlinarith only [A,area,sq,D,sc,cut,sq_nonneg (R*Real.cos θ)]

theorem polygon_bound (z : Fin 10→Point) (B : Finset (Fin 10)) (h : Pattern B)
    (short : ∀ i∈ordinary B,sqDist (z i) (z (i+1))≤4)
    (ears : ∀ i∈B,DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.Chart (z (i+1)) (z (i+2)) (z i)) :
    (∑ i : Fin 10,cross (z i) (z (i+1)))/2≤7*(52/25)+3+75/208 := by
  have cheap:=Finset.sum_le_sum (s:=ordinary B) short
  have paid:=Finset.sum_le_sum (s:=B) (fun i im=>ear_charge (ears i im))
  have poly:=seven (fun i=>z (keep B i))
  rw [keep_sum B h (fun i j=>sqDist (z i) (z j))] at poly
  change (∑ i∈B,(slice z i+(13/25)*sqDist (z i) (z (i+2))))≤_ at paid
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at paid
  simp only [Finset.sum_const,nsmul_eq_mul,(combinatorics B h).2.2.2.2.2.2,h.1,Nat.cast_ofNat] at paid cheap
  rw [split z B h]
  linarith only [cheap,paid,poly]

end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.Four.ThreeEars
