module

public import DiskCovering.N30.Lower.B18.K10.Separator.Arcs

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorOriginal
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq length_vsub_triangle vsub)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.ShortSeparator Classification.ShortCaps DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarBudget DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorSides
open DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorBank (lines)
open DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorCell (areaMax fee u rate count)
open scoped Classical BigOperators

def amount (n : Nat) (j : Fin 17) := if n=3 then DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorBank.amount3 j else DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorBank.amount4 j
def within (n : Nat) (j : Fin 17) (f : Nat) := decide ((f:Int)≤amount n j)

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "I" => interpret M T.P T.ten hb T.x T.y
local notation "W" => originalWord M T.P T.ten T.whole
local notation "J" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.ownerAt M T.P
local notation "z" => fun j:Site=>M.diagram.center (I j)
local notation "U" => upperRadius
variable (hm : M.diagram.m=30) (C : Finset (Finset Site)) (actual : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
local notation "S" => region C W

private theorem close {n : Nat} (how:n=3 ∨ n=4) (v:Side n) (base : Nat) (j:Fin 17)
    (closeFee:within n j v.faces.card=true) (ar:v.arc=DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorArcs.arc (base+(j.val+1)) (18-(j.val+1)))
    (lengths:sqDist (z (own base)) (z (own (base+(j.val+1))))≤(2*(n:ℝ)*U)^2)
    (each:∀i<count n,(∑e∈v.arc,value M T hb e)+cross (z (own base)) (z (own (base+(j.val+1))))/2+
      (rate n i:ℝ)*sqDist (z (own base)) (z (own (base+(j.val+1))))≤
      (v.faces.card:ℝ)*(areaMax:ℝ)*U^2+((n:ℝ)/(u i:ℝ)-(fee n:ℝ))*U^2) :
    Real.pi<arcTurn D (J base) 0 (j.val+1):=by
  by_contra! short
  let m:=j.val+1
  let k:=18-m
  let a:=z (own base)
  let b:=z (own (base+m))
  let q:=amount n j
  let g:=arcTurn D (J base) 0 m
  let h:=Real.sqrt (length a*length b)
  have upto : (v.faces.card:Int)≤q:=of_decide_eq_true closeFee
  have q0:0≤q:=by omega
  have budget:m+k=18:=by dsimp [m,k];omega
  have npos:0<m:=by dsimp [m];omega
  obtain ⟨g0,first,last,foot,crossed,chord⟩:=DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorArcs.coordinates M T hb base m npos k budget
  have complement:=DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorArcs.total M T hb base m k budget
  have mapped:(∑e∈v.arc,value M T hb e)=arcCross D (J base) m k/2:=by
    rw [ar];exact DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorArcs.sum M T hb base m k (by omega)
  have cf:(v.faces.card:ℝ)≤(q.toNat:ℝ):=by exact_mod_cast (show v.faces.card≤q.toNat by omega)
  have slack:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cf (by norm_num [areaMax] : 0≤(areaMax:ℝ))) (sq_nonneg U)
  let src:DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorCell.Source lines n m q.toNat:= {
    angle:=g,geom:=h,chordSq:=sqDist a b,outside:=arcCross D (J base) m k/2,
    lowAngle:=g0,shortAngle:=short,firstLength:=first,otherLength:=last,geom0:=Real.sqrt_nonneg _,
    footprint:=foot,chordFloor:=chord,chainCap:=lengths,
    side:=by
      intro p member
      have ok:=List.all_eq_true.mp DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorBank.line_prices p member
      have fit:=of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
      have aff:=DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorPhase.affine D (M.diagram.rho_lt.trans radius_lt_upperRadius) (J base) m k _ _ fit.1 fit.2
        (Bool.and_eq_true_iff.mp ok).2
      change (p.1:ℝ)*(2*Real.pi-g)-(k:ℝ)*(p.2:ℝ)≤_
      rw [show 2*Real.pi-g=arcTurn D (J base) m k by dsimp [g];linarith only [complement]]
      linarith only [aff],
    paid:=by
      intro i ix
      have truePrice:=each i ix
      change (∑e∈v.arc,value M T hb e)+cross a b/2+(rate n i:ℝ)*sqDist a b≤_ at truePrice
      change cross a b=h^2*Real.sin g at crossed
      rw [mapped,crossed] at truePrice
      linarith only [slack,truePrice]}
  have verified:DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorCell.accept lines n m q=true:=by
    rcases how with rfl|rfl
    · exact DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorBank.sound3 j
    · exact DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorBank.sound4 j
  rw [DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorCell.accept,ite_eq_right (not_lt_of_ge q0)] at verified
  exact DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorCell.impossible src DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorBank.line_prices verified

include hb hm actual in
theorem three (v : Side 3) (ok : checks S v=true) (a : Nat) (j : Fin 17) (p s : Site)
    (rods : v.rods= ![(own a,p),(p,s),(s,own (a+(j.val+1)))])
    (ar:v.arc=DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorArcs.arc (a+(j.val+1)) (18-(j.val+1))) (fee:within 3 j v.faces.card=true) :
    Real.pi<arcTurn D (J a) 0 (j.val+1):=by
  let A:=z (own a);let B:=z (own (a+(j.val+1)))
  have hr (i:Fin 3):=DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorArcs.source_length M T hb hm C actual v ok i
  have e0:=hr 0;have e1:=hr 1;have e2:=hr 2
  rw [rods] at e0 e1 e2
  change length (vsub A (z p))≤2*U at e0
  change length (vsub (z p) (z s))≤2*U at e1
  change length (vsub (z s) B)≤2*U at e2
  have l:length (vsub A B)≤2*3*U:=by
    linarith only [e0,e1,e2,length_vsub_triangle A (z p) B,length_vsub_triangle (z p) (z s) B]
  have cap:=pow_le_pow_left₀ (length_nonneg _) l 2
  rw [length_sq] at cap
  apply close M T hb (Or.inl rfl) v a j fee ar cap
  intro i ht
  have q:=DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorPay.three M T hb hm C actual v ok (own a) p s (own (a+(j.val+1))) rods ⟨i,ht⟩
  simp only [rate,u,DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorChain.tick,Caps.Quad.B18Actual.QuadSquare.chordPrice,areaMax,DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorCell.fee,ite_true,
    Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat,Rat.cast_natCast] at q ⊢
  linarith only [q]

include hb hm actual in
theorem four (v : Side 4) (ok : checks S v=true) (a : Nat) (j : Fin 17) (p s t : Site)
    (rods : v.rods= ![(own a,p),(p,s),(s,t),(t,own (a+(j.val+1)))])
    (ar:v.arc=DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorArcs.arc (a+(j.val+1)) (18-(j.val+1))) (off:within 4 j v.faces.card=true) :
    Real.pi<arcTurn D (J a) 0 (j.val+1):=by
  let A:=z (own a);let B:=z (own (a+(j.val+1)))
  have hr (i:Fin 4):=DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorArcs.source_length M T hb hm C actual v ok i
  have e0:=hr 0;have e1:=hr 1;have e2:=hr 2;have e3:=hr 3
  rw [rods] at e0 e1 e2 e3
  change length (vsub A (z p))≤2*U at e0
  change length (vsub (z p) (z s))≤2*U at e1
  change length (vsub (z s) (z t))≤2*U at e2
  change length (vsub (z t) B)≤2*U at e3
  have l:length (vsub A B)≤2*4*U:=by
    linarith only [e0,e1,e2,e3,length_vsub_triangle A (z p) B,length_vsub_triangle (z p) (z s) B,
      length_vsub_triangle (z s) (z t) B]
  have cap:=pow_le_pow_left₀ (length_nonneg _) l 2
  rw [length_sq] at cap
  apply close M T hb (Or.inr rfl) v a j off ar cap
  intro i ht
  have q:=DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorPay.four M T hb hm C actual v ok (own a) p s t (own (a+(j.val+1))) rods ⟨i,ht⟩
  simp only [rate,u,DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorChain.tick,DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorChain.charge,areaMax,DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorCell.fee,
    show ¬(4 : ℕ) = 3 by decide,ite_false,
    Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat,Rat.cast_natCast] at q ⊢
  linarith only [q]

end
end DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorOriginal
