module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Chart
public import DiskCovering.Exact.Certificate.DecodedBlocks
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.Dominant
open DiskCovering.Geometry.Basic (length vsmul vsub)
open DiskCovering.N30.Lower.Classification.EighteenFan.Five TwoFan.Prices.Radial TwoFan.Radial.Prices DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators

abbrev Net := Fin 57→Fin 34×Fin 34
abbrev network (s : DiskCovering.N30.Lower.Classification.EighteenFan.Capped.Rest) : Net := DiskCovering.N30.Lower.Classification.EighteenFan.Bands.wires (DiskCovering.N30.Lower.Classification.EighteenFan.Capped.originalColour s) (DiskCovering.N30.Lower.Classification.EighteenFan.Capped.originalPort s)
def decodeInts (P : Exact.Certificate.CompactStream.Payload) : Option (List Int) := do
  let a ← P.decode
  if a.size=1962 then some a.toList else none

structure Row extends DiskCovering.N30.Lower.Classification.EighteenFan.Five.Stress 57 where
  offset : ℤ
  floors : I→ℤ
def read (data : Array Int) (p : I) : Row :=
  let k:=218*p.val
  { toStress:=DiskCovering.N30.Lower.Classification.EighteenFan.Capped.readAt data k, offset:=data.getD (k+208) 0,
    floors:=fun i=>data.getD (k+209+i.val) 0 }
def direction (c : Row) := (c.offset:ℚ)/1000
def bottomAt (c : Row) (i : I) := (c.floors i:ℚ)/1000000
def axes (r : Role) (p : I) (c : Row) := centerDirection r p (direction c)
def values (r : Role) (p : I) (c : Row) (A : Finset I) : Bool :=
  decide ((∑e,(c.capRod e:ℚ))+3500≤
    L*(∑i,(c.multiplicity i:ℚ)*lower r p (direction c) i A)+(c.rate:ℚ)*supply r+
    ∑i,groupBonus r c.toStress (bottomAt c) i) &&
  decide (∀i : I,bottomAt c i≤lower r p (direction c) i A)

def checks (r : Role) (p : I) (c : Row) : Bool :=
  (Finset.univ:Finset I).powerset.checkAll (fun A=>!(decide (p∈A)) || values r p c A)

structure Accepted (E : Net) (r : Role) (p : I) (c : Row) : Prop where
  shape : Geometry (n:=25) E c.toStress
  component : Components (n:=25) E c.toStress
  axis_enclosures : ∀ i : I,
    let angle:=axes r p c i
    let v:=if angle<0 then angle+1 else angle
    Exact.Interval.RationalTrig.checkCosTurn v (((c.axisX i:ℚ)-1)/1000000) (((c.axisX i:ℚ)+1)/1000000)=true ∧
      Exact.Interval.RationalTrig.checkSinTurn v (((c.axisY i:ℚ)-1)/1000000) (((c.axisY i:ℚ)+1)/1000000)=true
  positive : 0≤c.rate ∧ 0≤direction c ∧ direction c≤1 ∧ ∀i,0≤bottomAt c i
  columns : checks r p c=true

noncomputable section
theorem rejected (E : Net) (r : Role) (c : I→Row) (ok : ∀p,Accepted E r p (c p))
    (g t : I→ℝ) (S : RoleData g t) (role : S.role=r)
    (cap : ∀i,g i≤0.794) (total : ∑i,g i=2*Real.pi) (limit : ∀i,(L:ℝ)+t i≤6)
    (z : Fin 34→Point) (pin : ∀i,z (Fin.castAdd 25 i)=vsmul ((L:ℝ)+t i) (boundaryPoint (base i+deviation g i)))
    (rods : ∀e,length (vsub (z (E e).1) (z (E e).2))≤1) : False:=by
  subst r
  let w:=residualWeight S.role g
  obtain ⟨p,_,big⟩:=(Finset.univ:Finset I).exists_max_image w Finset.univ_nonempty
  obtain ⟨D⟩:=DiskCovering.N30.Lower.Combinatorics.DominantSimplex.distribution p w (weight_nonneg _ S.gaps cap) (fun i=>big i (Finset.mem_univ i)) (weight_sum _ total)
  let C:=c p;let b:=direction C;let floorAt:=bottomAt C
  have yes:=ok p
  have check (A : Finset I) (hp : p∈A) :
      (∑e,(C.capRod e:ℚ))+3500≤L*(∑i,(C.multiplicity i:ℚ)*lower S.role p b i A)+(C.rate:ℚ)*supply S.role+
        ∑i,groupBonus S.role C.toStress floorAt i ∧ ∀i,floorAt i≤lower S.role p b i A:=by
    have h:=(Finset.checkAll_eq_true _ _).mp yes.columns A (Finset.mem_powerset.mpr (Finset.subset_univ _))
    simpa [values,hp] using h
  let quote:=fun i A=>if p∈A then lower S.role p b i A else floorAt i
  apply paid_oriented (n:=25) E S.role C.toStress g S.amount t (axes S.role p C) floorAt
    (alignment_axes (n:=25) E (axes S.role p C) C.toStress yes.component yes.axis_enclosures yes.shape)
    yes.shape yes.positive.1 yes.positive.2.2.2 D.weight quote D.positive D.unit
    _ (projection D b yes.positive.2.1 yes.positive.2.2.1 floorAt) _ S.range S.inactive S.budget S.radial limit z pin rods
  · intro i A;by_cases h:p∈A
    · simpa only [quote,ite_eq_left h] using (check A h).2 i
    · simp [quote,h]
  · intro A ne
    have h:=D.active A ne
    simpa only [quote,ite_eq_left h] using (check A h).1

end
end DiskCovering.N30.Lower.Classification.EighteenFan.Dominant
