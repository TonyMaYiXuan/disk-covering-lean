module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Five.Chart
meta import DiskCovering.N30.Lower.Classification.EighteenFan.Five.Chart

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.Five
open TwoFan.Prices.Radial TwoFan.Radial.Prices DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators
abbrev E5 := Fin 33
def firstEdge (e : E5) := DiskCovering.N30.Lower.Classification.EighteenFan.edge (e.castLE (by decide : 33≤36))
structure Stress (count : ℕ) extends DiskCovering.N30.Lower.Classification.EighteenFan.Force.Row count where
  axisX : I→ℤ
  axisY : I→ℤ
abbrev Cert := Stress 33
def magnitude (i j : I) : Fin 5 := Fin.ofNat 5 (steps i j).natAbs
def phase (r : Role) (k : Fin 5) : ℚ := (1-beta r)*(H-1/9)*(k.val:ℚ)
def floored (r : Role) (k : Fin 5) : ℚ :=
  let v : Fin 5→ℤ := if r=0 then ![999999,995388,981599,958759,927078] else ![999999,997473,989909,977345,959844]
  (v k:ℚ)/1000000
def lo (r : Role) (i j : I) := floored r (magnitude i j)
def bottom (r : Role) := floored r 4
def groupFee {e : ℕ} (r : Role) (c : Stress e) (floorAt : I→ℚ) (i : I) : ℚ :=
  bucket (group r) (fun j=>(c.multiplicity j:ℚ)*floorAt j) i
def groupBonus {e : ℕ} (r : Role) (c : Stress e) (floorAt : I→ℚ) (i : I) : ℚ :=
  if i∈active r then intercept10 (groupFee r c floorAt i) (c.rate:ℚ) (DiskCovering.N30.Lower.Classification.EighteenFan.Force.tangentAt c.toRow i) else 0
abbrev fee {e : ℕ} (r : Role) (c : Stress e) := groupFee r c (fun _=>bottom r)
abbrev bonus {e : ℕ} (r : Role) (c : Stress e) := groupBonus r c (fun _=>bottom r)

variable {n e : ℕ} (edges : Fin e→Fin (9+n)×Fin (9+n))
def Components (c : Stress e) : Prop:=∀ i : I,
    |1000000*DiskCovering.N30.Lower.Classification.EighteenFan.Force.net edges c.fx (Fin.castAdd n i)-c.multiplicity i*c.axisX i|+c.multiplicity i≤32000000 ∧
    |1000000*DiskCovering.N30.Lower.Classification.EighteenFan.Force.net edges c.fy (Fin.castAdd n i)-c.multiplicity i*c.axisY i|+c.multiplicity i≤32000000
def Directions (r : Role) (c : Stress e) : Prop:=∀ i : I,Exact.Interval.RationalTrig.checkCosTurn (wrapped r i) (((c.axisX i:ℚ)-1)/1000000) (((c.axisX i:ℚ)+1)/1000000)=true ∧
    Exact.Interval.RationalTrig.checkSinTurn (wrapped r i) (((c.axisY i:ℚ)-1)/1000000) (((c.axisY i:ℚ)+1)/1000000)=true
def Geometry (c : Stress e) : Prop:=(∀ j,0≤c.capRod j ∧ (c.fx j)^2+(c.fy j)^2≤(c.capRod j)^2) ∧
    (∀ j : Fin n,DiskCovering.N30.Lower.Classification.EighteenFan.Force.net edges c.fx (Fin.natAdd 9 j)=0 ∧ DiskCovering.N30.Lower.Classification.EighteenFan.Force.net edges c.fy (Fin.natAdd 9 j)=0) ∧
    (∀ i : I,0≤c.multiplicity i ∧ 0≤DiskCovering.N30.Lower.Classification.EighteenFan.Force.tangentAt c.toRow i)

structure Checked (r : Role) (c : Stress e) : Prop where
  component : ∀ i : I,
    |1000000*DiskCovering.N30.Lower.Classification.EighteenFan.Force.net edges c.fx (Fin.castAdd n i)-c.multiplicity i*c.axisX i|+c.multiplicity i≤32000000 ∧
    |1000000*DiskCovering.N30.Lower.Classification.EighteenFan.Force.net edges c.fy (Fin.castAdd n i)-c.multiplicity i*c.axisY i|+c.multiplicity i≤32000000
  trig : ∀ i : I,Exact.Interval.RationalTrig.checkCosTurn (wrapped r i) (((c.axisX i:ℚ)-1)/1000000) (((c.axisX i:ℚ)+1)/1000000)=true ∧
    Exact.Interval.RationalTrig.checkSinTurn (wrapped r i) (((c.axisY i:ℚ)-1)/1000000) (((c.axisY i:ℚ)+1)/1000000)=true
  shape : (∀ j,0≤c.capRod j ∧ (c.fx j)^2+(c.fy j)^2≤(c.capRod j)^2) ∧
    (∀ j : Fin n,DiskCovering.N30.Lower.Classification.EighteenFan.Force.net edges c.fx (Fin.natAdd 9 j)=0 ∧ DiskCovering.N30.Lower.Classification.EighteenFan.Force.net edges c.fy (Fin.natAdd 9 j)=0) ∧
    (∀ i : I,0≤c.multiplicity i ∧ 0≤DiskCovering.N30.Lower.Classification.EighteenFan.Force.tangentAt c.toRow i)
  full_price : ∀ j : I,(∑ e : Fin e,(c.capRod e:ℚ))+3500≤
    L*(∑ i,(c.multiplicity i:ℚ)*lo r i j)+(c.rate:ℚ)*supply r+(∑ i,bonus r c i)
  positive_rate : 0≤c.rate

abbrev Accept := Checked (n:=16) firstEdge

theorem values (r : Role) (i j : I) : (lo r i j:ℝ)≤Real.cos (2*Real.pi*(moved r i j:ℝ)):=by
  have grid : ∀ r : Role,∀ i j : I,|moved r i j|=phase r (magnitude i j):=by native_decide
  have checked (r : Role) : ∀ k : Fin 5,Exact.Interval.RationalTrig.checkCosTurn (phase r k) (floored r k) 2=true:=by
    by_cases h:r=0
    · subst r;native_decide
    · have same : ∀ k,(phase r k,floored r k)=(phase 1 k,floored 1 k):=by intro k;simp [phase,beta,floored,h]
      intro k
      rw [show phase r k=phase 1 k from congrArg Prod.fst (same k),
        show floored r k=floored 1 k from congrArg Prod.snd (same k)]
      exact (show ∀ k : Fin 5,Exact.Interval.RationalTrig.checkCosTurn (phase 1 k) (floored 1 k) 2=true by native_decide) k
  have c:=(Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ (checked r (magnitude i j))).1
  have absEq : |2*Real.pi*(moved r i j:ℝ)|=2*Real.pi*(phase r (magnitude i j):ℝ):=by
    rw [abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)]
    congr 1
    exact_mod_cast grid r i j
  simpa only [←absEq,Real.cos_abs,lo] using c

theorem alignment_axes (aim : I→ℚ) (c : Stress e) (co : Components edges c)
    (tr : ∀i : I,
      Exact.Interval.RationalTrig.checkCosTurn (if aim i<0 then aim i+1 else aim i) (((c.axisX i:ℚ)-1)/1000000) (((c.axisX i:ℚ)+1)/1000000)=true ∧
      Exact.Interval.RationalTrig.checkSinTurn (if aim i<0 then aim i+1 else aim i) (((c.axisY i:ℚ)-1)/1000000) (((c.axisY i:ℚ)+1)/1000000)=true) (sh : Geometry edges c) (i : I) :
    let D:=DiskCovering.N30.Lower.Classification.EighteenFan.Force.loadAt edges c.toRow (Fin.castAdd n i)
    let q:=boundaryPoint (aim i:ℝ)
    |D.1-(c.multiplicity i:ℝ)*q.1|≤32 ∧ |D.2-(c.multiplicity i:ℝ)*q.2|≤32 := by
  have cs:=Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ (tr i).1
  have sn:=Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ (tr i).2
  have changePhase : boundaryPoint ((if aim i<0 then aim i+1 else aim i:ℚ):ℝ)=boundaryPoint (aim i:ℝ):=by
    split <;> simp [Rat.cast_add,boundaryPoint_period_one]
  have hm : 0≤(c.multiplicity i:ℝ):=by exact_mod_cast (sh.2.2 i).1
  dsimp only
  rw [←changePhase]
  push_cast at cs sn
  exact ⟨DiskCovering.N30.Lower.Classification.EighteenFan.Force.rounded hm cs (by dsimp only [DiskCovering.N30.Lower.Classification.EighteenFan.Force.loadAt]; exact_mod_cast (co i).1),
    DiskCovering.N30.Lower.Classification.EighteenFan.Force.rounded hm sn (by dsimp only [DiskCovering.N30.Lower.Classification.EighteenFan.Force.loadAt]; exact_mod_cast (co i).2)⟩

theorem alignment_of (r : Role) (c : Stress e) (co : Components edges c)
    (tr : Directions r c) (sh : Geometry edges c) (i : I) :
    let D:=DiskCovering.N30.Lower.Classification.EighteenFan.Force.loadAt edges c.toRow (Fin.castAdd n i)
    let q:=boundaryPoint (axis r i:ℝ)
    |D.1-(c.multiplicity i:ℝ)*q.1|≤32 ∧ |D.2-(c.multiplicity i:ℝ)*q.2|≤32 :=
  alignment_axes edges (axis r) c co tr sh i

theorem alignment (r : Role) (c : Stress e) (ok : Checked edges r c) (i : I) :
    let D:=DiskCovering.N30.Lower.Classification.EighteenFan.Force.loadAt edges c.toRow (Fin.castAdd n i)
    let q:=boundaryPoint (axis r i:ℝ)
    |D.1-(c.multiplicity i:ℝ)*q.1|≤32 ∧ |D.2-(c.multiplicity i:ℝ)*q.2|≤32 :=
  alignment_of edges r c ok.component ok.trig ok.shape i

end DiskCovering.N30.Lower.Classification.EighteenFan.Five
