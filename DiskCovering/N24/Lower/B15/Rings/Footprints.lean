module

public import DiskCovering.N24.Lower.B15.Rings.OriginalMesh
public import DiskCovering.N24.Lower.B15.Rings.OriginalRods
public import DiskCovering.N24.Lower.B14.FootprintBudgets

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.Footprints
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B15.SharpMap B14.CentralWire B14.Footprint DiskCovering.N24.Lower.B15.Rings.OriginalMesh DiskCovering.N24.Lower.B15.Rings.ActualClock DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

abbrev Fans := Fin 8 → List ℕ
def part (W : Fans) (v : Fin 24) : Finset (Fin 15) :=
  if v.val<15 then {label15 v.val} else if h : v.val<23 then
    let i : Fin 8 := ⟨(v.val-15)%8,by omega⟩
    (Finset.range ((W i).sum+1)).image (fun k=>label15 (offset W i.val+k))
  else ∅

structure Feature where
  kind : ℕ
  name : ℕ
  deriving DecidableEq,Inhabited

def block (W : Fans) (h : Feature) : Finset (Fin 15) :=
  if h.kind=0 then part W (label24 h.name)
  else part W (first h.name) ∪ part W (middle h.name) ∪ part W (last h.name)

def price (h : Feature) : ℕ := if h.kind=0 then 26325 else if h.kind=1 then 41100 else 43900
def soundKey (fs : List ℕ) (h : Feature) :=
  if h.kind=0 then decide (15≤h.name ∧ h.name<24)
  else fs.contains h.name && decide (faceCode (first h.name) (middle h.name) (last h.name)=h.name ∧
    (h.kind=2 ∨ h.kind=1 ∧ (first h.name).val<15))

def quota (W : Fans) (fs : List ℕ) (a : Feature) (b : Option Feature) :=
  soundKey fs a &&
  match b with
  | none => decide (price a+7890*(15-(block W a).card)<100000)
  | some h => soundKey fs h && decide (price a+price h+7890*(15-(block W a∪block W h).card)<100000)

variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {hb : D.B=15} {fs : List ℕ}
variable (P : Placed D hb fs)

def originalIndex (i : Fin 15) := port D hb (if P.reversed then P.cut.val+15-i.val else P.cut.val+i.val)
theorem index_inj : Function.Injective (originalIndex P) := by
  intro i j h
  have t:=congrArg Fin.val h
  apply Fin.ext
  have ci:=P.cut.isLt
  have a:=i.isLt
  have b:=j.isLt
  cases z:P.reversed <;> simp only [originalIndex,port,z,Bool.false_eq_true,ite_true,ite_false] at t <;> omega

def Source (W : Fans) : Prop := ∀ v : Fin 24,
    Covers D ((part W v).image (originalIndex P)) (D.center (P.site v)) (3*comparisonRadius)

private theorem capacity (hR : R≤comparisonRadius) (W : Fans) (h : Source P W) (f : Feature)
    (ok : soundKey fs f=true) :
    (∑ j∈(block W f).image (originalIndex P),(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) j)*100000≤(price f:ℝ) := by
  by_cases center : f.kind=0
  · have p:=center_pays D _ _ (h (label24 f.name))
    simp only [block,price,center,ite_true,Nat.cast_ofNat]
    linarith only [p]
  · have keyShape : f.name ∈ fs ∧
        faceCode (first f.name) (middle f.name) (last f.name) = f.name ∧
        (f.kind = 2 ∨ f.kind = 1 ∧ (first f.name).val < 15) := by
      simpa [soundKey, center] using ok
    obtain ⟨mem, key, classify⟩ := keyShape
    obtain ⟨t,a,b,c⟩:=P.faces (first f.name) (middle f.name) (last f.name)
      (by rw [key]; exact mem)
    let marks:=(block W f).image (originalIndex P)
    have paid : OnFace D t marks := by
      simp only [marks,block,ite_eq_right center,Finset.image_union]
      exact join_face D (join_face D (paid_vertex D a (h _)) (paid_vertex D b (h _))) (paid_vertex D c (h _))
    rcases classify with inner|⟨outer,owner⟩
    · have z:=face_pays D hR paid
      simp only [price,inner,reduceCtorEq,ite_false]
      change (∑ j∈marks,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) j)*100000≤43900
      linarith only [z]
    · let i:=label15 (first f.name).val
      have tag : first f.name=i.castLE (by decide) := Fin.ext (Nat.mod_eq_of_lt owner).symm
      have lives : D.boundary.owner (originalIndex P i)∈t.val := by
        rw [←show P.site (i.castLE (by decide))=D.boundary.owner (originalIndex P i) from P.owner i,←tag]
        exact a
      have z:=marked_pays D hR paid lives
      simp only [price,outer,reduceCtorEq,ite_false,ite_true,Nat.cast_ofNat]
      change (∑ j∈marks,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) j)*100000≤41100
      linarith only [z]

theorem impossible (hR : R≤comparisonRadius) (W : Fans) (h : Source P W) (a : Feature) (b : Option Feature)
    (tested : quota W fs a b=true) : False := by
  obtain ⟨ha,rest⟩:=Bool.and_eq_true_iff.mp tested
  have firstCost:=capacity P hR W h a ha
  have totalResponsibility (U : Finset (Fin 15)) :
      100000-(15-(U.card:ℝ))*7890≤(∑ i∈U.image (originalIndex P),(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) i)*100000 := by
    have pay:=(DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.subset_arc_lower D.boundary) (U.image (originalIndex P)) (fun i _=>arc_cap D hR i)
    change 1 - ((D.B : ℝ) - ((U.image (originalIndex P)).card : ℝ)) * (789 / 10000) ≤
      ∑ i ∈ U.image (originalIndex P), (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) i at pay
    have count : (D.B : ℝ) = 15 := by exact_mod_cast hb
    rw [count, Finset.card_image_of_injective _ (index_inj P)] at pay
    linarith only [pay]
  have cardLe (t : Finset (Fin 15)) : t.card≤15 := by simpa using Finset.card_le_univ t
  cases b with
  | none =>
    have z:=of_decide_eq_true rest
    have z' : (price a:ℝ)+7890*(15-((block W a).card:ℝ))<100000 := by
      have x : ((price a+7890*(15-(block W a).card):ℕ):ℝ)<100000 := by exact_mod_cast z
      push_cast [Nat.cast_sub (cardLe _)] at x
      exact x
    linarith only [z',totalResponsibility (block W a),firstCost]
  | some b =>
    obtain ⟨bk,ok⟩:=Bool.and_eq_true_iff.mp rest
    let U:=block W a ∪ block W b
    let A:=(block W a).image (originalIndex P)
    let B:=(block W b).image (originalIndex P)
    have bound : (∑ i∈U.image (originalIndex P),(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) i)≤(∑ i∈A,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) i)+(∑ i∈B,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) i) := by
      rw [show U.image (originalIndex P)=A∪B by simp only [U,A,B,Finset.image_union]]
      have d:=Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D))
      linarith [show 0≤∑ i∈A∩B,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) i from Finset.sum_nonneg (fun i _=>((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) i).le)]
    have neg : price a+price b+7890*(15-U.card)<100000 := of_decide_eq_true ok
    have neg' : (price a:ℝ)+price b+7890*(15-(U.card:ℝ))<100000 := by
      have x : ((price a+price b+7890*(15-U.card):ℕ):ℝ)<100000 := by exact_mod_cast neg
      push_cast [Nat.cast_sub (cardLe U)] at x
      exact x
    have secondCost:=capacity P hR W h b bk
    change (∑ i∈A,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) i)*100000≤_ at firstCost
    change (∑ i∈B,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) i)*100000≤_ at secondCost
    linarith only [neg',totalResponsibility U,firstCost,secondCost,bound]

end
end DiskCovering.N24.Lower.B15.Rings.Footprints
