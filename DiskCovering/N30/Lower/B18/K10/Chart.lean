module

public import DiskCovering.N30.Lower.B18.Ears.Single
public import DiskCovering.N30.Lower.B18.K10.Collar
public import DiskCovering.N30.Lower.B18.K10.Ports

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenChart
open Planar.B18Actual (TenFacts)

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical BigOperators

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root = interiorSites M.diagram.center)
local notation "D" => M.diagram

include whole in
/-- No two-ear ten-shell diagram survives on its own pair of physical deep sites. -/
theorem few_ears (hm : M.diagram.m=30) (hb : M.diagram.B=18) (ten : TenFacts M P) : ears D≤1 := by
  obtain ⟨x,y,ne,deep,_⟩ := ten.deep
  exact Ears.B18Actual.TwoEars.Fan.Single.ten_at_most_one M P hm hb whole ten.size ne deep

/-- Marks in the physical shell word are the true original owner ears. With exactly
one ear there is a unique two-step marked port and in all other ports the jump is 1. -/
theorem word_ears (hm : M.diagram.m=30) (hb : M.diagram.B=18) (ten : TenFacts M P) :
    (ears D=0 ∧ ∀ p : Port M P whole, jump M P whole p.1 p.2=1) ∨
      (ears D=1 ∧ ∃ q : Port M P whole,
        ∀ p : Port M P whole, jump M P whole p.1 p.2=if p=q then 2 else 1) := by
  have few := few_ears M P whole hm hb ten
  have count := Planar.B18Actual.RunGeometry.ear_count M P whole few
  let A := Planar.B18Actual.RunGeometry.marked M P whole
  have ident (p : Port M P whole) : jump M P whole p.1 p.2=if p∈A then 2 else 1 := by
    rcases jump_shape M P whole few p.1 p.2 with ⟨one,_,_⟩|⟨two,_,_⟩ <;>
      simp [A,Planar.B18Actual.RunGeometry.marked, *]
  by_cases zero : ears D=0
  · have emp : A=∅ := Finset.card_eq_zero.mp (count.trans zero)
    exact Or.inl ⟨zero,fun p=>by simpa [emp] using ident p⟩
  · have one : ears D=1 := by omega
    obtain ⟨q,eq⟩ := Finset.card_eq_one.mp (count.trans one)
    exact Or.inr ⟨one,q,fun p=>by simpa [A,eq] using ident p⟩

/-- Both orientations of the deep labels number precisely forty original faces; their
underlying vertices also give the two port faces and the complete sorted fan partition. -/
theorem chart (hm : M.diagram.m=30) (hb : M.diagram.B=18) (facts : TenFacts M P) :
    ears D≤1 ∧
    ∃ x y p q : Fin M.diagram.m, x≠y ∧ deepSites M.diagram.center={x,y} ∧ VoronoiAdjacent M.diagram.center x y ∧
      p≠q ∧ p∈shellSites M.diagram.center ∧ q∈shellSites M.diagram.center ∧
      neighbors M.diagram.center x ∩ neighbors M.diagram.center y={p,q} ∧
      ({x,y,p}:Finset _)∈voronoiFaces M.diagram.center ∧ ({x,y,q}:Finset _)∈voronoiFaces M.diagram.center ∧
      (DiskCovering.N30.Lower.B18.TwoEars.bothDeep D x y).card=2 ∧
      (∃ a b : ℕ, 1≤a ∧ a≤b ∧ 2≤b ∧ a+b+(shellTriangles D).card=8 ∧
        (((neighbors M.diagram.center x).card=a+3 ∧ (neighbors M.diagram.center y).card=b+3) ∨
         ((neighbors M.diagram.center y).card=a+3 ∧ (neighbors M.diagram.center x).card=b+3))) ∧
      Nonempty (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.FaceSlots M P whole ≃ M.diagram.Face) := by
  obtain ⟨x,y,ne,pair,_⟩ := facts.deep
  have two : (deepSites M.diagram.center).card=2 := by rw [pair,Finset.card_pair ne]
  obtain ⟨edge,p,q,pq,ps,qs,common,fp,fq,count⟩ := DiskCovering.N30.Lower.B18.K10.B18Actual.TenPorts.physical_ports M hm hb whole ne pair
  exact ⟨few_ears M P whole hm hb facts,x,y,p,q,ne,pair,edge,pq,ps,qs,common,fp,fq,count,
    DiskCovering.N30.Lower.B18.K10.B18Actual.TenPorts.degree_census M hm hb P whole facts.size ne pair,
    ⟨DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.faceNumbering M P whole two (Equiv.refl _) facts.size hm hb⟩⟩

end
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenChart
