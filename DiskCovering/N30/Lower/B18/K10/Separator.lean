module

public import DiskCovering.N30.Lower.B18.K10.Stars.Budget
public import DiskCovering.N30.Lower.Classification.ThreeEdge.Physical

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenSeparator
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.ShortSeparator Classification.ShortCaps
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarBudget
open scoped Classical

/-- Endpoint owners at every actual shell incidence, including a skipped port's
two true endpoints. A common endpoint must yield a face, and diametrically
opposed owner indices cannot be joined by a chain of three true center rods. -/
def side (S : Finset (Finset Site)) (a b : Site) : Bool :=
  S.checkAny (fun f=>decide (a∈f ∧ b∈f))

def gate (S : Finset (Finset Site)) :=
  (List.finRange 10).all fun a=>(List.finRange 10).all fun b=>
    if a.val<b.val && side S (shell a) (shell b) then
      (List.finRange 18).all fun j=>
        if side S (.inl j) (shell a) then
          !(side S (.inl (j+9)) (shell b)) &&
          (!(side S (.inl j) (shell b)) || decide (({.inl j,shell a,shell b}:Finset Site)∈S))
        else true
    else true

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "I" => interpret M T.P T.ten hb T.x T.y
local notation "W" => originalWord M T.P T.ten T.whole

private theorem shift (i : Fin 18) :
    path D (DiskCovering.N30.Lower.B18.K10.B18Actual.TenNetwork.pinOrder M T.P hb i) 9=DiskCovering.N30.Lower.B18.K10.B18Actual.TenNetwork.pinOrder M T.P hb (i+9):=by
  have numeral : ∀j : Fin 18,Fin.ofNat 18 j.val=j ∧ Fin.ofNat 18 (j.val+9)=j+9:=by decide
  calc
    path D (DiskCovering.N30.Lower.B18.K10.B18Actual.TenNetwork.pinOrder M T.P hb i) 9=path D (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.ownerAt M T.P i.val) 9:=by
      rw [DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.turn M T.P hb i.val,(numeral i).1]
    _=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.ownerAt M T.P (i.val+9):=B15.PositiveCells.ShellFan.path_add M _ i.val 9
    _=DiskCovering.N30.Lower.B18.K10.B18Actual.TenNetwork.pinOrder M T.P hb (i+9):=by rw [DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.turn M T.P hb _,(numeral i).2]

private theorem adjacent {S : Finset (Finset Site)}
    (rows : S.image (Finset.image I)=(Finset.univ : Finset M.diagram.Face).image Subtype.val)
    {a b : Site} (diff : a≠b) (paid : side S a b=true) : VoronoiAdjacent M.diagram.center (I a) (I b):=by
  have inject:=Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge
  obtain ⟨f,mem,on⟩:=(Finset.checkAny_eq_true _ _).mp paid
  obtain ⟨x,y⟩:=of_decide_eq_true on
  have source:=Finset.mem_image_of_mem (Finset.image I) mem
  rw [rows] at source
  obtain ⟨F,_,eq⟩:=Finset.mem_image.mp source
  exact Classification.ShortCaps.original_pair D (fun h=>diff (inject h))
    (eq.symm ▸ Finset.mem_image_of_mem I x) (eq.symm ▸ Finset.mem_image_of_mem I y)

include hb in
theorem physical (hm : M.diagram.m=30) (C : Finset (Finset Site))
    (actual : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) : gate (region C W)=true:=by
  let S:=region C W
  have rows:=all_rows M T hb hm C actual
  have inject:=Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge
  apply List.all_eq_true.mpr
  intro a _
  apply List.all_eq_true.mpr
  intro b _
  by_cases hit : (decide (a.val<b.val) && side S (shell a) (shell b))=true
  · rw [ite_eq_left hit]
    obtain ⟨less,ab⟩:=Bool.and_eq_true_iff.mp hit
    have lt : a.val<b.val:=of_decide_eq_true less
    have different : shell a≠shell b:=by
      intro h
      have eq:a=b:=Sum.inl.inj (Sum.inr.inj h)
      omega
    have edge:=adjacent M T hb rows different ab
    apply List.all_eq_true.mpr
    intro j _
    by_cases curve:side S (.inl j) (shell a)=true
    · rw [ite_eq_left curve]
      have first:=adjacent M T hb rows (by intro h;cases h) curve
      apply Bool.and_eq_true_iff.mpr
      constructor
      · cases pay:side S (.inl (j+9)) (shell b) with
        | false=>rfl
        | true=>
          have last:=adjacent M T hb rows (by intro h;cases h) pay
          let p:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenNetwork.pinOrder M T.P hb j
          have right : VoronoiAdjacent M.diagram.center (I (shell b)) (O D (path D p 9)):=by
            rw [shift M T hb j];exact last.symm
          let chain : Classification.ThreeEdge.Chain D p (path D p 9):=⟨I (shell a),I (shell b),first,edge,right⟩
          have impossible:=Classification.ThreeEdge.ten_edges D (a:=9) (b:=9) (by omega)
            (M.diagram.rho_lt.trans radius_lt_upperRadius) chain
          omega
      · cases pay:side S (.inl j) (shell b) with
        | false=>rfl
        | true=>
          have last:=adjacent M T hb rows (by intro h;cases h) pay
          obtain ⟨F,id⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face
            M.diagram.normalizedCover M.diagram.prepared.private_points first edge last.symm
          have registered:F.val∈S.image (Finset.image I):=by
            rw [rows];exact Finset.mem_image.mpr ⟨F,Finset.mem_univ _,rfl⟩
          obtain ⟨f,member,eq⟩:=Finset.mem_image.mp registered
          have label:f={.inl j,shell a,shell b}:=Finset.image_injective inject
            (eq.trans (id.trans (by simp)))
          simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq, ← label]
          exact member
    · rw [ite_eq_right curve]
  · rw [ite_eq_right hit]

end
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenSeparator
