module

public import DiskCovering.N30.Lower.B18.K10.Separator.Bank

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorArcs
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (cross length length_nonneg vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.ShortSeparator Classification.ShortCaps DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarBudget DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorSides
open scoped BigOperators Classical

def arc (s k : Nat) : Finset Edge := (Finset.range k).image fun j=>(own (s+j),own (s+j+1))

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "I" => interpret M T.P T.ten hb T.x T.y
local notation "W" => originalWord M T.P T.ten T.whole
local notation "J" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.ownerAt M T.P
local notation "U" => upperRadius
variable (hm : M.diagram.m=30) (C : Finset (Finset Site)) (actual : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
local notation "S" => region C W

theorem ownAt (s j : Nat) : I (own (s+j))=O D (path D (J s) j):=by
  change O D (DiskCovering.N30.Lower.B18.K10.B18Actual.TenNetwork.pinOrder M T.P hb (Fin.ofNat 18 (s+j)))=_
  rw [←DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.turn M T.P hb]
  unfold DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.ownerAt
  rw [B15.PositiveCells.ShellFan.path_add M _ s j]

theorem shift (s a j : Nat) : point D (J (s+a)) j=point D (J s) (a+j):=by
  unfold point DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.ownerAt
  rw [B15.PositiveCells.ShellFan.path_add M _ (s+a) j,B15.PositiveCells.ShellFan.path_add M _ s (a+j),Nat.add_assoc]

theorem sum (s m k : Nat) (bound:k≤18) :
    (∑e∈arc (s+m) k,value M T hb e)=arcCross D (J s) m k/2:=by
  have inj:Set.InjOn (fun j:Nat=>(own (s+m+j),own (s+m+j+1))) (Finset.range k):=by
    intro j hj l hl eq
    have left:=congrArg (fun e:Edge=>I e.1) eq
    change I (own (s+m+j))=I (own (s+m+l)) at left
    rw [ownAt M T hb (s+m) j,ownAt M T hb (s+m) l] at left
    exact path_injOn D (J (s+m)) (k:=k) (by omega) hj hl (M.diagram.boundary.owner_injective left)
  rw [arc,Finset.sum_image inj]
  dsimp only [arcCross]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have a:=congrArg M.diagram.center (ownAt M T hb (s+m) j)
  have b:=congrArg M.diagram.center (ownAt M T hb (s+m) (j+1))
  change _=point D (J (s+m)) j at a
  change _=point D (J (s+m)) (j+1) at b
  have left:=a.trans (shift M T s m j)
  have right:=b.trans (shift M T s m (j+1))
  change cross (M.diagram.center (I (own (s+m+j)))) (M.diagram.center (I (own (s+m+j+1))))/2=_
  rw [left,show s+m+j+1=s+m+(j+1) by omega,right,show m+(j+1)=m+j+1 by omega]

include hb in
theorem total (s m k : Nat) (budget:m+k=18) :
    arcTurn D (J s) 0 m+arcTurn D (J s) m k=2*Real.pi:=by
  have all:=Classification.ShortCaps.full_angle D (J s)
  rw [←show m+k=M.diagram.B by omega,arcTurn,Finset.sum_range_add] at all
  simpa only [arcTurn,zero_add] using all

theorem cap (s m k : Nat) : arcTurn D (J s) m k≤(k:ℝ)*(11/25):=by
  have h:=Finset.sum_le_sum (s:=Finset.range k) (fun j _=>(DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorPhase.gap D (M.diagram.rho_lt.trans radius_lt_upperRadius) (J s) (m+j)).2)
  simpa only [arcTurn,Finset.sum_const,Finset.card_range,nsmul_eq_mul] using h

include hm actual in
theorem source_length {n : Nat} (v : Side n) (ok : checks S v=true) (i : Fin n) :
    length (vsub (M.diagram.center (I (v.rods i).1)) (M.diagram.center (I (v.rods i).2)))≤2*U:=by
  simp only [checks,Bool.and_eq_true,Finset.checkAll_eq_true,List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨good,_⟩,rods⟩,_⟩:=ok
  obtain ⟨present,diff,a,b⟩:=rods i
  have emb:=Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge
  have face:=faceAt_eq M T hb hm C actual (v.pay i) (good _ present).2.1
  obtain ⟨_,w,l,r⟩:=Classification.ShortCaps.original_pair D (fun eq=>diff (emb eq))
    (face.symm ▸ Finset.mem_image_of_mem I a) (face.symm ▸ Finset.mem_image_of_mem I b)
  have bound:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk M.diagram.radius_nonneg
    (cell_distance_le M.diagram.covering l) (cell_distance_le M.diagram.covering r)
  dsimp only [Energy.SupportCapacity.SupportCapacityGeometry.edgeLength] at bound
  linarith only [bound,M.diagram.rho_lt.trans radius_lt_upperRadius]

theorem coordinates (s m : Nat) (inside:0<m) (k : Nat) (budget : m+k=18) :
    let a:=M.diagram.center (I (own s));let b:=M.diagram.center (I (own (s+m)));let g:=arcTurn D (J s) 0 m
    let h:=Real.sqrt (length a*length b)
    0≤g ∧ g≤(m:ℝ)*(11/25) ∧ 2*Real.pi-g≤(k:ℝ)*(11/25) ∧
    h^2+1-U^2≤2*h*Real.cos (max 0 (g/2-(m-1:Nat)*(11/50))) ∧
    cross a b=h^2*Real.sin g ∧ 4*h^2*Real.sin (g/2)^2≤sqDist a b:=by
  let hU:=M.diagram.rho_lt.trans radius_lt_upperRadius
  have totalCost:=total M T hb s m k budget
  have back:=cap M T s m k
  have free:(0:ℝ)≤arcTurn D (J s) 0 m:=Finset.sum_nonneg (fun j _=>(DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorPhase.gap D hU (J s) (0+j)).1)
  have a0:=congrArg M.diagram.center (ownAt M T hb s 0)
  have b0:=congrArg M.diagram.center (ownAt M T hb s m)
  change _=point D (J s) 0 at a0
  change _=point D (J s) m at b0
  rw [Nat.add_zero] at a0
  dsimp only
  rw [a0,b0,Real.sq_sqrt (mul_nonneg (length_nonneg _) (length_nonneg _))]
  have f:=DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorPhase.extremes D hU (J s) m inside
  dsimp only at f
  rw [Real.sq_sqrt (mul_nonneg (length_nonneg _) (length_nonneg _))] at f
  exact ⟨free,cap M T s 0 m,by linarith only [totalCost,back],f,(DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorPhase.endpoints D hU (J s) m).1,
    (DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorPhase.endpoints D hU (J s) m).2⟩

end
end DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorArcs
