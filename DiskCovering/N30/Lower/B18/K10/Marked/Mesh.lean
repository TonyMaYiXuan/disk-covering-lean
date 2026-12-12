module

public import DiskCovering.N30.Lower.B18.K10.Pairs.Chart
public import DiskCovering.N30.Lower.B18.Caps.Read

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedMesh
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open scoped BigOperators Classical Fin.NatCast

/-- Traverse only the selected empty receivers. Moving the label of an SSO
owner across such a receiver keeps the endpoint of its actual boundary run. -/
def previous (Z : Finset (Fin 10)) : Nat→Fin 10→Fin 10
  | 0,i=>i
  | n+1,i=>if i∈Z then previous Z n (i-1) else i
def merge (Z : Finset (Fin 10)) : Site→Site
  | .inl j=>if h:j.val<10 then own (previous Z 10 ⟨j.val,h⟩).val else .inl j
  | .inr i=>.inr i
def mesh (C : Finset Tile) (Z : Finset (Fin 10)) :=
  (Pairs.B18Actual.TenPairPlan.whole C).image (Finset.image (merge Z))

theorem same_boundary (W : Word) (total : ∑i : Fin 10,steps W i=18) (i : Fin 10)
    (zero : W.width i=0) :
    own («prefix» W ((i-1).val+1))=own («prefix» W (i.val+1)):=by
  have step : steps W i=0:=by simp [steps,zero,offset]
  have add : «prefix» W (i.val+1)=«prefix» W i.val:=by
    unfold «prefix»
    rw [Finset.sum_range_succ]
    have cast : (i.val:Fin 10)=i:=by apply Fin.ext;simp
    rw [cast,step,Nat.add_zero]
  rw [add]
  by_cases atZero:i=0
  · subst i
    change own («prefix» W 10)=own («prefix» W 0)
    have all:«prefix» W 10=18:=by
      rw [«prefix»,←Fin.sum_univ_eq_sum_range (fun k => steps W (k : Fin 10))]
      have hc (k : Fin 10) : (k.val : Fin 10) = k := by apply Fin.ext; simp
      simp_rw [hc]
      exact total
    rw [all];simp [own,«prefix»]
  · have prev : (i-1).val+1=i.val:=by
      fin_cases i <;> first | contradiction | decide
    rw [prev]

theorem same_previous (W : Word) (total : ∑i : Fin 10,steps W i=18)
    (Z : Finset (Fin 10)) (empty : ∀i∈Z,W.width i=0) (n : Nat) (i : Fin 10) :
    own («prefix» W ((previous Z n i).val+1))=own («prefix» W (i.val+1)):=by
  induction n generalizing i with
  | zero=>rfl
  | succ n ih=>
    by_cases mem:i∈Z
    · rw [previous,ite_eq_left mem,ih]
      exact same_boundary W total i (empty i mem)
    · simp [previous,mem]

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "J" => Pairs.B18Actual.TenPairChart.actual M T hb
local notation "W" => originalWord M T.P T.ten T.whole

include hb in
theorem sum_of_few (few : ears D≤1) : ∑i : Fin 10,steps W i=18:=by
  have part (i : Fin 10) : steps W i=∑j,jump M T.P T.whole (shellIdx M T.P T.ten i) j:=by
    have span:=mixed_span M T.P T.whole few
    have read:=true_offset M T.P T.ten T.whole span i (((originalWord M T.P T.ten T.whole).width) i)
    exact read.trans (Planar.B18Actual.RunGeometry.sum_steps M T.P T.whole _)
  simp_rw [part]
  exact ((finCongr T.ten.symm).sum_comp (fun i=>∑j,jump M T.P T.whole i j)).trans ((runs M T.P T.whole few).total.trans hb)

include hb in
theorem names_few (few : ears D≤1) (Z : Finset (Fin 10)) (empty : ∀i∈Z,((originalWord M T.P T.ten T.whole).width) i=0)
    (v : Site) : J (merge Z v)=J v:=by
  rcases v with j|i
  · by_cases h:j.val<10
    · let i : Fin 10:=⟨j.val,h⟩
      have cast : (Fin.ofNat 18 (previous Z 10 i).val).val=(previous Z 10 i).val:=by
        change _%18=_
        exact Nat.mod_eq_of_lt (by omega)
      unfold Pairs.B18Actual.TenPairChart.actual
      rw [merge,dite_eq_left h]
      change interpret M T.P T.ten hb T.x T.y (own («prefix» W ((Fin.ofNat 18 (previous Z 10 i).val).val+1)))=_
      rw [cast]
      apply congrArg (interpret M T.P T.ten hb T.x T.y)
      exact same_previous W (sum_of_few M T hb few) Z empty 10 i
    · simp [merge,h]
  · rfl

include hb in
theorem chart_few (hm : M.diagram.m=30) (few : ears D≤1) (C : Finset Tile)
    (src : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (Z : Finset (Fin 10)) (empty : ∀i∈Z,((originalWord M T.P T.ten T.whole).width) i=0)
    (size : (Pairs.B18Actual.TenPairPlan.whole C).card=22) (merged : (mesh C Z).card=22) :
    ∃e : ↥(mesh C Z)≃↥(Pairs.B18Actual.TenPairChart.layers M),∀t,(e t).val.val=t.val.image J:=by
  let G:=Pairs.B18Actual.TenPairPlan.whole C
  let F:=mesh C Z
  obtain ⟨e,real⟩:=Pairs.B18Actual.TenPairChart.chart M T hb hm C src size
  let rel (t : ↥G) : ↥F:=⟨t.val.image (merge Z),Finset.mem_image_of_mem _ t.property⟩
  have onto : Function.Surjective rel:=by
    intro u
    obtain ⟨t,on,eq⟩:=Finset.mem_image.mp u.property
    exact ⟨⟨t,on⟩,Subtype.ext eq⟩
  have count:Fintype.card (↥G)=Fintype.card (↥F):=by
    simp only [Fintype.card_coe,G,F,size,merged]
  let map:=Equiv.ofBijective rel ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨onto,count⟩)
  refine ⟨map.symm.trans e,?_⟩
  intro t
  obtain ⟨s,rfl⟩:=map.surjective t
  rw [Equiv.trans_apply,Equiv.symm_apply_apply,real]
  change s.val.image J=(s.val.image (merge Z)).image J
  rw [Finset.image_image]
  exact Finset.image_congr (fun v _=>(names_few M T hb few Z empty v).symm)

include hb in
theorem names (one : ears D=1) (Z : Finset (Fin 10)) (empty : ∀i∈Z,((originalWord M T.P T.ten T.whole).width) i=0)
    (v : Site) : J (merge Z v)=J v:=names_few M T hb one.le Z empty v

include hb in
theorem chart (hm : M.diagram.m=30) (one : ears D=1) (C : Finset Tile)
    (src : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (Z : Finset (Fin 10)) (empty : ∀i∈Z,((originalWord M T.P T.ten T.whole).width) i=0)
    (size : (Pairs.B18Actual.TenPairPlan.whole C).card=22) (merged : (mesh C Z).card=22) :
    ∃e : ↥(mesh C Z)≃↥(Pairs.B18Actual.TenPairChart.layers M),∀t,(e t).val.val=t.val.image J:=
  chart_few M T hb hm one.le C src Z empty size merged

end
end DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedMesh
