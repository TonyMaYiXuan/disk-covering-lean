module

public import DiskCovering.N30.Lower.B18.K10.Zero.Cover

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroExit
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarBudget Stars.B18Actual.TenStarGeometry DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroPlan
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => originalWord M T.P T.ten T.whole
local notation "I" => interpret M T.P T.ten hb T.x T.y

theorem name (q v : ℚ) (t : Site) : Pairs.B18Actual.TenPairExit.feeAt M T q v (I t)=(rate q v t:ℝ):=by
  let x:Site:=.inr (.inr false);let y:Site:=.inr (.inr true)
  have inj:=Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge
  have ex:I x=T.x:=rfl
  have ey:I y=T.y:=rfl
  have tx (t:Site) : I t=T.x ↔ t=x:=by rw [←ex];exact inj.eq_iff
  have ty (t:Site) : I t=T.y ↔ t=y:=by rw [←ey];exact inj.eq_iff
  have out (t:Site) : (I t∈Finset.univ\Q D) ↔ ¬inside t=true:=by simp [Stars.B18Actual.TenStarGeometry.interior M T hb t]
  rcases t with j|s|d
  · norm_num [Pairs.B18Actual.TenPairExit.feeAt,tx,ty,out,x,y,rate,inside]
  · simp [Pairs.B18Actual.TenPairExit.feeAt,tx,ty,out,x,y,rate,inside]
  · cases d <;> simp [Pairs.B18Actual.TenPairExit.feeAt,tx,ty,out,x,y,rate,inside]

def faceAt {S : Finset Tile} (A : Chart M T hb S) (t : Tile) : M.diagram.Face :=
  if h:t∈S then A.face ⟨t,h⟩ else Classification.BoundaryFacePrices.face D (DiskCovering.N30.Lower.B18.K10.B18Actual.TenNetwork.pinOrder M T.P hb 0)

theorem select {S : Finset Tile} (A : Chart M T hb S) :
    (retained S).image (faceAt M T hb A)=Pairs.B18Actual.TenPairChart.layers M:=by
  ext f
  constructor
  · rintro h
    obtain ⟨t,used,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨ts,lo⟩:=Finset.mem_filter.mp used
    let u:↥S:=⟨t,ts⟩
    have e:=actual_rank M T hb A u
    have upper:=(Finset.card_le_card (Finset.inter_subset_left (s₁:=(A.face u).val) (s₂:=Q D))).trans (A.face u).card.le
    have cases:((A.face u).val∩Q D).card=3 ∨ ((A.face u).val∩Q D).card=2:=by change _=rank t at e;omega
    simp only [faceAt,dite_eq_left ts]
    rcases cases with k|k
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k⟩)
  · intro h
    obtain ⟨t,rfl⟩:=A.face.surjective f
    have e:=actual_rank M T hb A t
    have lo : 2≤rank t.val:=by
      rcases Finset.mem_union.mp h with k|k <;> have eq:=(Finset.mem_filter.mp k).2 <;> omega
    exact Finset.mem_image.mpr ⟨t.val,Finset.mem_filter.mpr ⟨t.property,lo⟩,by simp [faceAt,t.property]⟩

theorem sum {S : Finset Tile} (A : Chart M T hb S) (q v c : ℚ) (rows : List Atom)
    (accepted : accept q v (retained S) c rows=true) :
    (∑f∈Pairs.B18Actual.TenPairChart.layers M,Pairs.B18Actual.TenPairGeometry.cost D (Pairs.B18Actual.TenPairExit.feeAt M T q v) f)<(c:ℝ):=by
  obtain ⟨cover,verified⟩:=Bool.and_eq_true_iff.mp accepted
  obtain ⟨nodup,all,strict⟩:=of_decide_eq_true cover
  let F:=retained S
  let map:=faceAt M T hb A
  let cost:=Pairs.B18Actual.TenPairGeometry.cost D (Pairs.B18Actual.TenPairExit.feeAt M T q v)
  have pulled (t:Tile) (on:t∈F) : (map t).val=t.image I:=by
    have ts:t∈S:=(Finset.mem_filter.mp on).1
    simpa only [map,faceAt,dite_eq_left ts] using A.source ⟨t,ts⟩
  have each (a:Atom) (on:a∈rows) : (a.cells.map (cost ∘ map)).sum≤(a.fare q v:ℝ):=by
    apply DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroCover.cells D q v I (Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge) _
      (name M T hb q v) F map pulled a (List.all_eq_true.mp verified _ on)
    intro t ht
    rw [show F=(rows.flatMap TenZeroPlan.Atom.cells).toFinset from all.symm]
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨a,on,ht⟩)
  have total (xs:List Atom) (inRows:∀a∈xs,a∈rows) : ((xs.flatMap TenZeroPlan.Atom.cells).map (cost ∘ map)).sum≤
      (((xs.map (TenZeroPlan.Atom.fare q v)).sum:ℚ):ℝ):=by
    induction xs with
    | nil=>simp
    | cons a xs ih=>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,Rat.cast_add]
      exact add_le_add (each a (inRows a (by simp))) (ih (fun b hb=>inRows b (List.mem_cons_of_mem a hb)))
  have toSet : ((rows.flatMap TenZeroPlan.Atom.cells).map (cost ∘ map)).sum=∑f∈Pairs.B18Actual.TenPairChart.layers M,cost f:=by
    calc _=∑t∈(rows.flatMap TenZeroPlan.Atom.cells).toFinset,(cost ∘ map) t:=(List.sum_toFinset _ nodup).symm
         _=∑f∈Pairs.B18Actual.TenPairChart.layers M,cost f:=by
           rw [all,←select M T hb A,Finset.sum_image]
           · rfl
           · intro a ha b h' eq
             have za:a∈S:=(Finset.mem_filter.mp ha).1
             have zb:b∈S:=(Finset.mem_filter.mp h').1
             change faceAt M T hb A a=faceAt M T hb A b at eq
             simp only [faceAt,dite_eq_left za,dite_eq_left zb] at eq
             exact congrArg Subtype.val (A.face.injective eq)
  have bound:=total rows (fun _ h=>h)
  rw [toSet] at bound
  exact bound.trans_lt (by exact_mod_cast strict)

include hb in
theorem original (hm : M.diagram.m=30) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
    (src : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) :
    DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroPlan.blocked (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) W=false:=by
  apply Bool.eq_false_iff.mpr
  intro cut
  obtain ⟨_,cases⟩:=Bool.and_eq_true_iff.mp cut
  obtain ⟨r,rBook,accepted⟩:=List.any_eq_true.mp cases
  let F:=retained (region (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) W)
  let book:=compose r.1 r.2 F (atoms r.1 r.2 F W)
  change ((search book F.card (2^F.card-1) {}).1).any _=true at accepted
  cases result:(search book F.card (2^F.card-1) {}).1 with
  | none=>simp [result] at accepted
  | some answer=>
    have ok : accept r.1 r.2 F (floor W r.1 r.2) answer.2=true:=by
      simpa [result] using accepted
    obtain ⟨A⟩:=Stars.B18Actual.TenStarGeometry.original M T hb hm _ src
    have charge:=sum M T hb A r.1 r.2 _ answer.2 ok
    rw [Pairs.B18Actual.TenPairExit.account_at] at charge
    have outer:=Fans.Four.B18Actual.FourFanGain.inner M T.P T.whole hb T.ears_max
    have score:=Degrees.B18Actual.TenDegreeScore.lower M T.P T.ten T.whole hb T.ears_max
    have pos:0<(8.09:ℚ)+r.1+r.2:=by
      simp [rates] at rBook
      rcases rBook with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    have amp:0≤((8.09:ℝ)+(r.1:ℝ)+(r.2:ℝ)):=by
      have h : ((0:ℚ):ℝ)≤((8.09+r.1+r.2:ℚ):ℝ):=Rat.cast_le.mpr pos.le
      norm_num at h ⊢
      linarith only [h]
    have pi:=mul_le_mul_of_nonneg_left Real.pi_gt_d6.le amp
    unfold floor at charge
    push_cast at charge
    linarith only [charge,outer,score,pi]

end
end DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroExit
