module

public import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveSpokes
public import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveGroup
meta import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveSpokes
meta import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveGroup

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveClasses
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.TwoFanFootprints DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B17.OneDeep B18.Planar.B18Actual
open DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveSpokes DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveGroup Fin.NatCast
open scoped BigOperators

def kind (A : Finset I) (i : I) : OneDeep.EdgeGroups.Kind :=
  if i∈A then (if i+1∈A then .neighbors else .mixed)
  else (if i+1∈A then .mixed else .exterior)

def stat (A S : Finset I) (k : OneDeep.EdgeGroups.Kind) : ℕ := ∑i∈S,if kind A i=k then 1 else 0

def cls (A S : Finset I) : Class := ⟨stat A S .neighbors,stat A S .exterior,stat A S .mixed⟩

def interval (S : Finset I) : Prop :=
  ∀i∈S,∀j∈S,i≤j →
    (∀k : I,i≤k → k≤j → k∈S) ∨ ((∀k : I,k ≤ i → k∈S) ∧ (∀k : I,j≤k → k∈S))
instance (S : Finset I) : Decidable (interval S) := by unfold interval;infer_instance

def noFour (A S : Finset I) : Prop :=
  ∀i : I,i∈S → i+1∈S → i+2∈S → i∈A → i+1∈A → i+2∈A → i+3∈A → False
instance (A S : Finset I) : Decidable (noFour A S) := by unfold noFour;infer_instance

def arcs : Finset (Finset I) := (Finset.univ : Finset I).biUnion (fun i=>
  (Finset.range 4).image (fun w=>(Finset.range (w+1)).image (fun t : ℕ=>i+(t:I))))
def subsets := (Finset.univ : Finset I).powerset

private theorem shapes : subsets.checkAll (fun S=>decide
    (S.Nonempty → S.card≤4 → interval S → S∈arcs))=true := by native_decide

private theorem paid_shapes : subsets.checkAll (fun A=>arcs.checkAll fun S=>
    decide (shortRuns A → noFour A S →
      DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.eligible (cls A S).nn (cls A S).ee (cls A S).mixed=true))=true := by native_decide

private theorem mem_subsets (S : Finset I) : S∈subsets := Finset.mem_powerset.mpr (Finset.subset_univ _)

theorem eligible (A S : Finset I) (non : S.Nonempty) (small : S.card≤4) (connected : interval S)
    (short : shortRuns A) (four : noFour A S) :
    DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.eligible (cls A S).nn (cls A S).ee (cls A S).mixed=true := by
  have mem:=of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp shapes S (mem_subsets S)) non small connected
  exact of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp
    ((Finset.checkAll_eq_true _ _).mp paid_shapes A (mem_subsets A)) S mem) short four

noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=12)
local notation "D" => M.diagram

def held (o : Fin M.diagram.B) := Finset.univ.filter fun i : I=>owner D P (i.cast hk.symm)=o

theorem step (i : I) : finRotate P.size (i.cast hk.symm)=(i+1).cast hk.symm := by
  apply P.vertex.injective
  simpa only [B18.K10.B18Actual.TenCuts.vertex,B18.K10.B18Actual.TenCuts.site,zero_add] using
    B18.K10.B18Actual.TenCuts.vertex_step_all M P hk (0:I) (Or.inr (Or.inr rfl)) i

theorem actual_kind (z : Fin M.diagram.m) (i : I) :
    kind (labels M P hk z) i=OneDeep.EdgeGroups.kind D P z (i.cast hk.symm) := by
  simp only [kind,labels,Finset.mem_filter,Finset.mem_univ,true_and,B18.K10.B18Actual.TenCuts.site,OneDeep.EdgeGroups.kind,step M P hk]

theorem actual_stat (z : Fin M.diagram.m) (o : Fin M.diagram.B) (k : OneDeep.EdgeGroups.Kind) :
    stat (labels M P hk z) (held M P hk o) k=OneDeep.EdgeGroups.group D P z o k := by
  simp only [stat,held,Finset.sum_filter,actual_kind,OneDeep.EdgeGroups.group,B16.OneDeep.edges]
  exact (finCongr hk.symm).sum_comp (fun i=>if owner D P i=o then OneDeep.EdgeGroups.flag D P z k i else 0)

theorem actual_class (z : Fin M.diagram.m) (o : Fin M.diagram.B) :
    cls (labels M P hk z) (held M P hk o)=physical M P z o := by
  simp only [cls,physical,actual_stat,DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count]

theorem actual_ee (z : Fin M.diagram.m) : (ee (labels M P hk z)).card=OneDeep.EdgeGroups.total D P z .exterior := by
  let A:=labels M P hk z
  have elem (i : I) : kind A i=.exterior ↔ i∉A ∧ i+1∉A := by
    by_cases l : i∈A <;> by_cases r : i+1∈A <;> simp [kind,l,r]
  calc
    _ = ∑i : I, if kind A i=.exterior then (1:ℕ) else 0 := by simp only [elem,Finset.sum_boole,Nat.cast_id,ee,A]
    _ = _ := by
      simp only [A,actual_kind]
      exact (finCongr hk.symm).sum_comp (OneDeep.EdgeGroups.flag D P z .exterior)

theorem actual_size (o : Fin M.diagram.B) : (held M P hk o).card=(B16.OneDeep.edges D P o).card := by
  calc
    _ = ∑ i : I, if owner D P (i.cast hk.symm)=o then (1:ℕ) else 0 := by simp [held]
    _ = ∑ i : Fin P.size, if owner D P i=o then (1:ℕ) else 0 :=
      (finCongr hk.symm).sum_comp (fun i=>if owner D P i=o then (1:ℕ) else 0)
    _ = _ := by simp [B16.OneDeep.edges]

theorem actual_interval (hm : M.diagram.m=30) (hb : M.diagram.B=17)
    (whole : originalBlock M.root=M.diagram.interiorSites) (o : Fin M.diagram.B) : interval (held M P hk o) := by
  have name (i : I) : DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOrder.holder M P i.val=owner D P (i.cast hk.symm) := by
    apply congrArg (owner D P)
    exact Fin.ext (Nat.mod_eq_of_lt (by simpa only [hk] using i.isLt))
  have tag (i : I) : i∈held M P hk o ↔ DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOrder.holder M P i.val=o := by simp [held,name]
  intro i im j jm ij
  have ri:= (tag i).mp im
  have rj:= (tag j).mp jm
  have jb : j.val<P.size := by simpa only [hk] using j.isLt
  rcases DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOrder.fiber_interval M P whole hm.le hb ij jb (ri.trans rj.symm) with mid|⟨lo,hi⟩
  · exact Or.inl (fun k l r=>(tag k).mpr ((mid k.val l r).trans ri))
  · exact Or.inr ⟨fun k h=>(tag k).mpr ((lo k.val h).trans ri),
      fun k h=>(tag k).mpr ((hi k.val h (by simpa only [hk] using k.isLt)).trans rj)⟩

theorem actual_four {z : Fin M.diagram.m} (deep : z∈deepSites M.diagram.center) (o : Fin M.diagram.B) :
    noFour (labels M P hk z) (held M P hk o) := by
  let f (j : I) := j.cast hk.symm
  have pred (j : I) : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P (f (j+1))=f j := by
    change (finRotate P.size).symm ((j+1).cast hk.symm)=j.cast hk.symm
    rw [←step M P hk,Equiv.symm_apply_apply]
  have after (j : I) : finRotate P.size (f j)=f (j+1) := step M P hk j
  have bond (j : I) (hit : j∈labels M P hk z) : VoronoiAdjacent M.diagram.center z (P.vertex (f j)) :=
    mem_neighbors.mp (Finset.mem_filter.mp hit).2
  have anchor (j : I) (hit : j∈held M P hk o) : P.support (f j)=M.diagram.boundary.owner o :=
    (owner_id D P (f j)).symm.trans (congrArg M.diagram.boundary.owner (Finset.mem_filter.mp hit).2)
  intro i s0 s1 s2 a0 a1 a2 a3
  have next2 : i+1+1=i+2 := by fin_cases i <;> decide
  have next3 : i+2+1=i+3 := by fin_cases i <;> decide
  apply DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveLocalLink.no_four_near M P deep (f (i+1))
  · rw [pred];exact bond _ a0
  · exact bond _ a1
  · rw [after,next2];exact bond _ a2
  · rw [after,after,next2,next3];exact bond _ a3
  · rw [pred];exact (anchor _ s0).trans (anchor _ s1).symm
  · rw [after,next2];exact (anchor _ s1).trans (anchor _ s2).symm

end
end DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveClasses
