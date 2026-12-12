module

public import DiskCovering.N26.Lower.Minimality.CoreCode

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.CoreChart
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N26.Lower.Minimality.LocalStars DiskCovering.N26.Lower.Minimality.PhysicalFans DiskCovering.N26.Lower.Minimality.PhysicalChart DiskCovering.N26.Lower.Minimality.OwnerCuts
open DiskCovering.N26.Lower.Residual Residual.FanTopology
open scoped Classical
noncomputable section

def rename (p : Placement) (flip : Bool) (k d v : Nat) : Nat :=
  if v<15+k then p.rename k v else
  15+k+(if flip then d-1-(v-(15+k)) else v-(15+k))

def placed (p : Placement) (flip : Bool) (k d : Nat) (t : Face) : Face :=
  let h := rename p flip k d
  if p.reverse then ⟨h t.b,h t.a,h t.c⟩ else ⟨h t.a,h t.b,h t.c⟩

def fits (p : Placement) (flip : Bool) (k d : Nat) (front inner query : Faces) : Bool :=
  let available := front.filter (fun t => decide (t.a<15+k ∧ t.b<15+k ∧ t.c<15+k)) ++ inner
  let ts := query.map (placed p flip k d)
  DiskCovering.N26.Lower.Minimality.FoldChart.checked (15+k+d) ts && ts.all (covered available)

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary) (hb : D.B=15)
  (full : originalBlock A.root=interiorSites D.center)

def chart (hR : R≤workingUpper) (p : Placement) (flip : Bool) (q : Faces)
    (ok : fits p flip A.rim.size (DiskCovering.N26.Lower.Minimality.CoreCode.rest D A).card (rows D A hb full) (DiskCovering.N26.Lower.Minimality.CoreCode.faces D A) q=true) :
    B15.Physical.Residual.B15Physical.Chart D q := by
  let k := A.rim.size
  let d := (DiskCovering.N26.Lower.Minimality.CoreCode.rest D A).card
  let key := rename p flip k d
  let orig := DiskCovering.N26.Lower.Minimality.CoreCode.site D A hb
  let site := orig ∘ key
  let arc := (ownerEquiv p.ownerOrigin p.reverse).trans (finCongr hb.symm)
  let u := q.map (placed p flip k d)
  obtain ⟨checks,seen⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨nd,sizes⟩ := Bool.and_eq_true_iff.mp checks
  have unique : (u.map DiskCovering.N26.Lower.Minimality.FoldChart.ids).Nodup := of_decide_eq_true nd
  have tagged (j : Fin q.length) : placed p flip k d q[j]∈u := List.mem_map.mpr ⟨q[j],List.getElem_mem j.isLt,rfl⟩
  have all (j : Fin q.length) : trueRow D orig (placed p flip k d q[j]) := by
    obtain ⟨t,ht,rot⟩ := List.any_eq_true.mp (List.all_eq_true.mp seen _ (tagged j))
    apply equivalent_sound D orig _ _ rot
    rcases List.mem_append.mp ht with surface|central
    · obtain ⟨found,low⟩ := List.mem_filter.mp surface
      obtain ⟨a,b,c⟩ := of_decide_eq_true low
      change TrueFace D (DiskCovering.N26.Lower.Minimality.CoreCode.site D A hb t.a) (DiskCovering.N26.Lower.Minimality.CoreCode.site D A hb t.b) (DiskCovering.N26.Lower.Minimality.CoreCode.site D A hb t.c)
      rw [DiskCovering.N26.Lower.Minimality.CoreCode.site_shallow D A hb a,DiskCovering.N26.Lower.Minimality.CoreCode.site_shallow D A hb b,DiskCovering.N26.Lower.Minimality.CoreCode.site_shallow D A hb c]
      exact row_sound D A hb full hR found
    · exact DiskCovering.N26.Lower.Minimality.CoreCode.all_inside D A hb central
  let F := fun j : Fin q.length => (all j).choose
  have row (j : Fin q.length) :
      (F j).val={orig (placed p flip k d q[j]).a,orig (placed p flip k d q[j]).b,orig (placed p flip k d q[j]).c} ∧
        (orig (placed p flip k d q[j]).a,orig (placed p flip k d q[j]).b)∈
          DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (F j)) :=
    (all j).choose_spec
  have img (j : Fin q.length) : (DiskCovering.N26.Lower.Minimality.FoldChart.ids (placed p flip k d q[j])).image orig=(F j).val := by
    rw [(row j).1]
    simp [DiskCovering.N26.Lower.Minimality.FoldChart.ids]
  have low (j : Fin q.length) {x : Nat} (hx : x∈DiskCovering.N26.Lower.Minimality.FoldChart.ids (placed p flip k d q[j])) :
      x<15+(originalBlock A.root).card := by
    obtain ⟨a,b,c⟩ := of_decide_eq_true (List.all_eq_true.mp sizes _ (tagged j))
    have count := DiskCovering.N26.Lower.Minimality.CoreCode.partition D A
    change d+k=(originalBlock A.root).card at count
    simp only [DiskCovering.N26.Lower.Minimality.FoldChart.ids,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> omega
  have contained {i j : Fin q.length} (eq : F i=F j) :
      DiskCovering.N26.Lower.Minimality.FoldChart.ids (placed p flip k d q[i])⊆DiskCovering.N26.Lower.Minimality.FoldChart.ids (placed p flip k d q[j]) := by
    intro x hx
    have mem : orig x∈(DiskCovering.N26.Lower.Minimality.FoldChart.ids (placed p flip k d q[j])).image orig :=
      (img j).symm ▸ eq ▸ (img i ▸ Finset.mem_image_of_mem orig hx)
    obtain ⟨v,hv,ev⟩ := Finset.mem_image.mp mem
    exact DiskCovering.N26.Lower.Minimality.CoreCode.site_injective D A hb (low j hv) (low i hx) ev ▸ hv
  have injection : Function.Injective F := by
    intro i j eq
    have ids := Finset.Subset.antisymm (contained eq) (contained eq.symm)
    have hi : i.val<(u.map DiskCovering.N26.Lower.Minimality.FoldChart.ids).length := by simp [u,i.isLt]
    have hj : j.val<(u.map DiskCovering.N26.Lower.Minimality.FoldChart.ids).length := by simp [u,j.isLt]
    have id : (u.map DiskCovering.N26.Lower.Minimality.FoldChart.ids)[i.val]'hi=(u.map DiskCovering.N26.Lower.Minimality.FoldChart.ids)[j.val]'hj := by simpa [u] using ids
    exact Fin.ext (unique.getElem_inj_iff.mp id)
  refine ⟨p.reverse,arc,?_,site,?_,F,injection,?_⟩
  · cases rev : p.reverse with
    | false =>
      intro i
      change finCongr hb.symm (DiskCovering.N26.Lower.Minimality.PhysicalChart.shift p.ownerOrigin p.reverse (finRotate 15 i))=
        D.boundary.next (finCongr hb.symm (DiskCovering.N26.Lower.Minimality.PhysicalChart.shift p.ownerOrigin p.reverse i))
      have step := (DiskCovering.N26.Lower.Minimality.PhysicalChart.circular p.ownerOrigin false) i
      rw [rev,step,DiskCovering.N26.Lower.Minimality.OwnerCuts.next D hb]
    | true =>
      intro i
      change D.boundary.next (finCongr hb.symm (DiskCovering.N26.Lower.Minimality.PhysicalChart.shift p.ownerOrigin p.reverse (finRotate 15 i)))=
        finCongr hb.symm (DiskCovering.N26.Lower.Minimality.PhysicalChart.shift p.ownerOrigin p.reverse i)
      have step := (DiskCovering.N26.Lower.Minimality.PhysicalChart.circular p.ownerOrigin true) i
      rw [rev,←DiskCovering.N26.Lower.Minimality.OwnerCuts.next D hb,step]
  · intro i
    let j := DiskCovering.N26.Lower.Minimality.PhysicalChart.shift p.ownerOrigin p.reverse i
    have small : i.val<15+k := by have := i.isLt; omega
    have residue_eq : residue i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have idx : key i.val=j.val := by
      dsimp only [key]
      rw [rename,ite_eq_left small,PhysicalChart.Placement.rename,ite_eq_left i.isLt,residue_eq]
    change orig (key i.val)=D.boundary.owner (finCongr hb.symm j)
    rw [idx,show orig j.val=place D A hb j.val from DiskCovering.N26.Lower.Minimality.CoreCode.site_shallow D A hb (by have := j.isLt; omega)]
    exact place_owner D A hb j
  · intro j
    have sh := (row j).1
    have e := (row j).2
    cases rev : p.reverse with
    | false =>
      simp only [placed,rev,Bool.false_eq_true,ite_false] at sh e
      change (F j).val={site q[j].a,site q[j].b,site q[j].c} at sh
      have ne := DiskCovering.N26.Lower.Minimality.FullRim.triple_ne (F j) sh
      exact oriented_of_edge D.normalizedCover false site q[j] (F j) ne.1 ne.2.1 ne.2.2
        (by rw [sh]; simp) e
    | true =>
      simp only [placed,rev,ite_true] at sh e
      change (F j).val={site q[j].b,site q[j].a,site q[j].c} at sh
      have ne := DiskCovering.N26.Lower.Minimality.FullRim.triple_ne (F j) sh
      exact oriented_of_edge D.normalizedCover true site q[j] (F j) ne.1.symm ne.2.2 ne.2.1
        (by rw [sh]; simp) e

/-- Actual central triangles, including those meeting both deep sites,
can be charged in their original orientations. The finite test compares
integer triples and allows both assignments of the deep labels. -/
theorem excludes (hm : D.m=26) (hR : R≤workingUpper) (p : Placement) (flip : Bool) (q : Faces)
    (listed : q∈B15.Physical.Residual.B15Physical.physicalFaces)
    (ok : fits p flip A.rim.size (DiskCovering.N26.Lower.Minimality.CoreCode.rest D A).card (rows D A hb full) (DiskCovering.N26.Lower.Minimality.CoreCode.faces D A) q=true) : False :=
  B15.Physical.Residual.B15Physical.physical_excludes listed (chart D A hb full hR p flip q ok) hm hb hR

end
end DiskCovering.N26.Lower.Minimality.CoreChart
