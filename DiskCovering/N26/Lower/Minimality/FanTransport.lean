module

public import DiskCovering.N26.Lower.Minimality.FanAddress
public import DiskCovering.N26.Lower.Minimality.InwardCatalog

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.FanTransport
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N26.Lower.Minimality.LocalStars DiskCovering.N26.Lower.Minimality.FullRim DiskCovering.N26.Lower.Minimality.FanAddress DiskCovering.N26.Lower.Minimality.FanDomain
open DiskCovering.N26.Lower.Minimality.PhysicalFans DiskCovering.N26.Lower.Minimality.PhysicalChart DiskCovering.N26.Lower.Residual Residual.FanTopology B15.Macro.Residual.B15Macro DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hb : D.B=15) (b : Fin A.rim.size)

theorem owner (i : Fin 15) :
    relative D A hb b i.val=D.boundary.owner (arcOf D hb (first D A b) i) := by
  have h := lab_owner D A hb (first D A b) b A.root.val i.val
  have pin : pinOf i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [Nat.mod_eq_of_lt i.isLt,pin] at h
  exact h

theorem bounded_injective (hk : A.rim.size≤10) {u v : Nat} (hu : u<15+A.rim.size) (hv : v<15+A.rim.size)
    (eq : relative D A hb b u=relative D A hb b v) : u=v := by
  let mapO := arcOf D hb (first D A b)
  let rel := relative D A hb b
  have o (j : Nat) (low : j<15) : rel j=D.boundary.owner (mapO ⟨j,low⟩) := owner D A hb b ⟨j,low⟩
  have sh (j : Nat) (low : ¬j<15) (high : j<15+A.rim.size) :
      rel j=A.rim.vertex (rotateAt b ⟨j-15,by omega⟩) := by
    have h := at_shell D A hb b hk (j-15) (by omega)
    rw [show 15+(j-15)=j by omega] at h
    exact h
  have apart (u : Fin D.B) (v : Fin A.rim.size) : D.boundary.owner u≠A.rim.vertex v :=
    fun e => (mem_interiorSites.mp (DiskCovering.N26.Lower.Minimality.EightOrder.site_interior D A v)) (e ▸ D.boundary.owner_boundary u)
  change rel u=rel v at eq
  by_cases ou : u<15 <;> by_cases ov : v<15
  · rw [o _ ou,o _ ov] at eq
    exact congrArg Fin.val (mapO.injective (D.boundary.owner_injective eq))
  · rw [o _ ou,sh _ ov hv] at eq
    exact (apart _ _ eq).elim
  · rw [sh _ ou hu,o _ ov] at eq
    exact (apart _ _ eq.symm).elim
  · rw [sh _ ou hu,sh _ ov hv] at eq
    have he := congrArg Fin.val ((rotateAt_bijective b).1 (A.rim.vertex.injective eq))
    change u-15=v-15 at he
    omega

variable (full : originalBlock A.root=interiorSites D.center)

/-- A finite lookup entirely in relative fan integers. The positions of
the original owner and shell cycles are reconstructed here, including a
reflected packed query and an arbitrary change of both origins. -/
def chart (hR : R≤workingUpper) (hk : A.rim.size≤10) (p : Placement) (q : Faces)
    (ok : fits A.rim.size p (outside (fans D A hb full b)) q=true) :
    B15.Physical.Residual.B15Physical.Chart D q := by
  let k := A.rim.size
  let orig := relative D A hb b
  let site := orig ∘ p.rename k
  let moving := arcOf D hb (first D A b)
  let arc := (ownerEquiv p.ownerOrigin p.reverse).trans moving
  let u := q.map (p.row k)
  obtain ⟨checks,seen⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨nds,bounds⟩ := Bool.and_eq_true_iff.mp checks
  have distinct : (u.map DiskCovering.N26.Lower.Minimality.FoldChart.ids).Nodup := of_decide_eq_true nds
  have tagged (j : Fin q.length) : p.row k q[j]∈u := List.mem_map.mpr ⟨q[j],List.getElem_mem j.isLt,rfl⟩
  have all (j : Fin q.length) : trueRow D orig (p.row k q[j]) := by
    obtain ⟨t,ht,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp seen _ (tagged j))
    exact equivalent_sound D orig _ _ eq (outside_sound D A hb full b hR hk ht)
  let F := fun j : Fin q.length => (all j).choose
  have row (j : Fin q.length) :
      (F j).val={orig (p.row k q[j]).a,orig (p.row k q[j]).b,orig (p.row k q[j]).c} ∧
        (orig (p.row k q[j]).a,orig (p.row k q[j]).b)∈
          DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (F j)) :=
    (all j).choose_spec
  have img (j : Fin q.length) : (DiskCovering.N26.Lower.Minimality.FoldChart.ids (p.row k q[j])).image orig=(F j).val := by
    rw [(row j).1]
    simp [DiskCovering.N26.Lower.Minimality.FoldChart.ids]
  have low (j : Fin q.length) {v : ℕ} (mem : v∈DiskCovering.N26.Lower.Minimality.FoldChart.ids (p.row k q[j])) : v<15+k := by
    obtain ⟨l,m,r⟩ := of_decide_eq_true (List.all_eq_true.mp bounds _ (tagged j))
    simp only [DiskCovering.N26.Lower.Minimality.FoldChart.ids,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl|rfl <;> assumption
  have contained {i j : Fin q.length} (eq : F i=F j) : DiskCovering.N26.Lower.Minimality.FoldChart.ids (p.row k q[i])⊆DiskCovering.N26.Lower.Minimality.FoldChart.ids (p.row k q[j]) := by
    intro v hv
    have m : orig v∈(DiskCovering.N26.Lower.Minimality.FoldChart.ids (p.row k q[j])).image orig :=
      (img j).symm ▸ eq ▸ (img i ▸ Finset.mem_image_of_mem orig hv)
    obtain ⟨w,hw,eq⟩ := Finset.mem_image.mp m
    exact bounded_injective D A hb b hk (low j hw) (low i hv) eq ▸ hw
  have injection : Function.Injective F := by
    intro i j eq
    have e := Finset.Subset.antisymm (contained eq) (contained eq.symm)
    have hi : i.val<(u.map DiskCovering.N26.Lower.Minimality.FoldChart.ids).length := by simp [u,i.isLt]
    have hj : j.val<(u.map DiskCovering.N26.Lower.Minimality.FoldChart.ids).length := by simp [u,j.isLt]
    exact Fin.ext (distinct.getElem_inj_iff.mp (show (u.map DiskCovering.N26.Lower.Minimality.FoldChart.ids)[i.val]'hi=(u.map DiskCovering.N26.Lower.Minimality.FoldChart.ids)[j.val]'hj by simpa [u] using e))
  refine ⟨p.reverse,arc,?_,site,?_,F,injection,?_⟩
  · have cc (i : Fin 15) : moving (finRotate 15 i)=D.boundary.next (moving i) :=
      arc_next D hb (first D A b) i
    cases rev : p.reverse with
    | false =>
      intro i
      change moving (DiskCovering.N26.Lower.Minimality.PhysicalChart.shift p.ownerOrigin p.reverse (finRotate 15 i))=
        D.boundary.next (moving (DiskCovering.N26.Lower.Minimality.PhysicalChart.shift p.ownerOrigin p.reverse i))
      have step := (DiskCovering.N26.Lower.Minimality.PhysicalChart.circular p.ownerOrigin false) i
      rw [rev,step,cc]
    | true =>
      intro i
      change D.boundary.next (moving (DiskCovering.N26.Lower.Minimality.PhysicalChart.shift p.ownerOrigin p.reverse (finRotate 15 i)))=
        moving (DiskCovering.N26.Lower.Minimality.PhysicalChart.shift p.ownerOrigin p.reverse i)
      have step := (DiskCovering.N26.Lower.Minimality.PhysicalChart.circular p.ownerOrigin true) i
      rw [rev,←cc,step]
  · intro i
    let j := DiskCovering.N26.Lower.Minimality.PhysicalChart.shift p.ownerOrigin p.reverse i
    have residue_eq : residue i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have idx : p.rename k i.val=j.val := by
      rw [PhysicalChart.Placement.rename,ite_eq_left i.isLt,residue_eq]
    change orig (p.rename k i.val)=D.boundary.owner (moving j)
    rw [idx]
    exact owner D A hb b j
  · intro j
    have sh := (row j).1
    have e := (row j).2
    cases rev : p.reverse with
    | false =>
      simp only [PhysicalChart.Placement.row,rev,Bool.false_eq_true,ite_false] at sh e
      change (F j).val={site q[j].a,site q[j].b,site q[j].c} at sh
      have ne := DiskCovering.N26.Lower.Minimality.FullRim.triple_ne (F j) sh
      exact oriented_of_edge D.normalizedCover false site q[j] (F j) ne.1 ne.2.1 ne.2.2
        (by rw [sh]; simp) e
    | true =>
      simp only [PhysicalChart.Placement.row,rev,ite_true] at sh e
      change (F j).val={site q[j].b,site q[j].a,site q[j].c} at sh
      have ne := DiskCovering.N26.Lower.Minimality.FullRim.triple_ne (F j) sh
      exact oriented_of_edge D.normalizedCover true site q[j] (F j) ne.1.symm ne.2.2 ne.2.1
        (by rw [sh]; simp) e

theorem excludes (hR : R≤workingUpper) (hm : D.m=26) (hk : A.rim.size≤10) (p : Placement) (q : Faces)
    (listed : q∈B15.Physical.Residual.B15Physical.physicalFaces) (ok : fits A.rim.size p (outside (fans D A hb full b)) q=true) : False :=
  B15.Physical.Residual.B15Physical.physical_excludes listed (chart D A hb b full hR hk p q ok) hm hb hR

end
end DiskCovering.N26.Lower.Minimality.FanTransport
