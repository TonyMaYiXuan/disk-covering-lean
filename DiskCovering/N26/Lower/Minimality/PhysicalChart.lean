module

public import DiskCovering.N26.Lower.Minimality.PhysicalFans
meta import DiskCovering.N26.Lower.Minimality.PhysicalFans

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.PhysicalChart
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Classification.ActualCentral
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N26.Lower.Minimality.LocalStars DiskCovering.N26.Lower.Minimality.OwnerCuts DiskCovering.N26.Lower.Minimality.PhysicalFans
open DiskCovering.N26.Lower.Residual Residual.FanTopology
open scoped Classical
noncomputable section

def residue (x : ℕ) : Fin 15 := ⟨x%15,by omega⟩

def shift (s : Fin 15) (rev : Bool) (a : Fin 15) : Fin 15 :=
  residue (if rev then s.val+15-a.val else s.val+a.val)

def undo (s : Fin 15) (rev : Bool) (a : Fin 15) : Fin 15 :=
  residue (if rev then s.val+15-a.val else a.val+15-s.val)

theorem inverse : ∀ (s : Fin 15) (rev : Bool), (∀ a,undo s rev (shift s rev a)=a) ∧
    (∀ a,shift s rev (undo s rev a)=a) := by native_decide

theorem circular : ∀ (s : Fin 15) (rev : Bool), if rev then
    ∀ a,finRotate 15 (shift s rev (finRotate 15 a))=shift s rev a else
    ∀ a,shift s rev (finRotate 15 a)=finRotate 15 (shift s rev a) := by native_decide

def ownerEquiv (s : Fin 15) (rev : Bool) : Fin 15 ≃ Fin 15 :=
  ⟨shift s rev,undo s rev,(inverse s rev).1,(inverse s rev).2⟩

structure Placement where
  ownerOrigin : Fin 15
  shellOrigin : ℕ
  reverse : Bool

def Placement.rename (p : Placement) (k j : ℕ) : ℕ :=
  if j<15 then (shift p.ownerOrigin p.reverse (residue j)).val else
    15 + (if p.reverse then p.shellOrigin+k-(j-15)%k else p.shellOrigin+j-15)%k

def Placement.row (p : Placement) (k : ℕ) (t : Face) : Face :=
  let v := p.rename k
  if p.reverse then ⟨v t.b,v t.a,v t.c⟩ else ⟨v t.a,v t.b,v t.c⟩

/-- Check bounded physical triples and their distinctness after the
actual dihedral placement. Each paid face is then an original face. -/
def fits (k : ℕ) (p : Placement) (available query : Faces) : Bool :=
  let placed := query.map (p.row k)
  DiskCovering.N26.Lower.Minimality.FoldChart.checked (15+k) placed && placed.all (covered available)

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary) (hb : D.B=15)
  (full : originalBlock A.root=interiorSites D.center)

def physical (hR : R≤workingUpper) (p : Placement) (q : Faces) (ok : fits A.rim.size p (rows D A hb full) q=true) :
    { t : B15.Physical.Residual.B15Physical.Chart D q // t.reverse=p.reverse ∧ t.site=place D A hb ∘ p.rename A.rim.size } := by
  let k := A.rim.size
  let orig := place D A hb
  let site := orig ∘ p.rename k
  let arc := (ownerEquiv p.ownerOrigin p.reverse).trans (finCongr hb.symm)
  let u := q.map (p.row k)
  obtain ⟨checks,seen⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨nds,bounds⟩ := Bool.and_eq_true_iff.mp checks
  have distinct : (u.map DiskCovering.N26.Lower.Minimality.FoldChart.ids).Nodup := of_decide_eq_true nds
  have ij (j : Fin q.length) : p.row k q[j]∈u := List.mem_map.mpr ⟨q[j],List.getElem_mem j.isLt,rfl⟩
  have actual (j : Fin q.length) : trueRow D orig (p.row k q[j]) :=
    covered_sound D A hb full hR (List.all_eq_true.mp seen _ (ij j))
  let F := fun j : Fin q.length => (actual j).choose
  have shp (j : Fin q.length) :
      (F j).val={orig (p.row k q[j]).a,orig (p.row k q[j]).b,orig (p.row k q[j]).c} ∧
        (orig (p.row k q[j]).a,orig (p.row k q[j]).b)∈
          DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (F j)) :=
    (actual j).choose_spec
  have shape (j : Fin q.length) : (DiskCovering.N26.Lower.Minimality.FoldChart.ids (p.row k q[j])).image orig=(F j).val := by
    rw [(shp j).1]; simp [DiskCovering.N26.Lower.Minimality.FoldChart.ids]
  have injF : Function.Injective F := by
    have bound (j : Fin q.length) {v : ℕ} (mem : v∈DiskCovering.N26.Lower.Minimality.FoldChart.ids (p.row k q[j])) : v<15+k := by
      obtain ⟨a,b,c⟩ := of_decide_eq_true (List.all_eq_true.mp bounds _ (ij j))
      simp only [DiskCovering.N26.Lower.Minimality.FoldChart.ids,Finset.mem_insert,Finset.mem_singleton] at mem
      rcases mem with rfl|rfl|rfl <;> assumption
    have contain (i j : Fin q.length) (e : F i=F j) :
        DiskCovering.N26.Lower.Minimality.FoldChart.ids (p.row k q[i])⊆DiskCovering.N26.Lower.Minimality.FoldChart.ids (p.row k q[j]) := by
      intro v hv
      have m : orig v∈(DiskCovering.N26.Lower.Minimality.FoldChart.ids (p.row k q[j])).image orig :=
        (shape j).symm ▸ e ▸ (shape i ▸ Finset.mem_image_of_mem orig hv)
      obtain ⟨w,hw,hv'⟩ := Finset.mem_image.mp m
      exact place_injective D A hb (bound j hw) (bound i hv) hv' ▸ hw
    intro i j e
    have eq := Finset.Subset.antisymm (contain i j e) (contain j i e.symm)
    have hi : i.val<(u.map DiskCovering.N26.Lower.Minimality.FoldChart.ids).length := by simp [u]
    have hj : j.val<(u.map DiskCovering.N26.Lower.Minimality.FoldChart.ids).length := by simp [u]
    have same : (u.map DiskCovering.N26.Lower.Minimality.FoldChart.ids)[i.val]'hi=(u.map DiskCovering.N26.Lower.Minimality.FoldChart.ids)[j.val]'hj := by simpa [u] using eq
    exact Fin.ext (distinct.getElem_inj_iff.mp same)
  refine ⟨⟨p.reverse,arc,?_,site,?_,F,injF,?_⟩,rfl,rfl⟩
  · cases rev : p.reverse with
    | false =>
      intro i
      change finCongr hb.symm (shift p.ownerOrigin p.reverse (finRotate 15 i))=
        D.boundary.next (finCongr hb.symm (shift p.ownerOrigin p.reverse i))
      have step : shift p.ownerOrigin false (finRotate 15 i)=finRotate 15 (shift p.ownerOrigin false i) :=
        (circular p.ownerOrigin false) i
      rw [rev,step,DiskCovering.N26.Lower.Minimality.OwnerCuts.next D hb]
    | true =>
      intro i
      change D.boundary.next (finCongr hb.symm (shift p.ownerOrigin p.reverse (finRotate 15 i)))=
        finCongr hb.symm (shift p.ownerOrigin p.reverse i)
      have step : finRotate 15 (shift p.ownerOrigin true (finRotate 15 i))=shift p.ownerOrigin true i :=
        (circular p.ownerOrigin true) i
      rw [rev,←DiskCovering.N26.Lower.Minimality.OwnerCuts.next D hb,step]
  · intro i
    change place D A hb (p.rename k i.val)=_
    have h : residue i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [Placement.rename,ite_eq_left i.isLt,h]
    exact place_owner D A hb (shift p.ownerOrigin p.reverse i)
  · intro j
    have sh := (shp j).1
    have edge := (shp j).2
    cases rev : p.reverse with
    | false =>
      simp only [Placement.row,rev,Bool.false_eq_true,ite_false] at sh edge
      change (F j).val={site q[j].a,site q[j].b,site q[j].c} at sh
      have diff := DiskCovering.N26.Lower.Minimality.FullRim.triple_ne (F j) sh
      exact oriented_of_edge D.normalizedCover false site q[j] (F j) diff.1 diff.2.1 diff.2.2
        (by rw [sh]; simp) edge
    | true =>
      simp only [Placement.row,rev,ite_true] at sh edge
      change (F j).val={site q[j].b,site q[j].a,site q[j].c} at sh
      have diff := DiskCovering.N26.Lower.Minimality.FullRim.triple_ne (F j) sh
      exact oriented_of_edge D.normalizedCover true site q[j] (F j) diff.1.symm diff.2.2 diff.2.1
        (by rw [sh]; simp) edge

def chart (hR : R≤workingUpper) (p : Placement) (q : Faces) (ok : fits A.rim.size p (rows D A hb full) q=true) :
    B15.Physical.Residual.B15Physical.Chart D q := (physical D A hb full hR p q ok).val

theorem chart_labels (hR : R≤workingUpper) (p : Placement) (q : Faces) (ok : fits A.rim.size p (rows D A hb full) q=true) :
    (chart D A hb full hR p q ok).reverse=p.reverse ∧
    (chart D A hb full hR p q ok).site=place D A hb ∘ p.rename A.rim.size :=
  (physical D A hb full hR p q ok).prop

theorem excludes (hR : R≤workingUpper) (hm : D.m=26) (p : Placement) (q : Faces)
    (listed : q∈B15.Physical.Residual.B15Physical.physicalFaces) (ok : fits A.rim.size p (rows D A hb full) q=true) : False :=
  B15.Physical.Residual.B15Physical.physical_excludes listed (chart D A hb full hR p q ok) hm hb hR

end
end DiskCovering.N26.Lower.Minimality.PhysicalChart
