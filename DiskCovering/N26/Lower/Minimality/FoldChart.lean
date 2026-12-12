module

public import DiskCovering.N26.Lower.Minimality.LocalStars
meta import DiskCovering.N26.Lower.Minimality.LocalStars

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.FoldChart
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Classification.ActualCentral
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N26.Lower.Minimality.LocalStars DiskCovering.N26.Lower.Residual Residual.FanTopology DiskCovering.N26.Lower.Minimality.RimSelection
open scoped Classical
noncomputable section

def ids (f : Face) : Finset ℕ := {f.a,f.b,f.c}

def checked (k : ℕ) (t : Faces) : Bool :=
  decide (t.map ids).Nodup && t.all (fun f => decide (f.a<k ∧ f.b<k ∧ f.c<k))

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R)

def org (hb : D.B=14) (b : Fin D.B) (j : ℕ) : Fin D.m :=
  D.boundary.owner (DiskCovering.N26.Lower.Minimality.FullRim.ownerArc D.boundary hb b (idx14 j))

theorem org_eq (hb : D.B=14) (b : Fin D.B) (j : ℕ) :
    org D hb b j=D.boundary.owner (D.boundary.next^[j] b) := by
  rw [org,idx14,DiskCovering.N26.Lower.Minimality.FullRim.ownerArc_mod]

def site (hb : D.B=14) (b : Fin D.B) (other : List (Fin D.m)) (j : ℕ) : Fin D.m :=
  if j<14 then org D hb b j else other[j-14]?.getD (org D hb b 0)

private theorem original_owner {hb : D.B=14} {b : Fin D.B} {j : ℕ} : org D hb b j∈unitBoundaryCells D.center :=
  (D.owner_iff _).2 ⟨_,rfl⟩

theorem within_injective (hb : D.B=14) (b : Fin D.B) (other : List (Fin D.m))
    (nd : other.Nodup) (inner : ∀ x∈other,x∈interiorSites D.center) {j k : ℕ}
    (hj : j<14+other.length) (hk : k<14+other.length)
    (e : site D hb b other j=site D hb b other k) : j=k := by
  by_cases a : j<14 <;> by_cases q : k<14
  · have hh := D.boundary.owner_injective (show org D hb b j=org D hb b k by simpa [site,a,q] using e)
    have h2 := (DiskCovering.N26.Lower.Minimality.FullRim.ownerArc D.boundary hb b).injective hh
    simpa [idx14,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt q] using congrArg Fin.val h2
  · have hit : k-14<other.length := by omega
    have hh : org D hb b j=other[k-14] := by simpa [site,a,q,List.getElem?_eq_getElem hit] using e
    exact (mem_interiorSites.mp (inner _ (List.getElem_mem hit)) (hh ▸ original_owner D)).elim
  · have hit : j-14<other.length := by omega
    have hh : org D hb b k=other[j-14] := by simpa [site,a,q,List.getElem?_eq_getElem hit] using e.symm
    exact (mem_interiorSites.mp (inner _ (List.getElem_mem hit)) (hh ▸ original_owner D)).elim
  · have hi : j-14<other.length := by omega
    have hl : k-14<other.length := by omega
    have he : other[j-14]=other[k-14] := by simpa [site,a,q,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hl] using e
    have eq := nd.getElem_inj_iff.mp he
    omega

/-- Actual physical face existence suffices on bounded injective site labels.
Distinctness of the true faces follows from the checked unordered triples. -/
def chart (A : Frame D.center D.rho D.boundary) (hb : D.B=14) (b : Fin D.B) (other : List (Fin D.m))
    (nd : other.Nodup) (inner : ∀ x∈other,x∈interiorSites D.center) (t : Faces)
    (ck : checked (14+other.length) t=true)
    (real : ∀ f∈t,TrueFace D (site D hb b other f.a) (site D hb b other f.b) (site D hb b other f.c)) : Chart D t := by
  let s := site D hb b other
  let arc := DiskCovering.N26.Lower.Minimality.FullRim.ownerArc D.boundary hb b
  let F := fun j : Fin t.length => (real _ (List.getElem_mem j.isLt)).choose
  have rows (j : Fin t.length) : (F j).val={s t[j].a,s t[j].b,s t[j].c} ∧
      (s t[j].a,s t[j].b)∈DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (F j)) :=
    (real _ (List.getElem_mem j.isLt)).choose_spec
  obtain ⟨ndraw,sizes⟩ := Bool.and_eq_true_iff.mp ck
  have ndids : (t.map ids).Nodup := of_decide_eq_true ndraw
  have bound {j : Fin t.length} {a : ℕ} (ha : a∈ids t[j]) : a<14+other.length := by
    obtain ⟨a₀,a₁,a₂⟩ := of_decide_eq_true (List.all_eq_true.mp sizes _ (List.getElem_mem j.isLt))
    simp only [ids,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> assumption
  refine ⟨false,arc,DiskCovering.N26.Lower.Minimality.FullRim.ownerArc_next _ _ _,s,?_,F,?_,?_⟩
  · intro i
    simp [s,site,org,arc,i.isLt,idx14,Nat.mod_eq_of_lt i.isLt]
  · intro j k eq
    have image (q : Fin t.length) : (ids t[q]).image s=(F q).val := by
      rw [(rows q).1]; simp [ids]
    have mon {i l : Fin t.length} (e : F i=F l) : ids t[i]⊆ids t[l] := by
      intro a ha
      have m : s a∈(ids t[l]).image s := (image l).symm ▸ e ▸ (image i ▸ Finset.mem_image_of_mem s ha)
      obtain ⟨z,hz,hza⟩ := Finset.mem_image.mp m
      exact within_injective D hb b other nd inner (bound hz) (bound ha) hza ▸ hz
    have H := Finset.Subset.antisymm (mon eq) (mon eq.symm)
    have hj : j.val<(t.map ids).length := by simp
    have hk : k.val<(t.map ids).length := by simp
    have he : (t.map ids)[j.val]'hj=(t.map ids)[k.val]'hk := by simpa using H
    exact Fin.ext (ndids.getElem_inj_iff.mp he)
  · intro j
    exact DiskCovering.N26.Lower.Minimality.FullRim.from_three A _ s _ (rows j).1 (Or.inl (rows j).2)

def chain : Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,3,14⟩]
def leaf : Faces := [⟨0,15,14⟩,⟨0,1,15⟩,⟨1,2,15⟩,⟨2,14,15⟩]

private theorem chain_ok : checked 15 chain=true ∧ chain=B14.Residual.Block000.physicalFaces := by native_decide
private theorem leaf_ok : checked 16 leaf=true ∧ leaf=B14.Residual.Block058.physicalFaces := by native_decide

theorem chain_false (A : Frame D.center D.rho D.boundary) (hR : R≤workingUpper) (hb : D.B=14)
    (hm : D.m=26) (b : Fin D.B) {z : Fin D.m} (zI : z∈interiorSites D.center)
    (h0 : TrueFace D (org D hb b 0) (org D hb b 1) z)
    (h1 : TrueFace D (org D hb b 1) (org D hb b 2) z)
    (h2 : TrueFace D (org D hb b 2) (org D hb b 3) z) : False := by
  apply B14.Residual.Block000.excludes (hm:=hm) (hb:=hb) (cap:=hR)
  rw [←chain_ok.2]
  apply Residual.FanTopology.Chart.realization
  apply chart D A hb b [z] (by simp) (by simpa using zI) chain chain_ok.1
  intro f hf
  simp only [chain,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · simpa [site] using h0
  · simpa [site] using h1
  · simpa [site] using h2

theorem leaf_false (A : Frame D.center D.rho D.boundary) (hR : R≤workingUpper) (hb : D.B=14)
    (hm : D.m=26) (b : Fin D.B) {p x : Fin D.m} (pI : p∈interiorSites D.center) (xI : x∈interiorSites D.center)
    (px : p≠x) (h0 : TrueFace D (org D hb b 0) x p)
    (h1 : TrueFace D (org D hb b 0) (org D hb b 1) x)
    (h2 : TrueFace D (org D hb b 1) (org D hb b 2) x)
    (h3 : TrueFace D (org D hb b 2) p x) : False := by
  apply B14.Residual.Block058.excludes (hm:=hm) (hb:=hb) (cap:=hR)
  rw [←leaf_ok.2]
  apply Residual.FanTopology.Chart.realization
  apply chart D A hb b [p,x] (by simp [px]) (by simpa using And.intro pI xI) leaf leaf_ok.1
  intro f hf
  simp only [leaf,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · simpa [site] using h0
  · simpa [site] using h1
  · simpa [site] using h2
  · simpa [site] using h3

end
end DiskCovering.N26.Lower.Minimality.FoldChart
