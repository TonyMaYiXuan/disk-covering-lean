module

public import DiskCovering.N26.Lower.Minimality.OriginalAreaLedger

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.CoreCode
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea
open DiskCovering.N26.Lower.Minimality.OriginalAreaLedger DiskCovering.N26.Lower.Minimality.PhysicalFans DiskCovering.N26.Lower.Residual Residual.FanTopology
open scoped Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary) (hb : D.B=15)

def shell : Finset (Fin D.m) := Finset.univ.image A.rim.vertex
def rest := originalBlock A.root \ shell D A

theorem partition : (rest D A).card+A.rim.size=(originalBlock A.root).card := by
  have h : shell D A⊆originalBlock A.root := by
    rw [shell,A.rim.vertex_image]
    exact Finset.inter_subset_left
  have count := Finset.card_sdiff_add_card_eq_card h
  have deck : (shell D A).card=A.rim.size := by rw [shell,Finset.card_image_of_injective _ A.rim.vertex.injective]; simp
  simpa only [rest,deck] using count

theorem rest_deep : rest D A=DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center := by
  ext x
  rw [rest,shell,A.rim.vertex_image]
  constructor
  · intro h
    obtain ⟨xQ,other⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_sdiff.mpr ⟨originalBlock_subset A.root xQ,fun xs => other (Finset.mem_inter.mpr ⟨xQ,xs⟩)⟩
  · intro h
    exact Finset.mem_sdiff.mpr ⟨A.deep h,fun hs => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hs).2⟩

def encode (v : Fin D.m) : Nat := if i : ∃ j,A.rim.vertex j=v then 15+i.choose.val else
  15+A.rim.size+(if h : v∈rest D A then ((rest D A).equivFin ⟨v,h⟩).val else 0)

def site (i : Nat) : Fin D.m := if i<15+A.rim.size then place D A hb i else
  if h : i-(15+A.rim.size)<(rest D A).card then ((rest D A).equivFin.symm ⟨i-(15+A.rim.size),h⟩).val else A.root.val

theorem site_shallow {i : Nat} (hi : i<15+A.rim.size) : site D A hb i=place D A hb i := by simp [site,hi]

theorem encoded {v : Fin D.m} (vq : v∈originalBlock A.root) :
    15≤encode D A v ∧ encode D A v<15+(originalBlock A.root).card ∧ site D A hb (encode D A v)=v := by
  have count := partition D A
  by_cases h : ∃ j,A.rim.vertex j=v
  · rw [encode,dite_eq_left h]
    have hi := h.choose.isLt
    refine ⟨by omega,by omega,?_⟩
    rw [site_shallow D A hb (by omega),place_shell,h.choose_spec]
  · have deep : v∈rest D A := Finset.mem_sdiff.mpr ⟨vq,fun hm => by
      obtain ⟨j,_,e⟩ := Finset.mem_image.mp hm
      exact h ⟨j,e⟩⟩
    let u := (rest D A).equivFin ⟨v,deep⟩
    rw [encode,dite_eq_right h,dite_eq_left deep]
    change 15≤15+A.rim.size+u.val ∧ _ ∧ _
    refine ⟨by omega,by have := u.isLt; omega,?_⟩
    have high : ¬15+A.rim.size+u.val<15+A.rim.size := by omega
    change site D A hb (15+A.rim.size+u.val)=v
    unfold site
    rw [ite_eq_right high,Nat.add_sub_cancel_left,dite_eq_left u.isLt]
    exact congrArg Subtype.val ((rest D A).equivFin.symm_apply_apply ⟨v,deep⟩)

theorem shallow_outside {i : Nat} (hi : i<15+A.rim.size) : place D A hb i∉rest D A := by
  intro mem
  by_cases own : i<15
  · have eq := place_owner D A hb ⟨i,own⟩
    exact (mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_sdiff.mp mem).1))
      (eq.symm ▸ D.boundary.owner_boundary _)
  · let j : Fin A.rim.size := ⟨i-15,by omega⟩
    have key : 15+j.val=i := by dsimp [j]; omega
    rw [←key,place_shell] at mem
    exact (Finset.mem_sdiff.mp mem).2 (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)

theorem site_injective {i j : Nat} (hi : i<15+(originalBlock A.root).card)
    (hj : j<15+(originalBlock A.root).card) (eq : site D A hb i=site D A hb j) : i=j := by
  have count := partition D A
  have deep {i : Nat} (b : i<15+(originalBlock A.root).card) (l : ¬i<15+A.rim.size) :
      site D A hb i=((rest D A).equivFin.symm ⟨i-(15+A.rim.size),by omega⟩).val := by
    simp [site,l,show i-(15+A.rim.size)<(rest D A).card by omega]
  by_cases si : i<15+A.rim.size <;> by_cases sj : j<15+A.rim.size
  · rw [site_shallow D A hb si,site_shallow D A hb sj] at eq
    exact place_injective D A hb si sj eq
  · rw [site_shallow D A hb si,deep hj sj] at eq
    exact (shallow_outside D A hb si (eq.symm ▸ (Equiv.symm (rest D A).equivFin _).prop)).elim
  · rw [deep hi si,site_shallow D A hb sj] at eq
    exact (shallow_outside D A hb sj (eq ▸ (Equiv.symm (rest D A).equivFin _).prop)).elim
  · rw [deep hi si,deep hj sj] at eq
    have same := (rest D A).equivFin.symm.injective (Subtype.ext eq)
    have n := congrArg Fin.val same
    change i-(15+A.rim.size)=j-(15+A.rim.size) at n
    omega

def form (f : D.Face) : Face :=
  let t := positiveTriangle f
  ⟨encode D A t.a,encode D A t.b,encode D A t.c⟩

def faces := (DiskCovering.N26.Lower.Combinatorics.FiniteLabels.members (core D A)).map (form D A)

theorem length : (faces D A).length=(core D A).card := by simp [faces,DiskCovering.N26.Lower.Combinatorics.FiniteLabels.members]

theorem decode (f : D.Face) (hf : f∈core D A) :
    let t := form D A f
    f.val={(site D A hb t.a),(site D A hb t.b),(site D A hb t.c)} ∧
    (site D A hb t.a,site D A hb t.b)∈directedEdges (positiveTriangle f) := by
  let t := positiveTriangle f
  have vertices : t.vertices=f.val := positiveTriangle_vertices _
  have inside : t.vertices⊆originalBlock A.root := vertices.symm ▸ (Finset.mem_filter.mp hf).2
  have a := (encoded D A hb (inside (show t.a∈t.vertices by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]))).2.2
  have b := (encoded D A hb (inside (show t.b∈t.vertices by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]))).2.2
  have c := (encoded D A hb (inside (show t.c∈t.vertices by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]))).2.2
  change f.val={site D A hb (encode D A t.a),site D A hb (encode D A t.b),site D A hb (encode D A t.c)} ∧
    (site D A hb (encode D A t.a),site D A hb (encode D A t.b))∈directedEdges t
  rw [a,b,c]
  exact ⟨vertices.symm,by simp [directedEdges]⟩

include hb in
theorem nodup : ((faces D A).map DiskCovering.N26.Lower.Minimality.FoldChart.ids).Nodup := by
  let F := fun f : ↥(core D A) => DiskCovering.N26.Lower.Minimality.FoldChart.ids (form D A f.val)
  have im (f : ↥(core D A)) : (F f).image (site D A hb)=f.val.val := by
    rw [(decode D A hb f.val f.prop).1]
    simp [F,DiskCovering.N26.Lower.Minimality.FoldChart.ids]
  have inj : Function.Injective F := fun f g eq => Subtype.ext (Subtype.ext ((im f).symm.trans ((congrArg (Finset.image (site D A hb)) eq).trans (im g))))
  have recur (ls : List D.Face) (nd : ls.Nodup) (sub : ∀ f∈ls, f∈core D A) :
      (ls.map (fun f => DiskCovering.N26.Lower.Minimality.FoldChart.ids (form D A f))).Nodup := by
    induction ls with
    | nil => simp
    | cons f tail ih =>
      obtain ⟨neq,nodup⟩ := List.nodup_cons.mp nd
      rw [List.map_cons,List.nodup_cons]
      constructor
      · intro mem
        obtain ⟨g,hg,same⟩ := List.mem_map.mp mem
        have eq : g=f := congrArg Subtype.val (inj (show F ⟨g,sub g (.tail _ hg)⟩=F ⟨f,sub f (.head _)⟩ from same))
        exact neq (eq ▸ hg)
      · exact ih nodup (fun x hx => sub x (.tail _ hx))
  simpa only [faces,List.map_map,Function.comp_def] using
    recur (DiskCovering.N26.Lower.Combinatorics.FiniteLabels.members (core D A)) (DiskCovering.N26.Lower.Combinatorics.FiniteLabels.nodup_members _) (fun _ mem => DiskCovering.N26.Lower.Combinatorics.FiniteLabels.mem_members.mp mem)

theorem all_inside {f : Face} (hf : f∈faces D A) : trueRow D (site D A hb) f := by
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  exact ⟨g,decode D A hb g (DiskCovering.N26.Lower.Combinatorics.FiniteLabels.mem_members.mp hg)⟩

/- One root-wide code covers both possible nine-shell deep counts and the
single deep ten-shell case. All labels below 15 are reserved for owners. -/
include hb in
theorem counts (hm : D.m=26) (hsize : A.rim.size=9 ∨ A.rim.size=10) :
    (15+(originalBlock A.root).card≤26) ∧
    (faces D A).length=2*(rest D A).card+A.rim.size-2 ∧
    (rest D A).card=if A.rim.size=10 then 1 else if originalBlock A.root=interiorSites D.center then 2 else 1 := by
  have part := partition D A
  have total := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  change D.B+(interiorSites D.center).card=D.m at total
  have bound := Finset.card_le_card (originalBlock_subset A.root)
  have c := core_euler D A
  refine ⟨by omega,by rw [length]; omega,?_⟩
  rcases hsize with nine|ten
  · rw [ite_eq_right (by omega : A.rim.size≠10)]
    rcases DiskCovering.N26.Lower.Minimality.NineRings.block_cases D A hb hm nine with ⟨full,_⟩|⟨_,_,size,_⟩
    · rw [ite_eq_left full]
      have countEq : (originalBlock A.root).card=(interiorSites D.center).card :=
        congrArg Finset.card full
      omega
    · rw [ite_eq_right (by intro f; rw [f] at size; omega)]; omega
  · have full := (ten_core_card D A hm hb ten).1
    have countEq : (originalBlock A.root).card=(interiorSites D.center).card :=
      congrArg Finset.card full
    rw [ite_eq_left ten]
    omega

end
end DiskCovering.N26.Lower.Minimality.CoreCode
