module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTwoOutside
public import DiskCovering.N30.Lower.B17.Rings.FourStep.FourStepRim

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineFourCaps
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.Outer.SeventeenProfile Classification.BoundaryFacePrices
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

private theorem closed {i : Fin D.B} {k : ℕ} {j : Fin D.B} (h : j∈steps D i (k+1)) :
    j∈steps D i k ∨ j=path D i k := by
  obtain ⟨t,ht,eq⟩:=Finset.mem_image.mp h
  have lim:=Finset.mem_range.mp ht
  by_cases last:t=k
  · exact Or.inr (last ▸ eq.symm)
  · exact Or.inl (Finset.mem_image.mpr ⟨t,Finset.mem_range.mpr (by omega),eq⟩)

def inner {i : Fin D.B} {k : ℕ} (C : Bridge D i (path D i k)) := insert C.middle (insideSites D C)

/-- If the selected inner sites and the half-open owner arcs are disjoint, a common triangle
could use at most the two terminal boundary owners. -/
theorem separate {i j : Fin D.B} {k l : ℕ} (C : Bridge D i (path D i k)) (Q : Bridge D j (path D j l))
    (edges : Disjoint (steps D i k) (steps D j l)) (centers : Disjoint (inner D C) (inner D Q)) :
    Disjoint (capFaces D C) (capFaces D Q) := by
  apply Finset.disjoint_left.mpr
  intro f fc fq
  have sub : f.val⊆{O D (path D i k),O D (path D j l)}:=by
    intro y inF
    by_cases yI:y∈D.interiorSites
    · have belongs {s : Fin D.B} {m : ℕ} {P : Bridge D s (path D s m)}
          (inP : f∈capFaces D P) : y∈inner D P:=by
        by_cases mid:y=P.middle
        · exact mid.symm ▸ Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨yI,mid,f,inP,inF⟩)
      exact False.elim (Finset.disjoint_left.mp centers (belongs fc) (belongs fq))
    have own : y∈unitBoundaryCells D.center:=by by_contra no;exact yI (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr no)
    obtain ⟨t,eq⟩:=(D.boundary.owner_range _).mp own
    have left:=closed D (owner_on_closed_arc D C fc (eq.symm ▸ inF))
    have right:=closed D (owner_on_closed_arc D Q fq (eq.symm ▸ inF))
    rcases left with e|e
    · rcases right with g|g
      · exact False.elim (Finset.disjoint_left.mp edges e g)
      · rw [←eq,g];simp
    · rw [←eq,e];simp
  have cnt:=Finset.card_le_card sub
  have two : ({O D (path D i k),O D (path D j l)}:Finset _).card≤2:=Finset.card_le_two
  have f3:=f.card
  omega

/-- Simultaneously pay the two occupied spans with the same 32-face comparison. At (3,4)
the complement has at most 32 faces. At (4,4) one less exterior edge pays one extra face. -/
theorem conflict {i j : Fin D.B} {k : ℕ} (C : Bridge D i (path D i k)) (Q : Bridge D j (path D j 4))
    (kind : k=3 ∨ k=4) (hb : D.B=17) (hn : D.m≤30) (hu : D.rho<upperRadius)
    (edges : Disjoint (steps D i k) (steps D j 4)) (faces : Disjoint (capFaces D C) (capFaces D Q))
    (occupied : k=3→(insideSites D C).Nonempty) : False := by
  let E:=outsidePair D i j k 4
  let F:=(Finset.univ:Finset D.Face)\(capFaces D C∪capFaces D Q)
  have ec : E.card=13-k:=by
    dsimp only [E,outsidePair]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
      Finset.card_union_of_disjoint edges,steps_card D i (by omega),steps_card D j (by omega),hb]
    omega
  have cc:=span_le_cap_faces D (by omega) (by omega) C
  have qc:=span_le_cap_faces D (by decide) (by omega) Q
  have pos : k=3→k+2≤(capFaces D C).card:=by intro k3;obtain ⟨x,xin⟩:=occupied k3;exact one_inside_count D (by omega) (by omega) C xin
  have full:=(diagram_faces D).2
  have allF : Fintype.card D.Face=D.faces.card:=Fintype.card_coe _
  have card : F.card+(capFaces D C).card+(capFaces D Q).card=Fintype.card D.Face:=by
    have sum:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (capFaces D C∪capFaces D Q))
    rw [Finset.card_union_of_disjoint faces,Finset.card_univ] at sum
    simpa only [F,Nat.add_assoc] using sum
  have bounds : (k=3 ∧ F.card≤32) ∨ (k=4 ∧ F.card≤33):=by omega
  have paid:=double_floor D C Q ⟨by omega,by omega⟩ ⟨by omega,by decide⟩ edges hu
  change 32*(Classification.AngleSupport.charge:ℝ)+(10-(E.card:ℝ))*0.2479< _ at paid
  have opposite:=Finset.sum_sdiff (Finset.subset_univ (capFaces D C∪capFaces D Q)) (f:=faceFlux D)
  rw [Finset.sum_union faces,full_flux D] at opposite
  have ccFlux:=cap_area D (by omega) (by omega) C
  have qcFlux:=cap_area D (by decide) (by omega) Q
  change (∑f∈capFaces D C,faceFlux D f)=_ at ccFlux
  change (∑f∈capFaces D Q,faceFlux D f)=_ at qcFlux
  rw [ccFlux,qcFlux] at opposite
  change (∑f∈F,faceFlux D f)+_=_ at opposite
  have edgesum:=Finset.sum_sdiff (Finset.subset_univ (steps D i k∪steps D j 4)) (f:=edgeCross D)
  rw [Finset.sum_union edges,arc_cross_sum D (by omega : k≤D.B),arc_cross_sum D (by omega : 4≤D.B)] at edgesum
  change (∑v∈E,edgeCross D v)+_=_ at edgesum
  have limit:=Finset.sum_le_sum (s:=F) (fun f _=>face_le D hu f)
  simp only [Finset.sum_const,nsmul_eq_mul] at limit
  rcases bounds with ⟨k3,f32⟩|⟨k4,f33⟩
  · rw [ec,show 13-k=10 by rw [k3]] at paid
    norm_num at paid
    have h:=mul_le_mul_of_nonneg_right (show (F.card:ℝ)≤32 by exact_mod_cast f32)
      (by norm_num [Classification.AngleSupport.charge,upperRadiusQ] : 0≤(Classification.AngleSupport.charge:ℝ))
    linarith only [paid,opposite,edgesum,limit,h]
  · rw [ec,show 13-k=9 by rw [k4]] at paid
    norm_num at paid
    have h:=mul_le_mul_of_nonneg_right (show (F.card:ℝ)≤33 by exact_mod_cast f33)
      (by norm_num [Classification.AngleSupport.charge,upperRadiusQ] : 0≤(Classification.AngleSupport.charge:ℝ))
    have saved : (Classification.AngleSupport.charge:ℝ)<0.2479:=by norm_num [Classification.AngleSupport.charge,upperRadiusQ]
    linarith only [paid,opposite,edgesum,limit,h,saved]

/-- A pure ear whose two original edges lie outside the cap's half-open owner arc is
an outside face. At least one of its two different starts would otherwise lie strictly inside. -/
theorem outside_of_arc {i j : Fin D.B} {k : ℕ} (C : Bridge D i (path D i k)) {f : D.Face}
    (_ear : Ear D f j) (dis : Disjoint (steps D i k) (steps D j 2)) : face D j∈outsideFaces D C := by
  apply Finset.mem_sdiff.mpr;refine ⟨Finset.mem_univ _,?_⟩;intro inside
  have hs (t : Fin D.B) (on : t∈steps D j 2) (inE : O D t∈(face D j).val) :
      t=path D i k:= (closed D (owner_on_closed_arc D C inside inE)).resolve_left
        (fun hit=>Finset.disjoint_left.mp dis hit on)
  have a:=hs j (Finset.mem_image.mpr ⟨0,by decide,rfl⟩) (boundary_labels D j).1
  have b:=hs (N D j) (Finset.mem_image.mpr ⟨1,by decide,path_step D j 0⟩) (boundary_labels D j).2.1
  exact (boundary_labels D j).2.2 (congrArg (O D) (a.trans b.symm))

variable {p x : Fin D.m} (L : PhysicalLeaf D p x) (V : DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRoles.Roles D (p:=p) (x:=x))
abbrev total := V.l+V.q+V.r

def full : Bridge D V.a (path D V.a (total D V)) :=
  ⟨p,L.parent_mem,((V.parentAt _).mpr ⟨0,Nat.zero_le _,rfl,Or.inl (Nat.zero_le _)⟩).symm,
    (V.parentAt _).mpr ⟨_,le_rfl,rfl,Or.inr (Nat.le_add_right _ _)⟩⟩

theorem occupied (hb : D.B=17) : x∈insideSites D (full D L V) := by
  obtain ⟨s,pos,lim,leg⟩:=V.intermediate
  obtain ⟨f,xf,of'⟩:=neighbor_has_face D.normalizedCover (Finset.mem_sdiff.mp L.leaf_mem).2 (mem_neighbors.mpr leg)
  have small:=V.small
  have inCap:=closed_arc_star D (full D L V) (by change V.l+V.q+V.r<D.B;omega)
    (t:=V.l+s) (by omega) (by change V.l+s<V.l+V.q+V.r;omega) f of'
  exact Finset.mem_filter.mpr ⟨L.leaf_mem,L.spoke.1.symm,f,inCap,xf⟩

include L in
theorem parent_ears (hb : D.B=17) (hn : D.m≤30) (hu : D.rho<upperRadius) {u v : Fin D.B} {f g : D.Face}
    (one : Ear D f u) (two : Ear D g v) (a : Disjoint (steps D V.a (total D V)) (steps D u 2))
    (b : Disjoint (steps D V.a (total D V)) (steps D v 2)) : face D u=face D v := by
  let C:=full D L V
  have k : total D V=2 ∨ total D V=3:=by
    have h:=V.small;have q:=V.leafSpan;unfold total;omega
  exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTwoOutside.at_most_one D C k hb hn hu ⟨x,occupied D L V hb⟩
    (outside_of_arc D C one a) (outside_of_arc D C two b) one.pure two.pure

theorem empty_four {j : Fin D.B} (Q : Bridge D j (path D j 4)) (hb : D.B=17) (hn : D.m≤30)
    (hu : D.rho<upperRadius) : inner D Q={Q.middle} := by
  have count:=(large_cap_counts D (l:=D.B-4) (by omega) (by decide) ⟨by omega,by omega⟩ hn Q hu).2.1 rfl
  simp [inner,Finset.card_eq_zero.mp count]

include L in
theorem parent_three_four {j : Fin D.B} (Q : Bridge D j (path D j 4)) (hb : D.B=17)
    (hn : D.m≤30) (hu : D.rho<upperRadius) (m : total D V=3) (sp : Q.middle≠p) (sx : Q.middle≠x)
    (apart : Disjoint (steps D V.a (total D V)) (steps D j 4)) : False := by
  let P:=full D L V
  have paid:=(large_cap_counts D (l:=D.B-total D V) (by omega) (by omega) ⟨by omega,by omega⟩ hn P hu).2.2.1 m
  have hit:=occupied D L V hb
  have only : insideSites D P={x}:=by
    ext y;exact ⟨fun hy=>Finset.mem_singleton.mpr (Finset.card_le_one_iff.mp paid hy hit),
      fun hy=>Finset.mem_singleton.mp hy ▸ hit⟩
  have dis : Disjoint (inner D P) (inner D Q):=by
    rw [empty_four D Q hb hn hu]
    change Disjoint (insert p (insideSites D P)) _
    rw [only];simp [sp,sx]
  exact conflict D P Q (Or.inl m) hb hn hu apart (separate D P Q apart dis) (fun _=>⟨_,hit⟩)

theorem two_four {i j : Fin D.B} (C : Bridge D i (path D i 4)) (Q : Bridge D j (path D j 4))
    (hb : D.B=17) (hn : D.m≤30) (hu : D.rho<upperRadius) (ne : C.middle≠Q.middle)
    (apart : Disjoint (steps D i 4) (steps D j 4)) : False := by
  have faces:= separate D C Q apart (by rw [empty_four D C hb hn hu,empty_four D Q hb hn hu];simp [ne])
  exact conflict D C Q (Or.inr rfl) hb hn hu apart faces (fun h=>by cases h)

theorem four_ear {i j : Fin D.B} (C : Bridge D i (path D i 4)) (f : D.Face) (ear : Ear D f j)
    (hb : D.B=17) (hn : D.m≤30) (hu : D.rho<upperRadius) (apart : Disjoint (steps D i 4) (steps D j 2)) :
    False := Rings.FourStep.ear_outside D C ear (outside_of_arc D C ear apart) hb hn hu

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineFourCaps
