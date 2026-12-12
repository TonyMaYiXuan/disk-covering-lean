module

public import DiskCovering.N30.Lower.Classification.ThreeEdge.Topology
public import DiskCovering.N30.Lower.Classification.ShortCapsLeaf

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ThreeEdge
open Root (radius_lt_upperRadius)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling B17Profile.SeventeenProfile B17Profile.Outer.SeventeenProfile
open DiskCovering.N30.Lower.Classification.ShortSeparator hiding Bridge no_jump short_span endpoint_angle
open DiskCovering.N30.Lower.Classification.ShortCaps hiding capFaces outsideFaces insideSites inside_star two_inside_count
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (B : Data M.diagram.center (originalBlock M.root))

structure Apart {k : ℕ} (i j : Fin k) : Prop where
  separate : ∀ t : Fin k,({i,j}:Finset _)≠{t,finRotate k t}
  neighbor : ∀ t : Fin k,t≠i → t≠j → ∃ u : Fin k,u≠i ∧ u≠j ∧ u≠t ∧
    (u=finRotate k t ∨ t=finRotate k u)

private theorem apart_symm {k : ℕ} {i j : Fin k} (H : Apart i j) : Apart j i := by
  refine ⟨fun t=>by simpa only [Finset.pair_comm j i] using H.separate t,?_⟩
  intro t tj ti
  obtain ⟨u,ui,uj,ut,edge⟩:=H.neighbor t ti tj
  exact ⟨u,uj,ui,ut,edge⟩

theorem apart_of_span {k : ℕ} (hk : k=10 ∨ k=11) : ∀ i j : Fin k,
    3≤(j-i).val → (j-i).val≤k-3 → Apart i j := by
  have H : ∀ i j : Fin k,3≤(j-i).val → (j-i).val≤k-3 →
      (∀ t : Fin k,({i,j}:Finset _)≠{t,finRotate k t}) ∧
      (∀ t : Fin k,t≠i → t≠j → ∃ u : Fin k,u≠i ∧ u≠j ∧ u≠t ∧ (u=finRotate k t ∨ t=finRotate k u)) := by
    rcases hk with rfl|rfl <;> decide +kernel
  exact fun i j lo hi=>⟨(H i j lo hi).1,(H i j lo hi).2⟩

private theorem no_rim {i j : Fin B.size} (h : Apart i j) (t : Fin B.size) :
    ({B.vertex i,B.vertex j}:Finset _)≠{B.vertex t,B.vertex (finRotate B.size t)} := by
  intro eq
  apply h.separate t
  apply Finset.image_injective B.vertex.injective
  simpa only [Finset.image_insert,Finset.image_singleton] using eq

theorem two_sites (whole : originalBlock M.root=Q M.diagram)
    {a : Fin M.diagram.B} {k : ℕ} (P : Cut M.diagram a (path M.diagram a k))
    {i j : Fin B.size} (p : P.p=B.vertex i) (s : P.s=B.vertex j) (sep : Apart i j) :
    ∃ x∈insideSites M.diagram P,∃ y∈insideSites M.diagram P,x≠y := by
  let D:=M.diagram
  have inner (v : Fin B.size) : B.vertex v∈Q D:=whole ▸ (Finset.mem_inter.mp (B.vertex_mem v)).1
  have internal (t : Fin B.size) : ({P.s,P.p}:Finset _)≠{B.vertex t,B.vertex (finRotate B.size t)}:=by
    rw [s,p]; exact no_rim M B (apart_symm sep) t
  obtain ⟨t,ht⟩:=hits_rim M B whole P internal
  obtain ⟨_,xp,xs,_⟩:=Finset.mem_filter.mp ht
  rw [p] at xp; rw [s] at xs
  obtain ⟨u,ui,uj,ut,e⟩:=sep.neighbor t (fun eq=>xp (congrArg B.vertex eq)) (fun eq=>xs (congrArg B.vertex eq))
  have pair : ∃ f : D.Face,B.vertex t∈f.val ∧ B.vertex u∈f.val:=by
    rcases e with toU|toT
    · exact ⟨_,(B16Profile.SixteenProfile.Shell.rim_inside M B t).1,toU.symm ▸ (B16Profile.SixteenProfile.Shell.rim_inside M B t).2⟩
    · exact ⟨_,toT.symm ▸ (B16Profile.SixteenProfile.Shell.rim_inside M B u).2,(B16Profile.SixteenProfile.Shell.rim_inside M B u).1⟩
  obtain ⟨f,ft,fu⟩:=pair
  have hu : B.vertex u∈insideSites D P:=Finset.mem_filter.mpr
    ⟨inner u,p.symm ▸ B.vertex.injective.ne ui,s.symm ▸ B.vertex.injective.ne uj,f,inside_star D P ht f ft,fu⟩
  exact ⟨B.vertex t,ht,B.vertex u,hu,B.vertex.injective.ne ut.symm⟩

/-- Extract a three-edge cut at an actual shell chord, with both complementary
shell arcs containing two labels. The short owner cap has at least k+5 original faces. -/
theorem cut_of_chord (whole : originalBlock M.root=Q M.diagram) (hb : M.diagram.B≤18)
    {i j : Fin B.size} (sep : Apart i j) (chord : VoronoiAdjacent M.diagram.center (B.vertex i) (B.vertex j)) :
    ∃ (a : Fin M.diagram.B) (k : ℕ) (P : Cut M.diagram a (path M.diagram a k)),
      0<k ∧ k≤9 ∧ k+10≤M.diagram.B ∧ k+5≤(capFaces M.diagram P).card := by
  let D:=M.diagram
  have suport (t : Fin B.size) : ∃ a : Fin D.B,VoronoiAdjacent D.center (B.vertex t) (O D a):=by
    obtain ⟨x,xo,tx⟩:=(Finset.mem_filter.mp (Finset.mem_inter.mp (B.vertex_mem t)).2).2
    obtain ⟨a,eq⟩:=(D.boundary.owner_range x).mp xo
    exact ⟨a,by dsimp only [O]; rw [eq]; exact tx⟩
  obtain ⟨a,pa⟩:=suport i
  obtain ⟨b,sb⟩:=suport j
  have pQ (t : Fin B.size) : B.vertex t∈Q D:=whole ▸ (Finset.mem_inter.mp (B.vertex_mem t)).1
  have ab : a≠b:=by
    rintro rfl
    obtain ⟨f,fe⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover D.prepared.private_points chord sb pa.symm
    let e:=edgeOfAdjacent chord
    have incl : e.val⊆Q D:=Finset.insert_subset_iff.mpr ⟨pQ i,Finset.singleton_subset_iff.mpr (pQ j)⟩
    have ef : touch f e:=by
      dsimp only [touch,e,edgeOfAdjacent]; rw [fe]
      exact Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self _ _,Finset.singleton_subset_iff.mpr (by simp)⟩
    have extr : ¬f.val⊆Q D:=fun sub=>out D a (sub (by rw [fe]; simp))
    obtain ⟨t,et⟩:=exposed M B whole e incl f ef extr
    exact no_rim M B sep t et
  have oriented {a b : Fin D.B} {i j : Fin B.size} (P : Cut D a b) (pi : P.p=B.vertex i) (sj : P.s=B.vertex j)
      (ap : Apart i j) (k : ℕ) (k0 : 0<k) (k9 : k≤9) (kB : k<D.B) (eq : path D a k=b) :
      ∃ P : Cut D a (path D a k),k+10≤D.B ∧ k+5≤(capFaces D P).card := by
    subst b
    obtain ⟨x,hx,y,hy,xy⟩:=two_sites M B whole P pi sj ap
    have width:=ten_edges D (b:=D.B-k) (by omega) (D.rho_lt.trans radius_lt_upperRadius) P.toChain
    exact ⟨P,by omega,two_inside_count D k0 kB P hx hy xy⟩
  rcases shorter_order D a b ab hb with ⟨k,h0,h9,hB,e⟩|⟨k,h0,h9,hB,e⟩
  · let P : Cut D a b:=⟨⟨_,_,pa.symm,chord,sb⟩,pQ i,pQ j⟩
    obtain ⟨P,tax,cap⟩:=oriented P rfl rfl sep k h0 h9 hB e
    exact ⟨a,k,P,h0,h9,tax,cap⟩
  · let P : Cut D b a:=⟨⟨_,_,sb.symm,chord.symm,pa⟩,pQ j,pQ i⟩
    obtain ⟨P,tax,cap⟩:=oriented P rfl rfl (apart_symm sep) k h0 h9 hB e
    exact ⟨b,k,P,h0,h9,tax,cap⟩

/-- Every remaining eleven-shell 29/16 competitor forces an original short
three-edge cut with at most 35−k residual faces and precisely its own three-rod flux. -/
theorem eleven_cut (hn : M.diagram.m=29) (hb : M.diagram.B=16) (hk : B.size=11) :
    ∃ (a : Fin M.diagram.B) (k : ℕ) (P : Cut M.diagram a (path M.diagram a k)),
      0<k ∧ k≤6 ∧ (outsideFaces M.diagram P).card+k≤35 := by
  let D:=M.diagram
  obtain ⟨i,j,lo,hi,edge⟩:=B16Profile.SixteenProfile.Shell.long_chord M B hn hb hk
  obtain ⟨_,_,whole,_⟩:=DiskCovering.N30.Lower.Classification.OriginalShape.sixteen_29 M hn hb
  obtain ⟨a,k,P,h0,h9,cap,inner⟩:=cut_of_chord M B whole (by omega) (apart_of_span (Or.inr hk) i j lo (by omega)) edge
  have sizes : (outsideFaces D P).card+(capFaces D P).card=D.faces.card:=by
    rw [outsideFaces,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
    exact Fintype.card_coe _
  have all:=(diagram_faces D).2
  dsimp only [D] at sizes all
  exact ⟨a,k,P,h0,by omega,by omega⟩

end
end DiskCovering.N30.Lower.Classification.ThreeEdge
