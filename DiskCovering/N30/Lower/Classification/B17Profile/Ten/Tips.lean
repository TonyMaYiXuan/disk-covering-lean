module

public import DiskCovering.N30.Lower.Classification.B16Profile.ShellChord
public import DiskCovering.N30.Lower.Classification.ThreeEdge.Seventeen
public import DiskCovering.N30.Lower.Classification.B17Profile.ShellPorts

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Ten.SeventeenProfile
open DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile (core_iff layer physical rim_faces_injective shellTriangles ten_shell_geometry two_iff_rim)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree B16Profile.SixteenProfile.Shell
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

def receipts (i : Fin P.size) : Finset M.diagram.Face :=
  DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center (P.vertex i)∩layer M.diagram (interiorSites M.diagram.center) 1

theorem tip_core (hall : originalBlock M.root=interiorSites M.diagram.center)
    {i : Fin P.size} (hi : i∈tips M P) :
    DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center (P.vertex i)∩layer M.diagram (interiorSites M.diagram.center) 3={P.insideFace i} := by
  ext f
  simp only [Finset.mem_inter,mem_star,core_iff,Finset.mem_singleton]
  constructor
  · rintro ⟨vf,h⟩
    exact unique_inside M P hi h (fun _ hx=>by change _∈interiorSites M.diagram.center; rw [←hall]; exact P.inside_subset i hx) vf (rim_inside M P i).1
  · rintro rfl; exact ⟨(rim_inside M P i).1,hall ▸ P.inside_subset i⟩

theorem collar (hall : originalBlock M.root=interiorSites M.diagram.center) (i : Fin P.size) :
    DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center (P.vertex i)∩layer M.diagram (interiorSites M.diagram.center) 2=
      {P.outsideFace i,P.outsideFace ((finRotate P.size).symm i)} := by
  let D:=M.diagram
  let prev:=(finRotate P.size).symm i
  have owner (j : Fin P.size) : P.vertex i≠P.support j:=fun e=>
    mem_interiorSites.mp (originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem i)).1)
      (e.symm ▸ P.support_outer j)
  have read (f : D.Face) : f∈layer D (interiorSites D.center) 2 ↔ ∃j,f=P.outsideFace j:=by
    rw [←hall]; exact (by simpa only [layer,Finset.mem_filter,Finset.mem_univ,true_and] using two_iff_rim M P hall f)
  dsimp only [D] at read
  ext f
  simp only [Finset.mem_inter,mem_star,read,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨vf,j,rfl⟩
    rw [P.outside_vertices,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at vf
    rcases vf with v|v|v
    · exact Or.inl (congrArg P.outsideFace (P.vertex.injective v).symm)
    · have eq : j=prev:=(finRotate P.size).injective ((P.vertex.injective v).symm.trans
          ((finRotate P.size).apply_symm_apply i).symm)
      exact Or.inr (congrArg P.outsideFace eq)
    · exact False.elim (owner j v)
  · rintro (rfl|rfl)
    · exact ⟨by rw [P.outside_vertices]; simp,⟨i,rfl⟩⟩
    · refine ⟨?_,⟨_,rfl⟩⟩
      rw [P.outside_vertices,Equiv.apply_symm_apply]; simp

theorem tip_receipts (hall : originalBlock M.root=interiorSites M.diagram.center)
    {i : Fin P.size} (hi : i∈tips M P) :
    (receipts M P i).card+3=(neighbors M.diagram.center (P.vertex i)).card := by
  let D:=M.diagram
  let Q:=interiorSites D.center
  let V:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center (P.vertex i)
  let C : Finset D.Face:={P.insideFace i,P.outsideFace i,P.outsideFace ((finRotate P.size).symm i)}
  have inQ:=originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem i)).1
  have actual : V.card=(neighbors D.center (P.vertex i)).card:=star_card D.normalizedCover (mem_interiorSites.mp inQ)
  have h2:=collar M P hall i
  have h3:=tip_core M P hall hi
  have cardTwo (j : Fin P.size) : ((P.outsideFace j).val∩Q).card=2:=by
    dsimp only [Q,D]; rw [←hall]; exact (two_iff_rim M P hall _).mpr ⟨j,rfl⟩
  have cardThree : ((P.insideFace i).val∩Q).card=3:=by
    rw [Finset.inter_eq_left.mpr (fun _ hx=>by change _∈interiorSites M.diagram.center; rw [←hall]; exact P.inside_subset i hx),(P.insideFace i).card]
  have dis : Disjoint (receipts M P i) C:=by
    apply Finset.disjoint_left.mpr
    intro f hf hc
    have one:=(Finset.mem_filter.mp (Finset.mem_inter.mp hf).2).2
    dsimp only [Q,D] at cardThree one
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl
    · omega
    · have two:=cardTwo i; dsimp only [Q,D] at two; omega
    · have two:=cardTwo ((finRotate P.size).symm i); dsimp only [Q,D] at two; omega
  have all : receipts M P i∪C=V:=by
    ext f
    have h (k : ℕ) : f∈V∩layer D Q k ↔ f∈V ∧ (f.val∩Q).card=k:=by simp [layer]
    have split : f∈V↔(f∈V∩layer D Q 1 ∨ f∈V∩layer D Q 2 ∨ f∈V∩layer D Q 3):=by
      simp only [h]; constructor
      · intro vf
        have x:=(mem_star _ _).mp vf
        have pos : 0<(f.val∩Q).card:=Finset.card_pos.mpr ⟨P.vertex i,Finset.mem_inter.mpr ⟨x,by simpa [Q,D] using inQ⟩⟩
        have max : (f.val∩Q).card≤3:=(Finset.card_le_card (Finset.inter_subset_left (s₁:=f.val) (s₂:=Q))).trans_eq f.card
        rcases (show (f.val∩Q).card=1 ∨ (f.val∩Q).card=2 ∨ (f.val∩Q).card=3 by omega) with e|e|e
        · exact Or.inl ⟨vf,e⟩
        · exact Or.inr (Or.inl ⟨vf,e⟩)
        · exact Or.inr (Or.inr ⟨vf,e⟩)
      · rintro (⟨v,_⟩|⟨v,_⟩|⟨v,_⟩) <;> exact v
    rw [split]
    dsimp only [V,Q,D]
    change f∈receipts M P i∪C↔f∈receipts M P i ∨
      f∈DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center (P.vertex i)∩layer M.diagram (interiorSites M.diagram.center) 2 ∨
      f∈DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center (P.vertex i)∩layer M.diagram (interiorSites M.diagram.center) 3
    rw [h2,h3]
    dsimp only [C,D]
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (a|rfl|rfl|rfl)
      · exact Or.inl a
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr rfl))
    · rintro (a|(rfl|rfl)|rfl)
      · exact Or.inl a
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inl rfl)
  have no (j : Fin P.size) : P.insideFace i≠P.outsideFace j:=by
    intro e; rw [e,cardTwo j] at cardThree; omega
  have different : P.outsideFace i≠P.outsideFace ((finRotate P.size).symm i):=by
    intro e
    have v:=(rim_faces_injective M P) e
    have next : finRotate P.size i=i:=by simpa only [Equiv.apply_symm_apply] using congrArg (finRotate P.size) v
    exact P.consecutive_ne D.normalizedCover i (congrArg P.vertex next.symm)
  have third : C.card=3:=by
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; exact ⟨no i,no _⟩),
      Finset.card_pair different]
  have count:=congrArg Finset.card all
  rw [Finset.card_union_of_disjoint dis,third,actual] at count
  exact count

structure TwoTips : Prop where
  count : (tips M P).card=2
  shell_faces : (tips M P).image P.insideFace=shellTriangles M.diagram
  separate_faces : ∀ i∈tips M P,∀ j∈tips M P,∀ f : M.diagram.Face,
    P.vertex i∈f.val → P.vertex j∈f.val → i=j
  unique_core : ∀ i∈tips M P,
    DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center (P.vertex i)∩layer M.diagram (interiorSites M.diagram.center) 3={P.insideFace i}
  collar_faces : ∀ i,DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center (P.vertex i)∩layer M.diagram (interiorSites M.diagram.center) 2=
    {P.outsideFace i,P.outsideFace ((finRotate P.size).symm i)}
  total_receipts : ∀ i∈tips M P,(receipts M P i).card+3=(neighbors M.diagram.center (P.vertex i)).card

theorem two_tips (hm : M.diagram.m=29) (hb : M.diagram.B=17) (size : P.size=10) : TwoTips M P := by
  let D:=M.diagram
  have hall:=(physical M hm hb).1
  have cover:=shell_faces_are_tips M P hall (Or.inl size) (fun x y lo hi=>
    DiskCovering.N30.Lower.Classification.ThreeEdge.seventeen_no_long M P hm hb size (DiskCovering.N30.Lower.Classification.ThreeEdge.apart_of_span (Or.inl size) x y lo hi))
  have single (i : Fin P.size) (hi : i∈tips M P) : P.insideFace i∈shellTriangles D:=by
    have eq:=labels M P hall (Or.inl size) hi (P.insideFace i) (fun _ hx=>by change _∈interiorSites M.diagram.center; rw [←hall]; exact P.inside_subset i hx) (rim_inside M P i).1
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩; rw [←eq]
    intro x hx; obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hx; exact (Finset.mem_inter.mp (P.vertex_mem j)).2
  have image : (tips M P).image P.insideFace=shellTriangles D:=Finset.Subset.antisymm
    (by intro f h; obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h; exact single i hi) cover
  have inj : Set.InjOn P.insideFace (tips M P) :=by
    intro i hi j hj e
    exact B16Profile.SixteenProfile.Shell.separate M P hall (Or.inl size) hi hj (P.insideFace j) (e ▸ (rim_inside M P i).1) (rim_inside M P j).1
  obtain ⟨_,_,_,_,_,_,cnt⟩:=ten_shell_geometry M hm hb P size
  have number:=congrArg Finset.card image
  rw [Finset.card_image_of_injOn inj,cnt] at number
  exact ⟨number,image,fun _ hi _ hj f=>B16Profile.SixteenProfile.Shell.separate M P hall (Or.inl size) hi hj f,
    fun _ hi=>tip_core M P hall hi,collar M P hall,fun _ hi=>tip_receipts M P hall hi⟩

end
end DiskCovering.N30.Lower.Classification.B17Profile.Ten.SeventeenProfile
