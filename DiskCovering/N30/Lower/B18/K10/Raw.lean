module

public import DiskCovering.N30.Lower.B18.K10.Outer

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenRaw

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.BoundaryFacePrices
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B15.PositiveCells.ShellFan DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=10) (whole : originalBlock M.root=interiorSites M.diagram.center)
local notation "D" => M.diagram
local notation "Z" => deepSites M.diagram.center
local notation "W" => originalWord M P hk whole
variable (hb : M.diagram.B=18) (x y : Fin M.diagram.m)
local notation "I" => interpret M P hk hb x y

def outer (w : Word) := Finset.univ.biUnion (fun i=>Finset.univ.biUnion (entryRows w i))

private theorem outer_at {i : Fin 10} {j : Fin (((originalWord M P hk whole).width) i)} {f : Finset (Fin M.diagram.m)}
    (h : f∈(entryRows W i j).image (Finset.image I)) : f∈(outer W).image (Finset.image I) := by
  obtain ⟨s,hs,eq⟩ := Finset.mem_image.mp h
  exact Finset.mem_image.mpr ⟨s,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr
    ⟨j,Finset.mem_univ _,hs⟩⟩,eq⟩

private theorem covers {s : Fin P.size} (k : Fin (B15.PositiveCells.ShellFan.width M P whole s))
    (span : Classification.ShortCaps.MixedSpan D) :
    (atom M P whole s k).val∈(outer W).image (Finset.image I) ∧
    (jump M P whole s k=2 → (face D (left M P whole s k)).val∈(outer W).image (Finset.image I)) := by
  obtain ⟨i,rfl⟩ := (finCongr hk.symm).surjective s
  have known := entry_faces M P hk whole span hb x y i k
  constructor
  · apply outer_at M P hk whole hb x y (i:=i) (j:=k)
    rw [known]
    dsimp only
    split
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · exact Finset.mem_singleton_self _
  · intro double
    apply outer_at M P hk whole hb x y (i:=i) (j:=k)
    have double' : jump M P whole (shellIdx M P hk i) k=2 := double
    rw [known]
    dsimp only
    rw [ite_eq_left double']
    exact Finset.mem_insert_self _ _

theorem outer_faces (span : Classification.ShortCaps.MixedSpan D) :
    (outer W).image (Finset.image I)=(layer D (Q D) 0 ∪ layer D (Q D) 1).image Subtype.val := by
  ext f
  constructor
  · intro h
    obtain ⟨s,hs,eq⟩ := Finset.mem_image.mp h
    obtain ⟨i,_,members⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨j,_,row⟩ := Finset.mem_biUnion.mp members
    have here := Finset.mem_image_of_mem (Finset.image I) row
    rw [eq,entry_faces M P hk whole span hb x y] at here
    dsimp only at here
    have mixed := (atom_incidence M P whole (shellIdx M P hk i) j).2.1
    rcases jump_shape_of_span M P whole span (shellIdx M P hk i) j with ⟨one,_,_⟩|⟨two,_,ear⟩
    · have ne : jump M P whole (shellIdx M P hk i) j≠2 := by omega
      simp only [ite_eq_right ne,Finset.mem_singleton] at here
      exact Finset.mem_image.mpr ⟨_,Finset.mem_union_right _ mixed,here.symm⟩
    · simp only [ite_eq_left two,Finset.mem_insert,Finset.mem_singleton] at here
      rcases here with earF|normal
      · exact Finset.mem_image.mpr ⟨_,Finset.mem_union_left _ ((Classification.B17Profile.Outer.SeventeenProfile.pure_iff D _).mp ear.pure),earF.symm⟩
      · exact Finset.mem_image.mpr ⟨_,Finset.mem_union_right _ mixed,normal.symm⟩
  · intro h
    obtain ⟨f,mem,rfl⟩ := Finset.mem_image.mp h
    rcases Finset.mem_union.mp mem with e|s
    · obtain ⟨p,eq⟩ := (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.earEquiv M P whole span).surjective ⟨f,e⟩
      have actual : face D (left M P whole p.val.1 p.val.2)=f := congrArg Subtype.val eq
      rw [←actual]
      exact (covers M P hk whole hb x y p.val.2 span).2 (Finset.mem_filter.mp p.property).2
    · obtain ⟨p,eq⟩ := (entries M P whole).surjective ⟨f,s⟩
      have actual : atom M P whole p.1 p.2=f := congrArg Subtype.val eq
      rw [←actual]
      exact (covers M P hk whole hb x y p.2 span).1

theorem rim_faces (span : Classification.ShortCaps.MixedSpan D) :
    ((Finset.univ : Finset (Fin 10)).image (rimRow W)).image (Finset.image I)=
      (layer D (Q D) 2).image Subtype.val := by
  ext s
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    let atRim := DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.rimEquiv M P whole (shellIdx M P hk i)
    exact Finset.mem_image.mpr ⟨atRim.val,atRim.property,(rim_face M P hk whole span hb x y i).symm⟩
  · intro h
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨s,eq⟩ := (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.rimEquiv M P whole).surjective ⟨f,hf⟩
    obtain ⟨i,rfl⟩ := (finCongr hk.symm).surjective s
    exact Finset.mem_image.mpr ⟨rimRow W i,Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (rim_face M P hk whole span hb x y i).trans (congrArg (fun a=>a.val.val) eq)⟩

/-- The executable shell-word and cap formulas on this single original model give
precisely the forty genuine faces. No row is selected from an independent catalogue. -/
theorem original_rows (hm : M.diagram.m=30) (pair : Z={x,y}) (edge : VoronoiAdjacent M.diagram.center x y) :
    let A := Planar.B18Actual.ActiveCycle.labels M P hk x y
    let X := Planar.Deep.B18Actual.DeepArcs.near M P hk x
    let Y := Planar.Deep.B18Actual.DeepArcs.near M P hk y
    let B := Caps.B18Actual.CapPhysical.diagonal M P hk x y
    (raw W A X Y B).image (Finset.image I)=(Finset.univ : Finset M.diagram.Face).image Subtype.val := by
  dsimp only
  have span := (DiskCovering.N30.Lower.B18.OriginalEars.independent_only M hm hb).1
  have land : (layer D (Q D) 3).card=10+2 := DiskCovering.N30.Lower.B18.TwoEars.ten_faces M P hm hb whole hk
  have centre := Bare.B18Actual.BareGrammar.complete M P hk (Or.inl rfl) hm (Or.inr hb) span whole pair edge land
  have origin (s : Finset (Fin 10 ⊕ Bool)) :
      (s.image (Sum.inr : (Fin 10 ⊕ Bool)→Site)).image I=s.image (Bare.B18Actual.BareGrammar.label M P hk x y) := by
    rw [Finset.image_image];rfl
  have inner : ((Bare.B18Actual.BareGrammar.rows (Planar.B18Actual.ActiveCycle.labels M P hk x y) (Planar.Deep.B18Actual.DeepArcs.near M P hk x)
      (Planar.Deep.B18Actual.DeepArcs.near M P hk y) (Caps.B18Actual.CapPhysical.diagonal M P hk x y)).image (Finset.image (Sum.inr : (Fin 10 ⊕ Bool)→Site))).image
      (Finset.image I)=(layer D (Q D) 3).image Subtype.val := by
    rw [Finset.image_image]
    convert centre using 2
    funext s
    exact origin s
  have all : (layer D (Q D) 3 ∪ layer D (Q D) 2) ∪ (layer D (Q D) 0 ∪ layer D (Q D) 1)=Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro f
    have bound := (Finset.card_le_card (Finset.inter_subset_left (s₁:=f.val) (s₂:=Q D))).trans f.card.le
    have inL {k : ℕ} (eq : (f.val∩Q D).card=k) : f∈layer D (Q D) k := Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩
    simp only [Finset.mem_union]
    have cs : (f.val∩Q D).card=3 ∨ (f.val∩Q D).card=2 ∨ (f.val∩Q D).card=0 ∨ (f.val∩Q D).card=1 := by omega
    rcases cs with a|b|c|d
    · exact Or.inl (Or.inl (inL a))
    · exact Or.inl (Or.inr (inL b))
    · exact Or.inr (Or.inl (inL c))
    · exact Or.inr (Or.inr (inL d))
  rw [raw,Finset.image_union,Finset.image_union,inner,rim_faces M P hk whole hb x y span,
    ←show outer W=Finset.univ.biUnion (fun i=>Finset.univ.biUnion (entryRows W i)) from rfl,
    outer_faces M P hk whole hb x y span,←Finset.image_union,←Finset.image_union,all]

end
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenRaw
