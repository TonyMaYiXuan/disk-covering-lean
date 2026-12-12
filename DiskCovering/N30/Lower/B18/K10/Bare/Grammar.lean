module

public import DiskCovering.N30.Lower.B18.Caps.Physical

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.BareGrammar

open B16.Individual.Classification DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

/-- The two deep labels follow the shell labels. Each face is an unordered original
centre triple. The true diagonal of each length-three gap is recorded by B. -/
def rows {n : ℕ} [NeZero n] (A X Y B : Finset (Fin n)) : Finset (Finset (Fin n ⊕ Bool)) :=
  ((Caps.B18Actual.CapCombinatorics.capRows A B).image (Finset.image Sum.inl)) ∪
  ((Planar.B18Actual.ActiveCycle.pairs A).image (fun e=>insert (.inr (decide (¬e⊆X))) (e.image Sum.inl))) ∪
  ((X∩Y).image (fun p=>{.inr false,.inr true,.inl p}))

open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable {n : ℕ} [NeZero n] (hk : P.size=n)
local notation "D" => M.diagram
local notation "Z" => deepSites M.diagram.center
local notation "v" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenCuts.site M P hk
variable (size : n=10 ∨ n=11) (hm : M.diagram.m=30) (hb : M.diagram.B=17 ∨ M.diagram.B=18)
    (span : Classification.ShortCaps.MixedSpan M.diagram) (whole : originalBlock M.root=Q M.diagram)
    {x y : Fin M.diagram.m} (pair : (deepSites M.diagram.center)={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)

local notation "A" => Planar.B18Actual.ActiveCycle.labels M P hk x y
local notation "X" => Planar.Deep.B18Actual.DeepArcs.near M P hk x
local notation "Y" => Planar.Deep.B18Actual.DeepArcs.near M P hk y
local notation "B" => Caps.B18Actual.CapPhysical.diagonal M P hk x y

def label (x y : Fin M.diagram.m) : Fin n ⊕ Bool → Fin M.diagram.m
  | .inl j => v j
  | .inr false => x
  | .inr true => y

include size hm hb span whole pair edge in
private theorem actual_dss {s : Finset (Fin n)} (on : s∈Planar.B18Actual.ActiveCycle.pairs A) (f : ↥(DiskCovering.N30.Lower.B18.K10.B18Actual.TenDss.dss M))
    (base : DiskCovering.N30.Lower.B18.K10.B18Actual.TenDss.base M f=s.image v) :
    f.val.val=insert (if s⊆X then x else y) (s.image v) := by
  obtain ⟨a,az,eq⟩ := DiskCovering.N30.Lower.B18.K10.B18Actual.TenDss.source M f
  have af : a∈f.val.val := eq.symm ▸ Finset.mem_insert_self _ _
  have bonds (i : Fin n) (si : i∈s) : VoronoiAdjacent M.diagram.center a (v i) := by
    have h : v i∈DiskCovering.N30.Lower.B18.K10.B18Actual.TenDss.base M f := base.symm ▸ Finset.mem_image_of_mem v si
    obtain ⟨vf,nd⟩ := Finset.mem_sdiff.mp h
    exact Classification.ShortCaps.original_pair D (fun e=>nd (e ▸ az)) af vf
  rw [base] at eq
  rw [pair,Finset.mem_insert,Finset.mem_singleton] at az
  rcases az with hx|hy
  · rw [hx] at bonds eq
    have xu : s⊆X := fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,bonds i hi⟩
    simpa [xu] using eq
  · rw [hy] at bonds eq
    have absent : ¬s⊆X := by
      intro sub
      obtain ⟨a,_,one⟩ := Planar.B18Actual.ActiveCycle.edge_colour M P hk size hm hb span whole pair edge on
      have sx : x=a := one x ⟨by rw [pair];simp,fun i hi=>(Finset.mem_filter.mp (sub hi)).2⟩
      have sy : y=a := one y ⟨by rw [pair];simp,bonds⟩
      exact edge.1 (sx.trans sy.symm)
    simpa [absent] using eq

include size hm hb span whole pair edge in
theorem dss_rows : (Planar.B18Actual.ActiveCycle.pairs A).image (fun e=>insert (if e⊆X then x else y) (e.image v)) =
    (DiskCovering.N30.Lower.B18.K10.B18Actual.TenDss.dss M).image Subtype.val := by
  ext s
  constructor
  · intro h
    obtain ⟨e,on,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨f,eq,_⟩ := Planar.B18Actual.ActiveCycle.unique_source M P hk size hm hb span whole pair edge on
    exact Finset.mem_image.mpr ⟨f.val,f.property,actual_dss M P hk size hm hb span whole pair edge on f eq⟩
  · intro h
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
    let g : ↥(DiskCovering.N30.Lower.B18.K10.B18Actual.TenDss.dss M) := ⟨f,hf⟩
    have base : DiskCovering.N30.Lower.B18.K10.B18Actual.TenDss.base M g∈Finset.univ.image (DiskCovering.N30.Lower.B18.K10.B18Actual.TenDss.base M) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [Planar.B18Actual.ActiveCycle.all_bases M P hk size hm hb span whole pair edge] at base
    obtain ⟨e,on,eq⟩ := Finset.mem_image.mp base
    exact Finset.mem_image.mpr ⟨e,on,(actual_dss M P hk size hm hb span whole pair edge on g eq.symm).symm⟩

include whole pair edge in
omit [NeZero n] in
theorem dds_rows : (X∩Y).image (fun i=>({x,y,v i}:Finset _)) =
    (DiskCovering.N30.Lower.B18.TwoEars.bothDeep D x y).image Subtype.val := by
  have dx : x∈Z := by rw [pair];simp
  have dy : y∈Z := by rw [pair];simp
  have inj : Function.Injective (fun i : Fin n=>({x,y,v i}:Finset _)) := by
    intro i j same
    have mem : v i∈({x,y,v j}:Finset _) := by dsimp only at same; rw [←same]; simp
    have nd : v i∉Z := fun h=>(Finset.mem_sdiff.mp h).2 (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCuts.site_mem M P hk i)
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    have eq := (mem.resolve_left (fun e=>nd (e.symm ▸ dx))).resolve_left (fun e=>nd (e.symm ▸ dy))
    exact Fin.ext (congrArg (Fin.val : Fin P.size → ℕ) (P.vertex.injective eq))
  apply Finset.eq_of_subset_of_card_le
  · intro s h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨xi,yi⟩ := Finset.mem_inter.mp hi
    have trueFace := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces
      M.diagram.normalizedCover M.diagram.prepared.private_points edge (Finset.mem_filter.mp yi).2 (Finset.mem_filter.mp xi).2.symm
    let f : M.diagram.Face := ⟨{x,y,v i},trueFace⟩
    exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [f]⟩,rfl⟩
  · rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_image_of_injective _ inj,
      Planar.Deep.B18Actual.DeepArcs.ports M P hk whole pair edge,DiskCovering.N30.Lower.B18.TwoEars.both_card D edge.1 pair,ite_eq_left edge]

private theorem central_split {x y : Fin M.diagram.m} (pair : Z={x,y}) (ne : x≠y) :
    layer D (Q D) 3=(shellTriangles D∪DiskCovering.N30.Lower.B18.K10.B18Actual.TenDss.dss M)∪DiskCovering.N30.Lower.B18.TwoEars.bothDeep D x y := by
  have two : ((deepSites M.diagram.center).card)=2 := by rw [pair,Finset.card_pair ne]
  have dx : x∈Z := by rw [pair];simp
  ext f
  constructor
  · intro cf
    have upper := Finset.card_le_card (Finset.inter_subset_right (s₁:=f.val) (s₂:=Z))
    have cases : (f.val∩Z).card=0 ∨ (f.val∩Z).card=1 ∨ (f.val∩Z).card=2 := by omega
    rcases cases with z|o|t
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((DiskCovering.N30.Lower.B18.TwoEars.pure_iff D cf).mpr (Finset.card_eq_zero.mp z)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨cf,o⟩))
    · exact Finset.mem_union_right _ ((DiskCovering.N30.Lower.B18.TwoEars.both_iff D ne pair f).mpr t)
  · intro h
    rcases Finset.mem_union.mp h with left|both
    · rcases Finset.mem_union.mp left with pure|one
      · exact (core_iff D f).mpr ((Finset.mem_filter.mp pure).2.trans (fun _ mem=>(Finset.mem_filter.mp mem).1))
      · exact (Finset.mem_filter.mp one).1
    · exact at_deep D dx (Finset.mem_filter.mp both).2.1

include size hm hb span whole pair edge in
/-- Each central face and only each central face is reproduced from the actual active
shell sequence, its two source sets and the genuine short-cap diagonal choices. -/
theorem complete (land : (layer D (Q D) 3).card=n+2) :
    (rows A X Y B).image (Finset.image (label M P hk x y))=(layer D (Q D) 3).image Subtype.val := by
  have pure := Caps.B18Actual.CapPhysical.cap_rows M P hk size hm hb span whole pair edge land
  have one := dss_rows M P hk size hm hb span whole pair edge
  have two := dds_rows M P hk whole pair edge
  have t (s : Finset (Fin n)) :
      (s.image (Sum.inl : Fin n→Fin n ⊕ Bool)).image (label M P hk x y)=s.image v := by
    rw [Finset.image_image];rfl
  have d (s : Finset (Fin n)) :
      (insert (.inr (decide (¬s⊆X))) (s.image Sum.inl)).image (label M P hk x y)=
        insert (if s⊆X then x else y) (s.image v) := by
    rw [Finset.image_insert,t];by_cases c : s⊆X <;> simp [c,label]
  rw [central_split M pair edge.1,rows,Finset.image_union,Finset.image_union,Finset.image_union,Finset.image_union]
  congr 1
  · congr 1
    · rw [Finset.image_image,Finset.image_congr (fun s _=>by simpa only [Function.comp_apply] using t s)]
      exact pure
    · rw [Finset.image_image,Finset.image_congr (fun s _=>by simpa only [Function.comp_apply] using d s)]
      exact one
  · have u (p : Fin n) : (({.inr false,.inr true,.inl p}:Finset (Fin n ⊕ Bool))).image (label M P hk x y)={x,y,v p}:=by
      simp only [Finset.image_insert,Finset.image_singleton,label]
    rw [Finset.image_image,Finset.image_congr (fun p _=>by simpa only [Function.comp_apply] using u p)]
    exact two

end
end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.BareGrammar
