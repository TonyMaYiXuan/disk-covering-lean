module

public import DiskCovering.N28.Lower.B17.K8.Patch
meta import DiskCovering.N28.Lower.B17.K8.Patch

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K8.EightPatch
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock
open Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.UnitDiskVoronoi.VoronoiStarBudget
open DiskCovering.N28.Lower.B17.K8.EightChords (site inj)
open B16.LowDegree.DeepPayment (patch)
open Fin.NatCast
open scoped Classical BigOperators

def switches (w : Fin 8 → Fin 3):=Finset.univ.filter (fun i=>w (i-1)≠w i)
def run (w : Fin 8 → Fin 3):=∃ i,w i=w (i+1) ∧ w i=w (i+2)
instance (w : Fin 8 → Fin 3) : Decidable (run w):=by unfold run; infer_instance
def centralCount (w : Fin 8 → Fin 3) (x : Fin 3) :=
  (Finset.univ.filter (fun i=>w i=x)).card+
    ((switches w).filter (fun i=>w (i-1)=x ∨ w i=x)).card

/-- The finite test examines a labeled eight-cycle with its genuine three colors.
There is no quotient by rotations or reflections in either local incidence test. -/
private theorem four_changes : ∀ w : Fin 8 → Fin 3,¬run w → 4≤(switches w).card :=by native_decide
private theorem colored_degree : ∀ w : Fin 8 → Fin 3,(switches w).card=4 →
  (∀ x,5≤centralCount w x) → run w :=by native_decide

noncomputable section
variable {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)

/-- Every original filling with three deep sites of degree at least five contains
a consecutive shell ear or three consecutive DSS triangles sharing their deep
center. Only the original twelve faces are counted. -/
theorem local_faces (h17 : C.count=17) (h8 : A.rim.size=8) (Q : originalBlock A.root=interiorSites d)
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    (five : ∀ z∈deepSites d,5≤(neighbors d z).card) :
    (∃ i,Ear A h8 i) ∨ ∃ i,Sweep A h8 i :=by
  by_cases ear : ∃ i,Ear A h8 i
  · exact Or.inl ear
  right
  have noEar (i) : ¬Ear A h8 i:=fun h=>ear ⟨i,h⟩
  let s:=site A h8
  let F:=row A h8
  obtain ⟨sizeD,sizeP⟩:=DiskCovering.N28.Lower.B17.K8.EightDeficit.sizes A h17 h8 Q
  let L:Fin 3 ≃ ↥(deepSites d):=(Fintype.equivFinOfCardEq (by simpa using sizeD)).symm
  let deep (c : Fin 3):Fin 28:=(L c).val
  have dmem (c):deep c∈deepSites d:=(L c).property
  have di : Function.Injective deep:=Subtype.val_injective.comp L.injective
  choose z zd faces using row_deep A h8 hu hn hp noEar
  let w (i : Fin 8):=L.symm ⟨z i,zd i⟩
  have dz (i):deep (w i)=z i:=congrArg Subtype.val (L.apply_symm_apply _)
  have val (i):(F i).val={s i,s (i+1),deep (w i)}:=by rw [dz]; exact faces i
  have sep (i c):s i≠deep c:=off A h8 _ (dmem c) i
  have memS (i j : Fin 8):s j∈(F i).val ↔ j=i ∨ j=i+1:=by
    have si : Function.Injective s := inj A h8
    simp [val, si.eq_iff, sep]
  have memD (i : Fin 8) (c):deep c∈(F i).val ↔ c=w i:=by
    simp [val,di.eq_iff,Ne.symm (sep i c),Ne.symm (sep (i+1) c)]
  have fi : Function.Injective F:=by
    intro i j h
    have edges (t : Fin 8):t=i ∨ t=i+1 ↔ t=j ∨ t=j+1:=by rw [←memS,←memS,h]
    exact (by decide : ∀ a b : Fin 8,(∀ t,t=a ∨ t=a+1 ↔ t=b ∨ t=b+1) → a=b) i j edges
  let rows:=Finset.univ.image F
  let rest:=patch A \ rows
  have sub : rows⊆patch A:=by
    intro f h; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,A.rim.inside_subset _⟩
  have size : rest.card=4:=by
    rw [Finset.card_sdiff_of_subset sub,sizeP,Finset.card_image_of_injective _ fi]
    decide
  have shell_unique (f) (hf : f∈rest) {i j : Fin 8} (a : s i∈f.val) (b : s j∈f.val) : i=j:=by
    by_contra ne
    have adj:=B16.LowDegree.InsideDegree.in_face A f a b ((inj A h8).ne ne)
    obtain ⟨patchF,no⟩:=Finset.mem_sdiff.mp hf
    rcases shell_only A h8 hu hn hp noEar adj with e|e
    · have eq:=standard A h8 i f patchF a (e ▸ b)
      exact no (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq.symm⟩)
    · have eq:=standard A h8 j f patchF b (e ▸ a)
      exact no (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,eq.symm⟩)
  have run_to_sweep : run w → ∃ i,Sweep A h8 i :=by
    rintro ⟨i,h₁,h₂⟩
    refine ⟨i,deep (w i),dmem _,?_⟩
    intro j
    change (F (i + (j.val : Fin 8))).val =
      {s (i + (j.val : Fin 8)), s (i + (j.val : Fin 8) + 1), deep (w i)}
    rw [val]
    have same : w (i + (j.val : Fin 8)) = w i := by
      fin_cases j
      · change w (i + (0 : Nat)) = w i
        rw [Nat.cast_zero, add_zero]
      · exact h₁.symm
      · exact h₂.symm
    rw [same]
  by_cases triple : run w
  · exact run_to_sweep triple
  let T:=switches w
  have rim_other (i : ↥T) (k : Fin 8) (side : k=i.val-1 ∨ k=i.val) :
      ∃ f∈rest,s i.val∈f.val ∧ deep (w k)∈f.val :=by
    have ime : i.val∈switches w:=i.property
    have change:=(Finset.mem_filter.mp ime).2
    have sm:s i.val∈(F k).val:=(memS k i.val).mpr (by
      rcases side with e|e
      · right; rw [e]; abel
      · exact Or.inl e.symm)
    have dm:deep (w k)∈(F k).val:=(memD k _).mpr rfl
    let pair:=Finset.univ.filter (fun f : VoronoiFace d=>deep (w k)∈f.val ∧ s i.val∈f.val)
    have cnt : pair.card=2:=Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card A.diagram.normalized
      (mem_interiorSites.mp (Finset.mem_sdiff.mp (dmem _)).1)
      (B16.LowDegree.InsideDegree.in_face A _ dm sm (sep _ _).symm)
    have old:F k∈pair:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,dm,sm⟩
    have erase:=(Finset.card_erase_add_one old)
    obtain ⟨f,hf⟩:=Finset.card_pos.mp (show 0<(pair.erase (F k)).card by omega)
    obtain ⟨ne,inside⟩:=Finset.mem_erase.mp hf
    obtain ⟨hd,hs⟩:=(Finset.mem_filter.mp inside).2
    refine ⟨f,Finset.mem_sdiff.mpr ⟨B16.LowDegree.DeepPayment.deep_subset A (dmem _) f hd,?_⟩,hs,hd⟩
    intro seen
    obtain ⟨l,_,eq⟩:=Finset.mem_image.mp seen
    subst f
    have sides:=(memS l i.val).mp hs
    have color:=(memD l _).mp hd
    have s' : l=i.val ∨ l=i.val-1:=by rcases sides with e|e; exact Or.inl e.symm; exact Or.inr (by rw [e]; abel)
    rcases side with e|e <;> rcases s' with e'|e' <;> subst k <;> subst l <;>
      first | exact ne rfl | exact change color | exact change color.symm
  choose pick paid atS atD using fun (i : ↥T)=>rim_other i i.val (Or.inr rfl)
  have inject : Function.Injective pick:=by
    intro i j e
    apply Subtype.ext
    exact shell_unique (pick j) (paid j) (e ▸ atS i) (atS j)
  have cover : Finset.univ.image pick=rest:=by
    apply Finset.eq_of_subset_of_card_le (by intro f h; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h; exact paid i)
    rw [Finset.card_image_of_injective _ inject,Finset.card_univ,Fintype.card_coe,size]
    exact four_changes w triple
  have tsize : T.card=4:=by
    rw [←size,←cover,Finset.card_image_of_injective _ inject,Finset.card_univ,Fintype.card_coe]
  have left (i : ↥T):deep (w (i.val-1))∈(pick i).val:=by
    obtain ⟨f,hf,hs,hd⟩:=rim_other i (i.val-1) (Or.inl rfl)
    rw [←cover] at hf
    obtain ⟨j,_,eq⟩:=Finset.mem_image.mp hf
    subst f
    have e:i=j:=Subtype.ext (shell_unique _ (paid j) hs (atS j))
    subst j; exact hd
  have used (i : ↥T) : (pick i).val={s i.val,deep (w (i.val-1)),deep (w i.val)}:=
    face_vertices_of_three A.diagram.normalized (pick i) (sep _ _) (sep _ _)
      (di.ne (Finset.mem_filter.mp i.property).2) (atS i) (left i) (atD i)
  apply run_to_sweep (colored_degree w tsize ?_)
  intro c
  let visible:=Finset.univ.filter (fun i=>w i=c)
  let extra:=(switches w).filter (fun i=>w (i-1)=c ∨ w i=c)
  let filterP:=Finset.univ.filter (fun i : ↥T=>w (i.val-1)=c ∨ w i.val=c)
  have eSize:filterP.card=extra.card:=by
    have eq : filterP.image Subtype.val = extra := by
      ext i
      constructor
      · intro hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_filter.mpr ⟨j.property, (Finset.mem_filter.mp hj).2⟩
      · intro hi
        obtain ⟨ht, hc⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_image.mpr ⟨⟨i, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩
    rw [←eq,Finset.card_image_of_injective _ Subtype.val_injective]
  let star:=Finset.univ.filter (fun f : VoronoiFace d=>deep c∈f.val)
  have degree:star.card=(neighbors d (deep c)).card:=by
    rw [←incident_card_eq_neighbor_card A.diagram.normalized (mem_interiorSites.mp (Finset.mem_sdiff.mp (dmem c)).1)]
    exact (Fintype.card_subtype _).symm
  have bound : star⊆visible.image F∪filterP.image pick:=by
    intro f hf
    have hd:=(Finset.mem_filter.mp hf).2
    by_cases hrow : f∈rows
    · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hrow
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,((memD i c).mp hd).symm⟩,rfl⟩)
    · have restF:f∈rest:=Finset.mem_sdiff.mpr ⟨B16.LowDegree.DeepPayment.deep_subset A (dmem c) f hd,hrow⟩
      rw [←cover] at restF
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp restF
      rw [used] at hd
      have read:w (i.val-1)=c ∨ w i.val=c:=by
        simpa only [Finset.mem_insert,Finset.mem_singleton,Ne.symm (sep _ c),false_or,di.eq_iff,eq_comm] using hd
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,read⟩,rfl⟩)
  have cost:=(Finset.card_le_card bound).trans (Finset.card_union_le ..)
  rw [Finset.card_image_of_injective _ fi,Finset.card_image_of_injective _ inject,eSize,degree] at cost
  exact (five _ (dmem c)).trans cost

end
end DiskCovering.N28.Lower.B17.K8.EightPatch
