module

public import DiskCovering.N30.Lower.Classification.EighteenFan.OuterWalk

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.OuterPairs
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N30.Lower.Classification.BoundaryFacePrices DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.N30.Lower.Classification.ShortCaps DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open B17Profile.SeventeenProfile B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open B15.PositiveCells.ShellFan
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=interiorSites M.diagram.center)

abbrev Port := (i : Fin P.size) × Fin (width M P whole i)
abbrev entry (a : Port M P whole) : ↑(layer M.diagram (Q M.diagram) 1) :=
  ⟨atom M P whole a.1 a.2,(atom_incidence M P whole a.1 a.2).2.1⟩

include whole in
private theorem unique_shell {f : M.diagram.Face} (hf : f∈layer M.diagram (Q M.diagram) 1)
    {i j : Fin P.size} (hi : P.vertex i∈f.val) (hj : P.vertex j∈f.val) : i=j:=by
  have inside (k : Fin P.size) : P.vertex k∈Q M.diagram:=by
    change P.vertex k∈interiorSites M.diagram.center
    rw [←whole]; exact (Finset.mem_inter.mp (P.vertex_mem k)).1
  have small : (f.val∩Q M.diagram).card=1:=(Finset.mem_filter.mp hf).2
  exact P.vertex.injective (Finset.card_le_one.mp small.le _ (Finset.mem_inter.mpr ⟨hi,inside _⟩)
    _ (Finset.mem_inter.mpr ⟨hj,inside _⟩))

theorem entry_injective : Function.Injective (entry M P whole) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ same
  have e : atom M P whole i a=atom M P whole j b:=congrArg Subtype.val same
  have hi : P.vertex i∈(atom M P whole i a).val:=by rw [(atom_incidence M P whole i a).1];simp
  have hj : P.vertex j∈(atom M P whole i a).val:=by rw [e,(atom_incidence M P whole j b).1];simp
  have ij:=unique_shell M P whole (atom_incidence M P whole i a).2.1 hi hj
  subst j
  have ord:=congrArg Fin.val ((star M P whole i).face.injective e)
  change a.val+1=b.val+1 at ord
  have ab : a=b:=Fin.ext (by omega)
  subst b
  rfl

theorem entry_surjective : Function.Surjective (entry M P whole) := by
  rintro ⟨f,hf⟩
  let D:=M.diagram
  obtain ⟨s,hs⟩:=Finset.card_eq_one.mp (show (f.val∩Q D).card=1 from (Finset.mem_filter.mp hf).2)
  have has : s∈f.val∩Q D:=by rw [hs];simp
  obtain ⟨sf,inside⟩:=Finset.mem_inter.mp has
  obtain ⟨a,_,_,af,_⟩:=owners D f hf
  have sa : s≠O D a:=fun e=>out D a (e ▸ inside)
  have shell : s∈shellSites D.center:=Finset.mem_filter.mpr ⟨inside,_,D.boundary.owner_boundary a,
    original_pair D sa sf af⟩
  have rim : s∈Finset.univ.image P.vertex:=P.vertex_image.symm ▸ Finset.mem_inter.mpr ⟨whole.symm ▸ inside,shell⟩
  obtain ⟨i,_,siteEq⟩:=Finset.mem_image.mp rim
  let T:=star M P whole i
  have far : ¬f.val⊆originalBlock M.root:=fun sub=>
    out D a (by change O D a∈interiorSites M.diagram.center; rw [←whole]; exact sub af)
  have qi : P.vertex i∈f.val:=siteEq.symm ▸ sf
  obtain ⟨j,eq⟩:=T.face_complete f far qi
  have labels:=T.face_vertices j
  rw [eq] at labels
  have lo:=j.isLt
  have first : j.val≠0:=by
    intro z
    have prev : P.vertex (previous P i)∈f.val:=by
      rw [labels]
      have h0 : (⟨j.val,by omega⟩:Fin T.length)=⟨0,by omega⟩:=Fin.ext z
      rw [h0,T.first_eq];simp
    have clash:=unique_shell M P whole hf prev qi
    have ne:=P.consecutive_ne D.normalizedCover (previous P i)
    rw [next_previous] at ne
    exact ne (congrArg P.vertex clash)
  have last : j.val+1≠T.length-1:=by
    intro z
    have nxt : P.vertex (finRotate P.size i)∈f.val:=by
      rw [labels]
      have h1 : (⟨j.val+1,by omega⟩:Fin T.length)=⟨T.length-1,by omega⟩:=Fin.ext z
      rw [h1,T.last_eq];simp
    exact (P.consecutive_ne D.normalizedCover i) (congrArg P.vertex (unique_shell M P whole hf qi nxt))
  let l : Fin (width M P whole i):=⟨j.val-1,by change j.val-1<T.length-3;omega⟩
  refine ⟨⟨i,l⟩,Subtype.ext ?_⟩
  change T.face ⟨l.val+1,_⟩=f
  exact (congrArg T.face (Fin.ext (by dsimp [l];omega))).trans eq

def entries := Equiv.ofBijective (entry M P whole) ⟨entry_injective M P whole,entry_surjective M P whole⟩
def jump (i : Fin P.size) (j : Fin (width M P whole i)) : ℕ :=
  if right M P whole i j=N M.diagram (left M P whole i j) then 1 else 2

theorem jump_shape_of_span (span : MixedSpan M.diagram) (i : Fin P.size) (j : Fin (width M P whole i)) :
    let D:=M.diagram
    let u:=left M P whole i j
    let v:=right M P whole i j
    let f:=atom M P whole i j
    (jump M P whole i j=1 ∧ v=N D u ∧ face D u=f) ∨
    (jump M P whole i j=2 ∧ v=N D (N D u) ∧ Ear D f u) := by
  rcases directed_step M.diagram span (atom_incidence M P whole i j).2.1 (atom_incidence M P whole i j).2.2 with ⟨adj,act⟩|⟨adj,ear⟩
  · exact Or.inl ⟨ite_eq_left adj,adj,act⟩
  · have ne : right M P whole i j≠N M.diagram (left M P whole i j):=fun h=>
      next_ne M.diagram _ (adj.symm.trans h).symm
    exact Or.inr ⟨ite_eq_right ne,adj,ear⟩

theorem jump_shape (few : ears M.diagram≤1) (i : Fin P.size) (j : Fin (width M P whole i)) :
    let D:=M.diagram
    let u:=left M P whole i j
    let v:=right M P whole i j
    let f:=atom M P whole i j
    (jump M P whole i j=1 ∧ v=N D u ∧ face D u=f) ∨
    (jump M P whole i j=2 ∧ v=N D (N D u) ∧ Ear D f u) :=
  jump_shape_of_span M P whole (mixed_span M P whole few) i j

private theorem jump_bill (span : MixedSpan M.diagram) (a : Port M P whole) :
    jump M P whole a.1 a.2=1+((lists M.diagram span (entry M P whole a)).ears).card := by
  let D:=M.diagram
  let f:=entry M P whole a
  let L:=lists D span f
  change _=1+L.ears.card
  rcases jump_shape_of_span M P whole span a.1 a.2 with ⟨one,_,regular⟩|⟨two,_,ear⟩
  · rcases L.shape with ⟨_,_,_,empty⟩|⟨_,e,_,_⟩
    · rw [one,empty]; simp
    · exact (single_no_ear D f.property regular e.pure e.linked).elim
  · rcases L.shape with ⟨_,o,_,_⟩|⟨k,_,_,only⟩
    · exact (single_no_ear D f.property o ear.pure ear.linked).elim
    · rw [two,only]; simp

/-- The shell fan paths list all actual SOO faces bijectively. A two-step
jump consumes one actual OOO face as well. Their total is exactly one full
owner cycle, even when an individual shell receives no occupied step. -/
structure RunLedger : Prop where
  actual : Function.Bijective (entry M P whole)
  blocks : ∀ i j,Step M.diagram (atom M P whole i j) (left M P whole i j) (right M P whole i j)
  total : (∑ i,∑ j,jump M P whole i j)=M.diagram.B

theorem runs_of_span (span : MixedSpan M.diagram) : RunLedger M P whole := by
  let D:=M.diagram
  let L:=fun f : ↑(layer D (Q D) 1)=>lists D span f
  have wholeEars:=all_ears D span M.root
  have addEars : (∑ f,(L f).ears.card)=(layer D (Q D) 0).card := by
    have ss := Finset.sum_biUnion (s:=Finset.univ) (t:=fun f=>(L f).ears)
      (f:=fun _=>(1:ℕ)) (fun f _ g _ ne=>disjoint_ears D span ne)
    rw [wholeEars] at ss
    simpa using ss.symm
  have all:=count M P whole
  have dis : Disjoint (layer D (Q D) 0) (layer D (Q D) 1):=by
    apply Finset.disjoint_left.mpr
    intro f a b
    have A:=(Finset.mem_filter.mp a).2
    have B:=(Finset.mem_filter.mp b).2
    omega
  change (family D).card=D.B at all
  rw [family,Finset.card_union_of_disjoint dis] at all
  refine ⟨⟨entry_injective M P whole,entry_surjective M P whole⟩,fun i j=>directed_step D span (atom_incidence M P whole i j).2.1
    (atom_incidence M P whole i j).2.2,?_⟩
  calc
    _ = ∑ a : Port M P whole,jump M P whole a.1 a.2 := (Fintype.sum_sigma _).symm
    _ = ∑ f : ↑(layer D (Q D) 1),(1+(L f).ears.card) :=
      Fintype.sum_bijective (entry M P whole) ⟨entry_injective M P whole,entry_surjective M P whole⟩ _ _
        (fun a=>jump_bill M P whole span a)
    _ = D.B := by
      rw [Finset.sum_add_distrib,addEars]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,Nat.cast_id,mul_one]
      omega

theorem runs (few : ears M.diagram≤1) : RunLedger M P whole :=
  runs_of_span M P whole (mixed_span M P whole few)

end
end DiskCovering.N30.Lower.Classification.EighteenFan.OuterPairs
