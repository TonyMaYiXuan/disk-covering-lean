module

public import DiskCovering.N30.Lower.B18.TwoEarsShared
public import DiskCovering.N30.Lower.Classification.EighteenFan.OuterPairs
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique

@[expose] public section

namespace DiskCovering.N30.Lower.B18.TwoEars.Fan
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.BoundaryFacePrices (face)
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def Touch {span : MixedSpan D} (A : TwoCuts D span) (z : Fin D.B) : Prop :=
  (N D (N D A.i)=A.j ∧ z=A.j) ∨ (N D (N D A.j)=A.i ∧ z=A.i)

private theorem blocked {span : MixedSpan D} {A : TwoCuts D span} {z : Fin D.B} (touch : Touch D A z)
    (i : Fin D.B) (hi : i=z ∨ N D i=z) : i∈slots D A.i A.j:=by
  rcases touch with ⟨h,rfl⟩|⟨h,rfl⟩
  · rcases hi with rfl|hi
    · simp [slots]
    · have e:=D.boundary.next_injective (hi.trans h.symm)
      simp [slots,e]
  · rcases hi with rfl|hi
    · simp [slots]
    · have e:=D.boundary.next_injective (hi.trans h.symm)
      simp [slots,e]

theorem external {span : MixedSpan D} (A : TwoCuts D span) (z : Fin D.B) (touch : Touch D A z) :
    B16.StarFaceGeometry.star D.center (O D z)∩layer D (Q D) 0={face D A.i,face D A.j} ∧
    B16.StarFaceGeometry.star D.center (O D z)∩layer D (Q D) 1={A.x.val,A.y.val}:=by
  have ends (i : Fin D.B) {f : Subscribers D} (ear : Ear D f.val i)
      (h : z=i ∨ z=N D (N D i)) : O D z∈f.val.val ∧ O D z∈(face D i).val:=by
    have labels:=Classification.EighteenFan.OuterPairs.triple D ear.same.symm
    rcases h with h|h
    · rw [h]; exact ⟨ear.endpoints.1,(boundary_labels D i).1⟩
    · rw [h]; exact ⟨ear.endpoints.2,by rw [labels];simp⟩
  have sides : (z=A.i ∨ z=N D (N D A.i)) ∧ (z=A.j ∨ z=N D (N D A.j)):=by
    rcases touch with ⟨h,rfl⟩|⟨h,rfl⟩
    · exact ⟨Or.inr h.symm,Or.inl rfl⟩
    · exact ⟨Or.inl rfl,Or.inr h.symm⟩
  obtain ⟨first,pure1⟩:=ends _ A.first sides.1
  obtain ⟨second,pure2⟩:=ends _ A.second sides.2
  constructor
  · rw [A.original]
    apply Finset.inter_eq_right.mpr
    exact Finset.insert_subset ((mem_star _ _).mpr pure1) (Finset.singleton_subset_iff.mpr ((mem_star _ _).mpr pure2))
  · ext f
    constructor
    · intro hf
      obtain ⟨atZ,sub⟩:=Finset.mem_inter.mp hf
      let t : Subscribers D:=⟨f,sub⟩
      by_cases a : t=A.x
      · exact Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val a))
      by_cases b : t=A.y
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (congrArg Subtype.val b)))
      obtain ⟨i,eq,avoid⟩:=ordinary_source D A t a b
      obtain ⟨l,r,ne⟩:=boundary_labels D i
      change face D i=f at eq
      rw [eq] at l r
      have pair:=owner_pairs D sub ne l r (out D _) (out D _)
      have hit : O D z∈f.val\Q D:=Finset.mem_sdiff.mpr ⟨(mem_star _ _).mp atZ,out D _⟩
      rw [pair,Finset.mem_insert,Finset.mem_singleton] at hit
      exact (avoid (blocked D touch i (hit.imp (fun e=>D.boundary.owner_injective e.symm) (fun e=>D.boundary.owner_injective e.symm)))).elim
    · intro hf
      rcases Finset.mem_insert.mp hf with eq|eq
      · rw [eq];exact Finset.mem_inter.mpr ⟨(mem_star _ _).mpr first,A.x.property⟩
      · rw [Finset.mem_singleton.mp eq];exact Finset.mem_inter.mpr ⟨(mem_star _ _).mpr second,A.y.property⟩

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

def spokes (z : Fin M.diagram.B) : Finset (Fin P.size):=Finset.univ.filter (fun i=>P.support i=O M.diagram z)

theorem inside_injective (z : Fin M.diagram.B) : Set.InjOn P.insideFace (spokes M P z):=by
  let D:=M.diagram
  intro i hi j hj same
  let g:=P.insideFace i
  let C:=O D z
  have miss : ∃v∈g.val,¬VoronoiAdjacent D.center C v:=by
    by_contra! all
    have adj (a b : Fin 3) (ne : a≠b) : VoronoiAdjacent D.center (g.labels a) (g.labels b):=
      Classification.NineShellEars.face_adjacent D g (g.labels.injective.ne ne) (g.labels_mem a) (g.labels_mem b)
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique.not_four_adjacent D.normalizedCover D.prepared.private_points
      (all _ (g.labels_mem 0)) (all _ (g.labels_mem 1)) (all _ (g.labels_mem 2))
      (adj 0 1 (by decide)) (adj 0 2 (by decide)) (adj 1 2 (by decide))
  obtain ⟨v,vm,away⟩:=miss
  have labels (k : Fin P.size) (hk : k∈spokes M P z) (eq : P.insideFace k=g) :
      (P.outsideFace k).val=insert C (g.val.erase v):=by
    have support : P.support k=C:=(Finset.mem_filter.mp hk).2
    let a:=P.vertex k
    let b:=P.vertex (finRotate P.size k)
    have outer : (P.outsideFace k).val={a,b,C}:=by rw [P.outside_vertices,support]
    have ab:=P.consecutive_ne D.normalizedCover k
    have ao (k : Fin P.size) : P.vertex k∈Q D:=originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem k)).1
    have leg (u : Fin D.m) (inner : u∈Q D) (h : u=a ∨ u=b) : u≠v:=by
      intro e
      have ne : C≠u:=fun t=>out D z (by dsimp only [C] at t; rw [← t] at inner; exact inner)
      have edge:=Classification.NineShellEars.face_adjacent D (P.outsideFace k) ne
        (by rw [outer];simp) (by rw [outer];simp only [Finset.mem_insert,Finset.mem_singleton];tauto)
      exact away (e ▸ edge)
    obtain ⟨ag,bg⟩:=Classification.B16Profile.SixteenProfile.Shell.rim_inside M P k
    rw [eq] at ag bg
    have sub : ({a,b}:Finset _)⊆g.val.erase v:=Finset.insert_subset
      (Finset.mem_erase.mpr ⟨leg _ (ao k) (Or.inl rfl),ag⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨leg _ (ao _) (Or.inr rfl),bg⟩))
    have pair:=Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_pair ab];have a:=Finset.card_erase_add_one vm;have b:=g.card;omega)
    rw [outer,←pair]
    ext u
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  exact rim_faces_injective M P (Subtype.ext ((labels i hi rfl).trans (labels j hj same.symm).symm))

theorem interior (whole : originalBlock M.root=Q M.diagram) (z : Fin M.diagram.B) :
    let D:=M.diagram
    B16.StarFaceGeometry.star D.center (O D z)∩layer D (Q D) 2=(spokes M P z).image P.outsideFace ∧
    Disjoint (B16.StarFaceGeometry.star D.center (O D z)) (layer D (Q D) 3):=by
  let D:=M.diagram
  have atSite (i : Fin P.size) : O D z∈(P.outsideFace i).val ↔ P.support i=O D z:=by
    have inner (j : Fin P.size) : P.vertex j∈Q D:=originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem j)).1
    have away (j : Fin P.size) : O D z≠P.vertex j:=fun e=>out D z (e.symm ▸ inner j)
    rw [P.outside_vertices]
    simp only [Finset.mem_insert,Finset.mem_singleton,away,false_or]
    exact eq_comm
  constructor
  · ext f
    constructor
    · intro h
      obtain ⟨m,sub⟩:=Finset.mem_inter.mp h
      have count:=(Finset.mem_filter.mp sub).2
      rw [←whole] at count
      obtain ⟨i,rfl⟩:=(two_iff_rim M P whole f).mp count
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(atSite i).mp ((mem_star _ _).mp m)⟩,rfl⟩
    · intro h
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
      have count:=(two_iff_rim M P whole (P.outsideFace i)).mpr ⟨i,rfl⟩
      have count : ((P.outsideFace i).val ∩ Q D).card=2:=(congrArg (fun S=>((P.outsideFace i).val ∩ S).card) whole.symm).trans count
      exact Finset.mem_inter.mpr ⟨(mem_star _ _).mpr ((atSite i).mpr (Finset.mem_filter.mp hi).2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,count⟩⟩
  · exact Finset.disjoint_left.mpr (fun f atZ deep=>out D z ((core_iff D f).mp deep ((mem_star _ _).mp atZ)))

/-- The two outside faces, the complete circle of accepted shell subscriptions
at the shared site, and their distinct original mates. -/
structure Account {span : MixedSpan M.diagram} (A : TwoCuts M.diagram span) (z : Fin M.diagram.B) : Prop where
  ownerFaces : B16.StarFaceGeometry.star M.diagram.center (O M.diagram z)∩layer M.diagram (Q M.diagram) 0={face M.diagram A.i,face M.diagram A.j}
  cutFaces : B16.StarFaceGeometry.star M.diagram.center (O M.diagram z)∩layer M.diagram (Q M.diagram) 1={A.x.val,A.y.val}
  shellFaces : B16.StarFaceGeometry.star M.diagram.center (O M.diagram z)∩layer M.diagram (Q M.diagram) 2=(spokes M P z).image P.outsideFace
  noCore : Disjoint (B16.StarFaceGeometry.star M.diagram.center (O M.diagram z)) (layer M.diagram (Q M.diagram) 3)
  differentMates : Set.InjOn P.insideFace (spokes M P z)

theorem account (whole : originalBlock M.root=Q M.diagram) {span : MixedSpan M.diagram}
    (A : TwoCuts M.diagram span) (z : Fin M.diagram.B) (touch : Touch M.diagram A z) : Account M P A z:=by
  obtain ⟨owners,cuts⟩:=external M.diagram A z touch
  obtain ⟨shells,none⟩:=interior M P whole z
  exact ⟨owners,cuts,shells,none,inside_injective M P z⟩

end
end DiskCovering.N30.Lower.B18.TwoEars.Fan
