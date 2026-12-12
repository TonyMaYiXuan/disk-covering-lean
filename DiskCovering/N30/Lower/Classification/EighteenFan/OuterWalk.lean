module

public import DiskCovering.N30.Lower.Classification.EighteenFan.OuterSpan
public import DiskCovering.N30.Lower.B15.PositiveCells.ShellFan

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.OuterPairs
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N30.Lower.Classification.BoundaryFacePrices DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.N30.Lower.Classification.ShortCaps
open B17Profile.SeventeenProfile B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open B15.PositiveCells.ShellFan
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

inductive Step (f : D.Face) (u v : Fin D.B) : Prop
  | ordinary (advance : v=N D u) (original : face D u=f)
  | ear (advance : v=N D (N D u)) (original : Ear D f u)

private theorem ear_direction {f : D.Face} {u : Fin D.B} (e : Ear D f u) (mixedF : ¬IsOwnerFace D f) :
    (O D u,O D (N D (N D u)))∈directedEdges (positiveTriangle f) := by
  let p:=face D u
  have T:=triple D e.same.symm
  have oc : O D (N D (N D u))∈(positiveTriangle p).vertices:=by
    rw [positiveTriangle_vertices];change _∈(face D u).val;rw [T];simp
  have rev:=(DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid D.normalizedCover p)
    (directed D u) oc e.distinct.symm (boundary_labels D (N D u)).2.2.symm).2
  rcases (directed_or_swap_iff _ _ (positiveTriangle_valid D.normalizedCover f) _ _).mpr
      ⟨e.distinct,positiveTriangle_vertices f ▸ e.endpoints.1,positiveTriangle_vertices f ▸ e.endpoints.2⟩
    with h|h
  · exact h
  · exact (mixedF ((directed_edge_unique D.normalizedCover p f _ rev h) ▸ e.pure)).elim

theorem directed_step (span : MixedSpan D) {f : D.Face} (hf : f∈layer D (Q D) 1) {u v : Fin D.B}
    (dir : (O D u,O D v)∈directedEdges (positiveTriangle f)) : Step D f u v := by
  obtain ⟨_,_,af,bf,ab,_⟩:=directed_edge_owners D.normalizedCover f dir
  have align {s t : Fin D.B} (dir' : (O D s,O D t)∈directedEdges (positiveTriangle f)) : s=u ∧ t=v:=by
    obtain ⟨_,_,sf,tf,st,_⟩:=directed_edge_owners D.normalizedCover f dir'
    have seteq:=owner_pairs D hf ab af bf (out D _) (out D _)
    have label {a : Fin D.B} (h : O D a∈f.val) : a=u ∨ a=v:=by
      have mem : O D a∈f.val\Q D:=Finset.mem_sdiff.mpr ⟨h,out D _⟩
      rw [seteq,Finset.mem_insert,Finset.mem_singleton] at mem
      exact mem.imp (fun e => D.boundary.owner_injective e) (fun e => D.boundary.owner_injective e)
    rcases label sf with sU|sV <;> rcases label tf with tU|tV
    · exact (st (congrArg (O D) (sU.trans tU.symm))).elim
    · exact ⟨sU,tV⟩
    · rw [sV,tU] at dir'
      exact (DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover f dir dir').elim
    · exact (st (congrArg (O D) (sV.trans tV.symm))).elim
  obtain ⟨s,normal|ear⟩:=bundle D span hf
  · obtain ⟨su,sv⟩:=align (normal ▸ directed D s)
    exact .ordinary (sv.symm.trans (congrArg (N D) su)) (su ▸ normal)
  · obtain ⟨su,sv⟩:=align (ear_direction D ear (mixed D f hf))
    exact .ear (sv.symm.trans (congrArg (fun t=>N D (N D t)) su)) (su ▸ ear)

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=interiorSites M.diagram.center)

abbrev site (i : Fin P.size) (k : Fin ((star M P whole i).length-2)) := serial M P whole i k
abbrev atom (i : Fin P.size) (j : Fin (width M P whole i)) :=
  (star M P whole i).face ⟨j.val+1,by have :=j.isLt;unfold width at this;omega⟩
abbrev left (i : Fin P.size) (j : Fin (width M P whole i)) :=
  site M P whole i ⟨j.val,by have :=j.isLt;unfold width at this;omega⟩
abbrev right (i : Fin P.size) (j : Fin (width M P whole i)) :=
  site M P whole i ⟨j.val+1,by have :=j.isLt;unfold width at this;omega⟩

theorem atom_incidence (i : Fin P.size) (j : Fin (width M P whole i)) :
    let G:=M.diagram
    let f:=atom M P whole i j
    let u:=left M P whole i j
    let v:=right M P whole i j
    f.val={P.vertex i,O G u,O G v} ∧ f∈layer G (Q G) 1 ∧
      (O G u,O G v)∈directedEdges (positiveTriangle f) := by
  let G:=M.diagram
  let T:=star M P whole i
  let f:=atom M P whole i j
  let u:=left M P whole i j
  let v:=right M P whole i j
  have lim : j.val<T.length-3:=j.isLt
  have x : O G u=T.vertex ⟨j.val+1,by omega⟩:=serial_eq M P whole i _
  have y : O G v=T.vertex ⟨j.val+1+1,by omega⟩:=serial_eq M P whole i _
  have xy : O G u≠O G v:=by
    rw [x,y];intro eq
    have vals:=congrArg Fin.val (T.vertex.injective eq)
    change j.val+1=j.val+1+1 at vals
    omega
  have labels : f.val={P.vertex i,O G u,O G v}:=by
    rw [x,y];exact T.face_vertices _
  have inside : P.vertex i∈Q G:=by
    change P.vertex i∈interiorSites M.diagram.center
    rw [←whole]
    exact (Finset.mem_inter.mp (P.vertex_mem i)).1
  have lay : f∈layer G (Q G) 1:=by
    apply (Finset.mem_union.mp (family_of_owners G (fun e=>xy (congrArg (O G) e))
      (show O G u∈f.val by rw [labels];simp) (show O G v∈f.val by rw [labels];simp))).resolve_left
    intro h
    exact (mem_interiorSites.mp inside) (((pure_iff G f).mpr h) (by rw [labels];simp))
  have dir:=(DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid G.normalizedCover f)
    (show (P.vertex i,O G u)∈_ by rw [x];exact T.face_direction _)
    (positiveTriangle_vertices f ▸ (show O G v∈f.val by rw [labels];simp))
    (by rw [y];exact T.vertex_ne _) xy.symm).1
  exact ⟨labels,lay,dir⟩

theorem received (few : ears M.diagram≤1) (i : Fin P.size) (j : Fin (width M P whole i)) :
    Step M.diagram (atom M P whole i j) (left M P whole i j) (right M P whole i j) :=
  directed_step M.diagram (mixed_span M P whole few) (atom_incidence M P whole i j).2.1
    (atom_incidence M P whole i j).2.2

end
end DiskCovering.N30.Lower.Classification.EighteenFan.OuterPairs
