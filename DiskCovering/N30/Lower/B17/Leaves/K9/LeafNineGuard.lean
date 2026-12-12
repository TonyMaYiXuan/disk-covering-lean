module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRun

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineGuard
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRoles DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineInterval DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRun Classification.B17Profile.Outer.SeventeenProfile
open scoped Classical
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
variable {p x : Fin D.m} (L : PhysicalLeaf D p x)

include L in
/-- At least one true unit boundary edge of the pendant fan has the pendant as its third site.
That edge prevents the other shell receivers from making a second turn. -/
theorem unit (V : Roles D (p:=p) (x:=x)) : ∃t<V.q,
    x∈(Classification.BoundaryFacePrices.face D (path D V.a (V.l+t))).val := by
  let adj:=fun t=>VoronoiAdjacent D.center x (D.boundary.owner (path D V.a (V.l+t)))
  have left : adj 0:=by simpa [adj] using V.left
  have right : adj V.q:=V.right
  obtain ⟨s,sp,sq,mid⟩:=V.intermediate
  have hit : ∃t<V.q,adj t ∧ adj (t+1):=by
    rcases V.leafSpan with two|three
    · have e:s=1:=by omega
      exact ⟨0,by omega,left,by simpa [adj,e] using mid⟩
    · rcases (show s=1 ∨ s=2 by omega) with e|e
      · exact ⟨0,by omega,left,by simpa [adj,e] using mid⟩
      · exact ⟨2,by omega,by simpa [adj,e] using mid,by simpa [adj,three] using right⟩
  obtain ⟨t,tq,first,last⟩:=hit
  let u:=path D V.a (V.l+t)
  have next : path D V.a (V.l+(t+1))=D.boundary.next u:=by
    rw [←Nat.add_assoc,path_step]
  let C : Bridge D u (path D u 1):=⟨x,L.leaf_mem,first.symm,by
    rw [path_step D u 0]
    change VoronoiAdjacent D.center x (D.boundary.owner (D.boundary.next u))
    rw [←next];exact last⟩
  obtain ⟨f,labels⟩:=one_step_face D C
  have verts:=boundary_labels D u
  have step : path D u 1=D.boundary.next u:=path_step D u 0
  have eq:=common_outer_impossible D u verts.1 verts.2.1
    (show D.boundary.owner u∈f.val by rw [labels];simp)
    (show D.boundary.owner (D.boundary.next u)∈f.val by rw [←step,labels];simp)
  refine ⟨t,tq,?_⟩;rw [eq,labels];simp [C]

theorem between {k : ℕ} (s : Fin (k+1)→ℕ) {a : ℕ} (lo : s 0≤a) (hi : a<s (Fin.last k)) :
    ∃j : Fin k,s j.castSucc≤a ∧ a<s j.succ := by
  let S:=Finset.univ.filter (fun j : Fin (k+1)=>a<s j)
  have endAt : Fin.last k∈S:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  let m:=S.min' ⟨_,endAt⟩
  have above:=(Finset.mem_filter.mp (Finset.min'_mem S ⟨_,endAt⟩)).2
  have pos : 0<m.val:=by
    by_contra! no
    have e : m=0:=Fin.ext (by rw [Fin.val_zero]; omega)
    change a<s m at above;rw [e] at above;omega
  let j : Fin k:=⟨m.val-1,by have h:=m.isLt;omega⟩
  have succ : j.succ=m:=Fin.ext (by change m.val-1+1=m.val;omega)
  refine ⟨j,?_,succ.symm ▸ above⟩
  by_contra! no
  have mem : j.castSucc∈S:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,no⟩
  have low : m≤j.castSucc:=Finset.min'_le _ _ mem
  change m.val≤m.val-1 at low
  omega

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "G" => M.diagram
variable {p' x' : Fin M.diagram.m} (A : Leaf M p' x') (i : Fin P.size) (away : P.vertex i≠p')
local notation "T" => DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i

/-- Every unit edge of a nonparent receiver is physically different from every mixed
boundary edge of the leaf, including both slots represented by an original OOO ear. -/
theorem «omit» (k : ℕ) (h : k<span M P A i away) :
    x'∉(Classification.BoundaryFacePrices.face G (path G (support M P (previous P i)) k)).val := by
  let S:=slot M P A i away
  let I:=chart M P A i away
  have top : S 0+k<S (Fin.last (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRun.length M P A i)):=by
    change k<S (Fin.last (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRun.length M P A i))-S 0 at h;omega
  obtain ⟨j,jlo,jhi⟩:=between S (show S 0≤S 0+k by omega) top
  let u:=owner M P A i away j.castSucc
  let v:=owner M P A i away j.succ
  let f:=((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).face) ⟨j.val+1,by have o:=j.isLt;unfold DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRun.length at o;omega⟩
  have labels : f.val={P.vertex i,M.diagram.boundary.owner u,M.diagram.boundary.owner v}:=
    (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTransit.atom M P A i _ (label M P A i away j.castSucc) (label M P A i away j.succ)).1
  have notOwn (w : Fin M.diagram.B) : x'≠M.diagram.boundary.owner w:=fun e=>(Finset.mem_sdiff.mp A.leaf.leaf_mem).2
    (e ▸ M.diagram.boundary.owner_boundary _)
  have notShell : x'≠P.vertex i:=fun e=>outside M A (e.symm ▸ (Finset.mem_inter.mp (P.vertex_mem _)).1)
  have absent : x'∉f.val:=by rw [labels];simp [notShell,notOwn]
  have phase : path G (support M P (previous P i)) k=path G I.start (S 0+k):=by
    have at0 : path G I.start (S 0)=owner M P A i away 0:=at_offset G I (leg M P A i away 0)
    rw [←first M P A i away,←at0]
    unfold path;rw [Nat.add_comm (S 0) k,Function.iterate_add_apply]
  rw [phase]
  have atU : path G I.start (S j.castSucc)=u:=at_offset G I (leg M P A i away _)
  rcases slots M P A i away j with ⟨len,ordinary⟩|⟨len,ear⟩
  · change S j.succ=S j.castSucc+1 at len
    rw [show S 0+k=S j.castSucc by omega,atU,ordinary];exact absent
  · change S j.succ=S j.castSucc+2 at len
    have no : x'∉(Classification.BoundaryFacePrices.face G u).val:=fun h'=>(Finset.mem_sdiff.mp A.leaf.leaf_mem).2 (ear.pure h')
    rcases (show S 0+k=S j.castSucc ∨ S 0+k=S j.castSucc+1 by omega) with e|e
    · rwa [e,atU]
    · rwa [e,path_step,atU,ear.same]

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineGuard
