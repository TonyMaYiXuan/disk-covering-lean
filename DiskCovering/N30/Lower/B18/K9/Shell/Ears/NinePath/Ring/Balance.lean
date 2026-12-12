module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.EdgeGeometry

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarFaceGeometry DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink
open DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {b : ℝ} (D : RadialStrictVoronoiCover n b) {span : MixedSpan D} (A : TwoCuts D span)

private theorem separation :
    A.i≠A.j ∧ A.i≠N D A.i ∧ A.i≠N D A.j ∧ A.j≠N D A.i ∧ A.j≠N D A.j:=by
  have dis:=Classification.B17Profile.Outer.SeventeenProfile.disjoint_edges D span A.diff;rw [A.lx,A.ly] at dis
  have h (x y : Fin D.B) (a : x∈({A.i,N D A.i}:Finset _)) (b : y∈({A.j,N D A.j}:Finset _)) :
      x≠y:=fun eq=>Finset.disjoint_left.mp dis a (eq.symm ▸ b)
  have ne (k : Fin D.B):k≠N D k:=fun e=>(boundary_labels D k).2.2 (congrArg (O D) e)
  exact ⟨h _ _ (by simp) (by simp),ne _,h _ _ (by simp) (by simp),(h _ _ (by simp) (by simp)).symm,ne _⟩

private theorem survives {z : Fin D.B} : z∈kept D A ↔ z≠N D A.i ∧ z≠N D A.j:=by simp [kept]

theorem next_slot (z : Fin D.B) (alive : z∈kept D A) :
    right D A z∈kept D A ∧ left D A (right D A z)=z:=by
  obtain ⟨ij,ii,ij',ji,jj⟩:=separation D A
  obtain ⟨za,zb⟩:=(survives D A).mp alive
  have next {x y : Fin D.B} : N D x=N D y ↔ x=y:=D.boundary.next_injective.eq_iff
  have back (k : Fin D.B) : prev D.boundary (N D k)=k:=(eq_prev_of_next D.boundary rfl).symm
  rw [survives]
  by_cases eq : z=A.i
  · subst z
    simp [right,next,left,ii.symm,ji.symm]
  by_cases en : z=A.j
  · subst z
    simp [right,left,ij.symm,next,jj.symm,ij'.symm,ij]
  simp [right,left,eq,en,next,za.symm,zb.symm,back]

def step (z : ↥(kept D A)) : ↥(kept D A):=⟨right D A z.val,(next_slot D A z.val z.property).1⟩

def advance : ↥(kept D A) ≃ ↥(kept D A):=Equiv.ofBijective (step D A) (Finite.injective_iff_bijective.mp (by
  intro a b eq
  have h:=congrArg (fun t : ↥(kept D A)=>left D A t.val) eq
  change left D A (right D A a.val)=left D A (right D A b.val) at h
  exact Subtype.ext ((next_slot D A a.val a.property).2.symm.trans (h.trans (next_slot D A b.val b.property).2))))

theorem reindex (f : Fin D.B→Fin D.B→ℝ) :
    ringSum D A f=∑s∈kept D A,f s (right D A s):=by
  let U:=(Finset.univ : Finset (Fin D.B))\slots D A.i A.j
  let K:=({A.i,A.j}:Finset (Fin D.B))
  obtain ⟨ij,ii,ij',ji,jj⟩:=separation D A
  have cap : kept D A=U∪K:=by
    ext z
    simp only [kept,U,K,slots,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_union,
      Finset.mem_insert,Finset.mem_singleton]
    by_cases x : z=A.i <;> by_cases y : z=A.j <;> simp_all
  have dis : Disjoint U K:=by
    apply Finset.disjoint_left.mpr
    intro s hu hK
    have miss:=(Finset.mem_sdiff.mp hu).2
    rcases Finset.mem_insert.mp hK with e|e
    · exact miss (e.symm ▸ (show A.i∈slots D A.i A.j by simp [slots]))
    · have es:=Finset.mem_singleton.mp e
      exact miss (es.symm ▸ (show A.j∈slots D A.i A.j by simp [slots]))
  have rot : (∑s∈U,f s (right D A s))=∑s∈U,f s (N D s):=by
    apply Finset.sum_congr rfl
    intro s hu
    have miss:=(Finset.mem_sdiff.mp hu).2
    have x : s≠A.i:=fun eq=>miss (eq.symm ▸ (show A.i∈slots D A.i A.j by simp [slots]))
    have y : s≠A.j:=fun eq=>miss (eq.symm ▸ (show A.j∈slots D A.i A.j by simp [slots]))
    simp [right,x,y]
  rw [cap,Finset.sum_union dis,rot,show (∑s∈K,f s (right D A s))=f A.i (N D (N D A.i))+f A.j (N D (N D A.j)) by
    dsimp only [K]; rw [Finset.sum_pair ij];simp [right,ij.symm]]
  dsimp only [ringSum,U]
  ring

theorem endpoint_sum (v : Fin D.B→ℝ) :
    ringSum D A (fun j k=>v j*eta D j k+v k*eta D k j)=
      ∑s∈kept D A,v s*(eta D s (left D A s)+eta D s (right D A s)):=by
  let K:=kept D A
  let f:=fun s : Fin D.B=>v s*eta D s (left D A s)
  let g:=fun s : Fin D.B=>v (right D A s)*eta D (right D A s) s
  have move:=(advance D A).sum_comp (fun s : ↥K=>f s.val)
  have eq : (∑s∈K,g s)=∑s∈K,f s:=by
    rw [Finset.sum_subtype K (fun _=>Iff.rfl),Finset.sum_subtype K (fun _=>Iff.rfl)]
    refine (Finset.sum_congr rfl (fun s _=>?_)).trans move
    change v (right D A s.val)*eta D (right D A s.val) s.val=
      v (right D A s.val)*eta D (right D A s.val) (left D A (right D A s.val))
    rw [(next_slot D A s.val s.property).2]
  rw [reindex,Finset.sum_add_distrib]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib,add_comm _ (∑s∈kept D A,v s*eta D s (right D A s))]
  exact congrArg ((∑s∈kept D A,v s*eta D s (right D A s))+·) eq

theorem full_turn (hU : D.rho<upperRadius) : ringSum D A (turn D)=2*Real.pi:=by
  have reg (i : Fin D.B) : turn D i (N D i)=edgeTurn D i:=(ite_eq_left (Classification.OwnerEdgeGeometry.owner_gap_positive D i).le).symm
  have cut (i : Fin D.B) : turn D i (N D (N D i))=edgeTurn D i+edgeTurn D (N D i):=(Classification.OwnerTriangle.double_angle D i hU).symm
  have dis:=Classification.B17Profile.Outer.SeventeenProfile.disjoint_edges D span A.diff;rw [A.lx,A.ly] at dis
  have sep:=separation D A
  have all:=Finset.sum_sdiff (Finset.subset_univ (slots D A.i A.j)) (f:=edgeTurn D)
  rw [slots,Finset.sum_union dis,Finset.sum_pair sep.2.1,Finset.sum_pair sep.2.2.2.2,full_turns] at all
  dsimp only [ringSum];simp_rw [reg,cut]
  linarith only [all]

/-- This identity uses the 38 retained faces and the 16 retained owner
edges in the nine-shell case. Each endpoint angle is assigned to its own
directed edge and every internal squared-edge charge cancels. -/
theorem balance (hU : D.rho<upperRadius) (m : ℝ) (w : Fin D.m→ℝ) (v : Fin D.B→ℝ)
    (fee : Fin D.m×Fin D.m→ℝ) (skew : ∀ e,fee e+fee e.swap=0) :
    (∑f∈remaining D,(area f upperRadius+angles D A w v f+trace D fee f))+
    ringSum D A (fun j k=>m*turn D j k-wedge D j k-fee (O D j,O D k)-(v j*eta D j k+v k*eta D k j))=
      2*Real.pi*(m+∑s∈Q D,w s):=by
  have L:=ledger D hU A w v fee skew
  have F:=full_turn D A hU
  have E:=endpoint_sum D A v
  rw [L,←E]
  simp only [reindex,Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [reindex] at F
  rw [F]
  ring

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
