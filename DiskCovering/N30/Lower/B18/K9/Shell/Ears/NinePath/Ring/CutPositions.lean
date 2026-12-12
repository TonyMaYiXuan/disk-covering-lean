module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.PrivateReceivers
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.ManyExit

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan B15.PositiveCells.ShellFan B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=Q M.diagram)

private theorem site_injective (s : Fin P.size) : Function.Injective (site M P whole s):=by
  intro i j h
  have e:=congrArg M.diagram.boundary.owner h
  rw [serial_eq,serial_eq] at e
  have indices:=congrArg Fin.val ((star M P whole s).vertex.injective e)
  change i.val+1=j.val+1 at indices
  exact Fin.ext (by omega)

/-- A cut incident at the support of a shell-shell edge has to sit at
the end of the preceding shell path or at the start of the following path. -/
private theorem cut_location {z : Fin M.diagram.B} {s i : Fin P.size} (support : P.support i=O M.diagram z)
    (p : Fin (width M P whole s)) (atZ : O M.diagram z∈(atom M P whole s p).val) :
    (s=i → p.val+1=width M P whole s) ∧ (s=finRotate P.size i → p.val=0):=by
  let D:=M.diagram
  have inside : P.vertex s∈Q D:=whole ▸ (Finset.mem_inter.mp (P.vertex_mem s)).1
  rw [(atom_incidence M P whole s p).1,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at atZ
  have edge:=atZ.resolve_left (fun eq=>out D z (eq.symm ▸ inside))
  have zidx : index M P i=z:=D.boundary.owner_injective ((DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq D.boundary P i).trans support)
  have lower:=p.isLt
  constructor
  · intro e
    subst s
    have eq:=(last_serial M P whole i).trans zidx
    rcases edge with a|b
    · have bad:=congrArg Fin.val (site_injective M P whole i (eq.trans (D.boundary.owner_injective a)))
      change width M P whole i=p.val at bad
      omega
    · have good:=congrArg Fin.val (site_injective M P whole i (eq.trans (D.boundary.owner_injective b)))
      exact good.symm
  · intro e
    subst s
    have prev : previous P (finRotate P.size i)=i:=(finRotate P.size).symm_apply_apply i
    have eq:=(first_serial M P whole (finRotate P.size i)).trans ((congrArg (index M P) prev).trans zidx)
    rcases edge with a|b
    · exact (congrArg Fin.val (site_injective M P whole _ (eq.trans (D.boundary.owner_injective a)))).symm
    · have bad:=congrArg Fin.val (site_injective M P whole _ (eq.trans (D.boundary.owner_injective b)))
      change 0=p.val+1 at bad
      omega

/-- The endpoints z are the same actual owner. l and r name the two
distinct original SOO triangles subscribed to the two OOO faces. -/
structure Slots {span : MixedSpan M.diagram} (A : TwoCuts M.diagram span) where
  owner : Fin M.diagram.B
  touch : Touch M.diagram A owner
  shell : Fin P.size
  support : P.support shell=O M.diagram owner
  single : spokes M P owner={shell}
  l : Fin (width M P whole shell)
  r : Fin (width M P whole (finRotate P.size shell))
  last_index : l.val+1=width M P whole shell
  first_index : r.val=0
  left_step : jump M P whole shell l=2
  right_step : jump M P whole (finRotate P.size shell) r=2
  named : (atom M P whole shell l=A.x.val ∧ atom M P whole (finRotate P.size shell) r=A.y.val) ∨
    (atom M P whole shell l=A.y.val ∧ atom M P whole (finRotate P.size shell) r=A.x.val)

theorem cut_positions (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (hk : P.size=9) (t : M.diagram.Face) (center : t.val=deepSites M.diagram.center)
    {span : MixedSpan M.diagram} (A : TwoCuts M.diagram span) : Nonempty (Slots M P whole A):=by
  let D:=M.diagram
  obtain ⟨z,touch,one⟩:=DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Many.sole M P hm hb two whole hk t center A
  obtain ⟨i,sp,sup,cuts,_⟩:=single_patch M P whole A z touch one
  have ends (f : Subscribers D) (k : Fin D.B) (e : Ear D f.val k) (h : z=k ∨ z=N D (N D k)) :
      O D z∈f.val.val:=h.elim (fun h=>h.symm ▸ e.endpoints.1) (fun h=>h.symm ▸ e.endpoints.2)
  have zh : (z=A.i ∨ z=N D (N D A.i)) ∧ (z=A.j ∨ z=N D (N D A.j)):=by
    rcases touch with ⟨u,rfl⟩|⟨u,rfl⟩
    · exact ⟨Or.inr u.symm,Or.inl rfl⟩
    · exact ⟨Or.inl rfl,Or.inr u.symm⟩
  have mk (f : Subscribers D) (k : Fin D.B) (e : Ear D f.val k) (atZ : O D z∈f.val.val)
      (s : Fin P.size) (eq : f.val.val∩Q D={P.vertex s}) :
      ∃p : Fin (width M P whole s),atom M P whole s p=f.val ∧ jump M P whole s p=2 ∧
        (s=i → p.val+1=width M P whole s) ∧ (s=finRotate P.size i → p.val=0):=by
    have membership:=Finset.mem_inter.mp (eq.symm ▸ Finset.mem_singleton_self (P.vertex s))
    obtain ⟨p,l,step,_⟩:=cut_at M P whole hb hm span f k e s membership.1
    exact ⟨p,l,step,cut_location M P whole sup p (l.symm ▸ atZ)⟩
  have X:=mk A.x A.i A.first (ends A.x A.i A.first zh.1)
  have Y:=mk A.y A.j A.second (ends A.y A.j A.second zh.2)
  rcases cuts with ⟨x,y,_⟩|⟨y,x,_⟩
  · obtain ⟨p,l,sl,done,_⟩:=X i x
    obtain ⟨q,r,sr,_,start⟩:=Y _ y
    exact ⟨⟨z,touch,i,sup,sp,p,q,done rfl,start rfl,sl,sr,Or.inl ⟨l,r⟩⟩⟩
  · obtain ⟨p,l,sl,done,_⟩:=Y i y
    obtain ⟨q,r,sr,_,start⟩:=X _ x
    exact ⟨⟨z,touch,i,sup,sp,p,q,done rfl,start rfl,sl,sr,Or.inr ⟨l,r⟩⟩⟩

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
