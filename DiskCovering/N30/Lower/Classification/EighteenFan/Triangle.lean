module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Rim

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B17Profile.SevenArc.SeventeenProfile B17Profile.SeventeenProfile B17Profile.Path.SeventeenProfile B16Profile.SixteenProfile.Rim DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

/-- At a triangular deep core, each deep site meets three complementary
faces and at most five original DSS faces. -/
theorem triangle_charge (hk : P.size=9) (hb : M.diagram.B=18) (hn : M.diagram.m=30)
    (whole : originalBlock M.root=interiorSites M.diagram.center)
    (t : M.diagram.Face) (fd : t.val=deepSites M.diagram.center)
    (x : Fin M.diagram.m) (hx : x∈t.val) (R : OriginalRim M P hk) :
    (fiber M P R.W x).card+3=(neighbors M.diagram.center x).card := by
  let D:=M.diagram
  have free:=DiskCovering.N30.Lower.Classification.EighteenEar.no_shell_face M P hk hb.le whole
  have dx : x∈deepSites D.center:=fd ▸ hx
  have inc:=incidence_of_injective M P R.W (faithful R whole free) dx
  rw [residue_eq R free] at inc
  obtain ⟨y,z,yz,others⟩:=Finset.card_eq_two.mp (show (t.val.erase x).card=2 by rw [Finset.card_erase_of_mem hx,t.card])
  have yy : y∈t.val.erase x:=by rw [others];simp
  have zz : z∈t.val.erase x:=by rw [others];simp
  obtain ⟨yx,hy⟩:=Finset.mem_erase.mp yy
  obtain ⟨zx,hz⟩:=Finset.mem_erase.mp zz
  have labels:=face_vertices_of_three D.normalizedCover t yx.symm zx.symm yz hx hy hz
  have total:=owner_partition D
  rw [←whole] at total
  have count : (originalBlock M.root).card=12:=by dsimp only [D] at total; omega
  have sub : deepSites D.center⊆originalBlock M.root:=by rw [whole];exact Finset.sdiff_subset
  have cnt:=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.face_count D.normalizedCover M.root M.deep sub (by omega) P
  have core : (layer D (interiorSites D.center) 3).card=13:=by rw [core_card,←whole];omega
  obtain ⟨K⟩:=B17Profile.Marked.SeventeenProfile.patch D yx.symm zx.symm yz (fd.symm.trans labels) t labels
  obtain ⟨outside,tl,tm,_,lm,_,_⟩:=B17Profile.Marked.SeventeenProfile.outside_rim M P yx.symm zx.symm yz
    (fd.symm.trans labels) K whole free core hk
  have rest : DiskCovering.N30.Lower.Classification.EighteenEar.residual M P={K.t,K.l,K.m,K.r}:=outside
  have tx : x∈K.t.val:=by rw [K.central];simp
  have bill : ((DiskCovering.N30.Lower.Classification.EighteenEar.residual M P).filter (fun f=>x∈f.val)).card=3:=by
    rw [rest]
    have sub : ({K.t,K.l,K.m,K.r} : Finset D.Face).filter (fun f=>x∈f.val)={K.t,K.l,K.m}:=by
      ext f
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨rfl|rfl|rfl|rfl,hf⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact (K.right.2.2 hf).elim
      · rintro (rfl|rfl|rfl)
        · exact ⟨Or.inl rfl,tx⟩
        · exact ⟨Or.inr (Or.inl rfl),K.left.1⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)),K.middle.1⟩
    rw [sub,Finset.card_insert_of_notMem (by simp [tl,tm]),Finset.card_insert_of_notMem (by simp [lm]),
      Finset.card_singleton]
  omega

theorem triangle_degree (hk : P.size=9) (hb : M.diagram.B=18) (hn : M.diagram.m=30)
    (whole : originalBlock M.root=interiorSites M.diagram.center)
    (t : M.diagram.Face) (fd : t.val=deepSites M.diagram.center)
    (x : Fin M.diagram.m) (hx : x∈t.val) : (neighbors M.diagram.center x).card≤8 := by
  have free:=DiskCovering.N30.Lower.Classification.EighteenEar.no_shell_face M P hk hb.le whole
  obtain ⟨R⟩:=original M P hk whole free
  have charge:=triangle_charge M P hk hb hn whole t fd x hx R
  have bound:=at_most_five R hb.le whole x (triangle_borders R.W R.T t fd x (fd ▸ hx))
  omega

end
end DiskCovering.N30.Lower.Classification.EighteenFan
