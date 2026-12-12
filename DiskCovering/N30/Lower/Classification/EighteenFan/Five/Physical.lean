module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Five.Payment
public import DiskCovering.N30.Lower.Classification.EighteenFan.Seven.Exit

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.Five
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification.TwoFanTours DiskCovering.N30.Lower.Classification.TwoFanProjection DiskCovering.N30.Lower.Classification.TwoFanFootprints DiskCovering.N30.Lower.Classification.TwoFanRadialGeometry DiskCovering.N30.Lower.Classification.TwoFanRoleData DiskCovering.N30.Lower.Classification.PhysicalRim
open TwoFan.Prices.Radial TwoFan.Radial.Prices DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=9) (b : Fin P.size)
def slot (j : Fin 5) : Fin 6:=j.castLE (by decide)

private theorem actual_rods (v : Fin M.diagram.m) (touch : ∀ j : Fin 5,v∈(faceAt P hk b (slot j)).val)
    (e : E5) : sqDist (readPoint M P hk b v (firstEdge e).1) (readPoint M P hk b v (firstEdge e).2)≤M.diagram.rho^2:=by
  let D:=M.diagram
  have rim (i : I) : sqDist (raw P hk b i) (D.center (vertex P hk b i))≤D.rho^2 ∧
      sqDist (raw P hk b i) (D.center (vertex P hk b (finRotate 9 i)))≤D.rho^2:=by
    simp only [raw,vertex,index_next];exact ⟨(carrier_rods D P _).1,(carrier_rods D P _).2.1⟩
  have inside (j : Fin 5) : sqDist (D.witness (faceAt P hk b (slot j))) (D.center (vertex P hk b (atIndex (slot j))))≤D.rho^2 ∧
      sqDist (D.witness (faceAt P hk b (slot j))) (D.center (vertex P hk b (finRotate 9 (atIndex (slot j)))))≤D.rho^2 ∧
      sqDist (D.witness (faceAt P hk b (slot j))) (D.center v)≤D.rho^2:=by
    obtain ⟨_,_,a,c,_⟩:=directed_edge_owners D.normalizedCover _ (P.inside_edge (index hk b (atIndex (slot j))))
    simp only [vertex,index_next];exact ⟨D.witness_rods _ a,D.witness_rods _ c,D.witness_rods _ (touch j)⟩
  have table : ∀ e : E5,
      (∃ i : I,firstEdge e=(node i.val,node (9+i.val)) ∨ firstEdge e=(node i.val,node (9+(finRotate 9 i).val))) ∨
      (∃ j : Fin 5,firstEdge e=(node (19+(slot j).val),node (9+(atIndex (slot j)).val)) ∨
        firstEdge e=(node (19+(slot j).val),node (9+(finRotate 9 (atIndex (slot j))).val)) ∨
        firstEdge e=(node (19+(slot j).val),node 18)):=by decide +kernel
  rcases table e with ⟨i,h|h⟩|⟨j,h|h|h⟩
  · simpa only [h,anchor,shell] using (rim i).1
  · simpa only [h,anchor,shell] using (rim i).2
  · simpa only [h,joint,shell] using (inside j).1
  · simpa only [h,joint,shell] using (inside j).2.1
  · simpa only [h,joint,DiskCovering.N30.Lower.Classification.EighteenFan.deep] using (inside j).2.2

structure RoleData (g t : I→ℝ) where
  role : Role
  amount : I→ℝ
  gaps : ∀ i,g i≤(gapCap role i:ℝ)
  range : ∀ i,0≤amount i ∧ amount i≤0.219806
  inactive : ∀ i,i∉active role → amount i=0
  budget : (supply role:ℝ)≤∑ i,amount i
  radial : ∀ i,poly (amount (group role i))≤t i
  aperture_gap : ∀i,g i≤0.794-1.03*((amount (group role i))^2+(amount (group role (finRotate 9 i)))^2)

theorem actual_roles (hb : M.diagram.B≤18) (whole : originalBlock M.root=interiorSites M.diagram.center)
    (F : DiskCovering.N30.Lower.Classification.EighteenFan.Frame M P hk b) : Nonempty (RoleData F.g F.t) := by
  let D:=M.diagram
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have sub : deepSites D.center⊆originalBlock M.root:=by rw [whole];exact Finset.sdiff_subset
  have hw:=signed_carrier_winding D M.root hU sub P
  obtain ⟨r,C⟩:=encode (DiskCovering.N30.Lower.Classification.TwoFanMultiplicity.reindex P hk b (DiskCovering.N30.Lower.Classification.TwoFanMultiplicity.physical P hk hU (by omega) hw))
  have R:=physical_of_coding D P hk b hU (by dsimp only [D]; omega) hw C
  let a:=amount D P hk b r
  have range (i : I) : 0≤a i ∧ a i≤0.219806:=by
    have hr:=R.bounds i
    dsimp only [usableCap] at hr
    by_cases q:i∈active r <;> simp only [q,ite_true,ite_false,Rat.cast_zero] at hr
    · exact ⟨hr.1,by simp only [a,apertureCap] at hr ⊢; exact hr.2.trans (by norm_num)⟩
    · exact ⟨hr.1,hr.2.trans (by norm_num)⟩
  have cost : (supply r:ℝ)≤∑ i,a i:=by
    let Z:=(active r).image (site D P hk b)
    have inj : Set.InjOn (site D P hk b) (active r):=C.injective
    have card : Z.card=(if r=0 then 9 else 8):=by
      dsimp only [Z]; rw [Finset.card_image_of_injOn inj]
      exact (show ∀ r : Fin 10,(active r).card=(if r=0 then 9 else 8) by decide +kernel) r
    have total : (∑ i,a i)=∑ j∈Z,D.halfArc j:=by
      dsimp only [Z]; rw [Finset.sum_image inj];simp [a,amount,Finset.sum_ite_mem]
    have limit:=DiskCovering.N30.Lower.Classification.TwoFanFootprints.budget D hU Z
    have B : (D.B:ℝ)≤18:=by exact_mod_cast hb
    rw [card] at limit
    rw [total];by_cases q:r=0 <;> simp [supply,q] at limit ⊢ <;> linarith only [limit,B,Real.pi_gt_d6]
  refine ⟨⟨r,a,F.g_eq.symm ▸ R.angles,range,(fun i off=>by simp [a,amount,off]),cost,?_,?_⟩⟩
  · intro i
    dsimp only [a];rw [amount_rep D P hk b C,F.t_eq]
    exact actual D P hU _
  · intro i
    have bound:=B17Profile.SevenArc.SeventeenProfile.short_price P hU (index hk b i)
    simp only [a,amount_rep D P hk b C,F.g_eq,DiskCovering.N30.Lower.Classification.TwoFanProjection.gap,raw,index_next]
    simpa only [B17Profile.SevenArc.SeventeenProfile.mass,aperture] using bound

theorem forbidden (hb : M.diagram.B≤18) (whole : originalBlock M.root=interiorSites M.diagram.center)
    (v : Fin M.diagram.m) : ¬∀ j : Fin 5,v∈(faceAt P hk b (slot j)).val:=by
  intro touch
  obtain ⟨F⟩:=frame M P hk b hb whole
  obtain ⟨S⟩:=actual_roles M P hk b hb whole F
  let z:=fun i=>F.convert (readPoint M P hk b v i)
  refine paid S.role (witness S.role) (accepted S.role) F.g S.amount F.t S.gaps F.cap F.turn S.range
    S.inactive S.budget S.radial F.limit z ?_ (fun e=>F.rods _ _ (actual_rods M P hk b v touch e))
  intro i
  have eq : Fin.castAdd 16 i=node i.val:=by apply Fin.ext;change i.val=i.val%25;exact (Nat.mod_eq_of_lt (by omega)).symm
  dsimp only [z];rw [eq,anchor,F.pin]

end
end DiskCovering.N30.Lower.Classification.EighteenFan.Five
