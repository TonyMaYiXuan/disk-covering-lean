module

public import DiskCovering.N30.Lower.Classification.B17Profile.SevenArc.Payment
public import DiskCovering.N30.Lower.Classification.B17Profile.ShellPorts

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.SevenArc.SeventeenProfile
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N30.Lower.Classification.PhysicalRim
open DiskCovering.N30.Lower.Classification.TwoFanTours DiskCovering.N30.Lower.Classification.TwoFanProjection DiskCovering.N30.Lower.Classification.TwoFanFootprints DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R} {Q : Finset (Fin D.m)}
variable (P : Data D.center Q) (hk : P.size=9) (b : Fin P.size)

theorem wrapped (hU : D.rho<upperRadius) :
    gap P hk b 8+gap P hk b 0+gap P hk b 1 =
      DiskCovering.Geometry.Basic.SignedAngle.value (raw P hk b 8) (raw P hk b 2) := by
  let idx (j : ℕ) : Fin 9 := ⟨(8+j)%9, Nat.mod_lt _ (by decide)⟩
  let path:=fun j : ℕ=>raw P hk b (idx j)
  have pos (i : Fin 9) : 0<length (raw P hk b i):=by
    have a:=carrier_radius D P (index hk b i)
    have u : upperRadius<1/2:=by norm_num [upperRadius,upperRadiusQ]
    change 0<length (carrier P (index hk b i)); linarith only [a,hU,u]
  have next (j : ℕ) : idx (j+1)=finRotate 9 (idx j):=by
    apply Fin.ext; rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]; dsimp only [idx]; omega
  have bound (j : ℕ) : |DiskCovering.Geometry.Basic.SignedAngle.turn (path j) (path (j+1))|≤0.127 := by
    dsimp only [path,raw]
    rw [next,index_next,DiskCovering.Geometry.Basic.SignedAngle.turn,abs_div,abs_of_pos (by positivity : 0<2*Real.pi),
      div_le_iff₀ (by positivity)]
    have h:=DiskCovering.N30.Lower.Classification.TwoFanProjection.angle_cap P hU (index hk b (idx j))
    have hcap : (TwoFan.Prices.cap : ℝ) ≤ 0.127 * (2 * Real.pi) := by
      norm_num [TwoFan.Prices.cap]; linarith only [Real.pi_gt_d4]
    exact h.trans hcap
  have endBound : |DiskCovering.Geometry.Basic.SignedAngle.turn (path 0) (path 3)|≤1/2:=by
    rw [DiskCovering.Geometry.Basic.SignedAngle.abs_turn,div_le_iff₀ (by positivity)]
    linarith only [(DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc (path 0) (path 3)).2]
  have transport:=DiskCovering.N30.Lower.Geometry.ShortTurnPath.prefix_eq_turn_of_edge_bound (p:=path) (n:=3) (F:=0.127) (G:=1/2)
    (fun j _=>pos _) (fun j _=>bound j) endBound (by norm_num)
  change (∑ i∈Finset.range 3,DiskCovering.Geometry.Basic.SignedAngle.turn (path i) (path (i+1)))=_ at transport
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,DiskCovering.Geometry.Basic.SignedAngle.turn] at transport
  change DiskCovering.Geometry.Basic.SignedAngle.value (raw P hk b 8) (raw P hk b 0)/(2*Real.pi)+
    DiskCovering.Geometry.Basic.SignedAngle.value (raw P hk b 0) (raw P hk b 1)/(2*Real.pi)+
    DiskCovering.Geometry.Basic.SignedAngle.value (raw P hk b 1) (raw P hk b 2)/(2*Real.pi)=
    DiskCovering.Geometry.Basic.SignedAngle.value (raw P hk b 8) (raw P hk b 2)/(2*Real.pi) at transport
  rw [←add_div,←add_div] at transport
  exact (div_left_inj₀ (by positivity : 2*Real.pi≠0)).mp transport

theorem forbidden (hU : D.rho<upperRadius) (hB : D.B≤17)
    (hw : (∑ j,DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P j) (carrier P (finRotate P.size j)))=1)
    (e : D.Face) (labels : e.val={vertex P hk b 0,vertex P hk b 1,vertex P hk b 2}) : False := by
  let O:=fun i : Fin 9=>owner D P (index hk b i)
  let pts:=fun i : Fin 7=>raw P hk b (slot i)
  let g:=fun i : Fin 7=>DiskCovering.Geometry.Basic.SignedAngle.value (pts i) (pts (finRotate 7 i))
  have nxt : ∀ i : Fin 7,i≠6 → slot (finRotate 7 i)=finRotate 9 (slot i):=by decide +kernel
  have short (i : Fin 7) (hi : i≠6) : g i=gap P hk b (slot i):=by
    dsimp only [g,pts,gap]; rw [nxt i hi]
  have close : g 6=gap P hk b 8+gap P hk b 0+gap P hk b 1:=(wrapped P hk b hU).symm
  have total (v : Fin 7→ℝ) : (∑ i,v i)=v 0+v 1+v 2+v 3+v 4+v 5+v 6:=by
    simp [Fin.sum_univ_succ]; ring
  have all (v : Fin 9→ℝ) : (∑ i,v i)=v 0+v 1+v 2+v 3+v 4+v 5+v 6+v 7+v 8:=by
    simp [Fin.sum_univ_succ]; ring
  have τ:=(angular_data P hk b hU hw).2.1
  rw [all] at τ
  have loc : ∀ f : Fin 9→ℝ, f (slot 0)+f (slot 1)+f (slot 2)+f (slot 3)+f (slot 4)+f (slot 5)
      +(f 8+f 0+f 1)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8 := by
    intro f; change f 2+f 3+f 4+f 5+f 6+f 7+(f 8+f 0+f 1)=_; ring
  have circuit : (∑ i,g i)=2*Real.pi:=by
    rw [total,short 0 (by decide),short 1 (by decide),short 2 (by decide),short 3 (by decide),
      short 4 (by decide),short 5 (by decide),close,loc,τ]
  have substep : length (vsub (raw P hk b 8) (raw P hk b 2))≤4*D.rho:=by
    let X:=D.center (vertex P hk b 0)
    let Y:=D.center (vertex P hk b 2)
    have e0 : vertex P hk b 0∈e.val:=by rw [labels]; simp
    have e2 : vertex P hk b 2∈e.val:=by rw [labels]; simp
    have center : length (vsub X Y)≤2*D.rho:=
      Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg (D.witness_rods e e0) (D.witness_rods e e2)
    have a : length (vsub (raw P hk b 8) X)≤D.rho:=by
      have h:=length_le_radius_of_sqDist_le D.radius_nonneg (carrier_rods D P (index hk b 8)).2.1
      have e : finRotate P.size (index hk b 8)=index hk b 0:=(index_next hk b 8).symm
      rw [e] at h
      exact h
    have z : length (vsub (raw P hk b 2) Y)≤D.rho:=
      length_le_radius_of_sqDist_le D.radius_nonneg (carrier_rods D P (index hk b 2)).1
    have t:=length_vsub_triangle (raw P hk b 8) X (raw P hk b 2)
    have s:=length_vsub_triangle X Y (raw P hk b 2)
    rw [length_vsub_swap Y (raw P hk b 2)] at s
    linarith only [a,z,t,s,center]
  apply excluded D hU hB O
    (DiskCovering.N30.Lower.Classification.TwoFanMultiplicity.reindex P hk b (DiskCovering.N30.Lower.Classification.TwoFanMultiplicity.physical P hk hU (by omega) hw)) g circuit
  · intro i
    by_cases end' : i=6
    · subst i
      have price:=long_price P hU (index hk b 8) (index hk b 2) substep
      exact (le_abs_self _).trans price
    · rw [short i end']
      simp only [cap,ite_eq_right end',O,nxt i end',gap,raw,index_next]
      exact short_price P hU _
  · intro i hi eq
    exact duplicated P hU eq

end
end DiskCovering.N30.Lower.Classification.B17Profile.SevenArc.SeventeenProfile

namespace DiskCovering.N30.Lower.Classification.B17Profile.SevenArc.SeventeenProfile
open DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile (shellTriangles)
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N30.Lower.Classification.PhysicalRim DiskCovering.N30.Lower.Classification.TwoFanTours
open scoped Classical BigOperators
noncomputable section

def NineEarFree {ρ : ℝ} (M : StrictModel ρ) : Prop :=
  ∀ P : Data M.diagram.center (originalBlock M.root),P.size=9 → shellTriangles M.diagram=∅

theorem nine_ear_free {ρ : ℝ} (M : StrictModel ρ) (hm : M.diagram.m=29) (hb : M.diagram.B=17) :
    NineEarFree M := by
  intro P size
  let D:=M.diagram
  have hall:=(DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile.physical M hm hb).1
  have sub : deepSites D.center⊆originalBlock M.root:=by rw [hall]; exact Finset.sdiff_subset
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have hw:=signed_carrier_winding D M.root hU sub P
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have shell:=(Finset.mem_filter.mp he).2
  have all : e.val⊆originalBlock M.root∩shellSites D.center:=fun t ht=>
    Finset.mem_inter.mpr ⟨hall.symm ▸ (Finset.mem_filter.mp (shell ht)).1,shell ht⟩
  obtain ⟨b,labels⟩:=DiskCovering.N30.Lower.Classification.TwoFanEars.locate P size (DiskCovering.N30.Lower.Classification.TwoDeepEdge.short_order size P.vertex (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent D.center)
    (DiskCovering.N30.Lower.Classification.NineRimChords.short_chords D hU P size hw)) e all
  have id0 : index size b 0=b:=by simp [index]
  have id1 : index size b 1=finRotate P.size b:=(index_next size b 0).trans (congrArg (finRotate P.size) id0)
  have id2 : index size b 2=finRotate P.size (finRotate P.size b):=
    (index_next size b 1).trans (congrArg (finRotate P.size) id1)
  exact SeventeenProfile.forbidden P size b hU (by omega) hw e (by simpa only [vertex,id0,id1,id2] using labels)

end
end DiskCovering.N30.Lower.Classification.B17Profile.SevenArc.SeventeenProfile
