module

public import DiskCovering.N30.Lower.B18.TwoEarsTurn
public import DiskCovering.N30.Lower.B18.Planar.Run

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open B15.PositiveCells.ShellFan B16.StarFaceGeometry DiskCovering.N30.Lower.B18.TwoEars TwoEars.Fan
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Basic.VectorAngle
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=Q M.diagram)

private theorem middle_orient (s : Fin P.size) (j : Fin (width M P whole s)) :
    let D:=M.diagram;let p:=D.center (P.vertex s)
    0<orient (D.center (O D (left M P whole s j))) (D.center (O D (right M P whole s j))) p:=by
  let D:=M.diagram
  obtain ⟨labels,_,side⟩:=atom_incidence M P whole s j
  obtain ⟨k,hk,_,_,_,bk,ak,pos⟩:=directed_edge_owners D.normalizedCover _ side
  rw [labels,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hk
  have eq:=hk.resolve_right (fun h=>h.elim (fun e=>ak e.symm) (fun e=>bk e.symm))
  simpa only [eq] using pos

private theorem polar_edge (span : Classification.ShortCaps.MixedSpan M.diagram) (s : Fin P.size) (j : Fin (width M P whole s)) :
    let D:=M.diagram
    0<cross (D.center (O D (left M P whole s j))) (D.center (O D (right M P whole s j))) :=by
  let D:=M.diagram
  rcases jump_shape_of_span M P whole span s j with ⟨_,one,_⟩|⟨_,two,ear⟩
  · rw [one];exact Classification.OwnerEdgeGeometry.owner_gap_positive D _
  · rw [two]
    let f : Subscribers D:=⟨_,(atom_incidence M P whole s j).2.1⟩
    exact positive_cut D (D.rho_lt.trans radius_lt_upperRadius) (f:=f) ear

/-- Two consecutive original SOO faces have the same shell receiver and the
same middle owner. Their two angles at that owner equal the two radial
inclinations, including the case of a reflex total angle. -/
theorem receiver_turn (span : Classification.ShortCaps.MixedSpan M.diagram) (s : Fin P.size)
    (b c : Fin (width M P whole s)) (next : b.val+1=c.val) :
    let D:=M.diagram
    let k:=right M P whole s b
    angleAt (O D k) (atom M P whole s b)+angleAt (O D k) (atom M P whole s c)=
      eta D k (left M P whole s b)+eta D k (right M P whole s c):=by
  let D:=M.diagram
  let i:=left M P whole s b;let j:=right M P whole s b;let k:=right M P whole s c
  let f:=atom M P whole s b;let g:=atom M P whole s c
  let S:=P.vertex s
  have join : left M P whole s c=j:=congrArg (site M P whole s) (Fin.ext next.symm)
  have x:=middle_orient M P whole s b
  have y:=middle_orient M P whole s c
  have ab:=polar_edge M P whole span s b
  have bc:=polar_edge M P whole span s c
  dsimp only at x y ab bc
  rw [join] at y bc
  let I:=vsub (D.center (O D i)) (D.center (O D j))
  let S':=vsub (D.center S) (D.center (O D j))
  let K:=vsub (D.center (O D k)) (D.center (O D j))
  let O':=vsub (0,0) (D.center (O D j))
  have first : 0<cross S' I:=by
    change 0<orient (D.center (O D j)) (D.center S) (D.center (O D i))
    rw [orient_rotate];exact x
  have last : 0<cross K S':=y
  have ca : 0<cross O' I:=by
    change 0<cross (D.center (O D i)) (D.center (O D j)) at ab
    dsimp only [O',I,cross,vsub] at *;linarith only [ab]
  have cb : 0<cross K O':=by
    change 0<cross (D.center (O D j)) (D.center (O D k)) at bc
    dsimp only [O',K,cross,vsub] at *;linarith only [bc]
  have inQ : S∈Q D:=whole ▸ (Finset.mem_inter.mp (P.vertex_mem s)).1
  have distinct (v : Fin D.B) : O D v≠S:=fun e=>out D v (e.symm ▸ inQ)
  have nIJ : O D i≠O D j:=by intro e;change 0<cross (D.center (O D i)) (D.center (O D j)) at ab;rw [e] at ab;simp only [cross] at ab;linarith only [ab]
  have nJK : O D j≠O D k:=by intro e;change 0<cross (D.center (O D j)) (D.center (O D k)) at bc;rw [e] at bc;simp only [cross] at bc;linarith only [bc]
  have lf : f.val={S,O D i,O D j}:=(atom_incidence M P whole s b).1
  have lg : g.val={S,O D j,O D k}:=by simpa only [join] using (atom_incidence M P whole s c).1
  have a : angleAt (O D j) f=angle S' I:=named_angle (by rw [lf];simp) (by rw [lf];simp) (by rw [lf];simp)
    (distinct _) nIJ.symm (distinct _).symm
  have d : angleAt (O D j) g=angle K S':=named_angle (by rw [lg];simp) (by rw [lg];simp) (by rw [lg];simp)
    nJK (distinct _) (distinct _)
  change angleAt (O D j) f+angleAt (O D j) g=angle O' I+angle O' K
  rw [a,d,angle_symm O' K]
  have one:=angle_pos_lt_pi_of_cross_pos first;have two:=angle_pos_lt_pi_of_cross_pos last
  have outer:=angle_pos_lt_pi_of_cross_pos ca;have inner:=angle_pos_lt_pi_of_cross_pos cb
  apply lift_mod (add_nonneg one.1.le two.1.le) (by linarith only [one.2,two.2]) (add_pos outer.1 inner.1)
    (by linarith only [outer.2,inner.2])
  rw [Real.Angle.coe_add,Real.Angle.coe_add,positive_mod first,positive_mod last,positive_mod ca,positive_mod cb]
  abel

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath
