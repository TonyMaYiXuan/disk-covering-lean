module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Seven.Catalog
public import DiskCovering.N30.Lower.Classification.EighteenFan.Path

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.Seven
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.N30.Lower.Classification.TwoFanTours DiskCovering.N30.Lower.Classification.TwoFanProjection DiskCovering.N30.Lower.Classification.PhysicalRim DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=9) (b : Fin P.size) (d : Kind) (v : Fin M.diagram.m)

def label {n : ℕ} {r : ℝ} {D : RadialStrictVoronoiCover n r} {Q : Finset (Fin D.m)}
    (P : Data D.center Q) (hk : P.size=9) (b : Fin P.size) (d : Kind) (v : Fin D.m) (i : I) :=
  if live d i then vertex P hk b i else v

private theorem joint_exists (deep : v∈deepSites M.diagram.center)
    (given : ∀ i,live d i → VoronoiAdjacent M.diagram.center v (vertex P hk b i)) (i : I) :
    ∃ p : Point,sqDist p (M.diagram.center v)≤M.diagram.rho^2 ∧
      sqDist p (M.diagram.center (label P hk b d v i))≤M.diagram.rho^2 ∧
      sqDist p (M.diagram.center (label P hk b d v (finRotate 9 i)))≤M.diagram.rho^2 := by
  let D:=M.diagram
  have single (j : I) (on : live d j) : ∃ f : D.Face,v∈f.val ∧ vertex P hk b j∈f.val:=by
    have tally:=interior_pair_faces_card D.normalizedCover (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (Finset.mem_sdiff.mp deep).1) (given j on)
    have card2 : (Finset.univ.filter (fun f : D.Face=>v∈f.val ∧ vertex P hk b j∈f.val)).card = 2 := tally
    obtain ⟨f,hf⟩:=Finset.card_pos.mp (card2.symm ▸ (by decide : 0 < 2))
    exact ⟨f,(Finset.mem_filter.mp hf).2⟩
  by_cases a : live d i <;> by_cases c : live d (finRotate 9 i)
  · have side : VoronoiAdjacent D.center (vertex P hk b i) (vertex P hk b (finRotate 9 i)):=by
      simp only [vertex,index_next];exact DiskCovering.N30.Lower.Classification.TwoDeepEdge.ring_edge D P _
    obtain ⟨f,e⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover
      D.prepared.private_points (given i a) side (given _ c).symm
    exact ⟨D.witness f,D.witness_rods f (by rw [e];simp),
      D.witness_rods f (by dsimp only [label]; rw [ite_eq_left a,e]; simp),
      D.witness_rods f (by dsimp only [label]; rw [ite_eq_left c,e]; simp)⟩
  · obtain ⟨f,h,u⟩:=single i a
    simpa only [label,ite_eq_left a,ite_eq_right c] using
      (show ∃ p : Point,sqDist p (D.center v)≤D.rho^2 ∧ sqDist p (D.center (vertex P hk b i))≤D.rho^2 ∧
          sqDist p (D.center v)≤D.rho^2 from ⟨D.witness f,D.witness_rods f h,D.witness_rods f u,D.witness_rods f h⟩)
  · obtain ⟨f,h,u⟩:=single _ c
    simpa only [label,ite_eq_right a,ite_eq_left c] using
      (show ∃ p : Point,sqDist p (D.center v)≤D.rho^2 ∧ sqDist p (D.center v)≤D.rho^2 ∧
          sqDist p (D.center (vertex P hk b (finRotate 9 i)))≤D.rho^2 from
        ⟨D.witness f,D.witness_rods f h,D.witness_rods f h,D.witness_rods f u⟩)
  · exact ⟨D.center v,by dsimp only [D]; simp [sqDist]; exact sq_nonneg _,
      by dsimp only [D,label]; rw [ite_eq_right a]; simp [sqDist]; exact sq_nonneg _,
      by dsimp only [D,label]; rw [ite_eq_right c]; simp [sqDist]; exact sq_nonneg _⟩

def source (q : I→Point) (k : V) : Point :=
  if h : k.val<9 then raw P hk b ⟨k.val,h⟩
  else if k.val<18 then M.diagram.center (vertex P hk b ⟨(k.val-9)%9,Nat.mod_lt _ (by decide)⟩)
  else if k.val=18 then M.diagram.center v
  else q ⟨(k.val-19)%9,Nat.mod_lt _ (by decide)⟩

private theorem radial (q : I→Point) (i : I) : source M P hk b v q (node i.val)=raw P hk b i:=by
  simp [source,node,Nat.mod_eq_of_lt (show i.val<28 by omega),i.isLt]

private theorem center (q : I→Point) (i : I) : source M P hk b v q (shell i)=M.diagram.center (vertex P hk b i):=by
  simp [source,node,shell,Nat.mod_eq_of_lt (show 9+i.val<28 by omega),show ¬9+i.val<9 by omega,
    show 9+i.val<18 by omega,Nat.mod_eq_of_lt i.isLt]

private theorem inner (q : I→Point) : source M P hk b v q (node 18)=M.diagram.center v:=by simp [source,node]

private theorem hub (q : I→Point) (i : I) : source M P hk b v q (joint i)=q i:=by
  simp [source,node,joint,Nat.mod_eq_of_lt (show 19+i.val<28 by omega),show ¬19+i.val<9 by omega,
    show ¬19+i.val<18 by omega,show 19+i.val≠18 by omega,Nat.mod_eq_of_lt i.isLt]

private theorem tip (q : I→Point) (i : I) :
    source M P hk b v q (radialSite d i)=M.diagram.center (label P hk b d v i):=by
  by_cases h : live d i <;> simp only [radialSite,label,h,ite_true,ite_false,center,inner]

theorem excluded (hb : M.diagram.B≤18) (whole : originalBlock M.root=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites M.diagram.center)
    (deep : v∈deepSites M.diagram.center)
    (given : ∀ i,live d i → VoronoiAdjacent M.diagram.center v (vertex P hk b i)) : False := by
  let D:=M.diagram
  obtain ⟨F⟩:=frame M P hk b hb whole
  choose q deepRod leftRod rightRod using joint_exists M P hk b d v deep given
  let z:=fun i=>F.convert (source M P hk b v q i)
  refine DiskCovering.N30.Lower.Classification.EighteenFan.Force.paid (n := 19) (edge d) (row d) (accepted d) F.g F.a F.t F.cap F.turn F.aperture F.supply
    F.radial F.limit z ?_ ?_
  · intro i
    have ix : Fin.castAdd 19 i=node i.val:=by apply Fin.ext;change i.val=i.val%28;exact (Nat.mod_eq_of_lt (by omega)).symm
    simpa only [z,ix,radial] using F.pin i
  · intro e
    apply F.rods
    have kinds : ∀ d : Kind,∀ e : Rod,
        (∃ i : I,edge d e=(node i.val,shell i) ∨ edge d e=(node i.val,shell (finRotate 9 i))) ∨
        (∃ i : I,edge d e=(joint i,radialSite d i) ∨ edge d e=(joint i,radialSite d (finRotate 9 i)) ∨
          edge d e=(joint i,node 18)):=by decide +kernel
    have rim (i : I) : sqDist (raw P hk b i) (D.center (vertex P hk b i))≤D.rho^2 ∧
        sqDist (raw P hk b i) (D.center (vertex P hk b (finRotate 9 i)))≤D.rho^2:=by
      simp only [raw,vertex,index_next];exact ⟨(carrier_rods D P _).1,(carrier_rods D P _).2.1⟩
    rcases kinds d e with ⟨i,eq|eq⟩|⟨i,eq|eq|eq⟩
    · simpa only [eq,radial,center] using (rim i).1
    · simpa only [eq,radial,center] using (rim i).2
    · simpa only [eq,hub,tip] using leftRod i
    · simpa only [eq,hub,tip] using rightRod i
    · simpa only [eq,hub,inner] using deepRod i

end
end DiskCovering.N30.Lower.Classification.EighteenFan.Seven
