module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Capped.Exit
meta import DiskCovering.N30.Lower.Classification.EighteenFan.Capped.Exit

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.Capped
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree B17Profile.SevenArc.SeventeenProfile B17Profile.SeventeenProfile B17Profile.Path.SeventeenProfile
open scoped BigOperators
noncomputable section

abbrev Rest := Fin 4
def leftLength (s : Rest) : ℕ := if s.val<2 then 3 else 4
def midLength (s : Rest) : ℕ := if s=1 then 2 else if s=3 then 1 else 0
def originalColour (s : Rest) (i : I) : Fin 3 :=
  let a:=leftLength s;let b:=midLength s
  if i.val<a then 0 else if a+b ≤ i.val ∧ i.val<a+b+4 then 2 else 1
def originalPort (s : Rest) (j : Fin 4) : I :=
  let a:=leftLength s;let b:=midLength s
  Fin.ofNat 9 (if j=0 then 0 else if j=1 then a else if j=2 then a+b else a+b+4)

private theorem read_runs : ∀w : I→Fin 3,DiskCovering.N30.Lower.Classification.EighteenFan.Bands.cuts w 0≤2 → DiskCovering.N30.Lower.Classification.EighteenFan.Bands.cuts w 2≤2 → DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w 2=4 →
    (DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w 0=3 ∨ DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w 0=4) →
    (∃k : I,∀i,w (k+i)=paint 2 i) ∨ (∃k : I,∃s : Rest,∀i,w (k+i)=originalColour s i):=by native_decide
private theorem turns : ∀s : Rest,∀j : Fin 4,
    (originalColour s ((finRotate 9).symm (originalPort s j))=DiskCovering.N30.Lower.Classification.EighteenFan.Bands.leaf j ∧ originalColour s (originalPort s j)≠DiskCovering.N30.Lower.Classification.EighteenFan.Bands.leaf j) ∨
    (originalColour s ((finRotate 9).symm (originalPort s j))≠DiskCovering.N30.Lower.Classification.EighteenFan.Bands.leaf j ∧ originalColour s (originalPort s j)=DiskCovering.N30.Lower.Classification.EighteenFan.Bands.leaf j):=by decide +kernel

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

/-- In increasing order of leaf degree, only the two shared-end versions
of (3,2,4) or (4,1,4) survive. Mark both original deep sites and all
four actual two-deep faces in each allowed clockwise word. -/
theorem original (hk : P.size=9) (hb : M.diagram.B=18) (hn : M.diagram.m=30)
    (whole : originalBlock M.root=interiorSites M.diagram.center)
    {x y z : Fin M.diagram.m} (deep : deepSites M.diagram.center={x,y,z})
    (xy : VoronoiAdjacent M.diagram.center x y) (yz : VoronoiAdjacent M.diagram.center y z)
    (xz : x≠z) (no : ¬VoronoiAdjacent M.diagram.center x z)
    (order : (neighbors M.diagram.center x).card≤(neighbors M.diagram.center z).card) :
    ∃ (s : Rest) (T : DiskCovering.N30.Lower.Classification.EighteenFan.Bands.MarkedRuns M P hk (originalColour s) (originalPort s)),
      T.site 0=x ∧ T.site 1=y ∧ T.site 2=z ∧
      (neighbors M.diagram.center x).card=leftLength s+2 ∧
      (neighbors M.diagram.center y).card=9-leftLength s ∧
      (neighbors M.diagram.center z).card=6:=by
  let D:=M.diagram;let deg:=fun v=>(neighbors D.center v).card
  have dx : x∈deepSites D.center:=by rw [deep];simp
  have dy : y∈deepSites D.center:=by rw [deep];simp
  have dz : z∈deepSites D.center:=by rw [deep];simp
  have rev : ¬VoronoiAdjacent D.center z x:=fun h=>no h.symm
  have bottom (v : Fin D.m) (h : v∈deepSites D.center) : 4≤deg v:=interior_degree_at_least_four D.normalizedCover
    D.prepared.private_points v (mem_interiorSites.mp (Finset.mem_sdiff.mp h).1)
  have top:=DiskCovering.N30.Lower.Classification.EighteenFan.Five.leaf_six M P hk hb hn whole dz dy dx yz.symm xy.symm xz.symm rev
  have middle:=DiskCovering.N30.Lower.Classification.EighteenFan.Seven.deep_degree M P hk hb hn whole y dy
  have count : deg x+deg y+deg z=17:=by
    have n : edgeCount D x y z=2:=by simp [D,edgeCount,xy,yz,no]
    rcases DiskCovering.N30.Lower.Classification.EighteenEar.graph M P hn hb hk whole xy.1 xz yz.1 deep with ⟨_,sum⟩|⟨e,_⟩
    · exact sum
    · dsimp only [D] at n; omega
  have a45 : ¬(deg x=4 ∧ deg z=5):=fun h=>DiskCovering.N30.Lower.Classification.EighteenFan.Bands.path_excluded M P hk hb hn whole deep xy yz xz no (Or.inl h)
  have a46 : ¬(deg x=4 ∧ deg z=6):=fun h=>path_excluded M P hk hb hn whole deep xy yz xz no (Or.inl h)
  have a55 : ¬(deg x=5 ∧ deg z=5):=fun h=>path_excluded M P hk hb hn whole deep xy yz xz no (Or.inr (Or.inl h))
  change deg z≤6 at top;change deg y≤8 at middle;change deg x≤deg z at order
  have low:=bottom x dx
  have last : deg z=6:=by omega
  have first : deg x=5 ∨ deg x=6:=by omega
  obtain ⟨w,fx,fz,cx,cz,_,physical⟩:=DiskCovering.N30.Lower.Classification.EighteenFan.Bands.original_runs M P hk hb hn whole deep xy yz xz no
  change DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w 0+2=deg x at fx
  change DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w 2+2=deg z at fz
  rcases read_runs w cx cz (by omega) (by omega) with ⟨k,band⟩|⟨k,s,band⟩
  · have cross : ∀j : Fin 4,
        (paint 2 ((finRotate 9).symm (ports 2 j))=DiskCovering.N30.Lower.Classification.EighteenFan.Bands.leaf j ∧ paint 2 (ports 2 j)≠DiskCovering.N30.Lower.Classification.EighteenFan.Bands.leaf j) ∨
        (paint 2 ((finRotate 9).symm (ports 2 j))≠DiskCovering.N30.Lower.Classification.EighteenFan.Bands.leaf j ∧ paint 2 (ports 2 j)=DiskCovering.N30.Lower.Classification.EighteenFan.Bands.leaf j):=by decide +kernel
    obtain ⟨T,_,_,_⟩:=physical k (paint 2) (ports 2) band cross
    exact (excluded T hb.le whole).elim
  · obtain ⟨T,t0,t1,t2⟩:=physical k (originalColour s) (originalPort s) band (turns s)
    have wordcount : ∀ (w : I→Fin 3) (k : I) (s : Rest),
        (∀i,w (k+i)=originalColour s i) → DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w 0=leftLength s:=by native_decide
    have n:=wordcount w k s band
    exact ⟨s,T,t0,t1,t2,
      by dsimp only [deg,D] at fx; omega,
      by dsimp only [deg,D] at count fx last; omega,last⟩

end
end DiskCovering.N30.Lower.Classification.EighteenFan.Capped
