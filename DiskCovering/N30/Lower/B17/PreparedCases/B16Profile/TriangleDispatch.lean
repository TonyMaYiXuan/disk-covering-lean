module

public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.LabelTriangle
public import DiskCovering.N30.Lower.Classification.B16Profile.LabelDispatch
public import DiskCovering.N30.Lower.Classification.B16Profile.TrianglePrices

@[expose] public section

namespace DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.Classification.SixteenProfile.TriangleDispatch
open DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile (at_most_one_shell ten_three)
open DiskCovering.N30.Lower.Classification (StrictModel owner_partition)
open Root (radius_lt_upperRadius)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N30.Lower.Classification.B17Profile.Path.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.Outer.SeventeenProfile B16.StarFaceGeometry DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.Classification.SixteenProfile.LabelLedger DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.LabelLedger DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.LabelDispatch DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.LabelPrices DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.TrianglePrices
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem no577 (hn : M.diagram.m=29) (hb : M.diagram.B=16) (whole : originalBlock M.root=Q M.diagram)
    (hk : P.size=10) (zero : shellTriangles M.diagram=∅) {x y z : Fin M.diagram.m}
    (Z : deepSites M.diagram.center={x,y,z}) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (t : M.diagram.Face) (dt : t.val=deepSites M.diagram.center)
    (dx : (neighbors M.diagram.center x).card=5) (dy : (neighbors M.diagram.center y).card=7)
    (dz : (neighbors M.diagram.center z).card=7) : False := by
  let D:=M.diagram
  let w:=pick x y 0.58 (-0.08) (-0.08)
  let A:=pick x y 2.5112 1.8715 1.8715
  have hU:=(D.rho_lt.trans radius_lt_upperRadius).le
  have charges:=zero_triangle M P hn hb whole hk zero Z xy xz yz t dt w A 1.9122 1.133 1.9122 1.8296
    (select D Z xy xz yz pair58 pairNeg pairNeg)
    (by intro f a b; simpa [w,pick,xy.symm] using positive_negative D hU x y f a b)
    (by intro f a b; simpa [w,pick,xy.symm,xz.symm,yz.symm] using two_negative D hU yz f a b)
    (by intro f a b; simpa [w,pick,xz.symm,yz.symm] using swap D (positive_negative D hU x z) f a b)
    (by intro f a b c; simpa [w,pick,xy.symm,xz.symm,yz.symm] using center577 D hU xy xz yz f a b c)
  apply DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.LabelBalance.contradiction M P hn hb whole charges
  norm_num [triangleBill,dx,dy,dz,Z,w,A,pick,xy,xy.symm,xz,xz.symm,yz,yz.symm]
  linarith only [Real.pi_gt_d6]

theorem no567 (hn : M.diagram.m=29) (hb : M.diagram.B=16) (whole : originalBlock M.root=Q M.diagram)
    (hk : P.size=10) (one : (shellTriangles M.diagram).card=1) {x y z : Fin M.diagram.m}
    (Z : deepSites M.diagram.center={x,y,z}) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (t : M.diagram.Face) (dt : t.val=deepSites M.diagram.center)
    (dx : (neighbors M.diagram.center x).card=5) (dy : (neighbors M.diagram.center y).card=6)
    (dz : (neighbors M.diagram.center z).card=7) : False := by
  let D:=M.diagram
  let w:=pick x y 0.64 0.39 0
  let A:=pick x y 2.5734 2.3186 1.946
  let S:=pick x y 2.0542 1.7381 1.2991
  have hU:=(D.rho_lt.trans radius_lt_upperRadius).le
  have charges:=one_triangle M P hn hb whole hk one Z xy xz yz t dt w A 2.4574 1.7381 2.0542 2.4574
    (select D Z xy xz yz pair64 pair39 (fun _ h k=>DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.OnePath.ear_pair h k))
    (by intro f a b; simpa [w,pick,xy.symm] using positive_pair D hU xy f a b)
    (by intro f a b; simpa [w,pick,xy.symm,xz.symm,yz.symm] using with_zero D hU s39 y z f a b)
    (by intro f a b; simpa [w,pick,xz.symm,yz.symm] using swap D (with_zero D hU s64 x z) f a b)
    (by intro f a b c; simpa [w,pick,xy.symm,xz.symm,yz.symm] using center567 D hU (z:=z) xy f a b c)
    S (-0.5192)
    (by
      intro v hv
      rw [Z] at hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl|rfl
      · simpa [w,S,pick,Supports] using s64
      · simpa [w,S,pick,xy.symm,Supports] using s39
      · simpa [w,S,pick,xz.symm,yz.symm,Supports] using s0)
    (by
      intro v hv
      rw [Z] at hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl|rfl <;> norm_num [A,S,pick,xy.symm,xz.symm,yz.symm])
  apply DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.LabelBalance.contradiction M P hn hb whole charges
  norm_num [triangleBill,dx,dy,dz,Z,w,A,pick,xy,xy.symm,xz,xz.symm,yz,yz.symm]
  linarith only [Real.pi_gt_d6]

/-- The labelled DSS, DDS, DDD and SOO payments rule out every five-valent
deep star of a triangle, for both permissible shell-ear counts. -/
theorem six_le (hn : M.diagram.m=29) (hb : M.diagram.B=16) (t : M.diagram.Face)
    (dt : t.val=deepSites M.diagram.center) {x : Fin M.diagram.m} (dx : x∈deepSites M.diagram.center) :
    6≤(neighbors M.diagram.center x).card := by
  let D:=M.diagram
  let Z:=deepSites D.center
  obtain ⟨P,S,whole,hk,dc,_,_⟩:=ten_three M hn hb
  have c : (Z.erase x).card=2:=by rw [Finset.card_erase_of_mem dx,dc]
  obtain ⟨y,z,yz,others⟩:=Finset.card_eq_two.mp c
  have ym : y∈Z.erase x:=by rw [others]; simp
  have zm : z∈Z.erase x:=by rw [others]; simp
  obtain ⟨yx,dy⟩:=Finset.mem_erase.mp ym
  obtain ⟨zx,dz⟩:=Finset.mem_erase.mp zm
  have de : Z={x,y,z}:=by dsimp only [Z,D] at *; rw [←Finset.insert_erase dx,others]
  have X : x∈t.val:=by rw [dt]; exact dx
  have Y : y∈t.val:=by rw [dt]; exact dy
  have V : z∈t.val:=by rw [dt]; exact dz
  have e : edgeCount D x y z=3:=by simp [edgeCount,DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D t yx.symm X Y,
    DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D t zx.symm X V,DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D t yz Y V]
  have own:=owner_partition D
  change D.B+(Q M.diagram).card=D.m at own
  rw [←whole] at own
  have cf : (layer D (Q D) 3).card=14:=by rw [core_card,←whole]; have f:=S.faces; dsimp only [D] at own ⊢; omega
  have sum:=triple_census D yx.symm zx.symm yz de
  rw [cf,e,ite_eq_left rfl] at sum
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have a:=DiskCovering.N30.Lower.Classification.FourStar.five_le D dx hn (Or.inl hb) hU
  have b:=DiskCovering.N30.Lower.Classification.FourStar.five_le D dy hn (Or.inl hb) hU
  have c':=DiskCovering.N30.Lower.Classification.FourStar.five_le D dz hn (Or.inl hb) hU
  have upperY:=DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.EightFive.seven_max M hn hb dy
  have upperZ:=DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.EightFive.seven_max M hn hb dz
  dsimp only [D] at a b c' upperY upperZ sum ⊢
  by_contra! low
  have five : (neighbors M.diagram.center x).card=5:=by omega
  rcases Nat.eq_zero_or_pos (shellTriangles M.diagram).card with zero|positive
  · exact no577 M P hn hb whole hk (Finset.card_eq_zero.mp zero) de yx.symm zx.symm yz t dt five (by omega) (by omega)
  · have maxEar:=at_most_one_shell M hn hb
    have one : (shellTriangles M.diagram).card=1:=by omega
    by_cases ly : (neighbors M.diagram.center y).card=6
    · exact no567 M P hn hb whole hk one de yx.symm zx.symm yz t dt five ly (by omega)
    · have flip : Z={x,z,y}:=by rw [de]; ext v; simp [or_comm]
      exact no567 M P hn hb whole hk one flip zx.symm yx.symm yz.symm t dt five (by omega) (by omega)

end
end DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.Classification.SixteenProfile.TriangleDispatch
