module

public import DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTenCap
public import DiskCovering.N30.Lower.B18.TwoEarsPairs

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Cap DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Labels
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B16Profile.SixteenProfile DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Labels
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open B16.StarFaceGeometry B16.StarAngleSupport B18.TwoEars
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

/-- Both positions of the cap in a three-by-three-by-three fan have the
same payment on their actual two collar edges. A cap with only one
rim edge has a stronger separate bound. -/
theorem excluded (hm : M.diagram.m=30) (hb : M.diagram.B=17) (hk : P.size=10)
    (whole : originalBlock M.root=Q M.diagram) (shape : Classification.OriginalShape.Shape M P)
    (two : ears M.diagram=2) : False:=by
  let D:=M.diagram;let F:=layer D (Q D) 3;let G:=layer D (Q D) 2;let Z:=deepSites D.center
  let w:=fun _ : Fin D.m=>(0.27:ℝ)
  let c:=fun f : D.Face=>area f upperRadius+0.27*sector D Z f
  let d:=fun i : Fin P.size=>High.outer D (P.outsideFace i)
  let E:=directEdges M P
  let I:=E.image P.insideFace
  let V:=(Finset.univ : Finset (Fin P.size))\E
  obtain ⟨one,six⟩:=High.one_shell_face M P hm hb hk whole shape two
  obtain ⟨s,cap⟩:=Finset.card_eq_one.mp one
  obtain ⟨t,full⟩:=High.triangle M P hm hb hk whole shape two
  have Z3 : Z.card=3:=by rw [show Z=t.val from full.symm,t.card]
  have num:=owner_partition M.diagram
  have block : (originalBlock M.root).card=13:=by rw [whole];change (interiorSites M.diagram.center).card=13;omega
  have shapeFaces:=shape.faces
  have fc : F.card=14:=by
    dsimp only [F]; rw [core_card, ←whole]
    show (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)).card=14
    omega
  obtain ⟨ns,nd⟩:=counts D fc Z3 six s t cap full
  have included : I⊆group D 1:=by
    intro f hf;obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hf
    exact Finset.mem_filter.mpr ⟨(core_iff D _).mpr ((P.inside_subset i).trans whole.subset),
      (Classification.B17Profile.Ten.SeventeenProfile.nonpure_incidence M P whole (Finset.mem_filter.mp hi).2).1⟩
  have ci : I.card=E.card:=Finset.card_image_of_injOn (direct_inj M P whole)
  have k1:=Finset.card_le_card included
  have k2:=direct_count M P hk
  change 10≤E.card+2*(shellTriangles D).card at k2
  rw [one] at k2
  have cases : E.card=8 ∨ E.card=9:=by omega
  have cv : V.card=10-E.card:=by
    dsimp only [V]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have member (i : Fin P.size) (hv : i∈V) : P.insideFace i=s:=by
    have missed:=(Finset.mem_sdiff.mp hv).2
    have yes : P.insideFace i∈shellTriangles D:=by
      by_contra no;exact missed (Finset.mem_filter.mpr ⟨Finset.mem_univ _,no⟩)
    exact Finset.mem_singleton.mp (cap ▸ yes)
  have direct (i : Fin P.size) (hi : i∈E) : c (P.insideFace i)+d i≤2.3226:=by
    have out (j : Fin P.size) : P.vertex j∉Z:=fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem j)).2
    have support : ∀ x : ℝ,0≤x → x≤1 → chordCapacity (0.27:ℝ) x+chordCapacity (-0.54) x≤(2.3226:ℝ) := by
      intro x lo hi
      simpa only [Rat.cast_ofScientific] using
        High.joint 0.27 2.3226 (by norm_num) (by norm_num) (by norm_num [AngleSupport.piBill]) acute_checked lo hi
    exact Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.paired_at M P whole i Z (out _) (out _)
      (Classification.B17Profile.Ten.SeventeenProfile.nonpure_incidence M P whole (Finset.mem_filter.mp hi).2).1 support
  have paired:=Finset.sum_le_sum direct
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at paired
  have image : (∑i∈E,c (P.insideFace i))=∑f∈I,c f:=(Finset.sum_image (direct_inj M P whole)).symm
  rw [image] at paired
  have sp (f : D.Face) (hf : f∈group D 1\I) : c f≤1.5965:=
    Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.one_deep_at D 0.27 1.5965 (fun _ hx=>Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=0.27) (C:=1.5965)
      (by norm_num) (by norm_num) single_checked hx) hU f (Finset.mem_filter.mp (Finset.mem_sdiff.mp hf).1).2
  have dp (f : D.Face) (hf : f∈group D 2) : c f≤0.27*Real.pi+1.0305:=by
    apply Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.two_deep_at D 0.27 1.0305 (by norm_num) _ hU f (Finset.mem_filter.mp hf).2
    intro u hu
    linarith only [Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (s:=-0.27) (cap:=1.0305) (q:=-0.27) (C:=1.0305)
      (by norm_num) (by norm_num) opposite_checked hu]
  have singles:=Finset.sum_le_sum sp
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset included,ns,ci] at singles
  have doubles:=Finset.sum_le_sum dp
  rw [Finset.sum_const,nd,nsmul_eq_mul,Nat.cast_ofNat] at doubles
  have center : c t≤1.2991+0.27*Real.pi:=by
    have flat:=Classification.B17Profile.Marked.SeventeenProfile.scaled_face D hU.le t (t.labels_mem 0)
    have fee:=AngleSupport.flat_single (angle_domain (t.labels_mem 0))
    have ang : sector D Z t=Real.pi:=by rw [sector_on,show Z=t.val from full.symm,Finset.inter_self,face_angles]
    dsimp only [c];rw [ang];linarith only [flat,fee]
  have cap0 : c s=area s upperRadius:=by
    have mem : s∈group D 0:=by rw [Cap.pure,cap];simp
    have zero : s.val∩Z=∅:=Finset.card_eq_zero.mp (Finset.mem_filter.mp mem).2
    simp only [c,sector_on,zero,Finset.sum_empty,mul_zero,add_zero]
  have cvSum:=Finset.sum_sdiff (Finset.subset_univ E) (f:=d)
  change (∑i∈V,d i)+(∑i∈E,d i)=∑i,d i at cvSum
  have land:=partition D c
  rw [Cap.pure,cap,three D t full,Finset.sum_singleton,Finset.sum_singleton] at land
  have si:=Finset.sum_sdiff included (f:=c)
  have floor:=High.need M P hm.le hb two whole w
  have eq (f : M.diagram.Face) : core M.diagram w f=c f:=by
    simp only [core,w,c,sector,Z,Finset.mul_sum]
    rfl
  simp_rw [eq] at floor
  have outside : (∑f∈G,High.outer D f)=∑i,d i:=by
    have go : Finset.univ.image P.outsideFace=layer D (Q D) 2:=(Classification.B17Profile.Path.SeventeenProfile.outer_image M P whole).trans (by rw [whole])
    rw [show G=Finset.univ.image P.outsideFace from go.symm,Finset.sum_image (rim_faces_injective M P).injOn]
  change 25.685+(∑v∈Z,w v)*(2*Real.pi)≤(∑f∈F,c f)+∑f∈G,High.outer D f at floor
  rw [outside] at floor
  simp only [w,Finset.sum_const,Z3,nsmul_eq_mul,Nat.cast_ofNat] at floor
  rcases cases with eight|nine
  · obtain ⟨i,j,ij,vs⟩:=Finset.card_eq_two.mp (show V.card=2 by omega)
    have hi : i∈V:=by rw [vs];simp
    have hj : j∈V:=by rw [vs];simp
    have price:=two_rim M P whole hk s ij (member _ hi) (member _ hj)
    change area s upperRadius+d i+d j≤2.807 at price
    rw [vs,Finset.sum_pair ij] at cvSum
    rw [eight] at paired singles
    norm_num only [Nat.cast_ofNat,Nat.reduceSub,Nat.cast_one,one_mul] at paired singles
    linarith only [floor,price,cap0,cvSum,land,paired,si,singles,doubles,center,Real.pi_gt_d6]
  · obtain ⟨i,vs⟩:=Finset.card_eq_one.mp (show V.card=1 by omega)
    have hi : i∈V:=by rw [vs];simp
    have same:=member i hi
    have pureF : P.insideFace i∈shellTriangles D:=by rw [same,cap];simp
    have support : ∀ x : ℝ,0≤x → x≤1 → chordCapacity 0 x+chordCapacity (-0.54) x≤(2.0607:ℝ) := by
      intro x lo hi
      simpa only [Rat.cast_zero,Rat.cast_ofScientific] using
        High.joint 0 2.0607 (by norm_num) (by norm_num) (by norm_num [AngleSupport.piBill]) (by rw [zero_sub];exact flat_checked) lo hi
    have price:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.pure_pair_at M P 0.27 0.54 2.0607 support whole i pureF
    change c (P.insideFace i)+d i≤2.0607 at price
    rw [same] at price
    rw [vs,Finset.sum_singleton] at cvSum
    rw [nine] at paired singles
    norm_num only [Nat.cast_ofNat,Nat.reduceSub,Nat.cast_zero,zero_mul] at paired singles
    linarith only [floor,price,cvSum,land,paired,si,singles,doubles,center,Real.pi_gt_d6]

theorem at_most_one (hm : M.diagram.m=30) (hb : M.diagram.B=17) (hk : P.size=10)
    (whole : originalBlock M.root=Q M.diagram) (shape : Classification.OriginalShape.Shape M P) : ears M.diagram≤1:=by
  have limit:=Classification.OriginalEarPrice.seventeen_at_most_two M.diagram M.root hm.le hb (M.diagram.rho_lt.trans radius_lt_upperRadius)
  have no : ears M.diagram≠2:=fun h=>excluded M P hm hb hk whole shape h
  omega

end
end DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen
