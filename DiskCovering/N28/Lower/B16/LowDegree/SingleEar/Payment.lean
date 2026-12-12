module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Forms
public import DiskCovering.N28.Lower.Minimality.FanArea16

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.B16.LowDegree.WeakNine
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing DiskCovering.N28.Lower.Classification.AnnularReading DiskCovering.N28.Lower.Classification.OuterEar.ClippedAnnulus
open Geometry.Basic.OrthogonalPhase Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {Q : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : DiskCovering.N28.Lower.Classification.OuterEar.Reading A Q E)
variable {k : Nat} {rev : Bool} (S : Reading k A.rim.size rev) (O : Reading 16 C.count rev) (H : DiskCovering.N28.Lower.Classification.OuterEar.ClippedAnnulus.Faces T S O)
variable (h16 : C.count=16) (hk : k≤11) (tail : Site→Point)

open Minimality.TwoSideCapacity

def clippedPolygon (C : BoundaryCycle d) (E : OwnerFace d) := DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.ownerArea C-Geometry.UnitDiskVoronoi.VoronoiStarArea.area E.val

theorem signed_triangle (hn : NormalizedCover d σ) (f : VoronoiFace d) (a b c : Fin 28)
    (edge : (a,b)∈sides f) (hc : c∈f.val) (ca : c≠a) (cb : c≠b) :
    Geometry.UnitDiskVoronoi.VoronoiStarArea.area f=(cross (d a) (d b)+cross (d b) (d c)+cross (d c) (d a))/2 := by
  obtain ⟨k,H⟩:=corner_of_edge hn f edge
  rw [H.vertices] at hc
  have ck : c=k:=Finset.mem_singleton.mp ((Finset.mem_insert.mp ((Finset.mem_insert.mp hc).resolve_left ca)).resolve_left cb)
  change area2 f/2=_
  rw [H.area,←ck]

theorem ear_area :
    DiskCovering.N28.Lower.Energy.Area.Network.area (Entry.trace (chosen T S).ear) (points T S O H h16 hk tail)=Geometry.UnitDiskVoronoi.VoronoiStarArea.area E.val := by
  let s:=chosen T S
  let a:=Fin.ofNat 16 s.first
  let b:=finRotate 16 a
  let c:=finRotate 16 b
  let o (i : Fin 16):=C.owner (O.map i)
  have h1 : Fin.ofNat 16 (s.first+1)=b := by
    apply Fin.ext; simp only [a,b,Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_ofNat,Nat.mod_add_mod]
  have h2 : Fin.ofNat 16 (s.first+2)=c := by
    apply Fin.ext; simp only [a,b,c,Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_ofNat,Nat.mod_add_mod,Nat.add_assoc]
  have set' : E.val.val={o a,o b,o c}:=by
    have H':=ear_set T S O H
    change E.val.val={o a,o (Fin.ofNat 16 (s.first+1)),o (Fin.ofNat 16 (s.first+2))} at H'
    rwa [h1,h2] at H'
  have ua : o a∈E.val.val:=by simp [set']
  have ub : o b∈E.val.val:=by simp [set']
  have uc : o c∈E.val.val:=by simp [set']
  have sep (v : Fin 16) : v≠finRotate 16 v ∧ v≠finRotate 16 (finRotate 16 v) ∧
      finRotate 16 v≠finRotate 16 (finRotate 16 v) := by revert v; decide
  have inj : Function.Injective o:=C.owner_injective.comp O.map.injective
  unfold DiskCovering.N28.Lower.Energy.Area.Network.area Entry.trace WideCore.Payment.trace Entry.ear
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.cast_one,one_mul,add_zero,own_point]
  change (cross (reflected rev (d (o a))) (reflected rev (d (o (Fin.ofNat 16 (s.first+1)))))+
    (cross (reflected rev (d (o (Fin.ofNat 16 (s.first+1))))) (reflected rev (d (o (Fin.ofNat 16 (s.first+2)))))+
    cross (reflected rev (d (o (Fin.ofNat 16 (s.first+2))))) (reflected rev (d (o a)))))/2=_
  rw [h1,h2]
  by_cases flipped : rev=true
  · have move:C.next (O.map c)=O.map b:=by simpa only [flipped,ite_true,(boundary_next_eq_finRotate C),c] using O.step b
    have dir:=boundary_face_directed C A.diagram.normalized A.diagram.radius_lt_half (O.map c) E.val uc (by rw [move]; exact ub)
    rw [move] at dir
    have eq:=signed_triangle A.diagram.normalized E.val (o c) (o b) (o a) dir ua (inj.ne (sep a).2.1) (inj.ne (sep a).1)
    simp only [reflected,flipped,ite_true,reflect_cross]
    unfold cross at eq ⊢
    linarith only [eq]
  · have step := O.step a
    simp only [flipped, Bool.false_eq_true, ite_false] at step
    have move : C.next (O.map a) = O.map b := by
      simpa only [boundary_next_eq_finRotate C, b] using step.symm
    have dir:=boundary_face_directed C A.diagram.normalized A.diagram.radius_lt_half (O.map a) E.val ua (by rw [move]; exact ub)
    rw [move] at dir
    have eq:=signed_triangle A.diagram.normalized E.val (o a) (o b) (o c) dir uc (inj.ne (sep a).2.1.symm) (inj.ne (sep a).2.2.symm)
    simpa only [reflected,ite_eq_right flipped,add_assoc] using eq.symm

theorem clipped_of_loss (sixteen : C.count=16) {r δ : ℝ} (hn : NormalizedCover d r) (hr : r<1/2) {z : Fin 28}
    (hz : z∉unitBoundaryCells d) (loss : δ*r^2≤DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.deficit d r z) (E : OwnerFace d) :
    clippedPolygon C E≤(37*(triangleCap:ℝ)-δ)*r^2 := by
  let F:=(Finset.univ : Finset (VoronoiFace d)).erase E.val
  have all:=DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.charge_faces hn (z:=z) F (by
    intro f hf
    exact Finset.mem_erase.mpr ⟨fun eq=>hz (E.property (eq ▸ hf)),Finset.mem_univ _⟩)
  have num : Fintype.card (VoronoiFace d)=38:=by
    rw [Fintype.card_coe]
    have n:=face_count C hn (hr)
    omega
  have sz : F.card=37 := by
    unfold F
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, num]
  rw [sz] at all
  have sum:=Finset.sum_erase_add (Finset.univ : Finset (VoronoiFace d)) Geometry.UnitDiskVoronoi.VoronoiStarArea.area (Finset.mem_univ E.val)
  change (∑ f∈F,Geometry.UnitDiskVoronoi.VoronoiStarArea.area f)+Geometry.UnitDiskVoronoi.VoronoiStarArea.area E.val=∑ f : VoronoiFace d,Geometry.UnitDiskVoronoi.VoronoiStarArea.area f at sum
  have own : DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.ownerArea C=∑ f : VoronoiFace d,Geometry.UnitDiskVoronoi.VoronoiStarArea.area f:=by
    rw [DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.ownerArea,DiskCovering.N28.Lower.Classification.FaceBudget.owner_eq_faces C hn (hr),Finset.sum_div]
    rfl
  have price : Geometry.UnitDiskVoronoi.VoronoiStarArea.A*r^2≤(triangleCap:ℝ)*r^2:=
    mul_le_mul_of_nonneg_right ElevenShell.StarExclusion.sharp_le_triangleCap (sq_nonneg _)
  rw [clippedPolygon,own]
  norm_num only [Nat.cast_ofNat] at all
  linarith only [all,sum,loss,price]

theorem clipped_budget (sixteen : C.count=16) (hn : NormalizedCover d upperRadius) {z : Fin 28} (hz : z∉unitBoundaryCells d)
    (hd : (neighbors d z).card=4 ∨ (neighbors d z).card=5) (E : OwnerFace d) :
    clippedPolygon C E≤(37*(triangleCap:ℝ)-27/100)*upperRadius^2 :=
  clipped_of_loss sixteen hn (by norm_num [upperRadius,upperRadiusQ]) hz (DiskCovering.N28.Lower.B16.StarArea.star_loss hn hz hd) E

theorem kept_eq (g : (chosen T S).geometry=true) :
    DiskCovering.N28.Lower.Energy.Area.Network.area (chosen T S).kept (points T S O H h16 hk tail)=clippedPolygon C E := by
  let M:=layout T S O H h16 hk tail
  have link:=DiskCovering.N28.Lower.B16.LowDegree.PortBalance.sound _ _ (Bool.and_eq_true_iff.mp g).1 M.point
  rw [DiskCovering.N28.Lower.B16.LowDegree.PortBalance.area_append,ear_area T S O H h16 hk tail,UnmarkedRing.Layout.cycle_points M.point _ M.owner,
    area_read M.outer (fun b=>d (C.owner b))] at link
  unfold clippedPolygon DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.ownerArea
  simp only [(boundary_next_eq_finRotate C)]
  linarith only [link]

private theorem trace_bound {Y : Site→Point} {f : WideCore.Payment.Triple} (hf : actual f Y) :
    DiskCovering.N28.Lower.Energy.Area.Network.area (Entry.trace f) Y≤(triangleCap:ℝ)*upperRadius^2 := by
  obtain ⟨p,ab,ac,h⟩:=hf
  change sqDist p (Y f.a) ≤ upperRadius^2 at h
  have hh:=DiskCovering.N28.Lower.Classification.FaceBudget.triangle_bound h (ab ▸ h) (ac ▸ h)
  have cap:=mul_le_mul_of_nonneg_right ElevenShell.StarExclusion.sharp_le_triangleCap (sq_nonneg upperRadius)
  simp only [Entry.trace,WideCore.Payment.trace,DiskCovering.N28.Lower.Energy.Area.Network.area,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Int.cast_one,one_mul,add_zero]
  change _ ≤ (ElevenShell.StarExclusion.triangleCap : ℝ) * upperRadius^2
  linarith only [hh,cap]

private theorem sum_bound (X : List WideCore.Payment.Triple) {Y : Site→Point} (h : ∀ f∈X,actual f Y) :
    DiskCovering.N28.Lower.Energy.Area.Network.area (X.flatMap Entry.trace) Y≤X.length*(triangleCap:ℝ)*upperRadius^2 := by
  induction X with
  | nil => simp [DiskCovering.N28.Lower.Energy.Area.Network.area]
  | cons a l ih =>
    have rem:=ih fun i hi=>h i (List.mem_cons_of_mem _ hi)
    have one:=trace_bound (h a List.mem_cons_self)
    simp only [List.flatMap_cons,DiskCovering.N28.Lower.B16.LowDegree.PortBalance.area_append,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

theorem areas (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius) {z : Fin 28} (hz : z∉unitBoundaryCells d)
    (hd : (neighbors d z).card=4 ∨ (neighbors d z).card=5) (g : (chosen T S).geometry=true) :
    let s:=chosen T S
    let y:=points T S O H h16 hk tail
    (Shape.area s.kept (37*triangleCap-27/100)).Holds y ∧ (Shape.area s.band (22*triangleCap)).Holds y := by
  let M:=layout T S O H h16 hk tail
  let s:=chosen T S
  obtain ⟨clip,band⟩:=Bool.and_eq_true_iff.mp g
  have es:=DiskCovering.N28.Lower.B16.LowDegree.PortBalance.sound _ _ band M.point
  have own:=kept_eq T S O H h16 hk tail g
  have shell:=DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing.sixteen A h16 hu
  have read : DiskCovering.N28.Lower.Energy.Area.Network.area (cycle 32 s.word.length) M.point≤(22-(s.word.length:ℝ))*(triangleCap:ℝ)*upperRadius^2:=by
    change DiskCovering.N28.Lower.Energy.Area.Network.area (cycle 32 (raw T S).length) M.point ≤
      (22 - ((raw T S).length : ℝ)) * (triangleCap : ℝ) * upperRadius^2
    rw [UnmarkedRing.Layout.cycle_points M.point _ M.shellSite, area_read M.shell (fun j => d (A.rim.vertex j))]
    have len : (raw T S).length = A.rim.size := by
      simpa using Fintype.card_congr M.shell.map
    simpa only [len] using shell
  have bound:=sum_bound s.border (Y:=M.point) (by
    intro f hf
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hf
    have n:s.word.length=k:=by simp [s,chosen,raw]
    let j:Fin k:=⟨i,n ▸ List.mem_range.mp hi⟩
    exact shell_face T S O H h16 hk tail hn j)
  have count:s.border.length=s.word.length:=by simp [Entry.border]
  rw [count] at bound
  rw [DiskCovering.N28.Lower.B16.LowDegree.PortBalance.area_append] at es
  constructor
  · change DiskCovering.N28.Lower.Energy.Area.Network.area s.kept M.point≤_
    rw [own]
    push_cast
    exact clipped_budget h16 hn hz hd E
  · change DiskCovering.N28.Lower.Energy.Area.Network.area s.band M.point≤_
    push_cast
    change DiskCovering.N28.Lower.Energy.Area.Network.area s.band M.point≤22*(triangleCap:ℝ)*upperRadius^2
    linarith only [bound,read,es]

theorem common (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius) {z : Fin 28} (hz : z∉unitBoundaryCells d)
    (hd : (neighbors d z).card=4 ∨ (neighbors d z).card=5) (geom : (chosen T S).geometry=true)
    (q : Charge) (fit : ((chosen T S).basic q || (chosen T S).extra q)=true) :
    q.Physical (points T S O H h16 hk tail) := by
  let M:=layout T S O H h16 hk tail
  obtain ⟨clip,band⟩:=areas T S O H h16 hk tail hn hu hz hd geom
  have weak:=M.physical (s:=⟨raw T S,#[]⟩) hn hu hz hd
  rcases Bool.or_eq_true_iff.mp fit with base|extra
  · rcases Bool.or_eq_true_iff.mp base with tangent|covered
    · exact DiskCovering.N28.Lower.B16.LowDegree.TangentRing.physical M hn tangent
    obtain ⟨b,hb,allowed⟩:=(Option.any_eq_true _ _).mp covered
    obtain ⟨u,hu,eq⟩:=List.any_eq_true.mp allowed
    exact (physical_iff hb M.point).mpr ((physical_iff (beq_iff_eq.mp eq) M.point).mp (weak u hu))
  · obtain ⟨b,hb,fit⟩:=(Option.any_eq_true _ _).mp extra
    apply (physical_iff hb M.point).mpr
    rcases Bool.or_eq_true_iff.mp fit with first|bnd
    · rcases Bool.or_eq_true_iff.mp first with face|c
      · obtain ⟨f,hf,rfl⟩:=List.mem_map.mp (List.contains_iff_mem.mp face)
        exact all_faces T S O H h16 hk tail hn hf
      · simpa only [beq_iff_eq.mp c] using clip
    · simpa only [beq_iff_eq.mp bnd] using band

theorem physical (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius) {z : Fin 28} (hz : z∉unitBoundaryCells d)
    (hd : (neighbors d z).card=4 ∨ (neighbors d z).card=5) {r : Row} (ok : (chosen T S).accepts r=true) :
    ∀ q∈r.charges,q.Physical (points T S O H h16 hk tail) := by
  obtain ⟨key,charges⟩:=Bool.and_eq_true_iff.mp ok
  intro q hq
  exact common T S O H h16 hk tail hn hu hz hd (Bool.and_eq_true_iff.mp key).2 q (List.all_eq_true.mp charges q hq)

end
end DiskCovering.N28.Lower.B16.LowDegree.SingleEar
