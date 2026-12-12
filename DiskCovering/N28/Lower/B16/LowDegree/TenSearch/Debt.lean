module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.B16.LowDegree.TenSearch.Degrees

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.TenSearch.Debt
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius)
open Geometry.Basic (cross length)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Basic.OrthogonalPhase
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N28.Lower.Classification.OneDeepPatch
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.Annulus.Weak DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing DiskCovering.N28.Lower.Classification.AnnularReading B15.BoundaryBand DiskCovering.N28.Lower.B16.LowDegree.BoundaryBand DiskCovering.N28.Lower.B16.LowDegree.MarkedRing
open scoped BigOperators

def extra (w : List Nat) (v : ℚ) : Charge→Bool
  | .upperArea arcs _ cap => decide ((arcs=cycle 16 16 ∧ cap=38*triangleCap-v) ∨
      (arcs=cycle 32 w.length ∧ cap=(22-(w.length:ℚ))*triangleCap-v) ∨
      (arcs=bandArcs (recSite w) ∧ cap=22*triangleCap-v))
  | _ => false

def canPay (w : List Nat) (X : Finset DiskCovering.N28.Lower.B16.LowDegree.WideCore.Face) (v : ℚ) := decide
  (v≤2357/1000 ∧ ∃ j : Fin 2,v≤(DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.amount (degree w X (deep j)):ℚ)/1000 ∨
    (v=119614/100000 ∧ degree w X (deep j)=4))

noncomputable section
open scoped Classical
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}

open Geometry.UnitDiskVoronoi.VoronoiStarArea Geometry.UnitDiskVoronoi.VoronoiStarBudget

private theorem four_sharp {n : ℕ} {d : Fin n→Point} {r : ℝ} (hn : NormalizedCover d r)
    {z : Fin n} (hz : z∉unitBoundaryCells d) (hd : (neighbors d z).card=4) :
    (119614/100000:ℝ)*r^2≤∑ f : IncidentFace d z,(Geometry.UnitDiskVoronoi.VoronoiStarArea.A*r^2-area f.val) := by
  obtain ⟨v,lengths,polygon⟩ := Geometry.UnitDiskVoronoi.VoronoiFullStar.link_area hn hz hd
  have next (i : Fin 4) : finRotate 4 i=i+1 := finRotate_apply i
  have n1 : (1:Fin 4)+1=2 := rfl
  have n2 : (2:Fin 4)+1=3 := rfl
  have n3 : (3:Fin 4)+1=0 := rfl
  simp only [next,Fin.sum_univ_four,zero_add,n1,n2,n3] at polygon

  have e0 := lengths 0
  have e1 := lengths 1
  have e2 := lengths 2
  have e3 := lengths 3
  simp only [next,zero_add,n1,n2,n3] at e0 e1 e2 e3
  have quad (a b c e : Point) : 2*(cross a b+cross b c+cross c e+cross e a) ≤
      sqDist a b+sqDist b c+sqDist c e+sqDist e a := by
    unfold sqDist cross
    nlinarith only [sq_nonneg (a.1-c.1-(b.2-e.2)),sq_nonneg (a.2-c.2+(b.1-e.1)),
      sq_nonneg (a.1+c.1-b.1-e.1),sq_nonneg (a.2+c.2-b.2-e.2)]
  have hh : (∑ f : IncidentFace d z,area f.val)≤4*r^2 := by
    rw [polygon]
    linarith only [quad (d (v 0)) (d (v 1)) (d (v 2)) (d (v 3)),e0,e1,e2,e3]
  have cap : (119614/100000:ℝ)≤4*Geometry.UnitDiskVoronoi.VoronoiStarArea.A-4 := by
    have h := DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.lower_area
    norm_num [DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.lowerA] at h
    linarith only [h]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,incident_card_eq_neighbor_card hn hz,
    hd,nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [hh,mul_le_mul_of_nonneg_right cap (sq_nonneg r)]

theorem has_loss {rev : Bool} (S : Reading 10 A.rim.size rev) (L : FrameSites S)
    (h16 : C.count=16) (Q : originalBlock A.root=interiorSites d) (hp : PrivateWitnesses d σ)
    {v : ℚ} (pay : canPay (DiskCovering.N28.Lower.Classification.AnnularReading.word A S) L.T.patch v=true) :
    v≤2357/1000 ∧ ∃ z∈deepSites d,(v:ℝ)*σ^2≤DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.deficit d σ z := by
  obtain ⟨small,j,hj⟩:=of_decide_eq_true pay
  let z:=L.T.node (deep j)
  have hz : z∈deepSites d:=L.inDeep _ (by simp [deep])
  refine ⟨small,z,hz,?_⟩
  rw [exact_degree S L Q] at hj
  rcases hj with bound|⟨rfl,four⟩
  · have h := (Rat.cast_le (K := ℝ)).2 bound
    push_cast at h
    exact (mul_le_mul_of_nonneg_right h (sq_nonneg σ)).trans (DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.original_loss A h16 hp hz)
  · have h:=four_sharp A.diagram.normalized
      (mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1) four
    simpa only [DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.deficit, Rat.cast_div,Rat.cast_ofNat] using h

theorem physical {k : Nat} {rev : Bool} (S : Reading k A.rim.size rev) (O : Reading 16 C.count rev)
    (H : DiskCovering.N28.Lower.Classification.AnnularReading.Faces A S O) (hk : k≤11) (h16 : C.count=16)
    (Q : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d)) (hu : σ≤upperRadius)
    (hp : PrivateWitnesses d σ) (v : ℚ) (hmax : v≤2357/1000) {z : Fin 28} (hz : z∈deepSites d)
    (loss : (v:ℝ)*σ^2≤DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.deficit d σ z) (tail : Site→Point) (sw : coversSlots (DiskCovering.N28.Lower.Classification.AnnularReading.word A S)=true)
    {q : Charge} (valid : extra (DiskCovering.N28.Lower.Classification.AnnularReading.word A S) v q=true) : q.Physical (layoutWith S O H h16 hk tail).point := by
  let w:=DiskCovering.N28.Lower.Classification.AnnularReading.word A S
  let T:=layoutWith S O H h16 hk tail
  let p:=fun j => reflected rev (d (C.owner (O.map j)))
  let s := fun j => reflected T.reverse (d (A.rim.vertex (T.shell.map j)))
  have owner (j : Fin 16) : T.point (own j)=p j := T.owner j
  have tip' (j : Fin 16) : T.point (recSite w j)=reflected rev (d (tip A (O.edge j))) := by
    let t:=slot w j
    have hh:=of_decide_eq_true sw j
    let len := DiskCovering.N28.Lower.Classification.AnnularReading.word_length A S
    let i : Fin (DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.w S).length := ⟨t.1, hh.1⟩
    have atRim := T.shellSite i
    change T.point (recSite w j) = reflected rev
      (d (A.rim.vertex ((UnmarkedRing.Reading.castSource len S).map i))) at atRim
    rw [cast_map] at atRim
    exact atRim.trans (congrArg (fun y => reflected rev (d y)) (receiver S O H sw j))
  have own_area : DiskCovering.N28.Lower.Energy.Area.Network.area (cycle 16 16) T.point=DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.ownerArea C := by
    rw [UnmarkedRing.Layout.cycle_points T.point p (fun i => owner i),area_read O (fun j => d (C.owner j))]
    simp only [DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.ownerArea,(boundary_next_eq_finRotate C)]
  have shell_area : DiskCovering.N28.Lower.Energy.Area.Network.area (cycle 32 w.length) T.point=DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.shellArea A := by
    rw [UnmarkedRing.Layout.cycle_points T.point s T.shellSite]
    dsimp only [s]
    rw [area_read T.shell (fun j => d (A.rim.vertex j))]
    rfl
  have rem : DiskCovering.N28.Lower.Energy.Area.Network.area (bandArcs (recSite w)) T.point=DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.ownerArea C-∑ a,Geometry.UnitDiskVoronoi.VoronoiStarArea.area (ordinary A a) := by
    rw [band_area,own_area]
    simp_rw [owner,tip']
    change _-(∑ j,shoelace (reflected rev (d (C.owner (O.map j)))) (reflected rev (d (C.owner (O.map (finRotate 16 j)))))
      (reflected rev (d (tip A (O.edge j)))))=_
    simp_rw [reflected_face A O,←edgePerm_apply O]
    rw [(edgePerm O).sum_comp (fun a => Geometry.UnitDiskVoronoi.VoronoiStarArea.area (ordinary A a))]
  obtain ⟨o₁,o₂,o₃⟩:=DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.budgets_of_loss A h16 Q ho hu hp hz loss hmax
  have radius : (U : ℝ) = upperRadius := rfl
  cases q with
  | upperArea arcs price cap =>
    unfold extra at valid
    rcases of_decide_eq_true valid with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · change DiskCovering.N28.Lower.Energy.Area.Network.area (cycle 16 16) T.point≤_
      rw [own_area, radius]
      simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat] using o₁
    · change DiskCovering.N28.Lower.Energy.Area.Network.area (cycle 32 w.length) T.point≤_
      have hsz : w.length=A.rim.size := by
        simpa only [Fintype.card_fin] using Fintype.card_congr T.shell.map
      rw [shell_area, hsz, radius]
      simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] using o₂
    · change DiskCovering.N28.Lower.Energy.Area.Network.area (bandArcs (recSite w)) T.point≤_
      rw [rem, radius]
      simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat] using o₃
  | _ => simp only [extra, Bool.false_eq_true] at valid

end
end DiskCovering.N28.Lower.B16.LowDegree.TenSearch.Debt
