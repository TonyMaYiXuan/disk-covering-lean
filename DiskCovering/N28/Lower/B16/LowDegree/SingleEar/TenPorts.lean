module

public import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Original
public import DiskCovering.N28.Lower.B16.LowDegree.TenSearch.Space
public import DiskCovering.N28.Lower.Classification.PatchBits
meta import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Original
meta import DiskCovering.N28.Lower.B16.LowDegree.TenSearch.Space

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Ten
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Geometry.Rod.TwoLayerBoundaryCount
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.Basic.OrthogonalPhase (reflected)
open B15.BoundaryBand (shoelace)
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.Annulus.Weak DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing DiskCovering.N28.Lower.Classification.AnnularReading DiskCovering.N28.Lower.B16.LowDegree.WeakNine DiskCovering.N28.Lower.B16.LowDegree.LocalPort DiskCovering.N28.Lower.B16.LowDegree.CentralPorts DiskCovering.N28.Lower.Classification.OuterEar.ClippedAnnulus

def fixed : Entry:=⟨[1,2,1,2,1,2,1,2,2,2],8,0⟩
def ports : List (Port 10) := (List.finRange 10).flatMap fun i=>(List.finRange 3).filterMap fun j=>
  if (j=1 ∧ (i=6 ∨ i=7)) ∨ (j=2 ∧ i=6) then none else some ⟨i,j⟩

def earlier (p : Port 10) : Charge→Bool
  | .upperArea arcs _ cap => decide (p.kind=0 ∧ fixed.advance (p.start+1).val=1 ∧ arcs=fixed.kept ∧ cap=37*triangleCap-1196/1000)
  | _=>false

def accepts (p : Port 10) (q : Charge):=
  (fixed.basic q || fixed.extra q) || earlier p q || (shape q).any (fun h=>p.localShapes.contains h)

def key (p : Port 10) := DiskCovering.N28.Lower.Energy.Area.BandWords.ascii ("port:1212121222e13"++(if p.kind=0 then "ear" else "fan")++
  toString p.start.val++toString (p.kind.val+2))

def paid (p : Port 10) := p.valid && DiskCovering.N28.Lower.B16.LowDegree.Marked10.blocks.any fun b=>b.1.contains (key p) &&
  b.2.rows.any (fun r=>r.key==key p && r.charges.all (accepts p))

private theorem accepted : ports.all paid=true := by native_decide
private theorem diagramless :
    let g:=DiskCovering.N28.Lower.B16.LowDegree.TenSearch.space ports
    let p:=DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.build g
    DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.run g p (fun X=> !g.closed X) 12 ∅ ⟨p.waiting,p.free⟩=true := by native_decide

noncomputable section
open scoped Classical BigOperators
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {Q : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : DiskCovering.N28.Lower.Classification.OuterEar.Reading A Q E)
variable {rev : Bool} (S : Reading 10 A.rim.size rev) (O : Reading 16 C.count rev) (H : DiskCovering.N28.Lower.Classification.OuterEar.ClippedAnnulus.Faces T S O)

include H in
theorem absent (e : chosen T S=fixed) (h16 : C.count=16) (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius)
    (hp : PrivateWitnesses d σ) {x : Fin 28} (hx : x∉unitBoundaryCells d)
    (hd : (neighbors d x).card=4 ∨ (neighbors d x).card=5) (p : Port 10) (occurs : p∈ports) : ¬Occurs S p := by
  intro present
  have yes:=List.all_eq_true.mp accepted p occurs
  obtain ⟨valid,loc⟩:=Bool.and_eq_true_iff.mp yes
  obtain ⟨blk,_,where'⟩:=List.any_eq_true.mp loc
  obtain ⟨r,hr,paid'⟩:=List.any_eq_true.mp (Bool.and_eq_true_iff.mp where').2
  have all:=(Bool.and_eq_true_iff.mp paid').2
  obtain ⟨z,hz,atEar,atFan,g⟩:=occurs_data S p present
  let tail:=fun _:Site=>reflected rev (d z)
  let y:=points T S O H h16 (by decide) tail
  have geom:(chosen T S).geometry=true:=by rw [e];native_decide
  have read (i : Fin 10) : y (LocalPort.Port.shell i)=reflected rev (d (label A S i)) := shell_point T S O H h16 (by decide) tail i
  have top : y p.top=reflected rev (d z) := by
    by_cases ear : p.kind=0
    · simpa only [LocalPort.Port.top,ear,ite_true,atEar ear] using read (p.start+2)
    · simp [LocalPort.Port.top,ear,y,points,layout,UnmarkedRing.Layout.point,siteAt,Fin.ofNat,raw,tail]
  have vf (i : Fin 10) (hi : i∈p.steps) : (inner A S i).val={label A S i,label A S (i+1),z} ∧
      shoelace (y (LocalPort.Port.shell i)) (y (LocalPort.Port.shell (i+1))) (y p.top)=Geometry.UnitDiskVoronoi.VoronoiStarArea.area (inner A S i) := by
    simpa only [read,top,finRotate_apply] using DiskCovering.N28.Lower.B16.LowDegree.CentralPorts.actual A S hp i hz (g i hi).1 (by simpa only [finRotate_apply] using (g i hi).2)
  have shellArea : DiskCovering.N28.Lower.Energy.Area.Network.area (cycle 32 10) y=DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.shellArea A := by
    have atRim (i : Fin 10) : y (LocalPort.Port.shell i) = reflected rev (d (A.rim.vertex (S.map i))) := read i
    rw [UnmarkedRing.Layout.cycle_points y _ atRim, area_read S (fun i => d (A.rim.vertex i))]
    rfl
  have h10:A.rim.size=10:=by simpa using (Fintype.card_congr S.map).symm
  have cut : DiskCovering.N28.Lower.Energy.Area.Network.area p.cut y≤((22:ℝ)-10-p.length)*(triangleCap:ℝ)*upperRadius^2 := by
    have chain:=DiskCovering.N28.Lower.B16.LowDegree.PortBalance.sound _ _ (Bool.and_eq_true_iff.mp valid).2 y
    rw [DiskCovering.N28.Lower.B16.LowDegree.PortBalance.area_append,DiskCovering.N28.Lower.B16.LowDegree.PortBalance.sum_triangles,shellArea] at chain
    have fs : (p.edges.map (fun t=>shoelace (y t.1) (y t.2) (y p.top)))=((p.steps.map (inner A S)).map Geometry.UnitDiskVoronoi.VoronoiStarArea.area) := by
      simp only [LocalPort.Port.edges,List.map_map]
      apply List.map_congr_left
      intro i hi; exact (vf i hi).2
    rw [fs] at chain
    have limit:=rest A h16 Q hn (p.steps.map (inner A S)) (DiskCovering.N28.Lower.B16.LowDegree.LocalPort.distinct S p (by decide) hp valid hz atFan g) (by
      rintro _ hf
      obtain ⟨i,_,rfl⟩:=List.mem_map.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,A.rim.inside_subset _⟩)
    simp only [List.length_map,LocalPort.Port.steps,List.length_range,h10,Nat.cast_ofNat] at chain limit
    linarith only [chain,limit]
  apply DiskCovering.N28.Lower.Energy.Area.Network.excludes r (blk.2.checked_rows r hr) y
  intro q hq
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all q hq) with other|new
  · rcases Bool.or_eq_true_iff.mp other with shared|special
    · rw [←e] at shared
      exact common T S O H h16 (by decide) tail hn hu hx hd geom q shared
    cases q <;> try contradiction
    case upperArea arcs price cap =>
      obtain ⟨ear,one,rfl,rfl⟩:=of_decide_eq_true special
      have advance : A.advance (S.map (p.start+1))=1:=by rwa [←e,size] at one
      have ac : VoronoiAdjacent d (label A S p.start) (label A S (p.start+2)):=by simpa only [Occurs,ear,ite_true] using present
      have four:=DiskCovering.N28.Lower.B16.LowDegree.EarTip.degree S hp Q p.start (next S _) (by simpa only [show p.start+1+1=p.start+2 by abel] using next S (p.start+1)) ac advance
      have nz:=mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem (S.map (p.start+1)))).1)
      change (neighbors d (A.rim.vertex (S.map (p.start+1)))).card = 4 at four
      have loss := B17.StarLoss.physical A.diagram.normalized nz four.ge (four.le.trans (by decide))
      rw [four] at loss
      norm_num [B17.StarLoss.units] at loss
      have debt : (1196 / 1000 : ℝ) * σ ^ 2 ≤ DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.deficit d σ (A.rim.vertex (S.map (p.start + 1))) := by
        unfold DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.deficit
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        norm_num at loss ⊢
        exact loss
      have budget := clipped_of_loss h16 A.diagram.normalized A.diagram.radius_lt_half nz debt E
      change DiskCovering.N28.Lower.Energy.Area.Network.area fixed.kept y≤_
      rw [←e,kept_eq T S O H h16 (by decide) tail geom]
      push_cast
      exact budget.trans (mul_le_mul_of_nonneg_left ((sq_le_sq₀ A.diagram.normalized.covering.1 (by norm_num [upperRadius,upperRadiusQ])).2 hu)
        (by norm_num [triangleCap]))
  · obtain ⟨s,eq,hit⟩:=(Option.any_eq_true _ _).mp new
    apply (physical_iff eq y).mpr
    rcases List.mem_append.mp (List.contains_iff_mem.mp hit) with face|row
    · obtain ⟨i,hi,rfl⟩:=List.mem_map.mp face
      change ∃ u:Point,_
      simp only [read,top]
      exact witness hn _ (vf i hi).1 rev
    · obtain rfl:=List.mem_singleton.mp row
      change DiskCovering.N28.Lower.Energy.Area.Network.area _ _≤_
      push_cast
      exact cut

include T in
theorem excludes (h16 : C.count=16) (hE : Fintype.card (OwnerFace d)=1)
    (hs : (C.count,A.rim.size,DiskCovering.N28.Lower.Classification.SupportPrice.single A,DiskCovering.N28.Lower.Classification.SupportPrice.multiple A)∈DiskCovering.N28.Lower.Classification.SupportPrice.originalRows)
    (hn : NormalizedCover d upperRadius) (hu : σ<upperRadius) (hp : PrivateWitnesses d σ)
    {z : Fin 28} (hz : z∉unitBoundaryCells d) (hd : (neighbors d z).card=4 ∨ (neighbors d z).card=5) : False := by
  obtain ⟨rev,S,O,word,tip,H⟩:=ten_exception T h16 hE hs hn hu.le hz hd
  have place:=chosen_mem T S
  rw [word] at place
  have lookup : (placements fixed.word).all (fun x=>decide (x.tip=13 → x=fixed))=true:=by native_decide
  have e:=(of_decide_eq_true (List.all_eq_true.mp lookup (chosen T S) place)) tip
  have h10 : A.rim.size=10:=by simpa using (Fintype.card_congr S.map).symm
  let L:=DiskCovering.N28.Lower.B16.LowDegree.TenSearch.chart S h16 h10 Q
  let G:=DiskCovering.N28.Lower.B16.LowDegree.TenSearch.space ports
  have R:=DiskCovering.N28.Lower.B16.LowDegree.TenSearch.represents S L h10 hu hn ports (absent T S O H e h16 hn hu.le hp hz hd)
  have card:L.T.patch.card=12:=by have h:=DiskCovering.N28.Lower.B16.LowDegree.WideCore.count16 L.T h16 Q;omega
  have ok:=DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.sound G R (fun X=> !G.closed X) (by simpa only [card] using diagramless)
  rw [G.closed_of_represents R] at ok
  contradiction

end
end DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Ten
