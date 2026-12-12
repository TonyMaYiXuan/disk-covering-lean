module

public import DiskCovering.N30.Lower.B17.OneDeep.ElevenCircles
public import DiskCovering.N30.Lower.Classification.ShortCapsBlockTree

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep.Eleven
open DiskCovering.Geometry.Basic (length vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification Classification.PhysicalRim Classification.TwoFanFootprints
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Classical
noncomputable section

def outerWeight : ℝ := 60698321/20000000
def starWeight : ℝ := 9078243/6250000
def demand : ℝ := Real.pi*(1+outerWeight+starWeight+∑ j,weight j)

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

def sitePhi (i : Fin M.diagram.m) := phi (length (scaledSite M.diagram i))
def ownerBill (o : Fin M.diagram.B) :=
  outerWeight*M.diagram.halfArc o+sitePhi M (M.diagram.boundary.owner o)
def sourceBill (z : Fin M.diagram.m) (i : Fin P.size) :=
  if i∈near M.diagram P z then endCap (rad M P i)
    (length (vsub (scaledSite M.diagram (P.vertex i)) (scaledSite M.diagram z))) else 0
def shellBill (z : Fin M.diagram.m) (i : Fin P.size) :=
  sitePhi M (P.vertex i)+starWeight*sourceBill M P z i
def h (o : Fin M.diagram.B) := (B16.OneDeep.edges M.diagram P o).card
def free (o : Fin M.diagram.B) := if h M P o=0 then ownerBill M o else 0
def edgeBill (z : Fin M.diagram.m) (i j : Fin P.size) :=
  endpointFee (outer M P i) (rad M P j)+shellBill M P z j+
    ownerBill M (owner M.diagram P i)/(h M P (owner M.diagram P i):ℝ)

theorem split_sites {z : Fin M.diagram.m} (single : deepSites M.diagram.center={z})
    (f : Fin M.diagram.m→ℝ) :
    (∑ i∈Finset.univ.erase z,f i)=(∑ i,f (P.vertex i))+
      (∑ o,f (M.diagram.boundary.owner o))+∑ i∈Classification.ShortCaps.annex M,f i := by
  let D:=M.diagram
  let Q:=originalBlock M.root
  let O:=unitBoundaryCells D.center
  let L:=Classification.ShortCaps.annex M
  have zd : z∈deepSites D.center:=by rw [single];simp
  have zi:= (Finset.mem_sdiff.mp zd).1
  have root : M.root.val ∈ deepSites M.diagram.center := Finset.mem_sdiff.mpr ⟨M.root.property, M.deep⟩
  have r : M.root.val = z := by rw [single, Finset.mem_singleton] at root; exact root
  have inQ : z∈Q:=r ▸ origin_mem M.root
  have rim : Finset.univ.image P.vertex=Q.erase z := by
    rw [P.vertex_image]
    ext i
    rw [Finset.mem_inter,Finset.mem_erase]
    constructor
    · rintro ⟨iq,sh⟩
      exact ⟨fun eq=>(Finset.mem_sdiff.mp zd).2 (eq ▸ sh),iq⟩
    · rintro ⟨ne,iq⟩
      refine ⟨iq,?_⟩
      by_contra not_shell
      have dep : i ∈ deepSites M.diagram.center := Finset.mem_sdiff.mpr ⟨originalBlock_subset M.root iq, not_shell⟩
      rw [single, Finset.mem_singleton] at dep
      exact ne dep
  have owners : Finset.univ.image D.boundary.owner=O:=by
    ext i
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    exact (D.boundary.owner_range i).symm
  have dis : Disjoint (Q.erase z) O:=by
    apply Finset.disjoint_left.mpr
    intro i iq io
    exact (mem_interiorSites.mp (originalBlock_subset M.root (Finset.mem_erase.mp iq).2)) io
  have exterior : Disjoint ((Q.erase z)∪O) L:=by
    apply Finset.disjoint_left.mpr
    intro i owner annex
    rcases Finset.mem_union.mp owner with inner | bound
    · exact (Finset.mem_sdiff.mp annex).2 (Finset.mem_erase.mp inner).2
    · exact (mem_interiorSites.mp (Finset.mem_sdiff.mp annex).1) bound
  have cover : (Q.erase z)∪O∪L=Finset.univ.erase z := by
    ext i
    have isInterior : i∈D.interiorSites ↔ i∉O := mem_interiorSites
    change (i∈Q.erase z∪O∪(D.interiorSites\Q)) ↔ i∈Finset.univ.erase z
    simp only [Finset.mem_union,Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_sdiff]
    by_cases e : i=z
    · subst i
      have zno : z ∉ O := mem_interiorSites.mp zi
      simp [inQ, zno]
    · by_cases outer : i∈O
      · simp [e,outer]
      · by_cases iq : i∈Q <;> simp [e,iq,outer,isInterior.mpr outer]
  rw [←cover,Finset.sum_union exterior,Finset.sum_union dis,←rim,←owners,
    Finset.sum_image (fun _ _ _ _ eq=>P.vertex.injective eq),
    Finset.sum_image (fun _ _ _ _ eq=>D.boundary.owner_injective eq)]

private theorem pooled :
    (∑ i,ownerBill M (owner M.diagram P i)/(h M P (owner M.diagram P i):ℝ))+
       (∑ o,free M P o)=∑ o,ownerBill M o := by
  let D:=M.diagram
  let f (o : Fin D.B):=ownerBill M o/(h M P o:ℝ)
  have fibers:=Finset.sum_fiberwise_of_maps_to' (s:=Finset.univ) (t:=Finset.univ)
    (g:=owner D P) (fun _ _=>Finset.mem_univ _) f
  rw [←fibers,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro o _
  change (∑ _∈B16.OneDeep.edges D P o, f o)+free M P o=ownerBill M o
  rw [Finset.sum_const,nsmul_eq_mul]
  change (h M P o:ℝ)*(ownerBill M o/(h M P o:ℝ))+free M P o=ownerBill M o
  by_cases eq : h M P o=0
  · simp [eq,free]
  · have nz : (h M P o:ℝ)≠0:=by exact_mod_cast eq
    rw [free, ite_eq_right eq, add_zero, mul_div_cancel₀ _ nz]

/-- All five test circles, the source distribution, the actual external
boundary, and the original shell directions charge this same labelled graph.
An attachment pays its complete test-circle charge. -/
theorem physical_ledger {z : Fin M.diagram.m} (single : deepSites M.diagram.center={z})
    (hw : (∑ i,DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P i) (carrier P (finRotate P.size i)))=1) :
    demand ≤ (∑ i,(edgeBill M P z i i+edgeBill M P z i (finRotate P.size i))/2)+
      (∑ o,free M P o)+∑ i∈Classification.ShortCaps.annex M,sitePhi M i := by
  let D:=M.diagram
  let rot:=finRotate P.size
  let f (i : Fin P.size):=ownerBill M (owner D P i)/(h M P (owner D P i):ℝ)
  have slot (i : Fin P.size) : (edgeBill M P z i i+edgeBill M P z i (rot i))/2 =
      (endpointFee (outer M P i) (rad M P i)+endpointFee (outer M P i) (rad M P (rot i)))/2+
      (shellBill M P z i+shellBill M P z (rot i))/2+f i := by
    dsimp only [edgeBill,f];ring
  have eq : (∑ i,(edgeBill M P z i i+edgeBill M P z i (rot i))/2)=
      (∑ i,(endpointFee (outer M P i) (rad M P i)+endpointFee (outer M P i) (rad M P (rot i))))/2+
      (∑ i,shellBill M P z i)+∑ i,f i := by
    have hs : (∑ i, shellBill M P z (rot i)) = ∑ i, shellBill M P z i :=
      Equiv.sum_comp rot (fun i => shellBill M P z i)
    simp only [slot,Finset.sum_add_distrib,←Finset.sum_div,hs]
    ring
  have dir:=rim_total M P hw
  have star:=star_envelope M P single
  have hstar : Real.pi≤∑ i,sourceBill M P z i := by
    simpa only [sourceBill,near,rad,Finset.sum_filter,Finset.mem_filter,Finset.mem_univ,true_and] using star
  have center:=five_circles M single
  change (∑ j,weight j)*Real.pi≤∑ i∈Finset.univ.erase z,sitePhi M i at center
  rw [split_sites M P single] at center
  have rimPay : (∑ i,shellBill M P z i)=(∑ i,sitePhi M (P.vertex i))+starWeight*∑ i,sourceBill M P z i:=by
    simp only [shellBill,Finset.sum_add_distrib,Finset.mul_sum]
  have boundary : (∑ o,ownerBill M o)=outerWeight*Real.pi+∑ o,sitePhi M (D.boundary.owner o):=by
    simp only [ownerBill,Finset.sum_add_distrib,←Finset.mul_sum]
    rw [M.diagram.halfArc_sum]
  have owner := pooled M P
  change (∑ i,f i)+(∑ o,free M P o)=∑ o,ownerBill M o at owner
  rw [boundary] at owner
  change demand≤(∑ i,(edgeBill M P z i i+edgeBill M P z i (rot i))/2)+_+_
  rw [eq,rimPay]
  unfold demand
  nlinarith only [dir,center,owner,mul_le_mul_of_nonneg_left hstar (show 0≤starWeight by norm_num [starWeight])]

end
end DiskCovering.N30.Lower.B17.OneDeep.Eleven
