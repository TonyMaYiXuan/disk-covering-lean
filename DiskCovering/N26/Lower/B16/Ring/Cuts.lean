module

public import DiskCovering.N26.Lower.Minimality.EightSupport
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains
public import DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi
meta import DiskCovering.N26.Lower.Minimality.EightSupport
meta import DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.Cuts
open DiskCovering.N26.Lower.Residual (edge)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains
open scoped Classical BigOperators
noncomputable section

def distance (a b : Fin 16) : ℕ := (b.val+16-a.val)%16
def before (a b i : Fin 16) : Prop := distance a i<distance a b
instance (a b i : Fin 16) : Decidable (before a b i) := inferInstanceAs (Decidable (_ < _))

private theorem arc_balance : ∀ a b t : Fin 16,
    (∑ i∈Finset.univ.filter (before a b),((if t=i then 1 else 0)+(if t=finRotate 16 i then 1 else 0) : ZMod 2))=
    (if t=a then 1 else 0)+(if t=b then 1 else 0) := by native_decide

private theorem around : ∀ a b i t : Fin 16,t≠a → t≠b → (t=i ∨ t=finRotate 16 i) →
    (before a b i ↔ before a b t) := by native_decide

private theorem no_repeat : ∀ i j : Fin 16,
    ({i,finRotate 16 i}:Finset (Fin 16))={j,finRotate 16 j} → i=j := by native_decide

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (hb : D.B=16)

def owner (i : Fin 16) := D.boundary.owner (finCongr hb.symm i)
theorem owner_injective : Function.Injective (owner D hb) := D.boundary.owner_injective.comp (finCongr hb.symm).injective

theorem next (i : Fin 16) : finCongr hb.symm (finRotate 16 i)=D.boundary.next (finCongr hb.symm i) := by
  rw [(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary),DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate]

theorem spoke (i : Fin 16) : VoronoiAdjacent D.center (owner D hb i) (owner D hb (finRotate 16 i)) := by
  simp only [owner,next D hb]
  exact (DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundary_step_adjacent D.boundary) D.normalizedCover D.rho_half _

def rimEdge (i : Fin 16) : Edge D.center := edgeOfAdjacent (spoke D hb i)

theorem rim_val (i : Fin 16) : (rimEdge D hb i).val={owner D hb i,owner D hb (finRotate 16 i)} := rfl

theorem rim_inj : Function.Injective (rimEdge D hb) := by
  intro i j eq
  have h : ({i,finRotate 16 i}:Finset (Fin 16)).image (owner D hb)=
      ({j,finRotate 16 j}:Finset (Fin 16)).image (owner D hb) := by
    simpa only [Finset.image_insert,Finset.image_singleton,rim_val] using congrArg Subtype.val eq
  exact no_repeat i j (Finset.image_injective (owner_injective D hb) h)

theorem on_rim (e : Edge D.center) :
    e.val∈(DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.boundary) ↔ ∃ i : Fin 16,rimEdge D hb i=e := by
  constructor
  · intro h
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp h
    obtain ⟨i,rfl⟩ := (finCongr hb.symm).surjective j
    exact ⟨i,Subtype.ext (by rw [rim_val]; simpa only [DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge,owner,next D hb] using eq)⟩
  · rintro ⟨i,rfl⟩
    exact Finset.mem_image.mpr ⟨finCongr hb.symm i,Finset.mem_univ _,by simp only [DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge,rim_val,owner,next D hb]⟩

theorem full_coefficient (e : Edge D.center) :
    edgeCoefficient (fun _ : D.Face => (1:ZMod 2)) e=if e.val∈(DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.boundary) then 1 else 0 := by
  have count := (DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.actualLink_pair_incidence D.boundary) D.normalizedCover D.rho_half e.src e.dst e.adjacent
  have he {f : D.Face} : s(e.src,e.dst)∈f.linkTriangle.edges ↔ touch f e := by
    rw [f.linkTriangle_edge,touch_iff]
    exact ⟨fun h => h.2,fun h => ⟨e.src_ne_dst,h⟩⟩
  simp only [he,←e.val_eq] at count
  rw [edgeCoefficient_eq_filter,Finset.sum_const,nsmul_eq_mul,count]
  split_ifs <;> decide +kernel

def arc (a b : Fin 16) : Edge D.center → ZMod 2 :=
  ∑ i∈Finset.univ.filter (before a b),atom (rimEdge D hb i)

theorem arc_boundary (a b : Fin 16) : (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin (arc D hb a b)=
    endpoint (owner D hb a)+endpoint (owner D hb b) := by
  rw [arc,map_sum]
  funext v
  simp only [Finset.sum_apply,Pi.add_apply]
  simp_rw [rimEdge,incidence_atom]
  by_cases vis : ∃ t,owner D hb t=v
  · obtain ⟨t,rfl⟩ := vis
    simpa only [Pi.add_apply,endpoint,(owner_injective D hb).eq_iff] using arc_balance a b t
  · have miss (i : Fin 16) : v≠owner D hb i := fun eq => vis ⟨i,eq.symm⟩
    simp [endpoint,miss]

theorem value_rim (a b j : Fin 16) :
    arc D hb a b (rimEdge D hb j)=if before a b j then 1 else 0 := by
  simp [arc,Finset.sum_apply,atom,(rim_inj D hb).eq_iff]

theorem value_off (a b : Fin 16) (e : Edge D.center) (miss : e.val∉(DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.boundary)) :
    arc D hb a b e=0 := by
  have neq (i : Fin 16) : e≠rimEdge D hb i := fun he => miss ((on_rim D hb e).mpr ⟨i,he.symm⟩)
  simp [arc,Finset.sum_apply,atom,neq]

structure Cut (a b : Fin 16) (z : Fin D.m) : Prop where
  az : VoronoiAdjacent D.center (owner D hb a) z
  zb : VoronoiAdjacent D.center z (owner D hb b)

namespace Cut
variable {D hb} {a b : Fin 16} {z : Fin D.m} (P : Cut D hb a b z)

def chain := arc D hb a b + atom (edgeOfAdjacent P.az) + atom (edgeOfAdjacent P.zb)

theorem closed : (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin P.chain=0 := by
  rw [chain,map_add,map_add,arc_boundary,incidence_atom,incidence_atom]
  funext v
  simp only [Pi.add_apply,Pi.zero_apply]
  calc
    _ = (endpoint (owner D hb a) v + endpoint (owner D hb a) v) +
        (endpoint (owner D hb b) v + endpoint (owner D hb b) v) + (endpoint z v + endpoint z v) := by ring
    _ = 0 := by simp

def coeff : D.Face → ZMod 2 := (existsUnique_actual_filling D.normalizedCover P.chain P.closed).exists.choose
theorem coefficient (e : Edge D.center) : edgeCoefficient P.coeff e=P.chain e :=
  edgeCoefficient_of_filling _ _ (existsUnique_actual_filling D.normalizedCover P.chain P.closed).exists.choose_spec e

private theorem no_spokes {v : Fin D.m} (va : v≠owner D hb a) (vb : v≠owner D hb b) (vz : v≠z)
    {e : Edge D.center} (mem : v∈e.val) : P.chain e=arc D hb a b e := by
  have different {x y : Fin D.m} (vx : v≠x) (vy : v≠y) (edge : VoronoiAdjacent D.center x y) :
      e≠edgeOfAdjacent edge := by
    intro he
    rw [he] at mem
    simp [edgeOfAdjacent,vx,vy] at mem
  simp [chain,atom,different va vz P.az,different vz vb P.zb]

/-- At an original interior vertex disjoint from the crosscut, every incident
edge has coefficient zero. -/
theorem neutral {v : Fin D.m} (vi : v∈DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center) (vz : v≠z)
    (e : Edge D.center) (mem : v∈e.val) : edgeCoefficient P.coeff e=0 := by
  have different (i : Fin 16) : v≠owner D hb i := fun eq =>
    DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp vi (eq.symm ▸ D.boundary.owner_boundary _)
  rw [P.coefficient,P.no_spokes (different a) (different b) vz mem]
  apply value_off
  intro on
  obtain ⟨j,rfl⟩ := (on_rim D hb _).mp on
  simp only [rim_val,Finset.mem_insert,Finset.mem_singleton,different,false_or] at mem

/-- Every face at a third boundary owner has the side of its position on the
physical outer arc. The complemented filling is needed on the included arc. -/
theorem at_owner (zI : z∈DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center)
    {i : Fin 16} (ia : i≠a) (ib : i≠b) (f : D.Face) (fi : owner D hb i∈f.val) :
    P.coeff f=if before a b i then 1 else 0 := by
  let v := owner D hb i
  have outer : v∈unitBoundaryCells D.center := D.boundary.owner_boundary _
  have vz : v≠z := fun h => DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp zI (h ▸ outer)
  let bit : ZMod 2 := if before a b i then 1 else 0
  let c := fun g : D.Face => P.coeff g+bit
  have all (e : Edge D.center) (ve : v∈e.val) : edgeCoefficient c e=0 := by
    have C := P.no_spokes ((owner_injective D hb).ne ia) ((owner_injective D hb).ne ib) vz ve
    have expansion : edgeCoefficient c e=edgeCoefficient P.coeff e+
        bit*edgeCoefficient (fun _ : D.Face => 1) e := by
      simp only [c,edgeCoefficient,add_mul,Finset.sum_add_distrib,one_mul,Finset.mul_sum]
    rw [expansion,P.coefficient,C,full_coefficient D]
    by_cases on : e.val∈(DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.boundary)
    · obtain ⟨j,rfl⟩ := (on_rim D hb _).mp on
      have choice : i=j ∨ i=finRotate 16 j := by
        simpa only [v,rim_val,Finset.mem_insert,Finset.mem_singleton,(owner_injective D hb).eq_iff] using ve
      rw [ite_eq_left on,value_rim]
      simp [bit,around a b j i ia ib choice]
    · simp [value_off D hb a b e on,on]
  have zero := boundary_site_faces_zero D.normalizedCover c v outer all f fi
  dsimp [c,bit] at zero ⊢
  split_ifs at zero ⊢ with hi
  · have e := congrArg (fun x : ZMod 2 => x+1) zero
    simpa [add_assoc] using e
  · simpa using zero

end Cut
end
end DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.Cuts
