module

public import DiskCovering.N24.Lower.B15.Circle.RadialFrame
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace DiskCovering.N24.B15.Circle.SixGuardRods
open CoreLabels CoreCatalogue B14.SupportCircle
open scoped BigOperators

abbrev Node := Fin 31

/-- The six retained owner vertices precede the nine central sites and the
two sets of eight original face witnesses. -/
def embed (v : V) : Node :=
  if hv : v.val < 8 then ⟨23+v.val, by omega⟩ else ⟨v.val-2,by have := v.isLt; omega⟩

def edge (i : Core) (g : Port → Fin 6) (e : Fin 48) : Node × Node :=
  if h : e.val < 24 then
    let n : Rod := ⟨e.val,by omega⟩
    (embed (rod i n).1,embed (rod i n).2)
  else
    let j : Port := ⟨(e.val-24)/3,by have := e.isLt; omega⟩
    if e.val%3 = 2 then
      (embed (anchor j),(g j).castLE (by decide))
    else
      let n : Rod := ⟨24+2*j.val+(e.val%3)%2,by have := j.isLt; omega⟩
      (embed (rod i n).1,embed (rod i n).2)

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : B14.CentralGeometry D)
variable (H : ActualLayer D C) (L : Labels D C) (i : Core) (a : Action)

def rimEdge (j : Port) : Fin C.rim.size := Fin.cast H.shells.symm (edgePort a j)

structure Realization where
  owners : Fin 6 ↪o Fin D.B
  guard : Port → Fin 6
  guard_id : ∀ j, owners (guard j) = owner D C.rim (rimEdge D C H a j)
  witness : Port → UnitDiskVoronoi.VoronoiFace D.center
  original_faces : ∀ f, witness f ∈ original D C ∧
    ∀ k, L.site (act a (corner i f k)) ∈ (witness f).val
  points : Node → Point
  owners_at : ∀ t : Fin 6, points (t.castLE (by decide)) = D.center (D.boundary.owner (owners t))
  retained : ∀ v : V, points (embed v) = positionBy D C H L a id witness v
  rod_bound : ∀ e : Fin 48, sqDist (points (edge i guard e).1) (points (edge i guard e).2) ≤ D.rho^2
  responsibility : 1-(15-6:ℝ)*(Radial.SevenGapData.cap:ℝ) ≤ ∑ t,D.arc (owners t)

theorem actual (hit : (family D C L).image vertices = pattern i a)
    (hb : D.B=15) (hr : D.rho≤comparisonRadius) (hk : (used D C.rim).card = 6) :
    Nonempty (Realization D C H L i a) := by
  classical
  let order := (used D C.rim).orderIsoOfFin hk
  let owners := (used D C.rim).orderEmbOfFin hk
  let g (j : Port) : Fin 6 := order.symm ⟨owner D C.rim (rimEdge D C H a j),
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hg (j : Port) : owners (g j) = owner D C.rim (rimEdge D C H a j) :=
    congrArg Subtype.val (order.apply_symm_apply _)
  obtain ⟨F,hF,hrods⟩ := forty_rods_by D C H L i a hit id (T:=D.rho^2) (fun h=>h)
  let old := positionBy D C H L a id F
  let z (v : Node) : Point := if h : v.val<6 then
    D.center (D.boundary.owner (owners ⟨v.val,h⟩))
    else if h' : v.val<23 then old ⟨v.val+2,by omega⟩ else old ⟨v.val-23,by have := v.isLt; omega⟩
  have ze (v : V) : z (embed v) = old v := by
    by_cases h : v.val<8
    · simp [z,embed,h,show ¬23+v.val<6 by omega,show ¬23+v.val<23 by omega]
    · have hv := v.isLt
      simp [z,embed,h,show ¬v.val-2<6 by omega,show v.val-2<23 by omega,
        show v.val-2+2=v.val by omega]
  have zo (t : Fin 6) : z (t.castLE (by decide)) = D.center (D.boundary.owner (owners t)) := by
    simp [z,t.isLt]
  have arcs := D.boundary.subset_arc_lower (used D C.rim)
    (fun j _ => (Radial.arc_domain D hr j).2.trans Radial.arc_cap)
  change 1-((D.B:ℝ)-((used D C.rim).card:ℝ))*(Radial.SevenGapData.cap:ℝ)
    ≤ ∑ j∈used D C.rim,D.arc j at arcs
  rw [show (D.B:ℝ)=15 by exact_mod_cast hb,
    show ((used D C.rim).card:ℝ)=6 by exact_mod_cast hk] at arcs
  have esum : (∑ t,D.arc (owners t)) = ∑ j∈used D C.rim,D.arc j := by
    calc
      _ = ∑ j : (used D C.rim),D.arc j.val :=
        Equiv.sum_comp order.toEquiv (fun j => D.arc j.val)
      _ = _ := Finset.sum_coe_sort _ _
  refine ⟨⟨owners,g,hg,F,hF,z,zo,ze,?_,by simpa only [esum] using arcs⟩⟩
  intro e
  by_cases h : e.val < 24
  · simp only [edge,dite_eq_left h,ze]
    exact hrods _
  · by_cases last : e.val%3=2
    · let j : Port := ⟨(e.val-24)/3,by have := e.isLt; omega⟩
      change sqDist (z (edge i g e).1) (z (edge i g e).2) ≤ D.rho^2
      simp only [edge,dite_eq_right h,ite_eq_left last,ze,zo]
      change sqDist (positionBy D C H L a id F (anchor j)) (D.center (D.boundary.owner (owners (g j)))) ≤ _
      rw [positionBy_anchor,hg]
      have ownerSite : D.boundary.owner (owner D C.rim (rimEdge D C H a j)) = C.rim.support (rimEdge D C H a j) := D.boundary.owner_ownerIndex _
      rw [ownerSite]
      change sqDist (Radial.witness D C.rim (rimEdge D C H a j))
        (D.center (C.rim.support (rimEdge D C H a j))) ≤ D.rho^2
      exact (Radial.outside_rods D C.rim (rimEdge D C H a j)).2.2
    · simp only [edge,dite_eq_right h,ite_eq_right last,ze]
      exact hrods _

end
end DiskCovering.N24.B15.Circle.SixGuardRods
