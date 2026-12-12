module

public import DiskCovering.N30.Lower.Classification.OwnerWindows
public import DiskCovering.Geometry.Radial.RadialCycleNeighbors
public import DiskCovering.N30.Lower.B17.HighDegree.Full
public import DiskCovering.N30.Lower.B18.Terminal.Catalog
public import DiskCovering.N30.Lower.B18.Balanced.Cover

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OwnerRealizations
open Root (radius radius_lt_upperRadius upperRadius)
open Geometry.Radial (RadialStrictVoronoiCover)

open scoped BigOperators
open Geometry.UnitDiskVoronoi

noncomputable section

variable {n k : Nat} {R : ℝ}

inductive Node (D : RadialStrictVoronoiCover n R) where
  | pin (i : Fin D.B)
  | site (i : Fin D.m)
  | joint (f : D.Face)

def Node.point {D : RadialStrictVoronoiCover n R} : Node D → Point
  | .pin i => D.boundary.switch i
  | .site i => D.center i
  | .joint f => D.witness f

/-- Both ends of every leg are named by their original Voronoi incidence. -/
inductive Incident (D : RadialStrictVoronoiCover n R) : Node D → Node D → Prop where
  | before (i : Fin D.B) : Incident D (.pin i) (.site (D.boundary.owner i))
  | after (i : Fin D.B) : Incident D (.pin i) (.site (D.boundary.owner (D.boundary.next i)))
  | face (f : D.Face) (j : Fin D.m) (h : j∈f.val) : Incident D (.joint f) (.site j)

theorem Incident.bound {D : RadialStrictVoronoiCover n R} {u v : Node D} (h : Incident D u v) :
    sqDist u.point v.point ≤ D.rho^2 := by
  cases h with
  | before i => exact (D.anchor_rods i).2
  | after i =>
    change sqDist (D.boundary.switch i) (D.center (D.boundary.owner (D.boundary.next i))) ≤ _
    rw [D.boundary.switch_eq_next_start]
    exact (D.anchor_rods (D.boundary.next i)).1
  | face f j hj => exact D.witness_rods f hj

def slot (i : Nat) : Fin 88 := ⟨i%88,Nat.mod_lt _ (by decide)⟩

structure Installation (D : RadialStrictVoronoiCover n R) {m : Nat} (hB : D.B=m)
    (edges : List (Nat × Nat)) where
  node : Fin 88 → Node D
  anchors : ∀ i : Fin m,node (slot i.val) = .pin (i.cast hB.symm)
  rods : ∀ e∈edges,Incident D (node (slot e.1)) (node (slot e.2))

variable (D : RadialStrictVoronoiCover n R)

def grid (hB : D.B=k+1) (i : Fin ((k+1)+1)) : ℝ :=
  D.boundary.turns (i.cast (congrArg (fun a : Nat => a+1) hB.symm))

def turn (hB : D.B=k+1) (i : Fin (k+1)) : ℝ := grid D hB i.succ
def gap (x : Fin (k+1)→ℝ) (i : Fin (k+1)) : ℝ := x (i+1)-x i+(if i+1 < i then 1 else 0)

private theorem period (hB : D.B=k+1) :
    grid D hB (Fin.last (k+1))=grid D hB 0+1 := by
  have hl : (Fin.last (k+1)).cast (congrArg (fun a : Nat => a+1) hB.symm)=Fin.last D.B :=
    Fin.ext hB.symm
  rw [grid,hl,D.boundary.period]
  rfl

/-- The seam uses the original first owner's arc. All other switch gaps use the
next owner's interval in the same clipped boundary partition. -/
theorem gap_eq_arc (hB : D.B=k+1) (hk : 0<k) (i : Fin (k+1)) :
    gap (turn D hB) i = (Energy.Analytic.RadialStrictVoronoiCover.arc D) ((i+1).cast hB.symm) := by
  have harc (j : Fin (k+1)) : (Energy.Analytic.RadialStrictVoronoiCover.arc D) (j.cast hB.symm)=grid D hB j.succ-grid D hB j.castSucc := rfl
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have hl : (0 : Fin (k+1))<Fin.last k := hk
    simp only [gap,Fin.last_add_one,ite_eq_left hl,turn,harc]
    have last_succ : (Fin.last k).succ=Fin.last (k+1) := Fin.ext rfl
    rw [last_succ,period]
    change grid D hB (0 : Fin (k+1)).succ-(grid D hB 0+1)+1 =
      grid D hB (0 : Fin (k+1)).succ-grid D hB 0
    ring
  · have hn : ¬j.succ<j.castSucc := by change ¬j.val+1<j.val; omega
    simp only [gap,Fin.coeSucc_eq_succ,ite_eq_right hn,add_zero,harc,turn,Fin.castSucc_succ]

theorem gap_sum (hB : D.B=k+1) (hk : 0<k) :
    ∑ i,gap (turn D hB) i=1 := by
  simp_rw [gap_eq_arc D hB hk]
  calc
    ∑ i : Fin (k+1), (Energy.Analytic.RadialStrictVoronoiCover.arc D) ((i+1).cast hB.symm) = ∑ i : Fin (k+1),(Energy.Analytic.RadialStrictVoronoiCover.arc D) (i.cast hB.symm) :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin (k+1))) (fun i => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (i.cast hB.symm))
    _ = ∑ i,(Energy.Analytic.RadialStrictVoronoiCover.arc D) i := Equiv.sum_comp (finCongr hB.symm) (Energy.Analytic.RadialStrictVoronoiCover.arc D)
    _ = 1 := (Energy.Analytic.RadialStrictVoronoiCover.arc_sum D)

theorem gap_bounds (hB : D.B=k+1) (hk : 0<k) (hU : D.rho<upperRadius) (i : Fin (k+1)) :
    0 ≤ gap (turn D hB) i ∧ gap (turn D hB) i ≤ (DiskCovering.N30.Lower.Classification.OwnerWindows.maxTurn : ℝ) := by
  rw [gap_eq_arc D hB hk]
  exact ⟨((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le,(DiskCovering.N30.Lower.Classification.OwnerWindows.actual_gap D hU _).le⟩

variable {D}
def Installation.z {m : Nat} {hb : D.B=m} {edges : List (Nat×Nat)}
    (A : Installation D hb edges) (i : Fin 88) : Point := (A.node i).point

private theorem pin_eq {hb : D.B=k+1} {edges : List (Nat×Nat)} (A : Installation D hb edges)
    (j : Fin (k+1)) : A.z (slot j.val) =
      (Real.cos (2*Real.pi*turn D hb j),Real.sin (2*Real.pi*turn D hb j)) := by
  unfold Installation.z
  rw [A.anchors]
  rfl

private theorem installed_rod {m : Nat} {hb : D.B=m} {edges : List (Nat×Nat)}
    (A : Installation D hb edges) (hU : D.rho<upperRadius) (e : Nat×Nat) (he : e∈edges) :
    sqDist (A.z (slot e.1)) (A.z (slot e.2)) ≤ upperRadius^2 :=
  (A.rods e he).bound.trans (pow_le_pow_left₀ D.radius_nonneg hU.le 2)

theorem b17_high (D : RadialStrictVoronoiCover n radius) (hB : D.B=17) (key : Nat)
    (hk : key∈B17.HighDegree.family) (A : Installation D hB ((B17.HighDegree.sourceEdges key).getD [])) : False := by
  have hU := D.rho_lt.trans radius_lt_upperRadius
  apply B17.HighDegree.complete_exit key hk A.z (turn D hB)
  · intro e he
    exact installed_rod A hU e he
  · intro j
    simpa only [slot, B17.Ordered.lab, Geometry.Wheel.PolarChordDistance.polarPoint, one_mul] using pin_eq A j
  · intro i
    change 0≤gap (turn D hB) i ∧ gap (turn D hB) i≤69966142/10^9
    simpa [DiskCovering.N30.Lower.Classification.OwnerWindows.maxTurn] using gap_bounds D hB (by decide) hU i

private theorem gap_sin (x : Fin 18→ℝ) (i : Fin 18) :
    Real.sin (2*Real.pi*x (i+1)-2*Real.pi*x i)=Real.sin (2*Real.pi*gap x i) := by
  by_cases h : i+1 < i
  · rw [gap,ite_eq_left h,show 2*Real.pi*(x (i+1)-x i+1)=
      (2*Real.pi*x (i+1)-2*Real.pi*x i)+2*Real.pi by ring,Real.sin_add_two_pi]
  · rw [gap,ite_eq_right h,add_zero,mul_sub]

/-- Signed area floor for the actual eighteen switches in their original order. -/
theorem switch_area_floor (D : RadialStrictVoronoiCover n radius) (hB : D.B=18) :
    (B18.Terminal.areaFloor : ℝ) ≤ Energy.Analytic.CircleAnchorArea.area B18.Terminal.next
      (fun i : Fin 18 => D.boundary.switch (i.cast hB.symm)) := by
  have hU := D.rho_lt.trans radius_lt_upperRadius
  let x := turn D hB
  have eq (j : Fin 18) : D.boundary.switch (j.cast hB.symm) =
      (Real.cos (2*Real.pi*x j),Real.sin (2*Real.pi*x j)) := rfl
  rw [Energy.Analytic.CircleAnchorArea.area_eq_sin B18.Terminal.next (fun j => 2*Real.pi*x j)
    (fun j => 2*Real.pi*gap x j) _ eq (gap_sin x)]
  apply B18.Terminal.sine_area_floor
  · intro i
    obtain ⟨hl,hh⟩ := gap_bounds D hB (by decide) hU i
    have upper := mul_le_mul_of_nonneg_left hh Real.pi_pos.le
    change 0≤2*Real.pi*gap (turn D hB) i ∧ _ 
    constructor
    · exact mul_nonneg (by positivity) hl
    · norm_num [DiskCovering.N30.Lower.Classification.OwnerWindows.maxTurn] at upper
      dsimp only [x]
      linarith
  · rw [←Finset.mul_sum]
    change 2*Real.pi*(∑ i,gap (turn D hB) i)=2*Real.pi
    rw [gap_sum D hB (by decide),mul_one]

/-- The complete unit-circle and area data consumed by all three B18 price
families come from the switches of this one strict cover. -/
@[no_expose] def realization18 (D : RadialStrictVoronoiCover n radius) (hB : D.B=18) (key : Nat)
    (A : Installation D hB ((B18.Terminal.sourceEdges key).getD [])) : B18.Balanced.Realization key := by
  have hU := D.rho_lt.trans radius_lt_upperRadius
  let x := turn D hB
  have hq (i : Fin 18) : A.z (B18.Terminal.anchor i) = (Real.cos (2*Real.pi*x i),Real.sin (2*Real.pi*x i)) := by
    simpa [slot,B18.Terminal.anchor,Nat.mod_eq_of_lt (show i.val<88 by omega),x] using pin_eq A i
  refine ⟨A.z,?_,?_,?_⟩
  · intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact installed_rod A hU p hp
  · intro v hv
    let i : Fin 18 := ⟨v.val,hv⟩
    have eq : B18.Terminal.anchor i=v := Fin.ext rfl
    rw [←eq,hq]
    exact Real.cos_sq_add_sin_sq _
  · rw [B18.Terminal.anchor_area_eq]
    have pins : A.z ∘ B18.Terminal.anchor =
        fun j : Fin 18 => D.boundary.switch (j.cast hB.symm) := by
      funext j
      exact hq j
    rw [pins]
    exact switch_area_floor D hB

theorem b18_balanced (D : RadialStrictVoronoiCover n radius) (hB : D.B=18)
    (m : Fin 5) (w : Fin 10→Fin 3) (hs : (∑ j,(w j).val)=18) (htip : (w 1).val≠0)
    (A : Installation D hB ((B18.Terminal.sourceEdges (B18.Balanced.rawKey m w)).getD [])) : False :=
  B18.Balanced.balanced_excluded m w hs htip (realization18 D hB _ A)

theorem row18 {r : B18.Terminal.Row} (h : B18.Terminal.checkRow r=true)
    (hex : B18.Terminal.Excludes r.system) (real : B18.Balanced.Realization r.key) : False := by
  apply hex real.z
  · intro e he
    apply real.rods
    unfold B18.Balanced.wires
    rw [(B18.Terminal.checkRow_facts r h).1]
    apply List.mem_map.mpr
    refine ⟨(e.1.1.val,e.1.2.val),List.mem_map.mpr ⟨e,he,rfl⟩,?_⟩
    simp [B18.Balanced.vertex,Nat.mod_eq_of_lt]
  · intro e he
    exact real.unit _ (B18.Terminal.price_anchor r h e he)
  · exact real.area

theorem b18_terminal (D : RadialStrictVoronoiCover n radius) (hB : D.B=18) (i : Fin 1122)
    (A : Installation D hB ((B18.Terminal.sourceEdges (B18.Terminal.entry i).key).getD [])) : False :=
  row18 (B18.Terminal.table.property (i.cast B18.Terminal.table_size.symm))
    (B18.Terminal.entry_excludes i) (realization18 D hB _ A)

theorem b18_area (D : RadialStrictVoronoiCover n radius) (hB : D.B=18) (i : Fin 457)
    (A : Installation D hB ((B18.Terminal.sourceEdges (B18.AreaPrices.entry i).key).getD [])) : False :=
  row18 (B18.AreaPrices.row_valid i) (B18.AreaPrices.entry_excludes i) (realization18 D hB _ A)

end
end DiskCovering.N30.Lower.Classification.OwnerRealizations
