module

public import DiskCovering.N30.Lower.Geometry.RadialBoundarySwitches
public import DiskCovering.N30.Lower.Classification.Minimum
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Sequences

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.LimitDiagram
open DiskCovering.Geometry.FiniteComplex (unit_disk_compact)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover reduce_strict_radial_voronoi_cover)
open DiskCovering.Geometry.Basic (covers_restrict exists_irredundant_subcover restrictCenters sqNorm unitDisk_iff)
open DiskCovering.Geometry.UnitDiskVoronoi (PrivateWitnesses)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Filter
open scoped Topology Classical
noncomputable section

abbrev Diagram (m : ℕ) (R : ℝ) := {D : RadialStrictVoronoiCover m R // D.m = m}
abbrev Triple (m : ℕ) := Fin m × Fin m × Fin m
abbrev Slot (m : ℕ) := Fin m ⊕ (Fin m ⊕ Triple m)
abbrev Shape (m : ℕ) := Finset (Triple m) × (Fin m → Option (Fin m × Fin m))

variable {m : ℕ} {R : ℝ}

def labels (D : Diagram m R) (f : D.val.Face) : Triple m :=
  let t := positiveTriangle f
  (Fin.cast D.property t.a, Fin.cast D.property t.b, Fin.cast D.property t.c)

def ownerPair (D : Diagram m R) (j : Fin m) : Option (Fin m × Fin m) :=
  if h : j.val < D.val.B then
    let i : Fin D.val.B := ⟨j.val,h⟩
    some (Fin.cast D.property (D.val.boundary.owner i),
      Fin.cast D.property (D.val.boundary.owner (D.val.boundary.next i)))
  else none

def shape (D : Diagram m R) : Shape m :=
  (Finset.univ.image (labels D), ownerPair D)

def points (D : Diagram m R) : Slot m → Point
  | .inl j => D.val.center (Fin.cast D.property.symm j)
  | .inr (.inl j) => if h : j.val < D.val.B then D.val.boundary.switch ⟨j.val,h⟩ else (0,0)
  | .inr (.inr t) =>
      if h : ∃ f : D.val.Face, labels D f = t then D.val.witness h.choose else (0,0)

abbrev sites (p : Slot m → Point) (j : Fin m) := p (.inl j)
abbrev pin (p : Slot m → Point) (j : Fin m) := p (.inr (.inl j))
abbrev face (p : Slot m → Point) (t : Triple m) := p (.inr (.inr t))

theorem points_unit (D : Diagram m R) (j : Slot m) : inUnitDisk (points D j) := by
  have hz : inUnitDisk (0,0) := by norm_num [inUnitDisk,sqDist]
  rcases j with j | j
  · apply (unitDisk_iff _).mpr
    have h := D.val.radial_wall (Fin.cast D.property.symm j)
    change sqNorm (D.val.center _) ≤ 1
    linarith [sq_nonneg D.val.rho]
  · rcases j with i | t
    · simp only [points]
      split_ifs
      · exact (unitDisk_iff _).mpr (D.val.boundary.switch_unit _).le
      · exact hz
    · simp only [points]
      split_ifs with h
      · exact (D.val.witness_nearest h.choose (h.choose.labels_mem 0)).1
      · exact hz

theorem sites_cover (D : Diagram m R) : covers m (sites (points D)) D.val.rho := by
  refine ⟨D.val.radius_nonneg, fun p hp => ?_⟩
  obtain ⟨i,hi⟩ := D.val.covering.2 p hp
  exact ⟨Fin.cast D.property i,by simpa [sites,points] using hi⟩

theorem private_of_least {c : Fin m → Point} {r : ℝ} (h : LeastStrictCount R m)
    (hc : covers m c r) (hr : r < R) : PrivateWitnesses c r := by
  obtain ⟨s,_,hs,hsc,hp⟩ := exists_irredundant_subcover hc
  have hn := h s.card r ⟨restrictCenters c s,covers_restrict hsc⟩ hr
  have hall : s = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using hn)
  subst s
  intro i
  obtain ⟨p,hd,hpi,hou⟩ := hp i (Finset.mem_univ _)
  exact ⟨p,hd,hpi,fun j hj => hou j (Finset.mem_univ _) hj⟩

/-- A preparation tending down to the minimum may be selected with a single
ordered face list and a single labelled circle-owner cycle. Face and switch
witness points are carried along with the sites in the same compact product. -/
theorem stable_at_minimum {c : Fin m → Point} (hc : covers m c (optimalRadius m))
    (hr : optimalRadius m < R) (hR : R < 1/2) (hleast : LeastStrictCount R m) :
    ∃ (T : Shape m) (p : Slot m → Point) (u : ℕ → Diagram m R),
      (∀ k, shape (u k) = T) ∧
      Tendsto (fun k => (u k).val.rho) atTop (𝓝 (optimalRadius m)) ∧
      Tendsto (fun k => points (u k)) atTop (𝓝 p) ∧
      (∀ j, inUnitDisk (p j)) ∧ covers m (sites p) (optimalRadius m) ∧
      PrivateWitnesses (sites p) (optimalRadius m) := by
  let a := optimalRadius m
  let b (k : ℕ) := min R (a+1/((k:ℝ)+1))
  have pick (k : ℕ) : ∃ D : Diagram m R, a < D.val.rho ∧ D.val.rho < b k := by
    have hk : a < b k := lt_min hr (lt_add_of_pos_right _ (by positivity))
    have hupper : b k < 1/2 := (min_le_left _ _).trans_lt hR
    obtain ⟨D,ha⟩ := reduce_strict_radial_voronoi_cover hc hk hupper
    have hlt : D.rho < R := D.rho_lt.trans_le (min_le_left _ _)
    have hm := le_antisymm D.within_budget (hleast _ _ ⟨D.center,D.covering⟩ hlt)
    exact ⟨⟨⟨D.rho,hlt,D.rho_half,D.prepared⟩,hm⟩,ha,D.rho_lt⟩
  choose d hlo hhi using pick
  have hρ : Tendsto (fun k => (d k).val.rho) atTop (𝓝 a) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g:=fun _ : ℕ => a) (h:=fun k : ℕ => a + 1/((k:ℝ)+1)) tendsto_const_nhds
    · simpa only [add_zero] using
        (tendsto_const_nhds (x:=a)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
    · exact fun k => (hlo k).le
    · exact fun k => (hhi k).le.trans (min_le_right _ _)
  have htags : ∃ᶠ k in atTop, ∃ T : Shape m, shape (d k) = T :=
    (Eventually.of_forall fun k => ⟨shape (d k),rfl⟩).frequently
  obtain ⟨T,hT⟩ := Filter.frequently_exists.mp htags
  obtain ⟨s,hs,hshape⟩ := Filter.subseq_forall_of_frequently
    (x:=fun k : ℕ => k) (p:=fun k => shape (d k)=T) tendsto_id hT
  let K := {p : Slot m → Point | ∀ i, inUnitDisk (p i)}
  have hK : IsCompact K := isCompact_pi_infinite
    (s:=fun _ : Slot m => {z : Point | inUnitDisk z}) (fun _ => unit_disk_compact)
  obtain ⟨p,hp,φ,hφ,hlim⟩ := hK.tendsto_subseq (x:=fun k => points (d (s k)))
    (fun k j => points_unit _ j)
  let u := fun k => d (s (φ k))
  have h1 : Tendsto (fun k => (u k).val.rho) atTop (𝓝 a) := (hρ.comp hs).comp hφ.tendsto_atTop
  have h2 : Tendsto (fun k => points (u k)) atTop (𝓝 p) := hlim
  have hsites : Tendsto (fun k => sites (points (u k))) atTop (𝓝 (sites p)) :=
    tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mp h2 (Sum.inl j)
  have hcover : covers m (sites p) a := (covering_sets_closed m).mem_of_tendsto
    (h1.prodMk_nhds hsites) (Eventually.of_forall fun k => sites_cover (u k))
  exact ⟨T,p,u,fun k => hshape (φ k),h1,h2,hp,hcover,private_of_least hleast hcover hr⟩

end
end DiskCovering.N30.Lower.Classification.LimitDiagram
