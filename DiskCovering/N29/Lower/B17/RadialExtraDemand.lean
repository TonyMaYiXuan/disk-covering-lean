module

public import DiskCovering.N29.Lower.B17.RadialExtraPhysical
public import DiskCovering.N29.Lower.B18.Mass
public import DiskCovering.N29.Lower.Classification.Unit22Branch
meta import DiskCovering.N29.Lower.B17.RadialExtraPhysical
meta import DiskCovering.N29.Lower.B18.Mass
meta import DiskCovering.N29.Lower.Classification.Unit22Branch

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra
open Geometry.Radial (length_vsmul_nonneg sqDist_vsmul)
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqDist_pos sqNorm vadd vsmul vsub)
open DiskCovering.N29.Lower.Classification Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle B18.Classification.Eighteen Classification.Eighteen Geometry.Circle.HarmonicCircleMass Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

def deep (a : Fin 2) : Fin 29 := site (27+a.val)
def marked (a : Fin 2) : Finset (Fin 29) :=
  if a=0 then {17,19,20,25,26,28} else {20,22,23,24,25,27}
def geometry (w : List Int) := decide ((DiskCovering.N29.Lower.B17.B17Unit22.InteriorDegree.faceSet w).card=39 ∧
  ∀ a : Fin 2,DiskCovering.N29.Lower.B17.B17Unit22.InteriorDegree.star (DiskCovering.N29.Lower.B17.B17Unit22.InteriorDegree.faceSet w) (deep a)=marked a)
theorem original_stars : Fan.B17Unit22.FanFine.radialWords.all (fun row => geometry row.word)=true := by native_decide
theorem star_size (a : Fin 2) : (marked a).card=6 ∧ deep a∉marked a := by fin_cases a <;> decide

private theorem geometry_of_original {w : List Int} {i : Nat} (special : Fan.B17Unit22.FanFine.isRadial w i=true) : geometry w=true := by
  obtain ⟨row,member,match_⟩ := List.any_eq_true.mp special
  obtain ⟨_,eq,_⟩ := of_decide_eq_true match_
  exact eq ▸ List.all_eq_true.mp original_stars row member

private theorem neighbors_subset_star {n : Nat} {F : FaceSet 29} {G : FaceSet n}
    (label : Fin 29 ↪ Fin n) (complete : F.image (Finset.map label)=G) (u : Fin 29) :
    neighbors G (label u) ⊆ (DiskCovering.N29.Lower.B17.B17Unit22.InteriorDegree.star F u).map label := by
  intro j hj
  obtain ⟨f,hf,pair⟩ := Finset.mem_biUnion.mp (mem_neighbors.mp hj)
  have sub := (Finset.mem_powersetCard.mp pair).1
  have x : label u∈f := sub (by simp)
  have y : j∈f := sub (by simp)
  rw [←complete] at hf
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp y
  apply Finset.mem_map_of_mem
  refine Finset.mem_erase.mpr ⟨?_,Finset.mem_biUnion.mpr ⟨s,Finset.mem_filter.mpr
    ⟨hs,(Finset.mem_map' _).mp x⟩,hv⟩⟩
  rintro rfl
  exact not_self G _ hj

private theorem real_neighbors {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) {i : Nat} (special : Fan.B17Unit22.FanFine.isRadial T.word i=true)
    (a : Fin 2) : neighbors D.labels.1 (T.label (deep a)) ⊆ (marked a).map T.label := by
  have checked := geometry_of_original (w:=T.word) (i:=i) special
  unfold geometry at checked
  obtain ⟨card,stars⟩ := of_decide_eq_true checked
  have complete := DiskCovering.N29.Lower.B17.B17Unit22.InteriorDegree.faces_complete (label:=T.label) (w:=T.word)
    D.incidences.recurs L.count_le T.order card T.faces_mem
  rw [←stars a]
  exact neighbors_subset_star T.label complete (deep a)

/-- Expanding both the observed circle and the comparison disks by the same
amount preserves actual coverage by the same labelled Voronoi neighbours. -/
private theorem grown_neighbor {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) {x : Fin n}
    (interior : x∉positiveOwners d) {u : Point} (unit : sqNorm u=1) :
    ∃ j∈neighbors D.labels.1 x,sqDist (vadd (vsmul Q (d x)) u) (vsmul Q (d j))≤1 := by
  obtain ⟨j,edge,dist⟩ := neighbor_circle D (cover_radius_pos L.covering) interior unit
  refine ⟨j,edge,?_⟩
  let z := vadd (vsmul Q (d x)) u
  let y := vadd (d x) (vsmul r u)
  let v := vsmul Q y
  have rv : 0≤Q*r := mul_nonneg (by norm_num) L.covering.1
  have cap' : Q*r≤1 := (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ)≤Q)).trans (by norm_num [Root.cap])
  have unit' : length u=1 := by nlinarith only [length_sq u,length_nonneg u,unit]
  have first : vsub z v=vsmul (1-Q*r) u := by ext <;> dsimp [z,v,y,vsub,vsmul,vadd] <;> ring
  have second : vsub v (vsmul Q (d j))=vsmul Q (vsub y (d j)) := by ext <;> dsimp [v,vsmul,vsub] <;> ring
  have tri := length_vsub_triangle z v (vsmul Q (d j))
  rw [first,second,length_vsmul_nonneg _ _ (sub_nonneg.mpr cap'),unit',mul_one,
    length_vsmul_nonneg _ _ (by norm_num : (0:ℝ)≤Q)] at tri
  have original := mul_le_mul_of_nonneg_left (length_le_radius_of_sqDist_le L.covering.1 dist) (by norm_num : (0:ℝ)≤Q)
  change Q*length (vsub y (d j))≤Q*r at original
  have len : length (vsub z (vsmul Q (d j)))≤1 := by linarith only [tri,original]
  have qd := pow_le_pow_left₀ (length_nonneg _) len 2
  change sqNorm (vsub z (vsmul Q (d j)))≤1
  simpa only [length_sq,one_pow] using qd

theorem moving_demand {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) {i : Nat}
    (special : Fan.B17Unit22.FanFine.isRadial T.word i=true) (a : Fin 2) (near : length (pairAt d T.label a)≤E) :
    let z := fun j : Fin 29 => vsmul Q (d (T.label j))
    Real.pi≤∑ j∈marked a,capMass linear quad (length (z j)) (length (vsub (z j) (z (deep a)))) (sqNorm (z (deep a))) := by
  let x := T.label (deep a)
  let z (j : Fin 29) := vsmul Q (d (T.label j))
  have interior : x∉positiveOwners d := by
    rw [←T.order.2.1]
    intro hm
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hm
    have eq' := congrArg Fin.val (T.label.injective (show T.label (site j.val)=T.label (deep a) from eq))
    change j.val%29=(27+a.val)%29 at eq'
    rw [Nat.mod_eq_of_lt (by omega : j.val<29),Nat.mod_eq_of_lt (by omega : 27+a.val<29)] at eq'
    omega
  have separated (j : ↥(marked a)) : 0<length (vsub (z j.val) (z (deep a))) := by
    have ne : j.val≠deep a := fun eq => (star_size a).2 (eq ▸ j.property)
    have original := sqDist_pos (L.distinct.ne (T.label.injective.ne ne))
    have pos : 0<sqDist (z j.val) (z (deep a)) := by
      change 0<sqDist (vsmul Q _) (vsmul Q _)
      rw [sqDist_vsmul]; exact mul_pos (by norm_num) original
    exact Real.sqrt_pos.mpr pos
  have cover (u : Point) (unit : sqNorm u=1) :
      ∃ j : ↥(marked a),sqDist (vadd (z (deep a)) u) (z j.val)≤1 := by
    obtain ⟨j,m,pay⟩ := grown_neighbor D L hu interior unit
    obtain ⟨v,hv,eq⟩ := Finset.mem_map.mp (real_neighbors T L special a m)
    refine ⟨⟨v,hv⟩,?_⟩
    change sqDist (vadd (z (deep a)) u) (vsmul Q (d (T.label v)))≤1
    rw [eq];exact pay
  have mass := moving_budget_of_density (fun j : ↥(marked a) => z j.val) (z (deep a)) (b:=(linear:ℝ)) (c:=(quad:ℝ))
    (by norm_num [quad]) (by norm_num [linear,quad,densityMinimum,minimumPoint,min_def,max_def])
    (near.trans (by norm_num)) separated cover
  change Real.pi≤∑ j∈marked a,capMass linear quad (length (z j)) (length (vsub (z j) (z (deep a)))) (sqNorm (z (deep a)))
  rw [←Finset.sum_coe_sort (marked a) (fun j => capMass linear quad (length (z j)) (length (vsub (z j) (z (deep a)))) (sqNorm (z (deep a))))]
  exact mass

end
end DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra
