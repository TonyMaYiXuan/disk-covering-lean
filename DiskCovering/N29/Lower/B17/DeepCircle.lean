module

public import DiskCovering.N29.Lower.B17.Unrestricted
public import DiskCovering.Geometry.Circle.CircleDiskCapacity
public import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
meta import DiskCovering.N29.Lower.B17.Unrestricted

@[expose] public section

/-! The small concentric test circle is charged to the two actual deep
centers. All of the other 27 sites have a real path of at most three rods
from an original unit anchor. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm unitDisk_iff vsmul vsub)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.SparsePaths Geometry.Rod.TwoLayerBoundaryCount

noncomputable abbrev Q : ℝ := 3609/800
noncomputable abbrev R : ℝ := 409/800
noncomputable abbrev E : ℝ := 391/800
noncomputable abbrev A : ℝ := 1209/800

def around (adj : Adjacency) (v : Fin 27) : Bool :=
  (List.range 17).any (fun a => walk adj (17+v.val) 3 a)

def outerWalks (w : List Int) : Bool :=
  (List.finRange 27).all (around (adjacency (rods faces w)))

private theorem switch_graphs : switchPackets.toList.all (fun pack => pack.cases.all fun c =>
    validFaces c.word && outerWalks c.word) = true := by native_decide

private theorem length_triangle_origin (x y : Point) : length x ≤ length (vsub x y)+length y := by
  simpa [vsub] using length_vsub_triangle x y (0,0)

theorem similarity_length (x : Point) : length (vsmul Q x)=Q*length x := by
  apply (sq_eq_sq₀ (length_nonneg _) (mul_nonneg (by norm_num) (length_nonneg _))).mp
  rw [mul_pow,length_sq,length_sq]
  dsimp [vsmul,sqNorm]
  ring

noncomputable def pairAt {n : Nat} (d : Fin n → Point) (label : Fin 29 ↪ Fin n) (i : Fin 2) : Point :=
  vsmul Q (d (label (site (27+i.val))))

private theorem length_from_actual_walks {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int}
    (freq : Recurs d mark r K) (cover : covers n d r)
    (vf : validFaces w=true) (walks : outerWalks w=true) (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1) :
    ∀ v : Fin 27, 1 ≤ 3*r+length (d (label (site v.val))) := by
  obtain ⟨p,g,hg,physical,_,_,_,sites⟩ := realize_original_word_sites freq cover vf H actualFaces
  intro v
  let adj := adjacency (rods faces w)
  have walkAt : around adj v=true := List.all_eq_true.mp walks v (List.mem_finRange v)
  obtain ⟨a,ha,found⟩ := List.any_eq_true.mp walkAt
  have va : a<17 := List.mem_range.mp ha
  have near := walk_sound cover.1 (adjacency_sound physical) found
  change length (vsub (p a) (p (17+v.val))) ≤ (3:ℝ)*r at near
  let i : Fin 29 := ⟨v.val,by omega⟩
  have si : site v.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have one : length (p a)=1 := by
    have hq := hg.unit_length (⟨a,va⟩ : Fin 17)
    have hs := length_sq (p a)
    change sqNorm (p a)=1 at hq
    nlinarith only [hs,hq,length_nonneg (p a)]
  have tri := length_triangle_origin (p a) (p (17+v.val))
  rw [one,sites i] at tri
  rw [sites i] at near
  rw [si]
  linarith only [near,tri]

private theorem circle_from_outer_lengths {n : Nat} {d : Fin n → Point} {r : ℝ} {label : Fin 29 ↪ Fin n}
    (hn : n ≤ 29) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (away : ∀ v : Fin 27, 1 ≤ 3*r+length (d (label (site v.val)))) :
    ∀ z : Point, sqNorm z=R^2 → ∃ j : Fin 2, sqDist z (pairAt d label j) ≤ 1^2 := by
  have lower : 29 ≤ n := by simpa using Fintype.card_le_of_injective label label.injective
  obtain rfl : n=29 := by omega
  have onto : Function.Surjective label := Finite.surjective_of_injective label.injective
  have strict : Q*r<1 := by
    have lim : Q*(Root.cap:ℝ)<1 := by norm_num [Root.cap]
    exact (mul_le_mul_of_nonneg_left cap (by norm_num)).trans_lt lim
  intro z hz
  let small := vsmul (1/Q) z
  have smallSq : sqNorm small=(R/Q)^2 := by
    change sqNorm (vsmul (1/Q) z)=_
    calc
      _ = (1/Q)^2*sqNorm z := by dsimp [sqNorm,vsmul]; ring
      _ = _ := by rw [hz]; ring
  have smallLen : length small=R/Q := by
    apply (sq_eq_sq₀ (length_nonneg _) (by norm_num)).mp
    rw [length_sq,smallSq]
  have inside : inUnitDisk small := (unitDisk_iff small).mpr (smallSq.trans_le (by norm_num))
  obtain ⟨idx,near⟩ := cover.2 small inside
  obtain ⟨i,rfl⟩ := onto idx
  have outer : 27 ≤ i.val := by
    by_contra! hlt
    let v : Fin 27 := ⟨i.val,hlt⟩
    have eq : site v.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have old := away v
    rw [eq] at old
    have rad := length_triangle_origin (d (label i)) small
    have dist := length_le_radius_of_sqDist_le cover.1 near
    rw [length_vsub_swap,smallLen] at rad
    norm_num at strict rad
    linarith
  let k : Fin 2 := ⟨i.val-27,by omega⟩
  have ik : site (27+k.val)=i := by
    apply Fin.ext
    change (27+(i.val-27))%29=i.val
    rw [Nat.add_sub_of_le outer,Nat.mod_eq_of_lt i.isLt]
  refine ⟨k,?_⟩
  change sqDist z (vsmul Q (d (label (site (27+k.val))))) ≤ _
  rw [ik]
  have scaled : sqDist z (vsmul Q (d (label i)))=Q^2*sqDist small (d (label i)) := by
    dsimp [small,vsmul,sqDist]
    ring
  rw [scaled]
  calc
    _ ≤ Q^2*r^2 := mul_le_mul_of_nonneg_left near (sq_nonneg _)
    _ = (Q*r)^2 := (mul_pow _ _ _).symm
    _ ≤ 1^2 := (sq_le_sq₀ (mul_nonneg (by norm_num) cover.1) (by norm_num)).mpr strict.le

/-- The original short rods keep the outer sites off the entire scaled test
circle. The same two deep centers then cover it, including tangencies. -/
theorem circle_from_graph {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int}
    (freq : Recurs d mark r K) (hn : n ≤ 29) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (vf : validFaces w=true) (walks : outerWalks w=true) (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1) :
    ∀ z : Point, sqNorm z=R^2 → ∃ j : Fin 2, sqDist z (pairAt d label j) ≤ 1^2 :=
  circle_from_outer_lengths hn cover cap (length_from_actual_walks freq cover vf walks H actualFaces)

theorem circle_covered {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {pack : Packet} {c : PaidWord}
    (freq : Recurs d mark r K) (hn : n ≤ 29) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (hp : pack ∈ switchPackets.toList) (hc : c ∈ pack.cases) (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces c.word).getD j.val []) ∈ K.1) :
    ∀ z : Point, sqNorm z=R^2 → ∃ j : Fin 2, sqDist z (pairAt d label j) ≤ 1^2 := by
  obtain ⟨vf,walks⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (List.all_eq_true.mp switch_graphs pack hp) c hc)
  exact circle_from_graph freq hn cover cap vf walks H actualFaces

private noncomputable def ratio (x : ℝ) : ℝ := (x^2+R^2-1)/(2*x*R)

/-- For two proper (possibly disjoint before coverage is imposed) footprints,
the angular sum forces xy ≤ 1-R². Both the max and the sum bounds follow by
arithmetic with E=1-R and A=1+R. -/
theorem radii_from_coverage (x : Fin 2 → Point)
    (cover : ∀ z : Point, sqNorm z=R^2 → ∃ i : Fin 2, sqDist z (x i) ≤ 1^2)
    (proper : ∀ i, E < length (x i)) :
    max (length (x 0)) (length (x 1)) ≤ A ∧ length (x 0)+length (x 1) ≤ 2 := by
  let s := length (x 0)
  let t := length (x 1)
  have se : E<s := proper 0
  have te : E<t := proper 1
  have sp : 0<s := lt_trans (by norm_num : (0:ℝ)<E) se
  have tp : 0<t := lt_trans (by norm_num : (0:ℝ)<E) te
  have ratio_gt (a : ℝ) (e : E<a) : -1<ratio a := by
    dsimp [ratio]
    apply (lt_div_iff₀ (by norm_num at e ⊢; linarith)).mpr
    have pos := mul_pos (sub_pos.mpr e) (show 0<a+1+R by norm_num at e ⊢; linarith)
    norm_num at pos ⊢
    nlinarith
  have ws := Geometry.Circle.CircleDiskCapacity.one_le_sum_widths x R 1 (by norm_num)
    (fun i => lt_trans (by norm_num : (0:ℝ)<E) (proper i)) cover
  simp only [Fin.sum_univ_two,Geometry.Circle.CircleDiskCapacity.width,one_pow] at ws
  change 1 ≤ Real.arccos (ratio s)/Real.pi+Real.arccos (ratio t)/Real.pi at ws
  have width : Real.pi ≤ Real.arccos (ratio s)+Real.arccos (ratio t) := by
    rw [← add_div] at ws
    simpa using (le_div_iff₀ Real.pi_pos).mp ws
  have sl := Real.arccos_lt_pi.mpr (ratio_gt s se)
  have tl := Real.arccos_lt_pi.mpr (ratio_gt t te)
  have su := Real.arccos_pos.mp (show 0<Real.arccos (ratio s) by linarith)
  have tu := Real.arccos_pos.mp (show 0<Real.arccos (ratio t) by linarith)
  have angles := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ Real.pi-Real.arccos (ratio t) by linarith) sl.le
    (show Real.pi-Real.arccos (ratio t) ≤ Real.arccos (ratio s) by linarith)
  rw [Real.cos_pi_sub,Real.cos_arccos (ratio_gt s se).le su.le,
    Real.cos_arccos (ratio_gt t te).le tu.le] at angles
  have sumratio : ratio s+ratio t ≤ 0 := by linarith
  have alg : ratio s + ratio t = (s+t)*(s*t+R^2-1)/(2*s*t*R) := by
    dsimp [ratio]; field_simp [sp.ne',tp.ne']; ring
  rw [alg] at sumratio
  have sign : (s+t)*(s*t+R^2-1) ≤ 0 := by
    simpa using (div_le_iff₀ (by positivity : 0<2*s*t*R)).mp sumratio
  have prod : s*t ≤ 1-R^2 := by
    by_contra! bad
    exact (not_lt_of_ge sign) (mul_pos (add_pos sp tp) (by linarith))
  change max s t ≤ A ∧ s+t≤2
  have ub₁ := mul_le_mul_of_nonneg_left te.le sp.le
  have ub₂ := mul_le_mul_of_nonneg_right se.le tp.le
  have sum := mul_nonneg (sub_nonneg.mpr se.le) (sub_nonneg.mpr te.le)
  norm_num at prod ub₁ ub₂ sum ⊢
  constructor
  · exact ⟨by nlinarith only [prod,ub₁],by nlinarith only [prod,ub₂]⟩
  · nlinarith only [prod,sum]

/-- The only remaining radial alternative for a switch has one center
inside the full-footprint radius E and the other beyond the shell threshold A. -/
theorem switch_outlier {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {pack : Packet} {c : PaidWord}
    (freq : Recurs d mark r K) (hn : n ≤ 29) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (hp : pack ∈ switchPackets.toList) (hc : c ∈ pack.cases) (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces c.word).getD j.val []) ∈ K.1) :
    min (length (pairAt d label 0)) (length (pairAt d label 1)) ≤ E ∧
    A < max (length (pairAt d label 0)) (length (pairAt d label 1)) := by
  let x := pairAt d label
  let a := length (x 0)
  let b := length (x 1)
  have scaledA : a=Q*length (d (label (site 27))) := similarity_length _
  have scaledB : b=Q*length (d (label (site 28))) := similarity_length _
  have no (far : max a b ≤ A) (total : a+b ≤ 2) : False := by
    apply exclude_original_switch freq cover cap hp hc H actualFaces
    · change Q * max _ _ ≤ Q - 3
      rw [mul_max_of_nonneg _ _ (by norm_num)]
      have hA : A=Q-3 := by norm_num
      rw [← hA]
      change max (Q*length (d (label (site 27)))) (Q*length (d (label (site 28)))) ≤ A
      rw [scaledA,scaledB] at far
      exact far
    · change Q * (_ + _) ≤ 2
      rw [mul_add]
      rw [scaledA,scaledB] at total
      exact total
  have low : min a b ≤ E := by
    by_contra! high
    have both := lt_min_iff.mp high
    have proper : ∀ i, E < length (x i) := by
      intro i
      fin_cases i
      · exact both.1
      · exact both.2
    obtain ⟨far,total⟩ := radii_from_coverage x (circle_covered freq hn cover cap hp hc H actualFaces) proper
    exact no far total
  refine ⟨low,?_⟩
  change A < max a b
  by_contra! far
  apply no far
  rcases le_total a b with ab | ba
  · rw [min_eq_left ab] at low
    rw [max_eq_right ab] at far
    norm_num at low far
    linarith
  · rw [min_eq_right ba] at low
    rw [max_eq_left ba] at far
    norm_num at low far
    linarith

def outlier {n : Nat} (d : Fin n → Point) (label : Fin 29 ↪ Fin n) : Prop :=
  min (length (pairAt d label 0)) (length (pairAt d label 1)) ≤ E ∧
    A < max (length (pairAt d label 0)) (length (pairAt d label 1))

private theorem source_switches : words.zipIdx.all (fun a =>
    !DiskCovering.N29.Lower.B17.B17Unit22.Unrestricted.switchIndex a.2 || switchPackets.toList.any (fun pack =>
      pack.cases.any (fun c => decide (c.word=a.1 ∧ c.index=a.2)))) = true := by native_decide

theorem refined_original_word {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int}
    (freq : Recurs d mark r K) (hn : n ≤ 29) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (hw : w ∈ words) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1) :
    ∃ i, words[i]? = some w ∧ (Sector.Reversed.remaining w i = true ∨
      (DiskCovering.N29.Lower.B17.B17Unit22.Unrestricted.switchIndex i = true ∧ outlier d label)) := by
  obtain ⟨i,hit,poss⟩ := DiskCovering.N29.Lower.B17.B17Unit22.Unrestricted.possible_original_word freq hn cover cap hw order H actualFaces
  refine ⟨i,hit,?_⟩
  rcases Bool.or_eq_true_iff.mp poss with live | special
  · exact Or.inl live
  · right
    refine ⟨special,?_⟩
    have puts := List.all_eq_true.mp source_switches (w,i) (List.mk_mem_zipIdx_iff_getElem?.mpr hit)
    simp only [special,Bool.not_true,Bool.false_or] at puts
    obtain ⟨pack,hp,hcase⟩ := List.any_eq_true.mp puts
    obtain ⟨c,hc,same⟩ := List.any_eq_true.mp hcase
    have eq := (of_decide_eq_true same).1
    subst w
    exact switch_outlier freq hn cover cap hp hc H actualFaces

end DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle
