module

public import DiskCovering.N26.Lower.Minimality.ChordOrder
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath
meta import DiskCovering.N26.Lower.Minimality.ChordOrder
meta import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality
open DiskCovering.N26.Lower.Exact (workingUpper_lt_half workingUpper_pos workingUpper noStrictCover_of_le_count)
open DiskCovering.Geometry.Basic (cross dot length length_sq sqNorm)
open DiskCovering.Proof (NoStrictCover)

open DiskCovering.N26.Lower.Minimality.EndpointPrices DiskCovering.N26.Lower.Minimality.EarRows DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open scoped Classical BigOperators
noncomputable section

theorem distinct_four {b : ℕ} (hb : b=14 ∨ b=15 ∨ b=16) (i : Fin b) :
    let p := (finRotate b).symm i
    let j := finRotate b i
    let k := finRotate b j
    p≠i ∧ p≠j ∧ p≠k ∧ i≠j ∧ i≠k ∧ j≠k := by
  rcases hb with rfl|rfl|rfl <;> revert i <;> native_decide

theorem ear_area_at {n : ℕ} {c : Fin n → Point} {ρ : ℝ} (B : BoundaryCycle c)
    (h : NormalizedCover c ρ) (hsmall : ρ<1/2) (hb : B.count=14 ∨ B.count=15 ∨ B.count=16)
    (i : Fin B.count) (f : VoronoiFace c)
    (hface : f.val={B.owner i,B.owner (B.next i),B.owner (B.next (B.next i))}) :
    area f = (cross (c (B.owner i)) (c (B.owner (B.next i)))+
      cross (c (B.owner (B.next i))) (c (B.owner (B.next (B.next i))))+
      cross (c (B.owner (B.next (B.next i)))) (c (B.owner i)))/2 := by
  let a := B.owner i
  let b := B.owner (B.next i)
  let e := B.owner (B.next (B.next i))
  let t := positiveTriangle f
  have labels := distinct_four hb i
  simp only [←(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate B)] at labels
  have ab : a≠b := B.owner_injective.ne labels.2.2.2.1
  have ae : a≠e := B.owner_injective.ne labels.2.2.2.2.1
  have be : b≠e := B.owner_injective.ne labels.2.2.2.2.2
  have ha : a∈f.val := by rw [hface]; simp [a]
  have hbb : b∈f.val := by rw [hface]; simp [b]
  have he : e∈t.vertices := by rw [positiveTriangle_vertices,hface]; simp [e]
  have edge : (a,b)∈directedEdges t := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed B h hsmall i f ha hbb
  obtain ⟨edge₂,edge₃⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid h f) edge he ae.symm be.symm
  let S := ({(a,b),(b,e),(e,a)} : Finset (Fin n × Fin n))
  have sub : S ⊆ directedEdges t := by
    intro z hz
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact edge
    · exact edge₂
    · exact edge₃
  have q₀ : (a,b)≠(b,e) := fun ee => ab (congrArg Prod.fst ee)
  have q₁ : (a,b)≠(e,a) := fun ee => ae (congrArg Prod.fst ee)
  have q₂ : (b,e)≠(e,a) := fun ee => be (congrArg Prod.fst ee)
  have cardS : S.card=3 := by simp [S,q₀,q₁,q₂]
  have cardE : (directedEdges t).card ≤ 3 := by
    dsimp only [directedEdges]
    calc
      _ ≤ ({(t.b,t.c),(t.c,t.a)} : Finset _).card+1 := Finset.card_insert_le _ _
      _ ≤ ({(t.c,t.a)} : Finset _).card+1+1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
      _ = _ := by simp
  have H := Finset.eq_of_subset_of_card_le sub (by omega)
  change (∑ p∈directedEdges t,cross (c p.1) (c p.2))/2=_
  rw [←H]
  simp [S,q₀,q₁,q₂,a,b,e,add_assoc]

theorem ear_area {n : ℕ} {c : Fin n → Point} (B : BoundaryCycle c)
    (h : NormalizedCover c workingUpper) (hb : B.count=14 ∨ B.count=15 ∨ B.count=16)
    (i : Fin B.count) (f : VoronoiFace c)
    (hface : f.val={B.owner i,B.owner (B.next i),B.owner (B.next (B.next i))}) :
    area f = (cross (c (B.owner i)) (c (B.owner (B.next i)))+
      cross (c (B.owner (B.next i))) (c (B.owner (B.next (B.next i))))+
      cross (c (B.owner (B.next (B.next i)))) (c (B.owner i)))/2 := ear_area_at B h workingUpper_lt_half hb i f hface

theorem skip_cross {a b c : Point} (hb : 0 < length b) :
    cross a c=length a*length c*Real.sin (DiskCovering.Geometry.Basic.SignedAngle.value a b+DiskCovering.Geometry.Basic.SignedAngle.value b c) := by
  have prod : (length b)^2*cross a c=dot a b*cross b c+cross a b*dot b c := by
    rw [length_sq]
    dsimp [cross,dot,sqNorm]
    ring
  rw [DiskCovering.Geometry.Basic.SignedAngle.gram_value a b,DiskCovering.Geometry.Basic.SignedAngle.gram_value b c,DiskCovering.Geometry.Basic.SignedAngle.cross_value a b,
    DiskCovering.Geometry.Basic.SignedAngle.cross_value b c] at prod
  apply mul_left_cancel₀ (pow_ne_zero 2 hb.ne')
  rw [Real.sin_add]
  nlinarith only [prod]

/-- Replacing one true ear by its measured root subtracts precisely its
original area. All remaining original faces can each spend at most A.
Adjacent-edge refunds use the same endpoint twice with opposite signs. -/
theorem no_single_owner_ear {n : ℕ} {c : Fin n → Point} (B : BoundaryCycle c)
    (h : NormalizedCover c workingUpper) (hn : n≤25) (hb : B.count=15 ∨ B.count=16)
    (i : Fin B.count) (f : VoronoiFace c)
    (hface : f.val={B.owner i,B.owner (B.next i),B.owner (B.next (B.next i))}) : False := by
  let p := (finRotate B.count).symm i
  let j := B.next i
  let k := B.next j
  let four := ({p,i,j,k} : Finset (Fin B.count))
  let rest := Finset.univ \ four
  have prev : B.next p=i := by rw [(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate B)]; exact (finRotate B.count).apply_symm_apply _
  have labels := distinct_four (Or.inr hb) i
  have ne : p≠i ∧ p≠j ∧ p≠k ∧ i≠j ∧ i≠k ∧ j≠k := by
    simpa only [p,j,k,(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate B)] using labels
  obtain ⟨hpi,hpj,hpk,hij,hik,hjk⟩ := ne
  have four_card : four.card=4 := by simp [four,hpi,hpj,hpk,hij,hik,hjk]
  have rest_card : rest.card=B.count-4 := by
    change (Finset.univ \ four).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ four),Finset.card_univ,Fintype.card_fin,four_card]
  have partition (g : Fin B.count → ℝ) :
      (∑ a∈rest,g a)+(g p+(g i+(g j+g k)))=∑ a,g a := by
    simp [rest,four,hpi,hpj,hpk,hij,hik,hjk]
  let δ := θ B i+θ B j
  let cap := cross (c (B.owner i)) (c (B.owner k))/(2*workingUpper^2)
  have hk : 2≤B.count := by omega
  have ids : shift i 2=k := by rw [show 2=1+1 by decide,shift_succ B,show 1=0+1 by decide,shift_succ B]; rfl
  have spans : (∑ a∈segment i 2,θ B a)=δ := by
    rw [segment_sum (θ B) i 2 hk,show 2=1+1 by decide, Finset.sum_range_succ,Finset.sum_range_one]
    rw [show shift i 1=j by rw [show 1=0+1 by decide,shift_succ B]; rfl]
    rfl
  have phys := normalized_chord_eq B h i hk
  dsimp only at phys
  rw [spans,ids] at phys
  have actual := face_chord_le h f (i := B.owner i) (j := B.owner k)
    (by rw [hface]; simp) (by rw [hface]; simp [k,j])
  rw [phys] at actual
  have δdom : δ∈Set.Icc (0:ℝ) Real.pi := by
    have first := owner_angular_range B h i
    have second := owner_angular_range B h j
    constructor
    · exact add_nonneg (θ_nonneg B h i) (θ_nonneg B h j)
    · dsimp only [δ,θ]
      linarith only [first.1.2,first.2,second.1.2,second.2]
  have sc := original_chord_refund (y_mem B h i) (y_mem B h k) (r_mem B h i) (r_mem B h k)
    (r_sq B h i) (r_sq B h k) δdom actual
  have bpos : 0 < length (c (B.owner j)) := lt_of_lt_of_le (by norm_num [workingUpper])
    (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far h.covering ((B.owner_range _).2 ⟨j,rfl⟩))
  have capEq : cap=r B i*r B k*Real.sin δ/2 := by
    dsimp only [cap,r,δ,θ]
    rw [skip_cross (a := c (B.owner i)) (b := c (B.owner j)) (c := c (B.owner k)) bpos]
    field_simp [workingUpper_pos.ne']
    ring
  rw [←capEq] at sc
  have adjP := (three_prices B h p).2.2
  rw [prev] at adjP
  have adjK := (three_prices B h k).2.1
  have base := Finset.sum_le_sum (s := rest) (fun a _ => (three_prices B h a).1)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,rest_card,←Finset.mul_sum] at base
  have arc := partition (θ B)
  have parts := partition (W B)
  rw [show (∑ a,θ B a)=2*Real.pi from sum_actual_angles B h] at arc
  have ear := ear_area B h (Or.inr hb) i f hface
  have subtract : W B i+W B j-cap=area f/workingUpper^2 := by
    rw [ear]
    dsimp only [W,j,k,cap,cross]
    ring
  let d := fun g : VoronoiFace c => area g/workingUpper^2
  have tot : (∑ a,W B a)=∑ g,d g := normalized_shoelace B h
  have ex := Finset.sum_erase_add Finset.univ d (Finset.mem_univ f)
  have cost (g : VoronoiFace c) : d g ≤ A := (div_le_iff₀ (sq_pos_of_pos workingUpper_pos)).2
    (by simpa only [mul_comm] using face_le_equilateral h g)
  have up := Finset.sum_le_sum (s := Finset.univ.erase f) (fun g _ => cost g)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ f),Finset.card_univ] at up
  have hcount := face_count_eq B h
  have total : (2*Real.pi)*11+((B.count-4:ℕ):ℝ)*(-1824/1000)+2*(-1262/1000)-42/10 ≤
      ((Fintype.card (VoronoiFace c)-1 : ℕ):ℝ)*A := by
    change (∑ g∈Finset.univ.erase f,d g) + area f/workingUpper^2=∑ g,d g at ex
    dsimp only [δ] at sc
    linarith only [base,adjP,adjK,sc,arc,parts,subtract,tot,ex,up]
  rcases hb with H|H
  · have lim : ((Fintype.card (VoronoiFace c)-1:ℕ):ℝ)≤32 := by
      exact_mod_cast (show Fintype.card (VoronoiFace c)-1≤32 by omega)
    rw [H] at total
    norm_num only [Nat.reduceSub,Nat.cast_ofNat] at total
    nlinarith only [total,mul_le_mul_of_nonneg_right lim area_bounds.1,area_bounds.2,Real.pi_gt_d20]
  · have lim : ((Fintype.card (VoronoiFace c)-1:ℕ):ℝ)≤31 := by
      exact_mod_cast (show Fintype.card (VoronoiFace c)-1≤31 by omega)
    rw [H] at total
    norm_num only [Nat.reduceSub,Nat.cast_ofNat] at total
    nlinarith only [total,mul_le_mul_of_nonneg_right lim area_bounds.1,area_bounds.2,Real.pi_gt_d20]

/-- Independent minimality at the fixed comparison radius, with no other
disk-count theorem used as an input. -/
theorem noStrictCover_twenty_five : NoStrictCover 25 workingUpper := by
  intro c r hc hr
  obtain ⟨D,h,m,hb,f,hf⟩ := strict_cover_forces_owner_triangle (show 25≤25 by decide) hc hr
  obtain ⟨i,ear⟩ := owner_face_is_single_ear D.boundary h m.le hb f hf
  exact no_single_owner_ear D.boundary h m.le hb i f ear

theorem noStrictCover_at_most_twenty_five {m : ℕ} (hm : m≤25) :
    NoStrictCover m workingUpper :=
  noStrictCover_of_le_count hm noStrictCover_twenty_five

end
end DiskCovering.N26.Lower.Minimality
