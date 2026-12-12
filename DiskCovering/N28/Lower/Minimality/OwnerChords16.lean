module

public import DiskCovering.N28.Lower.Minimality.FiveStarPrices
public import DiskCovering.N28.Lower.Minimality.FiveStarSettlement
public import DiskCovering.N28.Lower.Minimality.OwnerChords15
public import DiskCovering.Geometry.UnitDiskVoronoi.OriginalOwnerEar

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.OwnerChords16
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi (PrivateWitnesses cell_distance_le)
open Geometry.Radial (sqDist_swap)
open Classification.OwnerJensen DiskCovering.N28.Lower.Minimality.OwnerEdgeTax DiskCovering.N28.Lower.Minimality.FiveStar Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.Radial.BoundaryFaceOrientation Geometry.Radial.BoundaryCenterWinding Geometry.Radial.RadialNormalization
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 27 → Point} {C : BoundaryCycle d}

def ownerCost (C : BoundaryCycle d) (i : Fin C.count) : ℝ :=
  cross (scaled upperRadius (d (C.owner i))) (scaled upperRadius (d (C.owner (C.next i))))/2

/-- In switch-aligned coordinates both endpoints have horizontal projection
at least 10/3. On the increasing branch arctangent has slope at most one. -/
theorem linear_price (hn : NormalizedCover d upperRadius) (i : Fin C.count) :
    (27/5)*delta C i ≤ ownerCost C i := by
  obtain ⟨K⟩ := chart_of_owner C hn i
  let a := siteXY K.s K.u
  let b := siteXY K.s K.v
  let x := a.2/a.1
  let y := b.2/b.1
  have ha : (10/3:ℝ)≤a.1 := (site_window K.radius K.left).1
  have hb : (10/3:ℝ)≤b.1 := (site_window K.radius K.right).1
  have hx : 0<a.1 := by linarith only [ha]
  have hy : 0<b.1 := by linarith only [hb]
  have hd : 0<delta C i := mul_pos (by positivity) (Classification.OwnerPositive.turn_pos C hn (by norm_num [upperRadius,upperRadiusQ]) _)
  have dif : delta C i=Real.arctan y-Real.arctan x := K.turn.symm.trans (Geometry.Basic.SignedAngle.value_eq_axisPhase_sub hx hy)
  have hxy : x≤y := Real.arctan_strictMono.le_iff_le.mp (by linarith only [hd,dif])
  have norm_derivative (t : ℝ) (_ : t∈Set.Ico x y) : ‖(1+t^2)⁻¹‖≤(1:ℝ) := by
    have hp : 0 < 1+t^2 := by positivity
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
    exact inv_le_one_of_one_le₀ (by linarith only [sq_nonneg t])
  have lip := norm_image_sub_le_of_norm_deriv_le_segment' (f:=Real.arctan) (a:=x) (b:=y)
    (f':=fun t => (1+t^2)⁻¹) (C:=1) (fun t _ => (Real.hasDerivAt_arctan' t).hasDerivWithinAt)
    norm_derivative y ⟨hxy,le_rfl⟩
  rw [Real.norm_eq_abs,one_mul] at lip
  have dist := (abs_le.mp lip).2
  have ep : cross a b=a.1*b.1*(y-x) := by
    dsimp [x,y,cross]; field_simp [hx.ne',hy.ne']
  have prod := mul_le_mul ha hb (by norm_num) hx.le
  have lb := mul_le_mul_of_nonneg_right prod (sub_nonneg.mpr hxy)
  change (27/5)*delta C i ≤ cross (scaled upperRadius (d (C.owner i))) (scaled upperRadius (d (C.owner (C.next i))))/2
  rw [←K.area,show cross (siteXY K.s K.u) (siteXY K.s K.v)=a.1*b.1*(y-x) from ep]
  linarith only [lb,hd,dif,dist]

theorem triple (hn : NormalizedCover d upperRadius) (h16 : C.count=16) (S : Finset (Fin 16))
    (h3 : S.card=3) : 12/125 < ∑ a ∈ S,edgeTurn C (finCongr h16.symm a) := by
  let e := finCongr h16.symm
  let angle (i : Fin 16) := delta C (e i)
  let cost (i : Fin 16) := ownerCost C (e i)
  have small (i : Fin 16) : (27/5)*angle i ≤ 1/200+cost i := by
    have hp := linear_price hn (e i)
    dsimp [cost,angle]
    linarith only [hp]
  have large (i : Fin 16) : (139286/10000)*angle i ≤ 267285/100000+cost i := by
    have hp := price_row 0 C hn (e i)
    simpa [FiveStar.Secant.row,angle,cost,ownerCost] using hp
  have h13 : Sᶜ.card=13 := by rw [Finset.card_compl,Fintype.card_fin,h3]
  have left := Finset.sum_le_sum (s:=S) (fun i _ => small i)
  have right := Finset.sum_le_sum (s:=Sᶜ) (fun i _ => large i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,h3,h13,nsmul_eq_mul] at left right
  have hh : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  have hw : (∑ a,edgeTurn C a)=1 := boundary_centers_turn_one C hn hh
  have sumAngle : (∑ a,delta C a)=2*Real.pi := by simp only [delta,←Finset.mul_sum,hw,mul_one]
  have angles := (Finset.sum_add_sum_compl S angle).trans ((e.sum_comp (delta C)).trans sumAngle)
  have f36 : (voronoiFaces d).card=36 := by have := face_count C hn hh; omega
  have hu : 0 < upperRadius^2 := sq_pos_of_pos (by norm_num [upperRadius,upperRadiusQ])
  have complete : (∑ i,ownerCost C i) ≤ 36 * A := by
    simp only [ownerCost,DiskCovering.N28.Lower.Minimality.FiveStarSettlement.scaled_cross,←Finset.sum_div]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    apply (div_le_iff₀ hu).mpr
    have bound := Classification.FaceBudget.budget C hn hh
    rw [f36] at bound
    unfold A
    linarith only [bound]
  have costs := (Finset.sum_add_sum_compl S cost).trans (e.sum_comp (ownerCost C))
  have bound : A≤13/10 := by
    have hx : Real.sqrt 3≤26/15 := (Real.sqrt_le_left (by norm_num : (0:ℝ)≤26/15)).mpr (by norm_num)
    dsimp [A]; linarith only [hx]
  by_contra! hbad
  have sh : (∑ i ∈ S,angle i) ≤ (2*Real.pi)*(12/125) := by
    have hp := mul_le_mul_of_nonneg_left hbad (by positivity : 0≤2*Real.pi)
    simpa only [angle,delta,Classification.OwnerJensen.edgeTurn,←Finset.mul_sum,e] using hp
  linarith only [sh,costs,left,right,angles,complete,bound,Real.pi_gt_d2]

private theorem size3 : ∀ a b : Fin 16, a.val+3≤b.val → b.val≤a.val+13 →
    3≤(DiskCovering.N28.Lower.Minimality.OwnerChords15.chain a b).card ∧ 3≤(DiskCovering.N28.Lower.Minimality.OwnerChords15.chain a b)ᶜ.card := by decide +kernel

def NoLongChord (C : BoundaryCycle d) (h16 : C.count=16) : Prop :=
  ∀ (a b : Fin 16), a.val+3≤b.val → b.val≤a.val+13 → ∀ f : VoronoiFace d,
    ¬(C.owner (finCongr h16.symm a)∈f.val ∧ C.owner (finCongr h16.symm b)∈f.val)

/-- Every edge between nonconsecutive owners spans exactly two of the
sixteen original owner intervals. Both intervening paths are measured in
the actual orientation of the original responsibility cycle. -/
theorem no_long (hn : NormalizedCover d upperRadius) (h16 : C.count=16) : NoLongChord C h16 := by
  intro a b hab hba f h
  obtain ⟨hleft,hright⟩ := size3 a b hab hba
  have sums (T : Finset (Fin 16)) (hT : 3≤T.card) : 12/125 < ∑ j∈T,edgeTurn C (finCongr h16.symm j) := by
    obtain ⟨S,hS,h3⟩ := Finset.exists_subset_card_eq hT
    exact (triple hn h16 S h3).trans_le (Finset.sum_le_sum_of_subset_of_nonneg hS
      (fun i _ _ => (Classification.OwnerPositive.turn_pos C hn (by norm_num [upperRadius,upperRadiusQ]) _).le))
  have far := DiskCovering.N28.Lower.Minimality.OwnerChords15.far_of_separated_chains (k:=15) C hn h16 a b (by omega)
    (sums _ hleft) (sums _ hright)
  have leg (j : Fin 27) (hj : j∈f.val) : sqDist (d j) f.witness ≤ upperRadius^2 := by
    rw [sqDist_swap]; exact cell_distance_le hn.covering (f.witness_mem hn.no_three_collinear _ hj)
  exact (not_lt_of_ge (Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le (leg _ h.1) (leg _ h.2))) far

/-- A possible two-step chord in the original layer cuts off precisely
one original all-owner face and has an actual face on its other side. -/
theorem cap_faces {r : ℝ} (hn : NormalizedCover d upperRadius) (hs : NormalizedCover d r)
    (hp : PrivateWitnesses d r) (h16 : C.count=16) (i : Fin C.count) (f : VoronoiFace d)
    (h₀ : C.owner i∈f.val) (h₂ : C.owner (C.next (C.next i))∈f.val) :
    ∃ ear back : VoronoiFace d, ear≠back ∧
      ear.val={C.owner i,C.owner (C.next i),C.owner (C.next (C.next i))} ∧
      (C.owner i,C.owner (C.next (C.next i)))∈Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
        (Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle back) := by
  have hn₂ := C.next_next_ne_self (by omega) i
  exact Geometry.UnitDiskVoronoi.OriginalOwnerEar.exists_faces C hn (by norm_num [upperRadius,upperRadiusQ]) hs hp (by omega) i
    ⟨C.owner_injective.ne hn₂,f.witness,f.witness_mem hs.no_three_collinear _ h₂,
      f.witness_mem hs.no_three_collinear _ h₀⟩

private theorem back_pairs : ∀ a b : Fin 16, b≠a → b≠a+1 →
    let vertices : Finset (Fin 16) := {a,a+2,b,b+1}
    4 ≤ vertices.card ∨ ∃ x∈vertices, ∃ y∈vertices, x.val+3≤y.val ∧ y.val≤x.val+13 := by
  decide +kernel

/-- The opposite original face at the short chord has no perimeter edge.
The two edges of the ear belong to the deleted face, and any other
perimeter edge meeting the chord would force a long owner chord. -/
theorem back_no_outer (h16 : C.count=16) (h : NoLongChord C h16) (i : Fin C.count)
    (ear back : VoronoiFace d) (hne : ear≠back)
    (ear_vertices : ear.val={C.owner i,C.owner (C.next i),C.owner (C.next (C.next i))})
    (h₀ : C.owner i∈back.val) (h₂ : C.owner (C.next (C.next i))∈back.val)
    (j : Fin C.count) (ha : C.owner j∈back.val) (hb : C.owner (C.next j)∈back.val) : False := by
  let E := finCongr h16.symm
  have next (a : Fin 16) : E (a+1)=C.next (E a) := by
    apply Fin.ext
    change (a.val+1)%16=(a.val+1)%C.count
    rw [h16]
  let a := E.symm i
  let b := E.symm j
  have ai : E a=i := E.apply_symm_apply i
  have bi : E b=j := E.apply_symm_apply j
  have one : E (a+1)=C.next i := (next a).trans (congrArg C.next ai)
  have two : E (a+2)=C.next (C.next i) := by
    rw [show a+2=(a+1)+1 by abel,next,one]
  have bnext : E (b+1)=C.next j := (next b).trans (congrArg C.next bi)
  have no_middle : C.owner (C.next i)∉back.val := by
    intro hm
    apply hne
    apply Subtype.ext
    rw [ear_vertices]
    apply Finset.eq_of_subset_of_card_le
    · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,h₀,h₂,hm,and_self]
    · rw [back.card,←ear_vertices,ear.card]
  have hba : b≠a := by
    intro eq
    have hji : j=i := bi.symm.trans ((congrArg E eq).trans ai)
    exact no_middle (hji ▸ hb)
  have hbb : b≠a+1 := by
    intro eq
    have hji : j=C.next i := bi.symm.trans ((congrArg E eq).trans one)
    exact no_middle (hji ▸ ha)
  let S : Finset (Fin 16) := {a,a+2,b,b+1}
  have mem (x : Fin 16) (hx : x∈S) : C.owner (E x)∈back.val := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · rwa [ai]
    · rwa [two]
    · rwa [bi]
    · rwa [bnext]
  rcases back_pairs a b hba hbb with h4 | ⟨x,hx,y,hy,hr₁,hr₂⟩
  · let lab : Fin 16 ↪ Fin 27 := E.toEmbedding.trans ⟨C.owner,C.owner_injective⟩
    have sub : S.map lab⊆back.val := fun _ hm => by
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hm
      exact mem x hx
    have hc := Finset.card_le_card sub
    rw [Finset.card_map,back.card] at hc
    change 4 ≤ S.card at h4
    omega
  · exact h x y hr₁ hr₂ back ⟨mem x hx,mem y hy⟩

end
end DiskCovering.N28.Lower.Minimality.OwnerChords16
