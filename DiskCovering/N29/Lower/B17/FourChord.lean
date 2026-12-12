module

public import DiskCovering.N29.Lower.B17.K11.Flux
public import DiskCovering.N29.Lower.Residual.ChordRadii
meta import DiskCovering.N29.Lower.B17.K11.Flux

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Classification.SeventeenFourChord
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim cycleNext positiveOwners switchPoint)
open Geometry.Basic (cross length length_nonneg vsmul)
open Geometry.Radial (length_vsmul_nonneg sqDist_swap)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven DiskCovering.N29.Lower.Classification.OriginalArea
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17}

private def floor (i j k : Slot) : ℚ :=
  if steps (j+1) k<12 then 97/100 else if k=i ∨ k=j then 91/100 else 77/100

private def weight (_i j k : Slot) : ℚ :=
  if steps (j+1) k<11 then 92/10
  else if steps (j+1) k=11 ∨ k=j then 86/10 else 57/10

private def loss (i j k : Slot) : ℚ := (92/10-weight i j k)*(448/1000)

private theorem table : ∀ i j : Slot,steps i j=4 →
    (∀ k,0≤floor i j k ∧ 0≤weight i j k ∧ weight i j k≤92/10 ∧
      weight i j k≤(966/1000)*((B18.Classification.Eighteen.Chord.q*floor i j k)*(B18.Classification.Eighteen.Chord.q*floor i j (k+1)))/2) ∧
    (∑ k,loss i j k)=4256/625 := by native_decide

theorem step (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (i : Slot) :
    let u := scaled d (ownerAt D hb i)
    let v := scaled d (ownerAt D hb (i+1))
    0≤cross u v ∧ ownerTurn D hb i≤448/1000 := by
  let k := finCongr hb.symm i
  have shift {m : ℕ} (h : m=17) (i : Slot) :
      cycleNext (finCongr h.symm i)=finCongr h.symm (i+1) := by
    subst m;exact (by decide : ∀ i : Slot,cycleNext i=i+1) i
  have different : D.owner k≠D.owner (cycleNext k) := by
    rw [shift hb i];exact (rim17 D hb).1.ne ((by decide : ∀ i : Slot,i≠i+1) i)
  have cross' := DiskCovering.N29.Lower.Classification.B17Unit22.FanAdvance.actual_cross M D.arcs different
  rw [shift hb i] at cross'
  let o := ownerAt D hb
  let q : ℝ := B18.Classification.Eighteen.Chord.q
  have qp : 0<q := by norm_num [q,B18.Classification.Eighteen.Chord.q]
  have pos (j : Slot) : 0<length (d (o j)) := by
    have far := B15.Classification.FifteenOwner.owner_far M (i:=o j) ((rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
    norm_num [Root.cap] at cap
    linarith only [far,cap]
  have sc : cross (scaled d (o i)) (scaled d (o (i+1)))=q^2*cross (d (o i)) (d (o (i+1))) := by
    dsimp [scaled,q,cross,vsmul];ring
  refine ⟨?_,?_⟩
  · rw [sc];exact mul_nonneg (sq_nonneg _) cross'.le
  let z := switchPoint D.turns k
  obtain ⟨unit,tie,leg⟩ := D.arcs.closed_arcs.switch_incidence M.covering k
  rw [shift hb i] at tie
  have one : length z=1 := by simp [z,length,unit]
  have small : r<length z := by rw [one];exact cap.trans_lt (by norm_num [Root.cap])
  have a : sqDist (d (o i)) z≤r^2 := by rw [sqDist_swap];exact leg
  have b : sqDist (d (o (i+1))) z≤r^2 := by rw [sqDist_swap];exact tie ▸ leg
  have h := Geometry.Rod.AngularWitness.common_witness_angle M.covering.1 small a b
  rw [one,div_one] at h
  have lim := Exact.Interval.InverseTrigUpper.asin_sound B15.Classification.FifteenOwner.angles_checked.1 cap
  change Geometry.Basic.VectorAngle.angle (vsmul q (d (o i))) (vsmul q (d (o (i+1))))≤_
  rw [Geometry.Wheel.RelativeLiftAngle.angle_smul qp qp (pos i) (pos (i+1))]
  norm_num [B15.Classification.FifteenOwner.alpha] at lim
  linarith only [h,lim]

/-- Without a shell count or an ear hypothesis, the 12 forced far owners
and the two actual chord ends enclose too much oriented area for 39 faces. -/
theorem impossible (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hn : n≤29) {i j : Slot}
    (edge : ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i)) (four : steps i j=4) : False := by
  let o := ownerAt D hb
  let z := fun k => scaled d (o k)
  let δ := ownerTurn D hb
  let q : ℝ := B18.Classification.Eighteen.Chord.q
  have qp : 0<q := by norm_num [q,B18.Classification.Eighteen.Chord.q]
  obtain ⟨fi,fj,exterior⟩ := four_radii D hb M.covering cap edge four
  obtain ⟨rows,total⟩ := table i j four
  have radius (k : Slot) : q*(floor i j k:ℝ)≤length (z k) := by
    change q*_≤length (vsmul q (d (o k)))
    rw [length_vsmul_nonneg _ _ qp.le];apply mul_le_mul_of_nonneg_left _ qp.le
    unfold floor
    split_ifs with outside middle
    · norm_num; exact exterior k outside
    · norm_num; rcases middle with l|l <;> subst k <;> assumption
    · have bound := B15.Classification.FifteenOwner.owner_far M (i:=o k)
        ((rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))
      norm_num [Root.cap] at cap
      norm_num;linarith only [bound,cap]
  let fee := fun p : Fin n×Fin n => cross (scaled d p.1) (scaled d p.2)/2
  have each (k : Slot) : (92/10:ℝ)*δ k-(loss i j k:ℝ)≤fee (o k,o (k+1)) := by
    obtain ⟨sg,limit⟩ := step D hb M cap k
    have p0 : 0≤δ k := (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1
    have sq := pow_le_pow_left₀ p0 limit 2
    have cube := mul_le_mul_of_nonneg_right sq p0
    have ratio : (966/1000:ℝ)*δ k≤Real.sin (δ k) := by
      nlinarith only [Real.sin_ge_sub_cube p0,cube,p0]
    have f0 (t : Slot) : 0≤(floor i j t:ℝ) := by exact_mod_cast (rows t).1
    have pp := mul_le_mul (radius k) (radius (k+1)) (mul_nonneg qp.le (f0 _)) (length_nonneg _)
    have entry : (weight i j k:ℝ)≤(966/1000)*(q*(floor i j k:ℝ)*(q*(floor i j (k+1):ℝ)))/2 := by
      have h := Rat.cast_le (K:=ℝ).mpr (rows k).2.2.2
      push_cast at h
      norm_num at h ⊢
      exact h
    have w : (weight i j k:ℝ)≤92/10 := by
      have h := Rat.cast_le (K:=ℝ).mpr (rows k).2.2.1
      norm_num at h ⊢
      exact h
    have lower : (weight i j k:ℝ)≤(966/1000)*(length (z k)*length (z (k+1)))/2 := by linarith only [pp,entry]
    have h1 := mul_le_mul_of_nonneg_right lower p0
    have h2 := mul_le_mul_of_nonneg_left ratio (mul_nonneg (length_nonneg (z k)) (length_nonneg (z (k+1))))
    have pay := mul_le_mul_of_nonneg_left limit (sub_nonneg.mpr w)
    change _≤cross (z k) (z (k+1))/2
    rw [Geometry.Basic.VectorAngle.cross_eq_of_nonneg sg]
    change _≤length (z k)*length (z (k+1))*Real.sin (δ k)/2
    dsimp only [loss];push_cast
    nlinarith only [h1,h2,pay]
  have totalArea := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => each k)
  have budget : (∑ k,(loss i j k:ℝ))=4256/625 := by
    have h := congrArg (fun x : ℚ => (x:ℝ)) total
    push_cast at h
    norm_num at h
    exact h
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,budget] at totalArea
  have rim : (∑ k,fee (o k,o (k+1)))=∑ e∈D.labels.2,fee e := by
    rw [(rim17 D hb).2.2]
    rw [Finset.sum_image (fun k _ s _ eq => (rim17 D hb).1 (congrArg Prod.fst eq))]
    rfl
  obtain ⟨a,pos⟩ := D.incidences.recurs.original_orientation M
  have st := DiskCovering.N29.Lower.Classification.OriginalArea.stokes a d
  change (∑ f∈D.labels.1,DiskCovering.N29.Lower.Classification.OriginalArea.area a d f)=∑ e∈D.labels.2,fee e at st
  have faces := D.incidences.face_count
  have size : D.labels.1.card≤39 := by omega
  have upper := Finset.sum_le_sum (fun f (mf : f∈D.labels.1) => DiskCovering.N29.Lower.Classification.OriginalArea.absolute_cap a pos M cap mf)
  simp only [Finset.sum_const,nsmul_eq_mul] at upper
  have C : (D.labels.1.card:ℝ)≤39 := by exact_mod_cast size
  have turn := border_turn D hb M
  change 2*Real.pi≤∑ k,δ k at turn
  rw [rim,←st] at totalArea
  linarith only [Real.pi_gt_d4,turn,totalArea,C,upper]

theorem short (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hn : n≤29) {i j : Slot}
    (edge : ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i)) : steps i j≤3 ∨ steps j i≤3 := by
  have limits := owner_chord_steps D hb M.covering cap edge
  have a : steps i j≠4 := impossible D hb M cap hn edge
  have b : steps j i≠4 := impossible D hb M cap hn (neighbor_symm edge)
  omega

end
end DiskCovering.N29.Lower.B17.Classification.SeventeenFourChord
