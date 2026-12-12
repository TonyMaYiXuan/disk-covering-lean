module

public import DiskCovering.N29.Lower.Residual.ChordRadii
public import DiskCovering.N29.Lower.Residual.Bridge.Boundary
public import DiskCovering.N29.Lower.Classification.NinePairOwners
meta import DiskCovering.N29.Lower.Residual.ChordRadii
meta import DiskCovering.N29.Lower.Residual.Bridge.Boundary
meta import DiskCovering.N29.Lower.Classification.NinePairOwners

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf
open Bridge.Receiver.BridgeLeaf (Slot ownerAt owner_chord_steps rim17 steps)
open Geometry.Basic (length length_vsub_triangle)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17} {Q : Finset (Fin n)}

private def radialFloor (outer : Bool) : ℚ := if outer then 97/100 else 91/100
private def singlePrice (outer : Bool) : ℚ := if outer then 61/100 else 66/100
private theorem angle_price (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    (outer : Bool) {v o : Fin 9→Fin n} {a : Lifts 9}
    (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (pos : ∀ k,0<length (d (v k)))
    (k : Fin 9) (money : (radialFloor outer:ℝ)≤length (d (o k))) : (a k).val≤(singlePrice outer:ℝ) := by
  have hr := M.covering.1
  obtain ⟨w,_,rods⟩ := D.face_rods M.covering (L.2.2.2 k)
  have toOwner := length_le_radius_of_sqDist_le hr (rods (o k) (by simp)).1
  have t := length_vsub_triangle (d (o k)) w (0,0)
  rw [length_vsub_zero,length_vsub_zero] at t
  have floorPos : 2*(Root.cap:ℝ)<(radialFloor outer:ℝ) := by cases outer <;> norm_num [radialFloor,Root.cap]
  have fw : (radialFloor outer:ℝ)-(Root.cap:ℝ)≤length w := by linarith only [money,toOwner,t,hu]
  have far : r<length w := by linarith only [floorPos,fw,hu]
  have half := Geometry.Rod.AngularWitness.common_witness_angle hr far (rods (v k) (by simp)).1
      (rods (v (finRotate 9 k)) (by simp)).1
  have fee := Exact.Interval.InverseTrigUpper.asin_sound (upper:=Root.cap/(radialFloor outer-Root.cap)) (angle:=singlePrice outer/2)
    (by cases outer <;> native_decide) (x:=r/length w) (by
      push_cast
      exact div_le_div₀ (hr.trans hu) hu (by linarith only [floorPos,hu,hr]) fw)
  rw [←lift_angle G pos] at half
  push_cast at fee
  linarith only [le_abs_self (a k).val,half,fee]

private def fee (i j k : Slot) : ℚ :=
  if steps (j+1) k<12 then 0 else if k=i ∨ k=j then 5/100 else 21/100

private theorem feeSum : ∀ i j : Slot,steps i j=4 → (∑ k,fee i j k)=73/100 := by native_decide

/-- On any physical B17 nine-shell block a four-index OO chord is
impossible. The twelve real long-arc centers, both actual chord ends,
and the three remaining owners pay the same nine physical shell angles.
Repeated labels share their two-edge cone charge. -/
theorem no_four_on_nine (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
    (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hn : n≤29) (hs : P.size=9) {i j : Slot}
    (edge : ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i)) (four : steps i j=4) : False := by
  obtain ⟨left,right,out⟩ := four_radii D hb M.covering hu edge four
  have qt := A.ten
  have sh : (shell Q (positiveOwners d) D.labels.1).card=9 := by
    change (ownerShell _ _ _).card=9
    rw [←P.vertex_set,Finset.card_image_of_injective _ P.vertices.injective]; simp [hs]
  obtain ⟨v,o,a,L,G⟩ := original_nine A hu (by omega) sh
  have pos := Classification.SignedShellArea.shell_pos (D:=D) L M W hu
  have bound := step_limit (D:=D) M W hu L G pos
  let δ := fun l : Fin 9 => (a l).val
  let source := ownerAt D hb
  obtain ⟨inj,all,_⟩ := rim17 D hb
  have select (l : Fin 9) : ∃ k,source k=o l := by
    have mem := L.2.2.1 l
    rw [←all] at mem
    obtain ⟨k,_,eq⟩ := Finset.mem_image.mp mem
    exact ⟨k,eq⟩
  choose f match' using select
  have owned (k : Slot) : source k∈positiveOwners d := all ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
  let tag := fun k : Slot => (⟨source k,owned k⟩ : ↥(positiveOwners d))
  have fib (k : Slot) : Classification.NinePair.fiber f k=Classification.NinePair.fiber (Classification.NinePair.Typed o L.2.2.1) (tag k) := by
    ext l
    simp only [Classification.NinePair.fiber,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro eq; apply Subtype.ext; exact (match' l).symm.trans (congrArg source eq)
    · intro eq; exact inj ((match' l).trans (congrArg Subtype.val eq))
  have one (k : Slot) (l : Fin 9) (eq : f l=k) : δ l≤61/100+(fee i j k:ℝ) := by
    have oo := (match' l).symm.trans (congrArg source eq)
    by_cases outer : steps (j+1) k<12
    · have rad : (radialFloor true : ℝ) ≤ length (d (source k)) := by
        norm_num [radialFloor]
        exact out k outer
      have h := angle_price (D:=D) M hu true L G pos l (by rw [oo]; exact rad)
      norm_num [δ, fee, outer, singlePrice] at h ⊢
      linarith only [h]
    by_cases mid : k=i ∨ k=j
    · have rad : (radialFloor false : ℝ) ≤ length (d (source k)) := by
        norm_num [radialFloor]
        rcases mid with rfl | rfl
        · exact left
        · exact right
      have h := angle_price (D:=D) M hu false L G pos l (by rw [oo]; exact rad)
      norm_num [δ,fee,outer,mid,singlePrice] at h ⊢
      linarith only [h]
    · have h := (le_abs_self (a l).val).trans (bound l)
      norm_num [δ,fee,outer,mid] at h ⊢
      linarith only [h]
  have row (k : Slot) : ∑ l∈Classification.NinePair.fiber f k,δ l ≤ (61/100:ℝ)*(Classification.NinePair.fiber f k).card+(fee i j k:ℝ) := by
    let F := Classification.NinePair.fiber f k
    have max : F.card≤2 := by
      dsimp only [F]; rw [fib]; exact Classification.NinePair.fiber_le_two (D:=D) M W hu L G _
    have non : 0≤(fee i j k:ℝ) := by unfold fee; split_ifs <;> norm_num
    rcases (show F.card=0 ∨ F.card=1 ∨ F.card=2 by omega) with z|s|t
    · have eq := Finset.card_eq_zero.mp z
      change (∑ l∈F,δ l)≤(61/100:ℝ)*F.card+(fee i j k:ℝ)
      simpa [eq] using non
    · obtain ⟨l,eq⟩ := Finset.card_eq_one.mp s
      have mem : l∈F := eq.symm ▸ Finset.mem_singleton_self _
      have h := one k l (Finset.mem_filter.mp mem).2
      change (∑ l∈F,δ l)≤(61/100:ℝ)*F.card+(fee i j k:ℝ)
      simpa [eq] using h
    · obtain ⟨l,m,ne,eq⟩ := Finset.card_eq_two.mp t
      have hm (l : Fin 9) (hl : l∈F) : Classification.NinePair.Typed o L.2.2.1 l=tag k :=
        (Finset.mem_filter.mp ((fib k ▸ hl) : l∈Classification.NinePair.fiber (Classification.NinePair.Typed o L.2.2.1) (tag k))).2
      have both := (Classification.NinePair.two_angles (D:=D) M W hu L G ne
        (hm l (eq.symm ▸ (by simp))) (hm m (eq.symm ▸ (by simp)))).2
      change (∑ l∈F,δ l)≤(61/100:ℝ)*F.card+(fee i j k:ℝ)
      simp [eq,ne,δ]
      linarith only [both,non]
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => row k)
  rw [Classification.NinePair.sum_fiber,Finset.sum_add_distrib,←Finset.mul_sum,Classification.NinePair.count_fiber] at total
  change (∑ l,(a l).val)≤_ at total
  rw [G.1] at total
  have prices : (∑ k,(fee i j k:ℝ))=73/100 := by
    simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_ofNat] using
      congrArg (fun x : ℚ => (x : ℝ)) (feeSum i j four)
  linarith only [total,prices,Real.pi_gt_d4]

theorem three_shell_chord (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
    (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hn : n≤29) (hs : P.size=9) {i j : Slot}
    (edge : ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i)) : steps i j≤3 ∨ steps j i≤3 := by
  have bound := owner_chord_steps D hb M.covering hu edge
  by_contra! fail
  rcases bound with f|b
  · exact no_four_on_nine A M W hu P hn hs edge (by omega)
  · exact no_four_on_nine A M W hu P hn hs (neighbor_symm edge) (by omega)

end
end DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf
