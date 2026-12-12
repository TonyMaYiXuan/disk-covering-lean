module

public import DiskCovering.N29.Lower.B18.FanOrder
public import DiskCovering.N29.Lower.B18.PortResponse
meta import DiskCovering.N29.Lower.B18.FanOrder
meta import DiskCovering.N29.Lower.B18.PortResponse

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow
open DiskCovering.N29.Lower.Classification (CappedMinimum FaceSet PhysicalDiagram Rim onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (neighbors shell)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports
open scoped BigOperators Classical
noncomputable section

def perm (j : Fin 9) : Equiv.Perm (Fin 9) := Equiv.ofBijective (fun i : Fin 9 => slot j i.val)
  ((show ∀ j : Fin 9,Function.Bijective (fun i : Fin 9 => slot j i.val) by native_decide) j)

theorem commutes (j i : Fin 9) : perm j (finRotate 9 i)=finRotate 9 (perm j i) := by
  change slot j (finRotate 9 i).val=finRotate 9 (slot j i.val)
  exact (show ∀ a b : Fin 9,slot a (finRotate 9 b).val=finRotate 9 (slot a b.val) by native_decide) j i

theorem rotate_labels {n : ℕ} {d : Fin n→Point} {S O : Finset (Fin n)} {F : FaceSet n} {v o : Fin 9→Fin n}
    (P : NineLabels S O F v o) {a : Lifts 9} (G : NineGeometry d v a) (j : Fin 9) :
    NineLabels S O F (v ∘ perm j) (o ∘ perm j) ∧ NineGeometry d (v ∘ perm j) (a ∘ perm j) := by
  have all : Finset.univ.image (v ∘ perm j)=Finset.univ.image v := by
    rw [←Finset.image_image]
    have cover : Finset.univ.image (perm j)=Finset.univ := by
      ext i; simp only [Finset.mem_image,Finset.mem_univ,true_and,iff_true]
      exact (perm j).surjective i
    rw [cover]
  refine ⟨⟨P.1.comp (perm j).injective,all.trans P.2.1,fun i => P.2.2.1 _,fun i => ?_⟩,
    ⟨?_,fun i => ?_,fun i => ?_⟩⟩
  · simpa only [Function.comp_apply,commutes] using P.2.2.2 (perm j i)
  · change (∑ i,(a (perm j i)).val)=2*Real.pi
    exact (Equiv.sum_comp (perm j) (fun i => (a i).val)).trans G.1
  · simpa only [Function.comp_apply,commutes] using G.2.1 (perm j i)
  · simpa only [Function.comp_apply,commutes] using G.2.2 (perm j i)

theorem rotated {n : ℕ} {d : Fin n→Point} {r : ℝ} {v o : Fin 9→Fin n}
    (H : PhysicalPorts d r v o) (s : Fin 9) :
    PhysicalPorts d r (v ∘ perm s) (o ∘ perm s) := by
  obtain ⟨w,sum,data⟩ := H
  have angle (i) : turn (w ∘ perm s) i=turn w (perm s i) := by
    change Geometry.Basic.SignedAngle.value (w (perm s i)) (w (perm s (finRotate 9 i))) =
      Geometry.Basic.SignedAngle.value (w (perm s i)) (w (finRotate 9 (perm s i)))
    rw [commutes]
  refine ⟨w ∘ perm s,?_,fun i => ?_⟩
  · simp_rw [angle]; rw [Equiv.sum_comp,sum]
  · simpa only [Function.comp_apply,commutes,angle] using data (perm s i)

def sites {n : ℕ} (v : Fin 9→Fin n) (x y : Fin n) (j : Fin 9) (i : Fin 11) : Fin n :=
  if h : i.val<9 then v (perm j ⟨i.val,h⟩) else if i=9 then x else y

private theorem triple_image {α : Type*} [DecidableEq α] (f : Fin 3→α) :
    Finset.univ.image f={f 0,f 1,f 2} := by
  have all : (Finset.univ:Finset (Fin 3))={0,1,2} := by decide
  simp [all]

/-- No face-order hypothesis is supplied by the caller. A two-sector
earless fan from the actual diagram is rotated onto the source indexing.
The nine physical signed turns and all sixty rod bounds use this one order. -/
theorem original_layout {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (fan : Fin 9) (D : PhysicalDiagram d mark r) (_L : CappedMinimum 29 n r d) (_hu : r≤(Root.cap:ℝ))
    {Q : Finset (Fin n)} {v o : Fin 9→Fin n}
    (P : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (inside : DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked.InnerThirds D.labels.1 Q v) (ports : PhysicalPorts d r v o)
    {x y : Fin n} (xy : x≠y) (pair : Q \ DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1={x,y})
    (edge : y∈neighbors D.labels.1 x) (fans : FanCounts D Q x y)
    (dds : ((onBlock D.labels.1 Q).filter (fun f => x∈f ∧ y∈f)).card=2)
    (noEar : ((onBlock D.labels.1 Q).filter (fun f => f⊆DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1)).card=0)
    (count : (starOnly (onBlock D.labels.1 Q) x y).card=fan.val) :
    ∃ j : Fin 9,∃ v' : Fin 11→Fin n,
      (∀ i,Finset.univ.image (fun k => v' (labelFor fan i k))∈D.labels.1) ∧
      PhysicalPorts d r (fun i => v' (shell i)) (o ∘ perm j) ∧
      sector v x j∈onBlock D.labels.1 Q ∧ sector v x (finRotate 9 j)∈onBlock D.labels.1 Q := by
  obtain ⟨j,k,size,lb,_,sec,dd0,ddk⟩ := two_contiguous_fans D P inside xy pair edge fans dds noEar
  have h2 := size.trans count
  rw [h2] at sec ddk
  let v' := sites v x y j
  have shellSite (i) : v' (shell i)=v (perm j i) := by simp [v',sites,shell,i.isLt]
  have deepX : v' 9=x := by simp [v',sites]
  have deepY : v' 10=y := by simp [v',sites]
  have arc : ∀ i : Fin 9,perm j i∈fanArc j fan.val ↔ i.val<fan.val := by
    intro i; exact (show ∀ a i t : Fin 9,slot t i.val∈fanArc t a.val ↔ i.val<a.val by native_decide) fan i j
  have advance : ∀ u : Fin 9, finRotate 9 u = u + 1 := by decide +kernel
  have faces (i : Fin 11) : Finset.univ.image (fun k => v' (labelFor fan i k))∈D.labels.1 := by
    rw [triple_image]
    by_cases hi : i.val<9
    · let t : Fin 9 := ⟨i.val,hi⟩
      have h := (Finset.mem_filter.mp (sec (perm j t))).1
      by_cases h2 : i.val<fan.val
      · have ha := (arc t).mpr h2
        have rotate : perm j (⟨i.val, hi⟩ + 1) = perm j ⟨i.val, hi⟩ + 1 := by
          simpa only [advance] using commutes j t
        simpa [labelFor,hi,h2,shellSite,deepX,deepY,t,sector,ha,rotate] using h
      · have ha := mt (arc t).mp h2
        have rotate : perm j (⟨i.val, hi⟩ + 1) = perm j ⟨i.val, hi⟩ + 1 := by
          simpa only [advance] using commutes j t
        simpa [labelFor,hi,h2,shellSite,deepX,deepY,t,sector,ha,rotate] using h
    · have hCases : i=9 ∨ i=10 := by
        rcases (show i.val=9 ∨ i.val=10 by omega) with e|e
        · left; exact Fin.ext e
        · right; exact Fin.ext e
      rcases hCases with rfl|rfl
      · simpa [labelFor,v',sites,perm,slot_zero] using (Finset.mem_filter.mp dd0).1
      · simpa [labelFor,v',sites,perm,shell,fan.isLt] using (Finset.mem_filter.mp ddk).1
  have low : 2≤fan.val := h2 ▸ lb
  have both := (show ∀ n i : Fin 9,2≤n.val →
    i∈fanArc i n.val ∧ finRotate 9 i∈fanArc i n.val by native_decide) fan j low
  refine ⟨j,v',faces,?_,?_,?_⟩
  · rw [show (fun i => v' (shell i)) = v ∘ perm j from funext shellSite]
    exact rotated ports j
  · simpa only [ite_eq_left both.1] using sec j
  · simpa only [ite_eq_left both.2] using sec (finRotate 9 j)

theorem of_original_two_fan {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    {Q : Finset (Fin n)} {v o : Fin 9→Fin n}
    (P : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (inside : DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked.InnerThirds D.labels.1 Q v) (ports : PhysicalPorts d r v o)
    {x y : Fin n} (xy : x≠y) (pair : Q \ DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1={x,y})
    (edge : y∈neighbors D.labels.1 x) (fans : FanCounts D Q x y)
    (dds : ((onBlock D.labels.1 Q).filter (fun f => x∈f ∧ y∈f)).card=2)
    (noEar : ((onBlock D.labels.1 Q).filter (fun f => f⊆DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1)).card=0)
    (two : (starOnly (onBlock D.labels.1 Q) x y).card=2) :
    ∃ j : Fin 9,∃ w : Fin 9→Point,(∑ i,turn w i)=2*Real.pi ∧ (∀ i,0<length (w i)) ∧
      (∀ i,|turn w i|≤(capAt (o ∘ perm j) i:ℝ)) ∧
      response w ≤ ∑ e : Fin 60,(normalizedWeight e:ℝ)*rodCap d (o ∘ perm j) e := by
  obtain ⟨j,v',faces,realPorts,_,_⟩ := original_layout 2 D L hu P inside ports xy pair edge fans dds noEar two
  exact ⟨j,physical_response D L hu v' (o ∘ perm j) faces realPorts⟩

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow
