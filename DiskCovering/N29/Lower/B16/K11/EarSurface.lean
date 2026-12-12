module

public import DiskCovering.N29.Lower.B16.K11.Pentagon
meta import DiskCovering.N29.Lower.B16.K11.Pentagon

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.SignedCore
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (Triangle nodes)
open scoped BigOperators

def vertices (j : S) (back : Bool) : Triangle 13 :=
  (shellSite (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin back j 10),shellSite j,shellSite (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin back j 1))

def present (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (j : S) : Prop :=
  ∃ f : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt s f=nodes (vertices j false)
instance (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (j : S) : Decidable (present s j) := by unfold present;infer_instance

def source (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (j : S) : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face :=
  ((List.finRange 13).find? (fun f => decide (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt s f=nodes (vertices j false)))).getD 0

def cyclic (t u : Triangle 13) : Prop :=
  t=u ∨ t=(u.2.1,u.2.2,u.1) ∨ t=(u.2.2,u.1,u.2.1)
instance (t u : Triangle 13) : Decidable (cyclic t u) := by unfold cyclic;infer_instance

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 1000000 in
theorem found : ∀ s j, present s j →
    (∀ b,cyclic (triangle s b (source s j)) (vertices j b) ∧ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt s (source s j)=nodes (vertices j b)) ∧
      ∀ k,present s k → source s j=source s k → j=k := by
  native_decide

noncomputable section
open scoped Classical

def signed (x : S→Point) (j : S) := Geometry.Rod.orient (x (j-1)) (x j) (x (j+1))/2

def addr {s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape} {x : S→Point} {r : ℝ} (C : SignedCore.Cut.Chart x s r) (j : S) := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin C.back C.start j
def marked {s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape} {x : S→Point} {r : ℝ} (C : SignedCore.Cut.Chart x s r) (T : List S) :=
  ∀ j∈T,present s (addr C j)

private theorem spin_distinct (a : S) (b : Bool) : Function.Injective (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin b a) := by
  intro i j h
  exact (by decide : ∀ (b : Bool) (a i j : S),DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin b a i=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin b a j → i=j) b a i j h

private theorem transport {s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape} {x : S→Point} {r : ℝ} (C : SignedCore.Cut.Chart x s r) (j : S) :
    let t := vertices (addr C j) C.back
    C.point t.1=x (j-1) ∧ C.point t.2.1=x j ∧ C.point t.2.2=x (j+1) := by
  have move := (by decide : ∀ (a j : S) (b : Bool),DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin b a (j-1)=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin b (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin b a j) 10 ∧
    DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin b a (j+1)=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin b (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin b a j) 1) C.start j C.back
  change C.point (shellSite (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin C.back (addr C j) 10))=_ ∧
    C.point (shellSite (addr C j))=_ ∧ C.point (shellSite (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin C.back (addr C j) 1))=_
  unfold addr
  rw [←move.1,←move.2]
  exact ⟨(C.shell _).symm,(C.shell _).symm,(C.shell _).symm⟩

theorem actual {s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape} {x : S→Point} {r : ℝ} (C : SignedCore.Cut.Chart x s r) {j : S}
    (one : present s (addr C j)) :
    DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.SignedCore.area C.point (triangle s C.back (source s (addr C j)))=signed x j ∧
      ∃ w,sqDist (x (j-1)) w≤r^2 ∧ sqDist (x j) w≤r^2 ∧ sqDist (x (j+1)) w≤r^2 := by
  let q := addr C j
  let f := source s q
  let t := vertices q C.back
  obtain ⟨cycle,which⟩ := (found s q one).1 C.back
  obtain ⟨p,h,w⟩ := transport C j
  have bill : area C.point t=signed x j := by
    change Geometry.Rod.orient (C.point t.1) (C.point t.2.1) (C.point t.2.2)/2=_
    rw [p,h,w];rfl
  refine ⟨?_,?_⟩
  · rw [←bill]
    rcases cycle with eq|eq|eq <;> rw [eq] <;> simp [area,t,Geometry.Rod.orient,cross,vsub] <;> ring
  · obtain ⟨center,legs⟩ := C.disk f
    rw [which] at legs
    exact ⟨center,p ▸ legs t.1 (by simp [nodes,t]),h ▸ legs t.2.1 (by simp [nodes,t]),w ▸ legs t.2.2 (by simp [nodes,t])⟩

/-- Every observed ear uses its own original central face and circumcenter. -/
theorem exterior {s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape} {x : S→Point} {r : ℝ} (C : SignedCore.Cut.Chart x s r)
    (T : Finset S) (all : ∀ j∈T,present s (addr C j)) :
    DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly x-(∑ j∈T,signed x j) ≤ (13-(T.card:ℝ))*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 := by
  let f := fun j => source s (addr C j)
  let mass := fun i => area C.point (triangle s C.back i)
  let E := T.image f
  have inj : Set.InjOn f T := by
    intro i hi j hj eq
    exact spin_distinct _ _ ((found s _ (all i hi)).2 _ (all j hj) eq)
  have shade : (∑ j∈T,signed x j) = ∑ i∈E,mass i := by
    rw [Finset.sum_image inj]
    exact Finset.sum_congr rfl (fun i hi => (actual C (all _ hi)).1.symm)
  have rim : x=fun k => (C.point∘shellSite) (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin C.back C.start k) := funext C.shell
  have total : (∑ i,mass i)=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly x := by rw [rim,spin];exact sourceSum _ _ _
  have sub : E ⊆ (Finset.univ : Finset DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face) := Finset.subset_univ _
  have sum := Finset.sum_sdiff (f:=mass) sub
  rw [total] at sum
  have count : (((Finset.univ : Finset DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face) \ E).card:ℝ)+(T.card:ℝ)=13 := by
    have eq := Finset.card_sdiff_add_card_eq_card sub
    rw [show E.card=T.card from Finset.card_image_of_injOn inj] at eq
    simpa using (show ((Finset.univ \ E).card:ℝ)+(T.card:ℝ)=((Finset.univ : Finset DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face).card:ℝ) by exact_mod_cast eq)
  have upper := Finset.sum_le_sum (s:=Finset.univ \ E) (fun i _ => C.upper i)
  simp only [Finset.sum_const,nsmul_eq_mul] at upper
  change (∑ i∈Finset.univ \ E,mass i)≤_ at upper
  rw [show (((Finset.univ : Finset DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face) \ E).card:ℝ)=13-T.card by linarith only [count]] at upper
  rw [shade]
  linarith only [sum,upper]

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear
