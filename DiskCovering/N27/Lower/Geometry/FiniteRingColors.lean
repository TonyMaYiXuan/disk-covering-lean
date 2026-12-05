module

public import DiskCovering.Geometry.FiniteComplex.FiniteCyclicList
public import DiskCovering.Geometry.FiniteComplex.FiniteRingWordComplete
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# A ring edge coloring is determined by its F₂ vertex boundary

There is one precisely described exception: a nonzero constant change
can exchange two colors when those are the only colors present.  Three
distinct colors exclude that exception.  The theorem is independent of
geometry and of any chosen direction of the ring.
-/
namespace DiskCovering.FiniteDirectedCycles

open Function
open scoped BigOperators

def colorIndicator {A : Type*} [DecidableEq A] (a c : A) : ZMod 2 :=
  if a=c then 1 else 0

def colorBoundary {n : ℕ} {A : Type*} [DecidableEq A]
    (f : Fin n → A) (i : Fin n) (c : A) : ZMod 2 :=
  colorIndicator (f ((finRotate n).symm i)) c+colorIndicator (f i) c

theorem sum_pair_color {n : ℕ} {A : Type*} [DecidableEq A]
    (hn : 2≤n) (f : Fin n → A) (a : Fin n) (c : A) :
    (∑ i : Fin n,if (i=a ∨ finRotate n i=a) ∧ f i=c then (1 : ZMod 2) else 0)=
      colorBoundary f a c := by
  have hsplit (i : Fin n) :
      (if (i=a ∨ finRotate n i=a) ∧ f i=c then (1 : ZMod 2) else 0)=
        (if i=a then colorIndicator (f i) c else 0)+
        (if i=(finRotate n).symm a then colorIndicator (f i) c else 0) := by
    have hne : a≠(finRotate n).symm a := by
      intro h
      have hh := congrArg (finRotate n) h
      rw [Equiv.apply_symm_apply] at hh
      exact DiskCovering.FiniteCyclicList.rotate_ne hn a hh
    by_cases hia : i=a
    · have hne' : i≠(finRotate n).symm a := hia ▸ hne
      by_cases hic : f i=c
      · rw [ite_eq_left ⟨Or.inl hia, hic⟩, ite_eq_left hia, ite_eq_right hne', add_zero]
        simp only [colorIndicator, ite_eq_left hic]
      · rw [ite_eq_right (fun h => hic h.2), ite_eq_left hia, ite_eq_right hne', add_zero]
        simp only [colorIndicator, ite_eq_right hic]
    · by_cases hip : i=(finRotate n).symm a
      · have hrot : finRotate n i=a := by rw [hip, Equiv.apply_symm_apply]
        by_cases hic : f i=c
        · rw [ite_eq_left ⟨Or.inr hrot, hic⟩, ite_eq_right hia, ite_eq_left hip, zero_add]
          simp only [colorIndicator, ite_eq_left hic]
        · rw [ite_eq_right (fun h => hic h.2), ite_eq_right hia, ite_eq_left hip, zero_add]
          simp only [colorIndicator, ite_eq_right hic]
      · have hrot : finRotate n i≠a := fun h =>
          hip ((Equiv.symm_apply_apply _ i).symm.trans (congrArg (finRotate n).symm h))
        rw [ite_eq_right (fun h => h.1.elim hia hrot), ite_eq_right hia, ite_eq_right hip, add_zero]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,colorBoundary]
  exact add_comm _ _

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul]
  have h2 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  rw [h2, zero_mul]

theorem color_eq_of_add_zero {a b : ZMod 2} (h : a+b=0) : a=b := by
  calc a = a + (b + b) := by rw [zmod2_add_self, add_zero]
    _ = (a + b) + b := (add_assoc a b b).symm
    _ = 0 + b := by rw [h]
    _ = b := zero_add b

theorem colorBoundary_map {n : ℕ} {A B : Type*} [DecidableEq A] [DecidableEq B]
    (e : A → B) (he : Function.Injective e) (f : Fin n → A) (i : Fin n) (c : A) :
    colorBoundary (fun j => e (f j)) i (e c)=colorBoundary f i c := by
  simp only [colorBoundary,colorIndicator,he.eq_iff]

theorem colorBoundary_precomp {n m : ℕ} {A : Type*} [DecidableEq A]
    (e : Fin n ≃ Fin m) (he : ∀ i,e (finRotate n i)=finRotate m (e i))
    (f : Fin m → A) (i : Fin n) (c : A) :
    colorBoundary (fun j => f (e j)) i c=colorBoundary f (e i) c := by
  have hp : e ((finRotate n).symm i)=(finRotate m).symm (e i) := by
    apply (finRotate m).injective
    rw [← he,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  simp only [colorBoundary,hp]

theorem image_precomp_equiv {n m : ℕ} {A : Type*} [DecidableEq A]
    (e : Fin n ≃ Fin m) (f : Fin m → A) :
    Finset.univ.image (fun j => f (e j))=Finset.univ.image f := by
  ext a
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,hj⟩; exact ⟨e j,hj⟩
  · rintro ⟨j,hj⟩; exact ⟨e.symm j,by rw [Equiv.apply_symm_apply]; exact hj⟩

private theorem toggle_of_sum {a b c d : ZMod 2} (h : a+b=c+d) : a+c=b+d := by
  apply color_eq_of_add_zero
  calc (a + c) + (b + d) = (a + b) + (c + d) := by abel
    _ = (c + d) + (c + d) := by rw [h]
    _ = 0 := zmod2_add_self _

private theorem indicator_toggle_support {A : Type*} [DecidableEq A]
    {a b x y : A} (hab : a≠b)
    (h : ∀ c,colorIndicator a c+colorIndicator b c=
      colorIndicator x c+colorIndicator y c) : x=a ∨ x=b := by
  by_cases hxa : x=a
  · exact Or.inl hxa
  by_cases hxb : x=b
  · exact Or.inr hxb
  have hax : a≠x := Ne.symm hxa
  have hbx : b≠x := Ne.symm hxb
  have hxy : y=x := by
    by_contra hyx
    have hh := h x
    norm_num [colorIndicator,hax,hbx,hyx] at hh
  have hh := h a
  norm_num [colorIndicator,hab,Ne.symm hab,hxa,hxy] at hh

/-- Equal boundaries force the difference between the two one-color
vectors to be constant all the way around the original ring. -/
theorem color_toggle_constant {n : ℕ} {A : Type*} [DecidableEq A]
    (f g : Fin n → A)
    (hboundary : ∀ i c,colorBoundary f i c=colorBoundary g i c)
    (i j : Fin n) (c : A) :
    colorIndicator (f i) c+colorIndicator (g i) c=
      colorIndicator (f j) c+colorIndicator (g j) c := by
  have hstep (p : Fin n) :
      colorIndicator (f p) c+colorIndicator (g p) c=
        colorIndicator (f (finRotate n p)) c+colorIndicator (g (finRotate n p)) c := by
    have h := hboundary (finRotate n p) c
    simp only [colorBoundary,Equiv.symm_apply_apply] at h
    exact toggle_of_sum h
  have hprop := rotate_predicate_complete
    (fun p => colorIndicator (f i) c+colorIndicator (g i) c=
      colorIndicator (f p) c+colorIndicator (g p) c)
    (fun p hp => hp.trans (hstep p)) i rfl j
  exact hprop

/-- Three colors make the boundary representation injective.  In collar
applications the colors are original physical shell labels; this proves
all OOI faces at once from the actual OI pair equations. -/
theorem color_eq_of_boundary {n : ℕ} {A : Type*} [DecidableEq A]
    (f g : Fin n → A)
    (hthree : 3≤(Finset.univ.image f).card)
    (hboundary : ∀ i c,colorBoundary f i c=colorBoundary g i c) : f=g := by
  funext i
  by_contra hne
  have hsub : Finset.univ.image f⊆{f i,g i} := by
    intro x hx
    obtain ⟨j,_hj,rfl⟩ := Finset.mem_image.mp hx
    have hs := indicator_toggle_support hne
      (fun c => color_toggle_constant f g hboundary i j c)
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hs
  have hc := Finset.card_le_card hsub
  have hp : ({f i,g i} : Finset A).card=2 := by simp [hne]
  rw [hp] at hc
  omega

/-- The finite gate supplied by a generated outer-graph family.  It does
not assert source coverage or any continuous inequality. -/
def collarBoundaryCheck {n k : ℕ}
    (support : Fin k → Fin n) (color : Fin n → Fin k) : Bool :=
  decide (3≤(Finset.univ.image color).card ∧
    ∀ i j,colorBoundary color i j=colorBoundary support j i)

theorem collarBoundaryCheck_sound {n k : ℕ}
    (support : Fin k → Fin n) (color actual : Fin n → Fin k)
    (hc : collarBoundaryCheck support color=true)
    (ha : ∀ i j,colorBoundary actual i j=colorBoundary support j i) :
    color=actual := by
  have hh := of_decide_eq_true hc
  exact color_eq_of_boundary color actual hh.1
    (fun i j => (hh.2 i j).trans (ha i j).symm)


end DiskCovering.FiniteDirectedCycles
