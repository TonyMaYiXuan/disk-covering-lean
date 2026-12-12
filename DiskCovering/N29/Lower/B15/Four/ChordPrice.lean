module

public import DiskCovering.N29.Lower.B15.ChordOwnerPrice
public import DiskCovering.N29.Lower.B15.Four.ChordData
public import DiskCovering.N29.Lower.B15.DoubleAngle
public import DiskCovering.N29.Lower.Classification.SignedShellArea

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Chord
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.Four.Chord (face_carrier_price footprint radiusDom t)
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ}
variable {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
variable {m : ℕ} {v o : Fin m→Fin n} {a : Lifts m}
variable (M : CappedMinimum 29 n r d) (W : CountWindow d r) (cap : r≤(Root.cap:ℝ))
variable (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
variable (G : NineGeometry d v a)
include M W cap L G

theorem face_price (i : Fin m) : (a i).val/2≤DiskCovering.N29.Lower.Classification.ShellPrice.h (t d (o i)) := by
  have price := (face_carrier_price D M cap (L.2.2.1 i) (L.2.2.2 i)).2.2.1
  rw [← lift_angle G (DiskCovering.N29.Lower.Classification.SignedShellArea.shell_pos L M W cap) i] at price
  linarith only [price, le_abs_self (a i).val]

/-- Any seven selected true shell sides are paid against the cone of
each actual common carrier exactly once. -/
theorem seven (hb : (positiveOwners d).card=15) (nonneg : ∀ j,0≤(a j).val)
    (cone : ∀ z∈positiveOwners d,(∑ i∈Finset.univ.filter (fun i=>o i=z),(a i).val/2)≤DiskCovering.N29.Lower.B15.Classification.FifteenTurns.cone d z)
    (T : Finset (Fin m)) (ct : T.card≤7) :
    (∑ i∈T,(a i).val/2)≤7*(3202/10000)+(24/25)*(15*(2236/10000)-Real.pi) := by
  let O:=↥(positiveOwners d)
  let tag : Fin m→O := fun j=>⟨o j,L.2.2.1 j⟩
  let m (z : O):=(T.filter fun i=>tag i=z).card
  let bill (z : O):=∑ i∈T.filter (fun i=>tag i=z),(a i).val/2
  have count : (∑ z : O,(m z:ℝ))=(T.card:ℝ) := by
    calc
      _ = ∑ z : O,∑ i∈T,if tag i=z then (1:ℝ) else 0 := by simp [m]
      _ = ∑ i∈T,∑ z : O,if tag i=z then (1:ℝ) else 0 := Finset.sum_comm
      _ = _ := by simp
  have total : (∑ z : O,bill z)=∑ i∈T,(a i).val/2 := by
    simp only [bill,Finset.sum_filter]
    rw [Finset.sum_comm];simp
  have line (z : O) : bill z+(24/25)*DiskCovering.N29.Lower.Classification.ShellPrice.beta (t d z.val)≤(m z:ℝ)*(3202/10000)+(24/25)*(2236/10000) := by
    have local1 : bill z≤(m z:ℝ)*DiskCovering.N29.Lower.Classification.ShellPrice.h (t d z.val) := by
      calc
        _ ≤ ∑ _i∈T.filter (fun i=>tag i=z),DiskCovering.N29.Lower.Classification.ShellPrice.h (t d z.val) := by
          apply Finset.sum_le_sum
          intro i hi
          have e : o i=z.val:=congrArg Subtype.val (Finset.mem_filter.mp hi).2
          simpa only [e] using face_price M W cap L G i
        _ = _ := by simp [m,nsmul_eq_mul]
    have local2 : bill z≤DiskCovering.N29.Lower.Classification.ShellPrice.k (t d z.val) := by
      have dom:=(radiusDom M cap z.property).1
      have lim : 1≤t d z.val := by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at dom;linarith
      have eq : DiskCovering.N29.Lower.B15.Classification.FifteenTurns.cone d z.val=DiskCovering.N29.Lower.Classification.ShellPrice.k (t d z.val) := by
        change Real.arcsin (2/max (t d z.val) 1)=Real.arcsin (2/t d z.val)
        rw [max_eq_left lim]
      apply le_trans _ ((cone z.val z.property).trans_eq eq)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg Subtype.val (Finset.mem_filter.mp hi).2⟩
      · intro j _ _;exact div_nonneg (nonneg j) (by norm_num)
    have bound : m z≤7 := (Finset.card_le_card (Finset.filter_subset _ T)).trans ct
    have treeBound:=(tree.sound 7 (by norm_num) (m z) bound (radiusDom M cap z.property) priced).2
    have v:=add_le_add_left (le_min local1 local2) ((24/25)*DiskCovering.N29.Lower.Classification.ShellPrice.beta (t d z.val))
    exact v.trans (by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.angleCap] at treeBound ⊢; exact treeBound)
  have cardO : Fintype.card O=15:=(Fintype.card_coe _).trans hb
  have all:=Finset.sum_le_sum (s:=Finset.univ) fun z _=>line z
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,total,count,Finset.sum_const,
    Finset.card_univ,cardO,nsmul_eq_mul] at all
  have mass : (T.card:ℝ)≤7 := by exact_mod_cast ct
  have circle : Real.pi≤∑ z : O,DiskCovering.N29.Lower.Classification.ShellPrice.beta (t d z.val) := by
    have eq : (∑ z : O,DiskCovering.N29.Lower.Classification.ShellPrice.beta (t d z.val)) =
        ∑ z∈positiveOwners d, DiskCovering.N29.Lower.Classification.ShellPrice.beta (t d z) :=
      Finset.sum_coe_sort (positiveOwners d) (fun z => DiskCovering.N29.Lower.Classification.ShellPrice.beta (t d z))
    rw [eq]
    exact footprint M cap
  norm_num at all
  linarith only [mass,circle,all]

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Chord
