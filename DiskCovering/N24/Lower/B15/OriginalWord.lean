module

public import DiskCovering.N24.Lower.B15.OriginalFans
public import DiskCovering.N24.Lower.B15.Circle.GuardAngles
public import DiskCovering.N24.Lower.B16.CapRows

@[expose] public section

namespace DiskCovering.N24.Lower.B15.OriginalWord
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N24.Lower.B14 B14.OwnerFan DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow Minimality.B13OwnerArea
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink Circle.GuardAngles
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R)

private def atIndex (n : ℕ) : Fin D.B := ⟨n%D.B,Nat.mod_lt _ D.boundary.count_pos⟩
private def prefixAngle (n : ℕ) := ∑ t∈Finset.range n,gap D (atIndex D t)

private theorem arc_prefix (i : Fin D.B) (k : ℕ) :
    prefixAngle D (i.val+k)=prefixAngle D i.val+B16.CapRows.arcAngle D i k := by
  unfold prefixAngle B16.CapRows.arcAngle
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (gap D)
  exact Fin.ext (DiskCovering.N24.Lower.Geometry.GuardPocket.step_val D i j).symm

private theorem full : prefixAngle D D.B=2*Real.pi := by
  have same (i : Fin D.B) : atIndex D i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have total := Fin.sum_univ_eq_sum_range (fun t=>gap D (atIndex D t)) D.B
  simpa only [same,gap_sum,prefixAngle] using total.symm

private theorem plus_cycle (n : ℕ) : prefixAngle D (D.B+n)=2*Real.pi+prefixAngle D n := by
  unfold prefixAngle
  rw [Finset.sum_range_add,show (∑ j∈Finset.range D.B,gap D (atIndex D j))=2*Real.pi from full D]
  congr 1
  apply Finset.sum_congr rfl; intro j _
  apply congrArg (gap D)
  exact Fin.ext (Nat.add_mod_left _ _)

private theorem local_turn (hR : R≤comparisonRadius) (i j : Fin D.B) (short : forward i j≤4) :
    DiskCovering.Geometry.Basic.SignedAngle.value (p D i) (p D j) +prefixAngle D i.val =
      prefixAngle D j.val+(if j.val < i.val then 2*Real.pi else 0) := by
  have end_at : D.boundary.next^[forward i j] i=j := by
    apply Fin.ext
    rw [DiskCovering.N24.Lower.Geometry.GuardPocket.step_val]
    have ib:=i.isLt
    have jb:=j.isLt
    unfold forward
    split_ifs with same
    · rw [Nat.add_sub_of_le same,Nat.mod_eq_of_lt jb]
    · rw [show i.val+(D.B-i.val+j.val)=D.B+j.val by omega,Nat.add_mod_left,Nat.mod_eq_of_lt jb]
  have angle:=B16.CapRows.short_arc_angle D hR i short
  rw [end_at] at angle
  change DiskCovering.Geometry.Basic.SignedAngle.value (p D i) (p D j)=_ at angle
  have pref:=arc_prefix D i (forward i j)
  rw [←angle] at pref
  by_cases order : j.val < i.val
  · have k : i.val+forward i j=D.B+j.val := by
      change i.val + (if i.val ≤ j.val then j.val-i.val else D.B-i.val+j.val) = D.B+j.val
      rw [ite_eq_right (by omega : ¬i.val≤j.val)]
      have hi : i.val < D.B := i.isLt
      omega
    rw [k,plus_cycle] at pref
    rw [ite_eq_left order];linarith
  · have k : i.val+forward i j=j.val := by
      unfold forward
      rw [ite_eq_left (by omega : i.val≤j.val)]
      exact Nat.add_sub_of_le (by omega)
    rw [k] at pref
    rw [ite_eq_right order];linarith

variable (C : CentralGeometry D) (H : ActualLayer D C)

def carry (s : Fin C.rim.size) : ℕ :=
  if (guard D C (finRotate _ s)).val<(guard D C s).val then 1 else 0

include H in
/-- The same oriented guard word crosses the original owner cut exactly once. -/
theorem one_carry (hR : R≤comparisonRadius) (hb : D.B=15) : (∑ s,carry D C s)=1 := by
  let next:=finRotate C.rim.size
  let f := fun s => prefixAngle D (guard D C s).val
  have short (s) : forward (guard D C s) (guard D C (next s))≤4 := by
    have z:=DiskCovering.N24.Lower.B15.OriginalFans.span_le D hR hb C H (DiskCovering.N24.Lower.B15.OriginalFans.no_attachment D C H) (next s)
    simpa only [span,previous,next,Equiv.symm_apply_apply] using z
  have ang (s) : step D C s*(2*Real.pi)+f s = f (next s)+(carry D C s:ℝ)*(2*Real.pi) := by
    have a:=local_turn D hR (guard D C s) (guard D C (next s)) (short s)
    have e (s) : p D (guard D C s)=point D C s := congrArg D.center (guard_label D C s)
    rw [e,e] at a
    dsimp only [step,DiskCovering.Geometry.Basic.SignedAngle.turn]
    rw [div_mul_cancel₀ _ (by positivity : 2*Real.pi≠0)]
    change _ + prefixAngle D (guard D C s).val =
      prefixAngle D (guard D C (next s)).val + ((carry D C s : ℕ):ℝ)*(2*Real.pi)
    unfold carry
    change _ + _ = _ + (((if (guard D C (next s)).val < (guard D C s).val then 1 else 0 : ℕ):ℝ))*(2*Real.pi)
    split_ifs with wraps
    · rw [ite_eq_left wraps] at a
      simpa only [Nat.cast_one,one_mul] using a
    · rw [ite_eq_right wraps] at a
      simpa only [Nat.cast_zero,zero_mul] using a
  have sum:=Finset.sum_congr (s₁:=(Finset.univ : Finset (Fin C.rim.size))) rfl (fun s _=>ang s)
  simp only [Finset.sum_add_distrib,←Finset.sum_mul,Equiv.sum_comp,←Nat.cast_sum] at sum
  rw [Circle.GuardAngles.winding D C (D.rho_lt.le.trans hR),one_mul] at sum
  have eq : ((∑ s,carry D C s : ℕ):ℝ)=1 := by
    apply mul_right_cancel₀ (by positivity : (2*Real.pi)≠0)
    linarith
  exact_mod_cast eq

include H in
theorem span_sum (hR : R≤comparisonRadius) (hb : D.B=15) : (∑ s,span D C s)=15 := by
  let N:=finRotate C.rim.size
  let v := fun s => (guard D C s).val
  have siteIdentity (s) : span D C (N s)+v s=v (N s)+15*carry D C s := by
    simp only [span,previous,N,Equiv.symm_apply_apply,v,carry,forward,hb]
    have x := (guard D C s).isLt
    split_ifs <;> omega
  have t:=Finset.sum_congr (s₁:=(Finset.univ : Finset (Fin C.rim.size))) rfl (fun s _=>siteIdentity s)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Equiv.sum_comp,one_carry D C H hR hb] at t
  omega

include H in
theorem step_nonneg (hR : R≤comparisonRadius) (hb : D.B=15) (s : Fin C.rim.size) :
    0≤step D C s := by
  let N:=finRotate C.rim.size
  let a:=guard D C s
  let b:=guard D C (N s)
  have z:=DiskCovering.N24.Lower.B15.OriginalFans.span_le D hR hb C H (DiskCovering.N24.Lower.B15.OriginalFans.no_attachment D C H) (N s)
  have span : forward a b≤4 := by simpa only [B14.OwnerFan.span,previous,N,Equiv.symm_apply_apply,a,b] using z
  have endpoint : D.boundary.next^[forward a b] a=b := by
    apply Fin.ext
    rw [DiskCovering.N24.Lower.Geometry.GuardPocket.step_val]
    have av:=a.isLt
    have bv:=b.isLt
    unfold forward
    split_ifs with ord
    · rw [Nat.add_sub_of_le ord,Nat.mod_eq_of_lt bv]
    · rw [show a.val+(D.B-a.val+b.val)=D.B+b.val by omega,Nat.add_mod_left,Nat.mod_eq_of_lt bv]
  have angle:=B16.CapRows.short_arc_angle D hR a span
  rw [endpoint] at angle
  have lo:=Finset.sum_nonneg (s:=Finset.range (forward a b))
    (fun k _=>B16.OriginalFacePrice.positive_gap D (D.rho_lt.le.trans hR) (D.boundary.next^[k] a))
  change 0≤B16.CapRows.arcAngle D a (forward a b) at lo
  rw [←angle] at lo
  change 0≤DiskCovering.Geometry.Basic.SignedAngle.value (p D a) (p D b) at lo
  have e (j) : p D (guard D C j)=point D C j := congrArg D.center (guard_label D C j)
  dsimp only [a,b] at lo
  rw [e,e] at lo
  exact div_nonneg lo (by positivity)

structure Reading : Prop where
  fans : ∀ s,DiskCovering.N24.Lower.B15.OriginalFans.OrderedFan D C s (ownerAt D C s (DiskCovering.N24.Lower.B15.OriginalFans.no_attachment D C H))
  bounds : ∀ s,span D C s≤4
  total : (∑ s,span D C s)=15
  cut : (∑ s,carry D C s)=1

theorem read (hR : R≤comparisonRadius) (hb : D.B=15) : Reading D C H :=
  ⟨fun s=>DiskCovering.N24.Lower.B15.OriginalFans.increasing_fan D hR hb C H s (DiskCovering.N24.Lower.B15.OriginalFans.no_attachment D C H),
   DiskCovering.N24.Lower.B15.OriginalFans.span_le D hR hb C H (DiskCovering.N24.Lower.B15.OriginalFans.no_attachment D C H),
   span_sum D C H hR hb,one_carry D C H hR hb⟩

end
end DiskCovering.N24.Lower.B15.OriginalWord
