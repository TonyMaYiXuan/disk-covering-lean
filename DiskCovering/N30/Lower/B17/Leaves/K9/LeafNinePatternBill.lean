module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineDispatch
public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineStarBill

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatternBill
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatterns DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineStarBill DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open B16.StarFaceGeometry B16.TwoFiveStars DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Energy.Schur.Exact.HermitianSchur
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=17)

abbrev keep (F : Triangle→D.Face) (ts : List Triangle) := (ts.map F).toFinset

theorem original_mass (z : Fin 88→Point) (F : Triangle→D.Face) (ts : List Triangle) (p : ℚ)
    (unique : (ts.map F).Nodup) (physical : ∀t∈ts,eval z (faceCycle p t)=(p:ℝ)*D.rho^2*area (F t) D.rho) :
    eval z (mass p ts)=(p:ℝ)*D.rho^2*(∑f∈keep D F ts,area f D.rho) := by
  rw [keep,List.sum_toFinset _ unique]
  induction ts with
  | nil=>simp [mass,eval]
  | cons t ts ih=>
    simp only [List.map_cons,List.nodup_cons] at unique
    have next:=ih unique.2 (fun t ht=>physical t (List.mem_cons_of_mem _ ht))
    change eval z (faceCycle p t++mass p ts)=_
    rw [Classification.UnifiedKernels.HermitianBudget.eval_append,physical t (List.mem_cons_self),next]
    simp only [List.map_cons,List.sum_cons,mul_add]

def fee (s : Pattern) : ℚ:=if taxed s then 1/5 else 0

theorem outside_credit (Q T : Finset D.Face) (credit : ℝ) (aside : Disjoint Q T)
    (already : credit≤∑f∈Q,tax D.rho f) : credit≤∑f∈Finset.univ\T,tax D.rho f:=by
  apply already.trans
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro f h;exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hf=>Finset.disjoint_left.mp aside h hf⟩
  · exact fun f _ _=>tax_nonneg D.normalizedCover (Classification.OwnerAreaBudget.positive_radius D) f

/-- The five shared area inequalities are evaluated on original face sets. The first
two flank faces use their genuine opposite sectors. Every selected face lies
outside the credited central subcomplex. -/
theorem pay {x : Fin D.m} (s : Pattern) (C : Chart D hb (exteriorSource s))
    (F : Triangle→D.Face) (E : Sides D x) (hm : D.m=30) (hu : D.rho<upperRadius)
    (inner : x∈D.interiorSites) (deg : (neighbors D.center x).card=4 ∨ (neighbors D.center x).card=5)
    (selectN : ((selected s).map F).Nodup) (starN : ((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatterns.star s).map F).Nodup)
    (unionN : ((unionFaces s).map F).Nodup)
    (starEq : keep D F (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatterns.star s)=B16.StarFaceGeometry.star D.center x)
    (jointEq : keep D F (unionFaces s)=entire D E)
    (read : ∀(ts : List Triangle),ts=selected s ∨ ts=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatterns.star s ∨ ts=unionFaces s →
      ∀t∈ts,∀p : ℚ,eval (point D hb C) (faceCycle p t)=(p:ℝ)*D.rho^2*area (F t) D.rho)
    (core : Finset D.Face) (credit : (fee s:ℝ)≤∑f∈core,tax D.rho f)
    (separate : ∀ts : List Triangle,ts=selected s ∨ ts=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatterns.star s ∨ ts=unionFaces s →
      Disjoint core (keep D F ts))
    (soft : ∀b∈extras s,eval (point D hb C) b.1≤(b.2:ℝ)*(U:ℝ)^2)
    (paid : s∈DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineDispatch.bank) : False:=by
  let z:=point D hb C
  let N:=(neighbors D.center x).card
  let L:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatterns.star s
  let H:=selected s
  let J:=unionFaces s
  have r : D.rho≤(U:ℝ):=hu.le
  have d : L.length=N:=by
    have h:=congrArg Finset.card starEq
    rw [keep,List.toFinset_card_of_nodup starN,List.length_map,star_card D.normalizedCover
      (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp inner)] at h
    exact h
  have hc : (keep D F H).card=H.length:=by rw [keep,List.toFinset_card_of_nodup selectN,List.length_map]
  have owner:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePay.owner D hb C
  change eval z ownArea=Classification.OwnerAreaBudget.flux D/2 at owner
  have sl:=original_mass D z F H (-1) selectN (fun t ht=>read H (Or.inl rfl) t ht (-1))
  have neg:=original_mass D z F L (-1) starN (fun t ht=>read L (Or.inr (Or.inl rfl)) t ht (-1))
  have plus:=original_mass D z F L 1 starN (fun t ht=>read L (Or.inr (Or.inl rfl)) t ht 1)
  have joint:=original_mass D z F J 1 unionN (fun t ht=>read J (Or.inr (Or.inr rfl)) t ht 1)
  have common (ts : List Triangle) (h : ts=H ∨ ts=L ∨ ts=J):=
    outside_credit D core (keep D F ts) (fee s:ℝ) (separate ts h) credit
  have full:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineStarBill.full D E inner deg hb hm r (fee s:ℝ)
    (jointEq ▸ common J (Or.inr (Or.inr rfl)))
  have selectedRest:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineStarBill.complement D hb hm r _ _ (common H (Or.inl rfl))
  rw [hc] at selectedRest
  have starRest:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineStarBill.complement D hb hm r _ _ (common L (Or.inr (Or.inl rfl)))
  rw [starEq,star_card D.normalizedCover (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp inner)] at starRest
  have pb:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineStarBill.physical D E inner deg
  have starPay:=fixed D _ r pb.1
  have unionPay:=fixed D _ r pb.2
  rw [starEq] at neg plus
  rw [jointEq] at joint
  obtain ⟨p,check⟩:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineDispatch.price paid
  apply DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatterns.eliminates s p check z (pin_unit D hb C) (fun _ => rods D hb C r) _ (floor D hb C hu)
  intro b hb'
  rcases List.mem_append.mp hb' with central|ext
  · change b∈[(ownArea,((39-L.length:ℕ):ℚ)*maximum+lim L.length-fee s),
      (ownArea++mass (-1) H,((41-H.length:ℕ):ℚ)*maximum-fee s),
      (mass 1 L,base L.length),(ownArea++mass (-1) L,((41-L.length:ℕ):ℚ)*maximum-fee s),
      (mass 1 J,lim L.length)] at central
    simp only [List.mem_cons,List.not_mem_nil,or_false] at central
    rcases central with rfl|rfl|rfl|rfl|rfl
    · simpa only [d,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,owner] using full
    · simp only [Classification.UnifiedKernels.HermitianBudget.eval_append,owner,sl,Rat.cast_neg,Rat.cast_one,neg_one_mul,
        Rat.cast_sub,Rat.cast_mul,Rat.cast_natCast]
      linarith only [selectedRest]
    · simpa only [d,plus,Rat.cast_one,one_mul] using starPay
    · simp only [Classification.UnifiedKernels.HermitianBudget.eval_append,owner,neg,Rat.cast_neg,Rat.cast_one,
        neg_one_mul,d,Rat.cast_sub,Rat.cast_mul,Rat.cast_natCast]
      linarith only [starRest]
    · simpa only [d,joint,Rat.cast_one,one_mul] using unionPay
  · exact soft b ext

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatternBill
