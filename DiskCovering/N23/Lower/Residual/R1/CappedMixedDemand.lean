module

public import DiskCovering.N23.Lower.Residual.R1.CappedMixedTags
public import DiskCovering.N23.Lower.Classification.SharedEarMixedPath

@[expose] public section

/-! The mixed prices are summed over the same root star. The two
designated faces are replaced together, and their actual phase is
charged exactly once at the mixed price αe. -/

namespace DiskCovering.N23.Lower.Residual.R1.CappedMixedDemand
open Root (U)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover Classification.StrictVoronoiCover.OriginEarStar DiskCovering.Energy.SupportCapacity
open DiskCovering.N23.Lower.Residual.R1.CappedMixedBudget DiskCovering.N23.Lower.Residual.R1.CappedMixedTags DiskCovering.N23.Lower.Residual.R1.CappedRepeatedResource
open DiskCovering.N23.Lower.Geometry.SharedEarPhase
open scoped BigOperators Classical
noncomputable section

theorem drop_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v b : ι → ℝ) (i : ι) (hrest : ∀ k,k≠i → v k ≤ b k) :
    (∑ k : ι,v k)-v i ≤ (∑ k : ι,b k)-b i := by
  have hv := Finset.sum_erase_add (Finset.univ : Finset ι) v (Finset.mem_univ i)
  have hb := Finset.sum_erase_add (Finset.univ : Finset ι) b (Finset.mem_univ i)
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset ι).erase i)
    (fun k hk => hrest k (Finset.mem_erase.mp hk).1)
  linarith only [hv,hb,h]

theorem replace_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v b : ι → ℝ) (i : ι) (hrest : ∀ k,k≠i → v k=b k) :
    (∑ k : ι,v k)=(∑ k : ι,b k)-b i+v i := by
  have h0 := drop_one v b i (fun k hk => (hrest k hk).le)
  have h1 := drop_one b v i (fun k hk => (hrest k hk).ge)
  linarith only [h0,h1]

theorem drop_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v b : ι → ℝ) (i j : ι) (hne : i≠j)
    (hrest : ∀ k,k≠i → k≠j → v k ≤ b k) :
    (∑ k : ι,v k)-v i-v j ≤ (∑ k : ι,b k)-b i-b j := by
  have hj : j ∈ (Finset.univ : Finset ι).erase i :=
    Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ j⟩
  have hvi := Finset.sum_erase_add (Finset.univ : Finset ι) v (Finset.mem_univ i)
  have hvj := Finset.sum_erase_add ((Finset.univ : Finset ι).erase i) v hj
  have hbi := Finset.sum_erase_add (Finset.univ : Finset ι) b (Finset.mem_univ i)
  have hbj := Finset.sum_erase_add ((Finset.univ : Finset ι).erase i) b hj
  have h := Finset.sum_le_sum (s := ((Finset.univ : Finset ι).erase i).erase j)
    (fun k hk => hrest k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      (Finset.mem_erase.mp hk).1)
  linarith only [hvi,hvj,hbi,hbj,h]

theorem replace_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v b : ι → ℝ) (i j : ι) (hne : i≠j)
    (hrest : ∀ k,k≠i → k≠j → v k=b k) :
    (∑ k : ι,v k)=(∑ k : ι,b k)-b i-b j+v i+v j := by
  have h0 := drop_two v b i j hne (fun k hi hj => (hrest k hi hj).le)
  have h1 := drop_two b v i j hne (fun k hi hj => (hrest k hi hj).ge)
  linarith only [h0,h1]

theorem fin_two_split (v : Fin 2 → ℝ) (j : Fin 2) :
    (∑ k : Fin 2,v k)=v j+v (Classification.StrictVoronoiCover.OriginEarStar.SharedPatchPair.otherPort j) := by
  fin_cases j <;> simp only [Fin.sum_univ_two,Classification.StrictVoronoiCover.OriginEarStar.SharedPatchPair.otherPort] <;> norm_num; ring

variable (D : StrictVoronoiCover) (S : OriginStar D) (hz : ShellNeighbors D S)

theorem normal_net (f : NormalFace D S)
    (a : Fin D.B → ℝ) (ha : ∀ o,a o ∈ physicalDomain U)
    (hrad : ∀ o,U*radialT U (a o) ≤ length (D.center (D.boundary.owner o)))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (3/10)) :
    edgeTurn D S f.val-t*edgePhase D S f.val ≤
      pricedEnvelope .E U t (a (chargeOwner D S hz (.inl f))) := by
  have h := normal_phase_shadow_at D S f (ha _) (hrad _) ht
  have hv := edgeTurn_le_edgeView D S f.val
  change _ ≤ pricedEnvelope .E U t (a (D.supportOwner (normalIndex D S f.val f.property)))
  linarith only [h,hv]

theorem pp_sum (P : SharedPatchPair D S hz) (a : Fin D.B → ℝ) (α e : ℝ) :
    (∑ c ∈ retained D S (.inr (P.right,P.rightPort)),
      value 2 α e (ppTag D S P c) (a (chargeOwner D S hz c)))=
      (∑ n : NormalFace D S,pricedEnvelope .E U (α*e) (a (chargeOwner D S hz (.inl n))))+
      (∑ f : PatchFace D S,∑ j : Fin 2,exactPort (α*e) (8/125)
        (a (chargeOwner D S hz (.inr (f,j)))))-
      (∑ j : Fin 2,exactPort (α*e) (8/125) (a (chargeOwner D S hz (.inr (P.left,j)))))-
      (∑ j : Fin 2,exactPort (α*e) (8/125) (a (chargeOwner D S hz (.inr (P.right,j)))))+
      sharedValue 2 α e (a P.owner)+
      farValue α e (a (chargeOwner D S hz (.inr (P.left,P.leftFar))))+
      farValue α e (a (chargeOwner D S hz (.inr (P.right,P.rightFar)))) := by
  let V (f : PatchFace D S) : ℝ := ∑ j : Fin 2,
    value 2 α e (ppTag D S P (.inr (f,j))) (a (chargeOwner D S hz (.inr (f,j))))
  let B (f : PatchFace D S) : ℝ := ∑ j : Fin 2,
    exactPort (α*e) (8/125) (a (chargeOwner D S hz (.inr (f,j))))
  have hrest (f : PatchFace D S) (hl : f≠P.left) (hr : f≠P.right) : V f=B f := by
    simp only [V,B,ppTag,hl,hr,false_and,false_or,ite_false,value]
  have hreplace := replace_two V B P.left P.right P.distinct hrest
  have hl : V P.left=sharedValue 2 α e (a P.owner)+
      farValue α e (a (chargeOwner D S hz (.inr (P.left,P.leftFar)))) := by
    dsimp only [V]
    rw [fin_two_split _ P.leftPort]
    simp only [ppTag,value,Classification.StrictVoronoiCover.OriginEarStar.SharedPatchPair.owner,Classification.StrictVoronoiCover.OriginEarStar.SharedPatchPair.leftFar,
      and_self,ite_true,(Classification.StrictVoronoiCover.OriginEarStar.SharedPatchPair.port_ne_other P.leftPort).symm,and_false,
      true_or,ite_false]
  have hr : V P.right=farValue α e (a P.owner)+
      farValue α e (a (chargeOwner D S hz (.inr (P.right,P.rightFar)))) := by
    dsimp only [V]
    rw [fin_two_split _ P.rightPort]
    simp only [ppTag,P.distinct.symm,false_and,or_true,ite_false,ite_true,value,
      ←P.repeated,Classification.StrictVoronoiCover.OriginEarStar.SharedPatchPair.owner,Classification.StrictVoronoiCover.OriginEarStar.SharedPatchPair.rightFar]
  rw [hl,hr] at hreplace
  have hs := Finset.sum_erase_add (Finset.univ : Finset (Charge D S))
    (fun c => value 2 α e (ppTag D S P c) (a (chargeOwner D S hz c)))
    (Finset.mem_univ (.inr (P.right,P.rightPort)))
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at hs
  have hdel : value 2 α e (ppTag D S P (.inr (P.right,P.rightPort)))
      (a (chargeOwner D S hz (.inr (P.right,P.rightPort))))=farValue α e (a P.owner) := by
    simp only [ppTag,P.distinct.symm,false_and,or_true,ite_false,ite_true,value,
      ←P.repeated,Classification.StrictVoronoiCover.OriginEarStar.SharedPatchPair.owner]
  rw [hdel] at hs
  simp only [ppTag,value] at hs
  change (∑ c ∈ retained D S (.inr (P.right,P.rightPort)),
      value 2 α e (ppTag D S P c) (a (chargeOwner D S hz c)))+
      farValue α e (a P.owner)=
      (∑ n : NormalFace D S,pricedEnvelope .E U (α*e) (a (chargeOwner D S hz (.inl n))))+
      ∑ f : PatchFace D S,V f at hs
  dsimp only [B] at hreplace
  linarith only [hs,hreplace]

theorem pp_demand (P : SharedPatchPair D S hz)
    (hshort : ∀ f : PatchFace D S,ShortPatch D S hz f)
    (a : Fin D.B → ℝ) (ha : ∀ o,a o ∈ physicalDomain U)
    (hrad : ∀ o,U*radialT U (a o) ≤ length (D.center (D.boundary.owner o)))
    {α e : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (he : e ∈ Set.Icc (0 : ℝ) (3/10)) (hek : e ≤ Real.pi*(8/125)) :
    1 ≤ (∑ c ∈ retained D S (.inr (P.right,P.rightPort)),
      value 2 α e (ppTag D S P c) (a (chargeOwner D S hz c)))+2*(α*e) := by
  have hte : α*e ≤ e := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hα.2 he.1
  have ht : α*e ∈ Set.Icc (0 : ℝ) (3/10) :=
    ⟨mul_nonneg hα.1 he.1,hte.trans he.2⟩
  have htk : α*e ≤ Real.pi*(8/125) := hte.trans hek
  have hn := Finset.sum_le_sum
    (fun n (_ : n ∈ (Finset.univ : Finset (NormalFace D S))) =>
      normal_net D S hz n a ha hrad ht)
  have hp := drop_two
    (fun f : PatchFace D S => edgeTurn D S f.val-(α*e)*edgePhase D S f.val)
    (fun f : PatchFace D S => ∑ j : Fin 2,exactPort (α*e) (8/125)
      (a (chargeOwner D S hz (.inr (f,j))))) P.left P.right P.distinct
    (fun f _ _ => patch_phase_net_at D S hz f (hshort f) a ha hrad ht.1 htk)
  have hpair := P.mixed_net_at (hshort P.left) (hshort P.right) a ha hrad hα he.1 hek
  have hturn := edgeTurn_sum D S hz
  have hphase := mul_le_mul_of_nonneg_left (edgePhase_budget D S) ht.1
  rw [sum_faces D S] at hturn hphase
  rw [pp_sum]
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum] at hn hp
  nlinarith only [hn,hp,hpair,hturn,hphase]

theorem np_sum (P : SharedNormalPatch D S hz) (a : Fin D.B → ℝ) (α e : ℝ) :
    (∑ c ∈ retained D S (.inr (P.patch,P.sharedPort)),
      value 1 α e (npTag D S P.normal P.patch c) (a (chargeOwner D S hz c)))=
      (∑ n : NormalFace D S,pricedEnvelope .E U (α*e) (a (chargeOwner D S hz (.inl n))))-
      pricedEnvelope .E U (α*e) (a P.owner)+
      (∑ f : PatchFace D S,∑ j : Fin 2,exactPort (α*e) (8/125)
        (a (chargeOwner D S hz (.inr (f,j)))))-
      (∑ j : Fin 2,exactPort (α*e) (8/125) (a (chargeOwner D S hz (.inr (P.patch,j)))))+
      sharedValue 1 α e (a P.owner)+farValue α e (a P.farOwner) := by
  let N (n : NormalFace D S) : ℝ :=
    value 1 α e (npTag D S P.normal P.patch (.inl n)) (a (chargeOwner D S hz (.inl n)))
  let F (n : NormalFace D S) : ℝ :=
    pricedEnvelope .E U (α*e) (a (chargeOwner D S hz (.inl n)))
  let V (f : PatchFace D S) : ℝ := ∑ j : Fin 2,
    value 1 α e (npTag D S P.normal P.patch (.inr (f,j))) (a (chargeOwner D S hz (.inr (f,j))))
  let B (f : PatchFace D S) : ℝ := ∑ j : Fin 2,
    exactPort (α*e) (8/125) (a (chargeOwner D S hz (.inr (f,j))))
  have hn := replace_one N F P.normal (by
    intro n hn
    simp only [N,F,npTag,ite_eq_right hn,value])
  have hp := replace_one V B P.patch (by
    intro f hf
    simp only [V,B,npTag,ite_eq_right hf,value])
  have hN : N P.normal=sharedValue 1 α e (a P.owner) := by
    simp only [N,npTag,ite_true,value,Classification.StrictVoronoiCover.OriginEarStar.SharedNormalPatch.owner,Classification.StrictVoronoiCover.OriginEarStar.SharedNormalPatch.normalEdge,
      chargeOwner,chargeEdge]
  have hrepeat := P.repeated
  change D.supportOwner (normalIndex D S P.normal.val P.normal.property) =
    D.supportOwner (portEdge D S hz P.patch.val P.sharedPort) at hrepeat
  have hV : V P.patch=farValue α e (a P.owner)+farValue α e (a P.farOwner) := by
    dsimp only [V]
    rw [fin_two_split _ P.sharedPort]
    simp only [npTag,ite_true,value,←hrepeat,
      Classification.StrictVoronoiCover.OriginEarStar.SharedNormalPatch.owner,Classification.StrictVoronoiCover.OriginEarStar.SharedNormalPatch.normalEdge,Classification.StrictVoronoiCover.OriginEarStar.SharedNormalPatch.farOwner,
      Classification.StrictVoronoiCover.OriginEarStar.SharedNormalPatch.farPort,Classification.StrictVoronoiCover.OriginEarStar.SharedNormalPatch.otherPort,Classification.StrictVoronoiCover.OriginEarStar.SharedPatchPair.otherPort,
      chargeOwner,chargeEdge]
  rw [hN] at hn
  rw [hV] at hp
  have hs := Finset.sum_erase_add (Finset.univ : Finset (Charge D S))
    (fun c => value 1 α e (npTag D S P.normal P.patch c) (a (chargeOwner D S hz c)))
    (Finset.mem_univ (.inr (P.patch,P.sharedPort)))
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at hs
  have hdel : value 1 α e (npTag D S P.normal P.patch (.inr (P.patch,P.sharedPort)))
      (a (chargeOwner D S hz (.inr (P.patch,P.sharedPort))))=farValue α e (a P.owner) := by
    simp only [npTag,ite_true,value,←hrepeat,Classification.StrictVoronoiCover.OriginEarStar.SharedNormalPatch.owner,
      Classification.StrictVoronoiCover.OriginEarStar.SharedNormalPatch.normalEdge,chargeOwner,chargeEdge]
  rw [hdel] at hs
  change (∑ c ∈ retained D S (.inr (P.patch,P.sharedPort)),
      value 1 α e (npTag D S P.normal P.patch c) (a (chargeOwner D S hz c)))+
      farValue α e (a P.owner)=(∑ n : NormalFace D S,N n)+∑ f : PatchFace D S,V f at hs
  dsimp only [F,B] at hn hp
  change (∑ n : NormalFace D S,N n)=
    (∑ n : NormalFace D S,pricedEnvelope .E U (α*e) (a (chargeOwner D S hz (.inl n))))-
    pricedEnvelope .E U (α*e) (a P.owner)+sharedValue 1 α e (a P.owner) at hn
  linarith only [hn,hp,hs]

theorem np_demand (P : SharedNormalPatch D S hz)
    (hshort : ∀ f : PatchFace D S,ShortPatch D S hz f)
    (a : Fin D.B → ℝ) (ha : ∀ o,a o ∈ physicalDomain U)
    (hrad : ∀ o,U*radialT U (a o) ≤ length (D.center (D.boundary.owner o)))
    {α e : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (he : e ∈ Set.Icc (0 : ℝ) (3/10)) (hek : e ≤ Real.pi*(8/125)) :
    1 ≤ (∑ c ∈ retained D S (.inr (P.patch,P.sharedPort)),
      value 1 α e (npTag D S P.normal P.patch c) (a (chargeOwner D S hz c)))+2*(α*e) := by
  have hte : α*e ≤ e := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hα.2 he.1
  have ht : α*e ∈ Set.Icc (0 : ℝ) (3/10) :=
    ⟨mul_nonneg hα.1 he.1,hte.trans he.2⟩
  have htk : α*e ≤ Real.pi*(8/125) := hte.trans hek
  have hn := drop_one
    (fun n : NormalFace D S => edgeTurn D S n.val-(α*e)*edgePhase D S n.val)
    (fun n : NormalFace D S => pricedEnvelope .E U (α*e)
      (a (chargeOwner D S hz (.inl n)))) P.normal
    (fun n _ => normal_net D S hz n a ha hrad ht)
  have hp := drop_one
    (fun f : PatchFace D S => edgeTurn D S f.val-(α*e)*edgePhase D S f.val)
    (fun f : PatchFace D S => ∑ j : Fin 2,exactPort (α*e) (8/125)
      (a (chargeOwner D S hz (.inr (f,j))))) P.patch
    (fun f _ => patch_phase_net_at D S hz f (hshort f) a ha hrad ht.1 htk)
  have hpair := P.mixed_net_at (hshort P.patch) a ha hrad hα he hek
  have hturn := edgeTurn_sum D S hz
  have hphase := mul_le_mul_of_nonneg_left (edgePhase_budget D S) ht.1
  rw [sum_faces D S] at hturn hphase
  rw [np_sum]
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum] at hn hp
  change _ ≤ _-pricedEnvelope .E U (α*e) (a P.owner) at hn
  nlinarith only [hn,hp,hpair,hturn,hphase]

end
end DiskCovering.N23.Lower.Residual.R1.CappedMixedDemand
