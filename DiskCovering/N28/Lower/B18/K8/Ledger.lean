module

public import DiskCovering.N28.Lower.B18.DeepBudget
public import DiskCovering.N28.Lower.B18.K8.OuterCost

public import DiskCovering.N28.Lower.B18.K8.Shell

@[expose] public section

namespace DiskCovering.N28.Lower.B18.K8.EightShell.Price
open DiskCovering.N28.Lower.B18.EightShell (angle shellPoint)
open Root (upperRadius upperRadiusQ)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Minimality.FiveStar Minimality.TwoSideCapacity Minimality.OwnerEdgeTax
open Geometry.Radial.BoundaryFaceOrientation Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryCenterWinding
open scoped Classical BigOperators
noncomputable section

private theorem symmetric (i j : Cell) : E i j=E j i :=by
  have one : s i j=s j i:=add_comm _ _
  have two : dist i j=dist j i:=max_comm _ _
  have three : g i j=g j i:=by unfold g; rw [one,two]; ring
  have four : tag i j=tag j i:=by
    apply Fin.ext
    change min 149 ((50 * g i j + 1/2).floor.toNat - 1) =
      min 149 ((50 * g j i + 1/2).floor.toNat - 1)
    rw [three]
  unfold E; rw [one,two,three,four,mul_comm (r i) (r j)]

def fanPrice (n : Nat) :=if n=1 then m₁ else if n=2 then m₂ else m₃

private theorem path_cost {n : Nat} (lo : 1≤n) (hi : n≤3) (p : Fin (n+1) → Cell) :
    fanPrice n≤H (p 0)+H (p (Fin.last n))+∑ j : Fin n,E (p j.castSucc) (p j.succ) :=by
  interval_cases n
  · have a:=(edges (p 0) (p 1)).1
    have b:=(ends (p 0)).1
    simp [fanPrice]; linarith only [a,b]
  · have a:=(edges (p 1) (p 0)).1
    have b:=(edges (p 1) (p 2)).1
    rw [symmetric (p 1) (p 0)] at a
    have e:=(ends (p 1)).2
    simp [fanPrice,Fin.sum_univ_succ]; linarith only [a,b,e]
  · have a:=(edges (p 1) (p 0)).1
    rw [symmetric (p 1) (p 0)] at a
    have b:=(edges (p 2) (p 3)).1
    have e:=(edges (p 1) (p 2)).2
    simp [fanPrice,Fin.sum_univ_succ]; linarith only [a,b,e]

variable {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)

theorem original_ledger (h18 : C.count=18) (h8 : A.rim.size=8) (ho : IsEmpty (OwnerFace d))
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) :
    (∑ i : Fin A.rim.size,(fanPrice (A.advance i):ℝ))+(93/4)*(2*Real.pi) ≤
      36*Minimality.OwnerEdgeTax.A+
      (5/4)*B16.LowDegree.DeepPayment.outerArea A/upperRadius^2 :=by
  have Q:=(A.saturated (by omega : 28=C.count+10)).1
  have fans:=(counts A h18 h8 ho hu hn).1
  choose v vl vr va using cells (C:=C) hn
  obtain ⟨F,fe⟩:=DiskCovering.N28.Lower.B18.DeepBudget.outer_embedding C hn ho
  let cost (a : Fin C.count):=ownerCost C a+Minimality.OwnerEdgeTax.A-value (F a)
  let e (a : Fin C.count):=(E (v a) (v (C.next a)):ℝ)
  let h (i : Fin A.rim.size):=(H (v (A.supportOwner i)):ℝ)
  have U : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have reduce (a : Fin C.count) : e a≤cost a-12*delta C a :=by
    apply regular hn a (F a) (fe a) (v a) (v (C.next a))
    · exact ⟨(le_div_iff₀ U).mpr (vl _),(div_le_iff₀ U).mpr (vr _)⟩
    · exact ⟨(le_div_iff₀ U).mpr (vl _),(div_le_iff₀ U).mpr (vr _)⟩
    · exact (B16.OwnerCaps.Radial.footprint_edge hn a).trans (by exact_mod_cast add_le_add (va a) (va (C.next a)))
  have hh : upperRadius<1/2:=by norm_num [upperRadius,upperRadiusQ]
  have ct:=excess hn F
  have sz : (voronoiFaces d).card=36 :=by have :=face_count C hn hh; omega
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_coe,Fintype.card_fin,
    h18,sz,nsmul_eq_mul] at ct
  have cap : (∑ a,cost a)≤36*Minimality.OwnerEdgeTax.A :=by
    simp only [cost,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,h18,nsmul_eq_mul,total C hn]
    norm_num only [Nat.cast_ofNat] at ct ⊢
    linarith only [ct]
  have α : (∑ a,delta C a)=2*Real.pi:=by
    have turn := boundary_centers_turn_one C hn hh
    change (∑ i, Classification.OwnerJensen.edgeTurn C i) = 1 at turn
    simp only [delta, ←Finset.mul_sum, turn, mul_one]
  have reg:=Finset.sum_le_sum (s:=Finset.univ) (fun a _ => reduce a)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,α] at reg
  have allH:=Finset.sum_le_sum (s:=Finset.univ) (fun i _ => actual_tax A h8 hu hn i _ (vl _))
  have sumθ : (∑ i,angle A i)=2*Real.pi :=by
    have hw:=A.shell_turn_one hu
    change (∑ i,angle A i/(2*Real.pi))=1 at hw
    rw [←Finset.sum_div] at hw
    simpa only [one_mul] using (div_eq_iff (ne_of_gt (by positivity : 0<2*Real.pi))).mp hw
  have priceH : (∑ i,h i)≤(5/8)*(B16.LowDegree.DeepPayment.outerArea A/upperRadius^2-9*(2*Real.pi)) :=by
    simp only [←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.sum_div,sumθ] at allH
    simpa only [h,B16.LowDegree.DeepPayment.outerArea,shellPoint,div_div] using allH
  let start (t : Steps A):=A.ownerAt Q t.1 t.2.castSucc
  obtain ⟨perm,inc⟩:=A.step_bijection Q ho
  have identify (a : Fin C.count) : start (perm a)=a :=by
    let t:=perm a
    let f:=A.middleFace t.1 t.2
    have hval : f.val={A.rim.vertex t.1,C.owner (start t),C.owner (C.next (start t))} :=by
      rw [show C.next (start t)=A.ownerAt Q t.1 t.2.succ from (A.ownerAt_next Q ho _ _).symm]
      simp only [start,A.ownerAt_eq]
      exact (A.star t.1).face_vertices _
    have actual (x : Fin C.count) (hsub : (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) x⊆f.val) : F x=f :=
      directed_edge_unique hn _ _ _ (fe _) (boundary_face_directed C hn hh x f
        (hsub (by simp [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge])) (hsub (by simp [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge])))
    exact F.injective ((actual (start t) (by rw [hval]; simp [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge])).trans
      (actual a (inc a)).symm)
  have terms : (∑ i,∑ j : Fin (A.advance i),e (start ⟨i,j⟩))=∑ a,e a :=by
    rw [←Fintype.sum_sigma']
    have he:=perm.sum_comp (fun t:Steps A=>e (start t))
    simpa only [identify] using he.symm
  have per (i : Fin A.rim.size) : (fanPrice (A.advance i):ℝ)≤
      h (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)+h i+∑ j : Fin (A.advance i),e (start ⟨i,j⟩) :=by
    have pc:=path_cost (fans i).1 (fans i).2 (fun j=>v (A.ownerAt Q i j))
    rw [A.ownerAt_first,A.ownerAt_last] at pc
    simpa only [h,e,start,A.ownerAt_next Q ho] using (show ((fanPrice (A.advance i):ℚ):ℝ)≤
      (H (v (A.supportOwner (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i))):ℝ)+(H (v (A.supportOwner i)):ℝ)+
      ∑ j : Fin (A.advance i),(E (v (A.ownerAt Q i j.castSucc)) (v (A.ownerAt Q i j.succ)):ℝ) by exact_mod_cast pc)
  have previous : (∑ i,h (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i))=∑ i,h i :=
    (finRotate A.rim.size).symm.sum_comp h
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _ => per i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,previous,terms] at sum
  rw [←two_mul (∑ i,h i)] at sum
  simp only [div_eq_mul_inv] at priceH ⊢
  linarith only [sum,priceH,reg,cap]

end
end DiskCovering.N28.Lower.B18.K8.EightShell.Price
