module

public import DiskCovering.N29.Lower.Residual.Bridge.SharpGroups
public import DiskCovering.N29.Lower.Classification.SignedShellArea
public import DiskCovering.N29.Lower.Classification.SharpShellArea

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Classification.BridgeSharp
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.SharpShell DiskCovering.N29.Lower.Classification.TenInnerRadial Exact.Interval
open DiskCovering.N29.Lower.Classification.EightPrice (radialAt footprintAt owner_domain_at target_sum_at)
open scoped BigOperators Classical

noncomputable section
variable {n k : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin k→Fin n} {a : Lifts k}

theorem area (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (hb : (positiveOwners d).card=17)
    (L : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (forward : ∀ i,0≤(a i).val)
    (conePaid : ∀ y∈positiveOwners d,(∑ i∈Finset.univ.filter (fun i => o i=y),(a i).val/2)≤cone (radialAt scale d y))
    (z : Fin n) (used : z∈B15.K10.Classification.FifteenTen.used o) (pair : B15.K10.Classification.FifteenTen.count o z=2)
    (seven : ((B15.K10.Classification.FifteenTen.used o).erase z).card=7)
    (solo : ∀ y∈(B15.K10.Classification.FifteenTen.used o).erase z,B15.K10.Classification.FifteenTen.count o y=1)
    (paid : CoverPrice (radialAt scale d z)) : (13934/1000:ℝ)<total d v := by
  let O := positiveOwners d
  let E := (B15.K10.Classification.FifteenTen.used o).erase z
  let S := fun y => Finset.univ.filter (fun i : Fin k => o i=y)
  have incl : B15.K10.Classification.FifteenTen.used o⊆O := by
    intro y hy;obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy;exact L.2.2.1 i
  have ze := incl used
  have sub : E⊆O := (Finset.erase_subset _ _).trans incl
  have hq : 1<(scale:ℝ) := by norm_num [scale]
  have hr : (scale:ℝ)*r≤1 := by norm_num [Root.cap] at hu;norm_num [scale];linarith
  let V := radialAt scale d
  let H := footprintAt scale d
  have domain (y) (hy : y∈O) : Contains vDomain (V y) := by
    simpa [vDomain,Contains] using owner_domain_at (zero_le_one.trans hq.le) M hr hy
  have ang (i : Fin k) : Contains dDomain (a i).val := by
    unfold Contains dDomain
    push_cast
    refine ⟨forward i,?_⟩
    have bound := (abs_le.mp (step_limit (D:=D) M W hu L G (DiskCovering.N29.Lower.Classification.SignedShellArea.shell_pos (D:=D) L M W hu) i)).2
    linarith only [bound]
  have capped (y) (hy : y∈O) : H y≤(footCap:ℝ) :=
    ((angleRow vDomain scale).sound foot_checked.1 (domain y hy)).trans (by exact_mod_cast foot_checked.2)
  choose x u hx hF using (fun i : Fin k => DiskCovering.N29.Lower.Classification.SignedShellArea.face_at (D:=D) (zero_le_one.trans hq.le) L G M hr i)
  let mass := fun i => (x i)^2*Real.sin (a i).val/2
  let fee := fun i => (g:ℝ)*(a i).val/2-mass i
  let tax := fun y : Fin n => (if y=z then (jointFee:ℝ) else 0)+(if y∈E then (singleFee:ℝ) else 0)
  have group (y) (hy : y∈O) :
      (p:ℝ)*H y+∑ i∈S y,fee i≤(p:ℝ)*footCap+tax y := by
    by_cases eq : y=z
    · subst y
      have h := doubled (S z) pair (V z) x u (fun i => (a i).val) paid (fun i _ => ang i)
        (fun i hi => (Finset.mem_filter.mp hi).2 ▸ hF i) (conePaid z hy)
      simpa [fee,mass,H,V,footprintAt,tax,E] using h
    by_cases inE : y∈E
    · have card : (S y).card=1 := solo y inE
      obtain ⟨i,one⟩ := Finset.card_eq_one.mp card
      have mem : i∈S y := by rw [one];simp
      have root : o i=y := (Finset.mem_filter.mp mem).2
      have charge := singleton (domain (o i) (L.2.2.1 i)) (ang i) (hF i)
      rw [root] at charge
      simp only [one,Finset.sum_singleton,tax,ite_eq_right eq,ite_eq_left inE,zero_add,fee,mass,H,footprintAt]
      dsimp [V] at charge;linarith only [charge]
    · have empty : S y=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have oi : o i=y := (Finset.mem_filter.mp hi).2
        exact inE (Finset.mem_erase.mpr ⟨eq,oi ▸ Finset.mem_image_of_mem o (Finset.mem_univ i)⟩)
      simpa [empty,tax,eq,inE] using mul_le_mul_of_nonneg_left (capped y hy) (show (0:ℝ)≤p by norm_num [p])
  have groupSum := Finset.sum_le_sum (s:=O) (fun y hy => group y hy)
  have lump : (∑ y∈O,∑ i∈S y,fee i)=∑ i,fee i :=
    Finset.sum_fiberwise_of_maps_to (fun i (_ : i∈(Finset.univ:Finset (Fin k))) => L.2.2.1 i) fee
  have charge : (∑ y∈O,tax y)=(jointFee:ℝ)+7*singleFee := by
    simp only [tax,Finset.sum_add_distrib,Finset.sum_ite_eq',ze,ite_true,←Finset.sum_filter]
    have filtered : O.filter (·∈E)=E := by ext y;simp only [Finset.mem_filter];exact and_iff_right_of_imp (fun h => sub h)
    rw [filtered,Finset.sum_const,show E.card=7 from seven];norm_num
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,lump,charge,Finset.sum_const,nsmul_eq_mul,show O.card=17 from hb] at groupSum
  have wind := G.1
  have footprints := target_sum_at hq M hr
  have poly : total d v=∑ i,mass i := by
    rw [total,Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl;intro i _
    rw [G.2.1 i];dsimp only [mass];rw [hx i];dsimp only [radialAt];ring
  rw [poly]
  change Real.pi≤∑ y∈O,H y at footprints
  simp only [fee,Finset.sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum,wind] at groupSum
  norm_num [p,g,footCap,jointFee,singleFee] at groupSum
  linarith only [footprints,groupSum,Real.pi_gt_d6]

end
end DiskCovering.N29.Lower.Residual.Bridge.Classification.BridgeSharp
