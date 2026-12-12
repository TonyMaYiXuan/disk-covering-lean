module

public import DiskCovering.N29.Lower.Classification.SharpShellArea
public import DiskCovering.N29.Lower.Classification.SharpShellRefined
public import DiskCovering.N29.Lower.B15.Profiles
public import DiskCovering.N29.Lower.B15.Turns
public import DiskCovering.N29.Lower.Classification.OriginalSevenStar
meta import DiskCovering.N29.Lower.Classification.SharpShellArea
meta import DiskCovering.N29.Lower.Classification.SharpShellRefined
meta import DiskCovering.N29.Lower.Classification.OriginalSevenStar

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenDistinct
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow Orientation PhysicalDiagram Rim onBlock positiveOwners)
open Geometry.Basic (cross)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Eighteen.Chord B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.SharpShell DiskCovering.N29.Lower.Classification.TenInnerRadial DiskCovering.N29.Lower.Classification.OriginalArea
open DiskCovering.N29.Lower.Classification.EightPrice (radialAt footprintAt owner_domain_at)
open scoped Classical BigOperators

/-- The first original ten-shell price, with a larger allowance per face. -/
def distinctPrice : DiskCovering.N29.Lower.Classification.SharpShell.Price := ⟨14367/43210,200/4321,56754061/172840000⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem price_checked : DiskCovering.N29.Lower.Classification.SharpShell.run distinctPrice vDomain dDomain 36=true := by native_decide

def tenPrice (fee : ℚ) : DiskCovering.N29.Lower.Classification.SharpShell.Price := ⟨14367/43210,200/4321,footCap+fee*(200/4321)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem strong_checked : refined.run (tenPrice (2259/1000)) vDomain dDomain 36=true := by native_decide

noncomputable section
theorem area_from (m : DiskCovering.N29.Lower.Classification.SharpShell.Model) (sound : m.Sound) (fee limit : ℚ)
    (checked : m.run (tenPrice fee) vDomain dDomain 36=true)
    (margin : limit<((14367/1000+4321/200)*(3141592/1000000)-15*(4321/200)*footCap-10*fee)) {n k : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin k→Fin n} {a : Lifts k}
    (hk : k=10) (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (B : (positiveOwners d).card=15) (L : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1)
      (positiveOwners d) D.labels.1 v o) (G : NineGeometry d v a)
    (forward : ∀ i,0≤(a i).val) (inj : Function.Injective o) :
    (limit:ℝ) < total d v := by
  subst k
  have hqr : (scale:ℝ)*r≤1 := by norm_num [Root.cap] at hu; norm_num [scale]; linarith
  have hq : 1<(scale:ℝ) := by norm_num [scale]
  have bound (j : Fin n) (hj : j∈positiveOwners d) : Exact.Interval.Contains vDomain (radialAt scale d j) := by
    simpa [vDomain,Exact.Interval.Contains] using owner_domain_at (zero_le_one.trans hq.le) M hqr hj
  have cap (j : Fin n) (hj : j∈positiveOwners d) : footprintAt scale d j≤(footCap:ℝ) :=
    ((angleRow vDomain scale).sound foot_checked.1 (bound j hj)).trans (by exact_mod_cast foot_checked.2)
  have tar := DiskCovering.N29.Lower.Classification.SignedShellArea.distinct_budget_at hq M hqr L.2.2.1 inj cap
  rw [B] at tar
  let Z := fun i => radialAt scale d (v i)*radialAt scale d (v (finRotate 10 i))*Real.sin (a i).val/2
  have loc (i : Fin 10) :
      (4321/200:ℝ)*footprintAt scale d (o i)+(14367/1000:ℝ)*(a i).val/2-Z i≤
        (4321/200:ℝ)*footCap+(fee:ℝ) := by
    obtain ⟨x,U,xx,F⟩ := DiskCovering.N29.Lower.Classification.SignedShellArea.face_at (D:=D) (zero_le_one.trans hq.le) L G M hqr i
    have h := m.run_sound sound (P:=tenPrice fee) (by norm_num [tenPrice]) (by norm_num [tenPrice]) 36 checked
      (bound (o i) (L.2.2.1 i)) (by
        unfold Exact.Interval.Contains dDomain
        push_cast
        exact ⟨forward i,by linarith only [(abs_le.mp (step_limit (D:=D) M W hu L G
          (DiskCovering.N29.Lower.Classification.SignedShellArea.shell_pos (D:=D) L M W hu) i)).2]⟩) F
    unfold Charge at h
    rw [xx] at h
    dsimp only [Z,footprintAt]
    norm_num [tenPrice,footCap] at h ⊢
    linarith only [h]
  have rows := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => loc i)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_div,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,G.1] at rows
  have original : total d v=∑ i,Z i := by
    rw [total,Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [G.2.1 i]
    dsimp [Z,radialAt]; ring
  rw [original]
  norm_num [footCap] at tar rows
  have strict : (limit:ℝ)<(14367/1000+4321/200)*(3141592/1000000)-15*(4321/200)*(footCap:ℝ)-10*(fee:ℝ) := by
    have b : (limit : ℝ) <
        (((14367/1000+4321/200)*(3141592/1000000)-15*(4321/200)*footCap-10*fee : ℚ) : ℝ) :=
      Rat.cast_lt.mpr margin
    push_cast at b
    exact b
  norm_num [footCap] at strict
  linarith only [rows,tar,strict,Real.pi_gt_d6]

theorem area {n k : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin k→Fin n} {a : Lifts k}
    (hk : k=10) (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (B : (positiveOwners d).card=15) (L : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1)
      (positiveOwners d) D.labels.1 v o) (G : NineGeometry d v a)
    (forward : ∀ i,0≤(a i).val) (inj : Function.Injective o) :
    448/25 < total d v := by
  have same : tenPrice (453/200)=distinctPrice := by
    unfold tenPrice distinctPrice
    congr 1; norm_num [footCap]
  simpa only [Rat.cast_div,Rat.cast_ofNat] using area_from basic basic_bounds (453/200) (448/25) (same.symm ▸ price_checked)
    (by norm_num [footCap]) hk M W hu B L G forward inj

/-- The measured area of this same fourteen-face block excludes every deep
degree other than six, independently of the shell support multiplicities. -/
theorem degree_of_area {n k : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v : Fin k→Fin n}
    (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q) (hu : r≤(Root.cap:ℝ))
    (outer : DiskCovering.N29.Lower.B15.Classification.FifteenOuter.Outside D Q) (ct : (onBlock D.labels.1 Q).card=14)
    (disk : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v) (low : (899/50:ℝ)<total d v) :
    ∀ z∈DiskCovering.N29.Lower.B15.Classification.FifteenOuter.deep D Q,(neighbors D.labels.1 z).card=6 := by
  obtain ⟨T,pos⟩ := D.incidences.recurs.original_orientation M
  intro z deep
  have no := Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp deep).1
  let F := onBlock D.labels.1 Q
  have sub : D.labels.1.filter (fun f => z∈f)⊆F := by
    intro f hf
    rw [←DiskCovering.N29.Lower.B15.Classification.FifteenOuter.deep_faces A outer deep] at hf
    exact (Finset.mem_filter.mp hf).1
  have mass := disk T
  unfold DiskCovering.N29.Lower.Classification.BlockStokes.Identity at mass
  have paid : (∑ i,cross (d (v i)) (d (v (finRotate k i))))/2=∑ f∈F,raw T d f := by
    rw [mass,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro f hf
    have fm := (Finset.mem_filter.mp hf).1
    rw [DiskCovering.N29.Lower.Classification.BlockStokes.mass,dite_eq_left fm,abs_of_pos (pos ⟨f,fm⟩),raw,dite_eq_left fm]
  have contradiction (K : ℝ) (posK : 0≤K) (smallK : K≤899/50)
      (cap : (∑ f∈F,raw T d f)≤K*r^2) : False := by
    have fee : (∑ i,cross (d (v i)) (d (v (finRotate k i))))≤2*r^2*K := by
      linarith only [paid,cap]
    have high := DiskCovering.N29.Lower.Classification.SharpShell.to_physical posK M.covering.1 hu fee
    linarith only [low,high,smallK]
  symm
  apply le_antisymm
  · by_contra! small
    have cap := DiskCovering.N29.Lower.Classification.SmallStar.contained M T pos z no (by omega) F (Finset.filter_subset _ _) sub
    change (∑ f∈F,raw T d f)≤(((onBlock D.labels.1 Q).card:ℝ)*(faceCap:ℝ)-27/100)*r^2 at cap
    rw [ct] at cap
    exact contradiction (14*(faceCap:ℝ)-27/100) (by norm_num [faceCap]) (by norm_num [faceCap]) cap
  · by_contra! large
    have cap := DiskCovering.N29.Lower.Classification.SevenStar.contained M T pos no (F:=F) (Finset.filter_subset _ _) sub
    have high : (7:ℝ)≤(neighbors D.labels.1 z).card := by exact_mod_cast (show 7≤(neighbors D.labels.1 z).card by omega)
    have cheap : 14*(faceCap:ℝ)-((neighbors D.labels.1 z).card:ℝ)*((faceCap-DiskCovering.N29.Lower.Classification.SevenStar.ceiling:ℚ):ℝ)+
        4*Real.pi/5≤899/50 := by
      norm_num [faceCap,DiskCovering.N29.Lower.Classification.SevenStar.ceiling]
      linarith only [high,Real.pi_lt_d4]
    have x : F.card=14 := ct
    rw [x] at cap
    exact contradiction (899/50) (by norm_num) le_rfl
      (cap.trans (mul_le_mul_of_nonneg_right cheap (sq_nonneg r)))

/-- The same marked oriented disk supplies both bounds; on the true bridge
branch with ten distinct support owners each of the three deep sites has
exactly six actual original neighbours. -/
theorem degree {n k : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin k→Fin n} {a : Lifts k}
    (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=15)
    (L : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (forward : DiskCovering.N29.Lower.B15.Classification.FifteenTurns.Forward a) (outer : DiskCovering.N29.Lower.B15.Classification.FifteenOuter.Outside D Q)
    (hk : k=10) (ct : (onBlock D.labels.1 Q).card=14) (inj : Function.Injective o)
    (disk : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v) :
    ∀ z∈DiskCovering.N29.Lower.B15.Classification.FifteenOuter.deep D Q,(neighbors D.labels.1 z).card=6 := by
  obtain ⟨U,size,sign⟩ := forward
  have Uall : U=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    (by simp [size,hk])
  have positive (i : Fin k) : 0≤(a i).val := sign i (by rw [Uall];exact Finset.mem_univ _)
  have low := area_from refined refined_sound (2259/1000) (899/50) strong_checked
    (by norm_num [footCap]) hk M W hu hb L G positive inj
  exact degree_of_area M A hu outer ct disk (by simpa only [Rat.cast_div,Rat.cast_ofNat] using low)

end
end DiskCovering.N29.Lower.B15.Classification.FifteenDistinct
