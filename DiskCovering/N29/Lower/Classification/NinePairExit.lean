module

public import DiskCovering.N29.Lower.Classification.NinePairData
public import DiskCovering.N29.Lower.Classification.NinePairOwners
public import DiskCovering.N29.Lower.B15.K9

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.NinePair
open B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.EightPrice
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}

private theorem budget (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (B : (positiveOwners d).card≤18)
    (L : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (capA : FaceArea d r 10 v) (hpos : ∀ i,0≤(a i).val)
    (T : Tariff) (hg : T.k≤T.g) (hk : 0≤T.k) (hη : 0≤T.η)
    (one : run T.single vDomain dDomain 24=true)
    (two : 0<(twice (Typed o L.2.2.1)).card → pairRun T vDomain dDomain 24=true) :
    let j : ℝ := (twice (Typed o L.2.2.1)).card
    (1+2*(T.g:ℝ))*(31415/10000) ≤
      18*(2236/10000)+9*((T.c₁:ℝ)-2236/10000)+j*(2*(T.c₂:ℝ)-2*T.c₁+2236/10000)+
        (T.η:ℝ)*(9*13/10) := by
  let f := Typed o L.2.2.1
  let O := ↥(positiveOwners d)
  let δ := fun i => (a i).val
  let area := fun i => radial d (v i)*radial d (v (finRotate 9 i))*Real.sin (δ i)
  let spare : ℝ := 2236/10000
  have scale : (DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)*r≤1 := by norm_num [Root.cap] at hu; norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q]; linarith
  have hG : 0≤(T.g:ℝ) := by exact_mod_cast hk.trans hg
  have hK : 0≤(T.k:ℝ) := by exact_mod_cast hk
  have hE : 0≤(T.η:ℝ) := by exact_mod_cast hη
  have dom (i : Fin 9) : Exact.Interval.Contains vDomain (radial d (o i)) ∧ Exact.Interval.Contains dDomain (δ i) := by
    have top := (abs_le.mp (step_limit (D:=D) M W hu L G (DiskCovering.N29.Lower.Classification.SignedShellArea.shell_pos (D:=D) L M W hu) i)).2
    exact ⟨by simpa [Exact.Interval.Contains,vDomain] using owner_domain M scale (L.2.2.1 i),
      by simp only [Exact.Interval.Contains, dDomain, Rat.cast_zero]; exact ⟨hpos i,by norm_num; linarith only [top]⟩⟩
  have single (i : Fin 9) : footprint d (o i)+(T.g:ℝ)*δ i-(T.η:ℝ)/2*area i≤(T.c₁:ℝ) := by
    obtain ⟨x,R,xx,_,F⟩ := DiskCovering.N29.Lower.Classification.SignedShellArea.face (D:=D) L G M scale i
    have h := run_sound (P:=T.single) (hk.trans hg) hη 24 one (dom i).1 (dom i).2 F
    dsimp only [EightPrice.Price.Charge,Tariff.single] at h
    rw [xx] at h
    change DiskCovering.N29.Lower.Classification.TenInnerRadial.beta DiskCovering.N29.Lower.Classification.EightPrice.q _ + _ - _ ≤ _
    dsimp only [area]
    linarith only [h]
  have double (ck : pairRun T vDomain dDomain 24=true) (i : Fin 9) :
      footprint d (o i)+2*(T.k:ℝ)*Real.arcsin (2/radial d (o i))+
        2*((T.g:ℝ)-T.k)*δ i-(T.η:ℝ)*area i ≤ 2*(T.c₂:ℝ) := by
    obtain ⟨x,R,xx,_,F⟩ := DiskCovering.N29.Lower.Classification.SignedShellArea.face (D:=D) L G M scale i
    have h := pairRun_sound hg hk hη 24 ck (dom i).1 (dom i).2 F
    dsimp only [DoubleCharge] at h
    rw [xx] at h
    dsimp only [footprint,area]
    linarith only [h]
  have localSum (u : O) :
      footprint d u.val+(T.g:ℝ)*(∑ i∈fiber f u,δ i)-(T.η:ℝ)/2*(∑ i∈fiber f u,area i) ≤
        spare+((fiber f u).card:ℝ)*((T.c₁:ℝ)-spare)+indicator f u*(2*(T.c₂:ℝ)-2*T.c₁+spare) := by
    have max := fiber_le_two (D:=D) M W hu L G u
    change (fiber f u).card≤2 at max
    rcases (show (fiber f u).card=0 ∨ (fiber f u).card=1 ∨ (fiber f u).card=2 by omega) with z|s|t
    · simpa [indicator,Finset.card_eq_zero.mp z,spare] using other_cap M scale u.property
    · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp s
      have hm : i∈fiber f u := by rw [hi]; simp
      have oi : o i=u.val := congrArg Subtype.val (Finset.mem_filter.mp hm).2
      have H := single i
      rw [oi] at H
      simpa [indicator,hi] using H
    · obtain ⟨i,j,ij,h⟩ := Finset.card_eq_two.mp t
      have hi : i∈fiber f u := by rw [h]; simp
      have hj : j∈fiber f u := by rw [h]; simp
      have eqi : o i=u.val := congrArg Subtype.val (Finset.mem_filter.mp hi).2
      have eqj : o j=u.val := congrArg Subtype.val (Finset.mem_filter.mp hj).2
      have mem : u∈twice f := Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩
      have ck := two (Finset.card_pos.mpr ⟨u,mem⟩)
      have A := double ck i
      have B' := double ck j
      rw [eqi] at A
      rw [eqj] at B'
      have cone := mul_le_mul_of_nonneg_left (two_angles (D:=D) M W hu L G ij (Finset.mem_filter.mp hi).2
        (Finset.mem_filter.mp hj).2).1 hK
      change (T.k:ℝ)*(δ i+δ j)≤_ at cone
      simp [indicator,h,ij]
      linarith only [A,B',cone]
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => localSum u)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,sum_fiber,count_fiber,indicator_sum] at H
  have ft := target_sum M scale
  have hh : Real.pi≤∑ u : O,footprint d u.val := by
    change Real.pi ≤ ∑ u : ↥(positiveOwners d), footprint d u.val
    rwa [Finset.sum_coe_sort]
  have ha : ∑ i,area i≤9*(26/10:ℝ) := by simpa [area, δ] using DiskCovering.N29.Lower.Classification.SignedShellArea.scaled G capA M.covering.1 scale
  have hs : (∑ i,δ i)=2*Real.pi := G.1
  rw [hs] at H
  have priceArea := mul_le_mul_of_nonneg_left ha (show 0≤(T.η:ℝ)/2 by linarith)
  have ownerLimit := mul_le_mul_of_nonneg_right (by exact_mod_cast B : ((positiveOwners d).card:ℝ)≤18)
    (show 0≤spare by norm_num [spare])
  have πlimit := mul_le_mul_of_nonneg_left Real.pi_gt_d4.le (show 0≤1+2*(T.g:ℝ) by linarith)
  have hcard : Fintype.card O = (positiveOwners d).card := Fintype.card_coe (positiveOwners d)
  rw [hcard] at H
  dsimp only [spare] at H ownerLimit
  change _ ≤ _ + ((twice f).card:ℝ)*_ + _
  linarith only [H,hh,priceArea,ownerLimit,πlimit]

/-- For any physical owner count at most 18 a true nine-shell block with
ten sites is impossible. Shared supports, zero steps in the weak limit,
and the unused original owners are all included. -/
theorem eleven_sites (M : CappedMinimum 29 n r d) (W : CountWindow d r)
    (A : Autonomous d mark r D.labels Q) (hu : r≤(Root.cap:ℝ))
    (attach : n<(positiveOwners d).card+Q.card+4) (B : (positiveOwners d).card≤18)
    (h9 : (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1).card=9) : 11≤Q.card := by
  by_contra! small
  have eq : Q.card=10 := by have := A.ten; omega
  obtain ⟨v',o',a',L,G,area,pos,_⟩ := original_nine_positive A hu attach B h9
    (fun _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ => trivial)
  rw [eq] at area
  let j := (twice (Typed o' L.2.2.1)).card
  have max : j≤2 := at_most_two_doubles (D:=D) M W hu L G
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with z|s|t
  · have H := budget M W hu B L G area pos tariff0 (by norm_num [tariff0]) (by norm_num [tariff0])
      (by norm_num [tariff0]) one0 (fun bad => by change 0<j at bad; omega)
    change _≤_+((j:ℕ):ℝ)*_+_ at H
    norm_num [z,tariff0] at H
  · have H := budget M W hu B L G area pos tariff1 (by norm_num [tariff1]) (by norm_num [tariff1])
      (by norm_num [tariff1]) one1 (fun _ => two1)
    change _≤_+((j:ℕ):ℝ)*_+_ at H
    norm_num [s,tariff1] at H
  · have H := budget M W hu B L G area pos tariff2 (by norm_num [tariff2]) (by norm_num [tariff2])
      (by norm_num [tariff2]) one2 (fun _ => two2)
    change _≤_+((j:ℕ):ℝ)*_+_ at H
    norm_num [t,tariff2] at H

end
end DiskCovering.N29.Lower.Classification.NinePair
