module

public import DiskCovering.N29.Lower.B18.FanDomain
public import DiskCovering.N29.Lower.B18.FanOuter
meta import DiskCovering.N29.Lower.B18.FanDomain
meta import DiskCovering.N29.Lower.B18.FanOuter

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (neighbors shell)
open Geometry.Basic (cross)
open K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N29.Lower.Classification.TenInnerRadial
open scoped BigOperators Classical
noncomputable section

/-- Full consumption of the radial leaf inequalities on the original
signed circuit. Unused owners retain their ordinary cap. Each used owner
pays its entire price exactly once, whatever its actual multiplicity. -/
private theorem combine {n : ℕ} (O : Finset (Fin n)) (u : Fin n→ℝ)
    (v o : Fin 10→Fin n) (δ : Fin 10→ℝ) (owner : ∀ i,o i∈O)
    (rim : O.card=18) (wind : (∑ i,δ i)=2*Real.pi)
    (area : (∑ i,u (v i)*u (v (finRotate 10 i))*Real.sin (δ i))≤2*(266/25))
    (mass_total : Real.pi ≤ (∑ i,mass (u (v i)))+∑ y∈O,mass (u y))
    (outside : ∀ y∈O,mass (u y)≤181/1000)
    (each : ∀ i j,charge j (u (v i)) (u (v (finRotate 10 i))) (u (o i)) (δ i)≤213/1000)
    (groups : ∀ y∈O,let B := Finset.univ.filter (fun i => o i=y)
      B.Nonempty → ∃ j : Fin 3,B.card=j.val+1 ∧ (∑ i∈B,δ i)≤cone (u y)) : False := by
  let B (y : Fin n) := Finset.univ.filter (fun i => o i=y)
  let wedge (i : Fin 10) := u (v i)*u (v (finRotate 10 i))*Real.sin (δ i)
  let cost (i : Fin 10) := (mass (u (v i))+mass (u (v (finRotate 10 i))))/2+
    (716/1000)*δ i-(103/1000)*wedge i
  have per (y : Fin n) (hy : y∈O) :
      (∑ i∈B y,cost i)+mass (u y) ≤ ((B y).card:ℝ)*(213/1000)+181/1000 := by
    by_cases hn : (B y).Nonempty
    · obtain ⟨j,hc,hcone⟩ := groups y hy hn
      let k : ℝ := premium j
      let fee := (mass (u y)+k*cone (u y)-181/1000)/(mult j:ℝ)
      have kc : 0≤k := by fin_cases j <;> norm_num [k,premium]
      have share (i) (hi : i∈B y) : cost i+fee-k*δ i≤213/1000 := by
        have eqn : o i=y := (Finset.mem_filter.mp hi).2
        have h := each i j
        rw [eqn] at h
        dsimp [cost,wedge,fee,k,charge] at h ⊢
        linarith only [h]
      have hsum := Finset.sum_le_sum share
      simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hsum
      have den : ((B y).card:ℝ)=(mult j:ℝ) := by rw [hc]; simp [mult]
      have nz : (mult j:ℝ)≠0 := by unfold mult; positivity
      have eqn : ((B y).card:ℝ)*fee=mass (u y)+k*cone (u y)-181/1000 := by
        rw [den]; dsimp [fee]; field_simp
      rw [eqn] at hsum
      linarith only [hsum,mul_le_mul_of_nonneg_left hcone kc]
    · simpa [Finset.not_nonempty_iff_eq_empty.mp hn] using outside y hy
  have tot := Finset.sum_le_sum (s:=O) (fun y hy => per y hy)
  have link : ∀ i∈(Finset.univ:Finset (Fin 10)),o i∈O := fun i _ => owner i
  have card : ∑ y∈O,((B y).card:ℝ)=10 := by
    simpa only [B,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_ofNat] using
      Finset.sum_fiberwise_of_maps_to link (fun _ => (1:ℝ))
  simp only [Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,rim,nsmul_eq_mul,card,Nat.cast_ofNat] at tot
  have hcost : (∑ y∈O,∑ i∈B y,cost i)=∑ i,cost i := Finset.sum_fiberwise_of_maps_to link cost
  rw [hcost] at tot
  have rotated := Equiv.sum_comp (finRotate 10) (fun i => mass (u (v i)))
  simp only [cost,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum] at tot
  rw [rotated,wind] at tot
  change (∑ i,wedge i)≤2*(266/25) at area
  linarith only [tot,area,mass_total,Real.pi_gt_d4]

/-- A ten-shell full fan at the original selected weak diagram is
impossible once its two scalar prices are established. -/
theorem exclude_degree_ten {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} (A : Autonomous d mark r D.labels Q)
    (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (hn : n=29) (hb : (positiveOwners d).card=18)
    (hs : (shell Q (positiveOwners d) D.labels.1).card=10) {x : Fin n}
    (hx : x∈Q \ shell Q (positiveOwners d) D.labels.1) (degree : (neighbors D.labels.1 x).card=10)
    (C : ScalarChecks) : False := by
  let S := shell Q (positiveOwners d) D.labels.1
  let O := positiveOwners d
  have hq := A.shell_lt
  change S.card<Q.card at hq
  have hS : S.card = 10 := hs
  have hab := A.attachment_budget.1
  have hQ : Q.card=11 := by omega
  have hattach : n<O.card+Q.card+4 := by dsimp [O]; omega
  obtain ⟨patch⟩ := A.patch hattach
  have hten : patch.size=10 := patch.size_eq.trans hs
  obtain ⟨x',ex,J,star⟩ := ten_star D A L W hu hn hb patch hten
  have same : x=x' := Finset.mem_singleton.mp (ex ▸ hx)
  subst x'
  obtain ⟨v,o,a,P,H,_,_⟩ := original_cycle_with_pred A hu hattach hs (fun _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ => trivial)
  have hx' := Finset.mem_sdiff.mp hx
  have sv (i : Fin 10) : v i∈S := by
    change v i ∈ shell Q (positiveOwners d) D.labels.1
    rw [← P.2.1]
    exact Finset.mem_image_of_mem v (Finset.mem_univ i)
  have xv (i : Fin 10) : v i≠x := fun e => hx'.2 (e ▸ sv i)
  have adj (i) : v i∈neighbors D.labels.1 x := (star degree).1.symm ▸ sv i
  have row : ∀ i : Fin 10,i≠finRotate 10 i := by native_decide
  have inside (i : Fin 10) : ({x,v i,v (finRotate 10 i)}:Finset (Fin n))∈D.labels.1 :=
    original_three D (adj i) (adjacent_of_face (P.2.2.2 i) (P.1.ne (row i)) (by simp) (by simp)) (neighbor_symm (adj _))
  have swap (i) : ({v i,v (finRotate 10 i),x}:Finset (Fin n))∈D.labels.1 := by
    convert inside i using 1; ext k; simp [or_comm,or_left_comm]
  have raw := original_ten_flux D x v (Finset.disjoint_left.mp A.nonowners hx'.1) degree inside
    (starFaces_injective ⟨v,P.1⟩ (x:=x) rfl xv)
  let q : ℝ := DiskCovering.N29.Lower.Classification.EightPrice.q
  have qr := scaled_small hu
  have qs : q^2*r^2≤1 := by
    simpa only [mul_pow,one_pow] using pow_le_pow_left₀ (mul_nonneg (by norm_num [q,DiskCovering.N29.Lower.Classification.EightPrice.q]) L.covering.1) qr 2
  have area : (∑ i,DiskCovering.N29.Lower.Classification.EightPrice.radial d (v i)*DiskCovering.N29.Lower.Classification.EightPrice.radial d (v (finRotate 10 i))*Real.sin (a i).val)≤2*(266/25) := by
    calc
      _ = ∑ i,q^2*cross (d (v i)) (d (v (finRotate 10 i))) := by
        apply Finset.sum_congr rfl; intro i _
        rw [H.2.1 i]; dsimp [q,DiskCovering.N29.Lower.Classification.EightPrice.radial]; ring
      _ ≤ _ := by rw [←Finset.mul_sum]; nlinarith only [mul_le_mul_of_nonneg_left raw (sq_nonneg q),qs]
  apply combine O (DiskCovering.N29.Lower.Classification.EightPrice.radial d) v o (fun i => (a i).val) P.2.2.1 hb H.1 area
  · have h := physical_mass D A L W hu hn hb patch hten
    rw [←P.2.1,Finset.sum_image P.1.injOn] at h
    exact h
  · intro y hy
    have h := DiskCovering.N29.Lower.Classification.EightPrice.owner_domain L qr hy
    norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q] at h
    exact C.outer (by linarith only [h.1]) h.2
  · intro i j
    exact C.joint j (physical_domain D L W hu P H J adj inside i)
  · dsimp only
    intro y hy nonempty
    obtain ⟨i,j,_,hcard,hcone⟩ := owner_runs D A hx'.1 L W hu P H swap y nonempty
    exact ⟨j,hcard,hcone⟩

/-- Only the joint three-radius price is required from the larger
interval tree. The owner price and all geometric preconditions are local. -/
theorem exclude_degree_ten_of_joint {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} (A : Autonomous d mark r D.labels Q)
    (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (hn : n=29) (hb : (positiveOwners d).card=18)
    (hs : (shell Q (positiveOwners d) D.labels.1).card=10) {x : Fin n}
    (hx : x∈Q \ shell Q (positiveOwners d) D.labels.1) (degree : (neighbors D.labels.1 x).card=10)
    (joint : ∀ (j : Fin 3) {s t v δ : ℝ},EdgeDomain s t v δ → charge j s t v δ≤213/1000) : False :=
  exclude_degree_ten D A L W hu hn hb hs hx degree ⟨full_outer,joint⟩

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan
