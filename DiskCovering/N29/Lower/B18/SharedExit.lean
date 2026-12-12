module

public import DiskCovering.N29.Lower.B18.SharedBudget

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Shared
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim cover_radius_pos positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (neighbors)
open Geometry.Basic (length length_sq unitDisk_iff)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N29.Lower.Classification.TenInnerRadial
open scoped BigOperators Classical
noncomputable section

private theorem assemble {n : ℕ} (row : Fin 6) (p : Prices) (hp : p=rows row)
    (O : Finset (Fin n)) (o : Fin 10→Fin n) (s δ H : Fin 10→ℝ) (v F : Fin n→ℝ)
    (l : Fin 10→Bool) (own : ∀ i,o i∈O) (eighteen : O.card=18)
    (wind : ∑ i,δ i=2*Real.pi) (area : ∑ i,s i*s (finRotate 10 i)*Real.sin (δ i)≤2*areaCost p.k)
    (mass_total : Real.pi≤(∑ i,H i)+∑ y∈O,F y)
    (ordinary : ∀ y∈O,F y≤(p.outer:ℝ))
    (prices : ∀ i j,(H i+H (finRotate 10 i))/2+
      (F (o i)+(p.premium j:ℝ)*DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.cone (v (o i))-(p.outer:ℝ))/(DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.mult j:ℝ)+
      ((p.g:ℝ)-(p.premium j:ℝ))*δ i-(p.eta:ℝ)/2*(s i*s (finRotate 10 i))*Real.sin (δ i)≤
      (p.limit (kind (l i) (l (finRotate 10 i))):ℝ))
    (counts : (∑ i,(p.limit (kind (l i) (l (finRotate 10 i))):ℝ))=
      ((p.k-p.h:ℕ):ℝ)*p.limit 0+((2*p.h:ℕ):ℝ)*p.limit 1+((10-p.k-p.h:ℕ):ℝ)*p.limit 2)
    (group : ∀ y∈O,let B := Finset.univ.filter (fun i => o i=y)
      B.Nonempty → ∃ j : Fin 3,B.card=j.val+1 ∧ (∑ i∈B,δ i)≤DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.cone (v y)) : False := by
  have valid_row := valid.2.2 row
  rw [← hp] at valid_row
  obtain ⟨_,_,_,_,_,_,_,ep,gp,ks,_,_,cap⟩ := valid_row
  let A (i : Fin 10) := s i*s (finRotate 10 i)*Real.sin (δ i)
  let C (i : Fin 10) := (H i+H (finRotate 10 i))/2+(p.g:ℝ)*δ i-(p.eta:ℝ)/2*A i
  let term (i : Fin 10) : ℝ := p.limit (kind (l i) (l (finRotate 10 i)))
  let G (y : Fin n) := Finset.univ.filter (fun i => o i=y)
  have per (y) (hy : y∈O) : (∑ i∈G y,C i)+F y≤(∑ i∈G y,term i)+(p.outer:ℝ) := by
    by_cases yes : (G y).Nonempty
    · obtain ⟨j,k,sum⟩ := group y hy yes
      let m : ℝ := DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.mult j
      let a : ℝ := p.premium j
      let fee := (F y+a*DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.cone (v y)-(p.outer:ℝ))/m
      have aa : 0≤a := Rat.cast_nonneg.mpr (ks j)
      have share (i) (hi : i∈G y) : C i+fee-a*δ i≤term i := by
        have h := prices i j
        rw [(Finset.mem_filter.mp hi).2] at h
        dsimp only [C,fee,a,m,term,A]; linarith only [h]
      have Z := Finset.sum_le_sum share
      simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at Z
      have den : ((G y).card:ℝ)=m := by rw [k]; simp [m,DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.mult]
      have nz : m≠0 := by dsimp [m,DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.mult]; positivity
      have eqn : ((G y).card:ℝ)*fee=F y+a*DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.cone (v y)-(p.outer:ℝ) := by rw [den]; dsimp [fee]; field_simp
      rw [eqn] at Z
      linarith only [Z,mul_le_mul_of_nonneg_left sum aa]
    · simpa only [Finset.not_nonempty_iff_eq_empty.mp yes,Finset.sum_empty,zero_add] using ordinary y hy
  have Z := Finset.sum_le_sum (s:=O) (fun y hy => per y hy)
  have link : ∀ i∈(Finset.univ:Finset (Fin 10)),o i∈O := fun i _ => own i
  have lc : (∑ y∈O,∑ i∈G y,C i)=∑ i,C i := Finset.sum_fiberwise_of_maps_to link C
  have rc : (∑ y∈O,∑ i∈G y,term i)=∑ i,term i := Finset.sum_fiberwise_of_maps_to link term
  simp only [Finset.sum_add_distrib,Finset.sum_const,eighteen,nsmul_eq_mul,lc,rc,Nat.cast_ofNat] at Z
  have rot := Equiv.sum_comp (finRotate 10) H
  simp only [C,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum] at Z
  rw [rot,wind,show (∑ i,term i)=_ from counts] at Z
  have row_area := area_upper row
  rw [← hp] at row_area
  have da : ∑ i,A i≤2*(areaBound p:ℝ) := area.trans (mul_le_mul_of_nonneg_left row_area (by norm_num))
  have bound := mul_le_mul_of_nonneg_left da (div_nonneg (Rat.cast_nonneg.mpr ep.le) (by norm_num : (0:ℝ) ≤ 2))
  have M : 18*(p.outer:ℝ)+((p.k-p.h:ℕ):ℝ)*p.limit 0+((2*p.h:ℕ):ℝ)*p.limit 1+
      ((10-p.k-p.h:ℕ):ℝ)*p.limit 2+(p.eta:ℝ)*(areaBound p:ℝ)<(1+2*(p.g:ℝ))*(3141592/1000000) := by
    have h := (Rat.cast_lt.mpr cap : (↑(_ : ℚ) : ℝ) < ↑(_ : ℚ))
    push_cast at h
    norm_num at h ⊢
    exact h
  have pi := mul_le_mul_of_nonneg_left Real.pi_gt_d6.le
    (add_nonneg (by norm_num : (0:ℝ) ≤ 1) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Rat.cast_nonneg.mpr gp.le)))
  nlinarith only [Z,bound,M,pi,mass_total]

theorem exclude {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} {x : Fin n}
    (A : Autonomous d mark r D.labels Q) (L : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (rim : (positiveOwners d).card=18)
    (lo : 7≤(neighbors D.labels.1 x).card) (hi : (neighbors D.labels.1 x).card≤9)
    (phys : MarkedRows D Q x) : False := by
  obtain ⟨v,o,a,B,h,P,H,_,_,reduced,ecc,edges,masses,pairs,_,img,h0,hh,n0,n1,n2,_,runs⟩ := phys
  have size : B.card=(neighbors D.labels.1 x).card := by rw [←img,Finset.card_image_of_injective _ P.1]
  have k0 : 7≤B.card := size.symm ▸ lo
  have k1 : B.card≤9 := size.symm ▸ hi
  obtain ⟨j,jk,jh⟩ := row_cases ⟨B.card,by omega⟩ ⟨h,by omega⟩ k0 h0 hh
  let P' := rows j
  let R (i : Fin n) := shellRadius r (d i)
  let S (i : Fin 10) := R (v i)
  let b (i : Fin 10) := decide (i∈B)
  let δ (i : Fin 10) := (a i).val
  have hr := cover_radius_pos L.covering
  have ownerR (y) (hy : y∈positiveOwners d) : 351/100≤R y ∧ R y≤451/100 := by
    have low := div_le_div_of_nonneg_right (DiskCovering.N29.Lower.Classification.NineDisk.far hr.le y (W.positive_touch hy)) hr.le
    have upper := div_le_div_of_nonneg_right
      (show length (d y)≤1 by nlinarith [length_sq (d y),(unitDisk_iff _).mp (L.inside y)]) hr.le
    rw [show (1-r)/r=1/r-1 by field_simp [hr.ne']] at low
    change length (d y)/r ≤ 1/r at upper
    dsimp only [R,shellRadius]
    norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q,one_div] at low upper ⊢
    constructor <;> linarith only [low,upper]
  have all := rows_checked
  unfold allRows at all
  have tests : ∀ row : Fin 6,rowCheck (rows row)=true := of_decide_eq_true all
  obtain ⟨out,er⟩ := Bool.and_eq_true_iff.mp (tests j)
  have er' : ∀ l r : Bool,needed P' l r=true → edgeRun P' l r (endRange l) (endRange r) ownerRange 66=true :=
    of_decide_eq_true er
  apply assemble j P' rfl (positiveOwners d) o S δ (fun i => markedMass P' (i∈B) (S i)) R (mass P' ∘ R)
    b P.2.2.1 rim H.1 (by simpa only [P',jk] using reduced.2)
    (total_mass D L hu A P img ecc (fun i => (reduced.1 i).1) masses j)
  · intro y hy
    exact owner_sound out (by simpa [ownerRange,Exact.Interval.Contains] using ownerR y hy)
  · intro i m
    let k := finRotate 10 i
    have needed' : needed P' (b i) (b k)=true := by
      by_cases u : i∈B <;> by_cases w : k∈B <;> simp [needed,b,u,w]
      have mem : i∈DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked.kind B 2 := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        have wr : finRotate 10 i ∉ B := w
        unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked.category
        rw [ite_eq_right u,ite_eq_right wr]
      have pos := Finset.card_pos.mpr ⟨i,mem⟩
      rw [n2] at pos
      simpa [P',jk,jh] using pos
    have E := edges i
    have short (z : Fin 10) (small : z∈B → S z≤2+7/20) : Exact.Interval.Contains (endRange (b z)) (S z) := by
      by_cases y : z∈B
      · have hi : S z ≤ (235/100:ℝ) := (small y).trans_eq (by norm_num)
        simpa [endRange,b,y,Exact.Interval.Contains] using And.intro (reduced.1 z).1 hi
      · simpa [endRange,b,y,Exact.Interval.Contains] using reduced.1 z
    have scalar : Scalar (S i) (S k) (R (o i)) (δ i) (b i && b k) := by
      obtain ⟨p,z,o',w,lp,lz,lo',d',_,pr,zr,orr,more⟩ := E.physical
      refine ⟨⟨(reduced.1 i).1,(reduced.1 k).1⟩,E.owner.1,E.step,p,z,o',w,lp,lz,lo',d',pr,zr,orr,?_⟩
      intro yes
      have both := Bool.and_eq_true_iff.mp yes
      exact more (by simpa only [b,decide_eq_true_eq] using both.1) (by simpa only [b,decide_eq_true_eq] using both.2)
    have atom := run_sound scalar (pairs i) (er' (b i) (b k) needed')
      (short i E.left_upper) (short k E.right_upper) (by simpa [ownerRange,Exact.Interval.Contains] using E.owner) m
    simpa only [charge,b,decide_eq_true_eq,P',k,Function.comp_apply] using atom
  · have eqn (i : Fin 10) : (P'.limit (kind (b i) (b (finRotate 10 i))):ℝ)=
        (if i∈DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked.kind B 0 then (P'.limit 0:ℝ) else 0)+
        (if i∈DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked.kind B 1 then (P'.limit 1:ℝ) else 0)+
        (if i∈DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked.kind B 2 then (P'.limit 2:ℝ) else 0) := by
      have rotate : finRotate 10 i = i + 1 := (by decide : ∀ k : Fin 10, finRotate 10 k = k + 1) i
      by_cases l : i∈B <;> by_cases r : i+1∈B <;> simp [kind,b,DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked.kind,DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked.category,rotate,l,r]
    simp only [eqn,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_univ_mem,Finset.sum_const,nsmul_eq_mul,
      n0,n1,n2,jk,jh,P']
  · intro y hy used hit
    obtain ⟨i,m,_,card,cone⟩ := runs y hit
    refine ⟨m,card,cone.trans ?_⟩
    have len : length (d y)≤1 := by nlinarith [length_sq (d y),(unitDisk_iff _).mp (L.inside y)]
    have q : (451/100:ℝ)≤1/r := (physical_scale hr hu).le
    have sub : R y≤DiskCovering.N29.Lower.Classification.EightPrice.radial d y := by
      have h := mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr len)
      have id : DiskCovering.N29.Lower.Classification.EightPrice.radial d y-R y=(1/r-451/100)*(1-length (d y)) := by
        dsimp [R,shellRadius,DiskCovering.N29.Lower.Classification.EightPrice.radial]; norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q]; ring
      simp only [one_div] at id h
      linarith only [id,h]
    apply mul_le_mul_of_nonneg_left (Real.arcsin_le_arcsin _) (by norm_num)
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith [(ownerR y hy).1]) sub

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Shared
