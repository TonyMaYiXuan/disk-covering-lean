module

public import DiskCovering.N29.Lower.Residual.Bridge.TwinGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins
open DiskCovering.N29.Lower.Residual.Receiver (budget)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {x : Fin n} {t : Kind}

private theorem face_injective (K : Diagram t D Q) : Function.Injective (faceSet K) :=
  (Finset.image_injective K.label.injective).comp (simple t).1

private theorem named_sum (K : Diagram t D Q) (u : Node t) (z : Fin n) (eq : z=K.label u) (no : z∉positiveOwners d)
    (M : CappedMinimum 29 n r d)
    (count : ((Finset.univ : Finset (Face t)).filter fun j => u∈vertices t j).card=(neighbors D.labels.1 z).card) :
    (∑ j : Face t,∑ h : Fin 3,if triple t j h=u then corner K j h else 0)=2*Real.pi := by
  let F := Finset.univ.filter (fun j : Face t => u∈vertices t j)
  let U := D.labels.1.filter (fun f => z∈f)
  have inside : F.image (faceSet K)⊆U := by
    rintro f hf;obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hf
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (K.face j)).1,eq.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mp hj).2⟩
  have all : F.image (faceSet K)=U := Finset.eq_of_subset_of_card_le inside (by
    rw [Finset.card_image_of_injective _ (face_injective K),show F.card=_ from count]
    exact (original_degree D no).2.le)
  have answer := DiskCovering.N29.Lower.Classification.OriginalAngles.star D M z no
  change (∑ f∈U,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f z)=2*Real.pi at answer
  rw [←all,Finset.sum_image (face_injective K).injOn,Finset.sum_filter] at answer
  refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) answer
  by_cases mem : u∈vertices t j
  · obtain ⟨h,_,yes⟩ := Finset.mem_image.mp mem
    have key (k : Fin 3) : triple t j k=u ↔ k=h := by rw [←yes];exact ((simple t).2.1 j).eq_iff
    simp only [ite_eq_left mem,key,Finset.sum_ite_eq',Finset.mem_univ,ite_true,corner,index,yes,eq]
  · have all (h : Fin 3) : triple t j h≠u := fun yes => mem (yes ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    simp [all,mem]

theorem contradiction (K : Diagram t D Q) (paid : ∀ j : Face t,Price.checked t j=true) (T : Remaining D Q hb x)
    (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (hn : n=29) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) : False := by
  obtain ⟨Y,pos⟩ := D.incidences.recurs.original_orientation M
  let F := onBlock D.labels.1 Q
  let S := Finset.univ.image (faceSet K)
  have sub : S⊆F := by intro f hf;obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf;exact K.face j
  have fs : F.card=11 := by have h := P.face_count;have := T.eleven;dsimp only [F];omega
  have ss : S.card=8+t.val := by simp only [S,Finset.card_image_of_injective _ (face_injective K),Finset.card_univ,Fintype.card_fin]
  have leftNo : K.label (left t)∉positiveOwners d := Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp K.deep₀).1
  have rightNo : K.label (right t)∉positiveOwners d := Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp K.deep₁).1
  have sumA := named_sum K (left t) _ rfl leftNo M ((simple t).2.2.1.trans K.degree₀.symm)
  have sumB := named_sum K (right t) _ rfl rightNo M ((simple t).2.2.2.trans K.degree₁.symm)
  have ab : left t≠right t := by intro eq;have h := congrArg Fin.val eq;dsimp only [left,right] at h;omega
  have unpack (j : Face t) (h : Fin 3) : (rate t j h:ℝ)*corner K j h=
      (apex t false:ℝ)*(if triple t j h=left t then corner K j h else 0)+
      (apex t true:ℝ)*(if triple t j h=right t then corner K j h else 0) := by
    by_cases a : triple t j h=left t <;> by_cases b : triple t j h=right t
    · exact (ab (a.symm.trans b)).elim
    all_goals simp [rate,a,b,ab,ab.symm]
  have angle : (∑ j,∑ h,(rate t j h:ℝ)*corner K j h)=2*Real.pi*((apex t false:ℝ)+(apex t true:ℝ)) := by
    simp_rw [unpack,Finset.sum_add_distrib,←Finset.mul_sum,sumA,sumB];ring
  have rods := rod_cancel t (fun e => sqDist (points K e.1) (points K e.2))
  change (∑ j,∑ h,(rod t j h:ℝ)*sqSide K j h)=0 at rods
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => paid_face K j (paid j) M Y pos)
  simp only [Finset.sum_add_distrib,angle,rods,add_zero] at all
  have into : (∑ f∈S,DiskCovering.N29.Lower.Classification.OriginalScaled.value r⁻¹ Y d f)=∑ j,DiskCovering.N29.Lower.Classification.OriginalScaled.value r⁻¹ Y d (faceSet K j) :=
    Finset.sum_image (face_injective K).injOn
  have rp := cover_radius_pos M.covering
  have rem := Finset.sum_le_sum (s:=F \ S) (fun f hf => DiskCovering.N29.Lower.Classification.OriginalScaled.cap (inv_pos.mpr rp)
    (show r⁻¹*r≤1 by simp [rp.ne']) M Y (Finset.mem_filter.mp (Finset.mem_sdiff.mp hf).1).1)
  rw [Finset.sum_const,Finset.card_sdiff_of_subset sub,fs,ss,nsmul_eq_mul] at rem
  have together := Finset.sum_sdiff (f:=DiskCovering.N29.Lower.Classification.OriginalScaled.value r⁻¹ Y d) sub
  have fee : 2*(if (0:ℚ)≤apex t false+apex t true then (3141592/1000000:ℝ) else 3141593/1000000)*
      ((apex t false:ℝ)+(apex t true:ℝ))≤2*Real.pi*((apex t false:ℝ)+(apex t true:ℝ)) := by
    split
    next ok =>
      have sign : 0≤((apex t false:ℝ)+(apex t true:ℝ)) := by exact_mod_cast ok
      exact mul_le_mul_of_nonneg_right (by linarith only [Real.pi_gt_d6]) sign
    next no =>
      have sign : ((apex t false:ℝ)+(apex t true:ℝ))≤0 := by exact_mod_cast (le_of_lt (lt_of_not_ge no))
      exact mul_le_mul_of_nonpos_right (by linarith only [Real.pi_lt_d6]) sign
  have bill : (∑ j : Face t,(limit t j:ℝ))-2*(if (0:ℚ)≤apex t false+apex t true then (3141592/1000000:ℝ) else 3141593/1000000)*
      ((apex t false:ℝ)+(apex t true:ℝ))+((11-(8+t.val):ℕ):ℝ)*(faceCap:ℝ)<13934/1000 := by
    have cert := apex_rows t
    by_cases sign : (0:ℚ)≤apex t false+apex t true
    · rw [ite_eq_left sign] at cert ⊢
      have bill := (Rat.cast_lt (K:=ℝ)).mpr cert
      push_cast at bill
      norm_num [cap0,faceCap] at bill ⊢
      exact bill
    · rw [ite_eq_right sign] at cert ⊢
      have bill := (Rat.cast_lt (K:=ℝ)).mpr cert
      push_cast at bill
      norm_num [cap0,faceCap] at bill ⊢
      exact bill
  have budget : (∑ f∈F,DiskCovering.N29.Lower.Classification.OriginalScaled.value r⁻¹ Y d f)<13934/1000 := by
    rw [←into] at all
    linarith only [bill,fee,rem,together,all]
  simp only [DiskCovering.N29.Lower.Classification.OriginalScaled.value,←Finset.mul_sum] at budget
  have low := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.SharpCone.sharp_central T A M W hu hn P hs Y pos
  change 13934/1000*r^2<∑ f∈F,raw Y d f at low
  have hh := mul_lt_mul_of_pos_left low (sq_pos_of_pos (inv_pos.mpr rp))
  have id : (r⁻¹)^2*(13934/1000*r^2)=13934/1000 := by field_simp [rp.ne']
  rw [id] at hh;exact (not_lt_of_ge hh.le) budget

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins
