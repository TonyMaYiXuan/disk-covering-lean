module

public import DiskCovering.N26.Lower.B16.K9.WindingPacket

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.WindingLinear
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (edge endpoints price)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.OriginalWinding DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.PocketTurns DiskCovering.N26.Lower.Classification Classification.ActualCentral Energy.SupportCapacity
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped Classical BigOperators
noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
variable (A : Frame D.center D.rho D.boundary) (s9 : A.rim.size=9) (cap : R≤workingUpper)

include cap in
theorem real_line (i : Shell) (kind : BasicKind) (k : Fin 8) :
    basicCapacity kind workingUpper (share A s9 i)+(lineFor kind k).price*(share A s9 i)≤
      ((lineFor kind k).intercept:ℝ) := by
  have phys := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical D.boundary) D.normalizedCover D.rho_half
    (DiskCovering.Geometry.Radial.RadialNormalization.covers_mono_radius D.covering (D.rho_lt.le.trans cap)) (owner A s9 i)
  have paid := priced kind (share A s9 i) phys k
  cases kind <;> exact paid

include cap in
private theorem share_cap (o : Fin D.B) : (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare D.boundary) o≤(Classification.SupportTangents.arcCap:ℝ) :=
  ((Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical D.boundary) D.normalizedCover D.rho_half
    (DiskCovering.Geometry.Radial.RadialNormalization.covers_mono_radius D.covering (D.rho_lt.le.trans cap)) o).2.trans Classification.SupportTangents.max_arc_le

include cap in
private theorem share_lower (r : Role) (fit : r.fits A s9) (hb : D.B=16) :
    1-(16-(r.reps.length:ℝ))*(Classification.SupportTangents.arcCap:ℝ) ≤
      (sum (r.reps.map aVar)).value (coord A s9) := by
  classical
  let s := r.reps.toFinset
  have nd : r.reps.Nodup := (List.nodup_finRange 9).filter _
  have inj : Set.InjOn (owner A s9) ↑s := by
    intro i hi j hj eq
    exact fit.2.2 i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj) eq
  have h := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.subset_arc_lower D.boundary (s.image (owner A s9)) (A:=(Classification.SupportTangents.arcCap:ℝ)))
    (fun o _ => share_cap (D:=D) cap o)
  rw [Finset.sum_image inj,Finset.card_image_of_injOn inj] at h
  have count : s.card=r.reps.length := List.toFinset_card_of_nodup nd
  rw [show D.boundary.count=D.B from rfl,hb,count] at h
  rw [sum_real,List.map_map,←List.sum_toFinset _ nd]
  simpa only [Function.comp_def,coord_a,share,Nat.cast_ofNat,s] using h

private theorem sign_le (b : Bool) (v : ℝ) : (if b then (-1:ℝ) else 1)*v≤|v| := by
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul]
  · exact le_abs_self _
  · exact neg_le_abs _

private theorem rep_share (r : Role) (fit : r.fits A s9) (i : Shell) :
    (aVar (r.rep i)).value (coord A s9)=share A s9 i := by
  simp only [coord_a,share,fit.2.1 i]

private theorem run_ends (i : Shell) (n : Nat) (hn : 0<n) :
    endFace (walk i n) true=walk i (n-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  simp [endFace,before,walk,Function.iterate_succ_apply']

def Role.atCover (r : Role) := {r with spokes:=neighborMask (actualFaces A s9)}

def RowDesc.pocketPrice (d : RowDesc) : Prop :=
  let g := endFace d.i d.left
  let j := walk d.i d.span.val
  let h := endFace j d.right
  Rows A s9 d.i j g h ∧ along A s9 d.i d.span.val=turn A s9 d.i j

include cap in
theorem actual_row_on (hb : D.B=16) (r : Role) (fit : (r.atCover A s9).fits A s9)
    (d : RowDesc) (ad : d.allowed r=true)
    (pocket : d.rowKind=.chord ∨ d.rowKind=.endpoints → d.pocketPrice A s9) :
    (d.lhs r).value (coord A s9)≤(d.rhs r:ℝ) := by
  rcases d with ⟨kind,i,n,l,h,sg,k⟩
  have simple (x y : ℝ) (bound : |x|≤y) := (sign_le sg x).trans bound
  have line (v : Shell) := real_line A s9 cap v
  have repr : ∀j,(aVar (r.rep j)).value (coord A s9)=share A s9 j := rep_share A s9 (r.atCover A s9) fit
  cases kind with
  | totalShare =>
    have low := share_lower A s9 cap (r.atCover A s9) fit hb
    change 1-(16-(r.reps.length:ℝ))*(Classification.SupportTangents.arcCap:ℝ)≤(sum (r.reps.map aVar)).value _ at low
    simp [RowDesc.lhs,RowDesc.arcTerms,RowDesc.rhs,Lin.value]
    push_cast at *
    linarith
  | half =>
    have step := half_bounds A s9 cap i
    have b : |(hVar i l).value (coord A s9)|≤F workingUpper (share A s9 i)/2 := by
      rw [coord_h]
      cases l <;> first | exact step.1 | exact step.2
    have v := simple _ _ b
    have p := line i .F k
    change F _ _ + _ ≤ _ at p
    simp only [RowDesc.lhs,RowDesc.angle,RowDesc.arcTerms,RowDesc.kind,RowDesc.rhs,Lin.value,repr]
    push_cast
    split_ifs at * <;> linarith
  | run | middle =>
    have flags := Bool.and_eq_true_iff.mp ad
    have nz : 0<n.val := of_decide_eq_true flags.1
    have rep : repeatedRun A s9 i n.val := by
      refine ⟨nz,fun t ht => ?_⟩
      have id := beq_iff_eq.mp (List.all_eq_true.mp flags.2 t (List.mem_range.mpr ht))
      exact (fit.2.1 _).symm.trans ((congrArg (owner A s9) id).trans (fit.2.1 _))
    have rows := run_prices A s9 cap i n.val rep
    first
    | have b := simple _ _ rows.1
      have p := line i .G k
      change G _ _ + _ ≤ _ at p
      change (↑(if sg then (-1:ℚ) else 1):ℝ)*(path i n.val).value (coord A s9) +
        ↑((lineFor .G k).price/1)*(aVar (r.rep i)).value (coord A s9)≤↑((lineFor .G k).intercept/1)
      simp only [div_one]
      rw [real_path A s9 cap,repr]
      cases sg <;> norm_num at b ⊢ <;> linarith only [b,p]
    | have b := simple _ _ rows.2
      have p := line i .D k
      change Energy.SupportCapacity.D _ _ + _ ≤ _ at p
      change (↑(if sg then (-1:ℚ) else 1):ℝ)*(witnesses i n.val false true).value (coord A s9) +
        ↑((lineFor .D k).price/1)*(aVar (r.rep i)).value (coord A s9)≤↑((lineFor .D k).intercept/1)
      simp only [div_one]
      rw [real_witnesses A s9 cap,repr,run_ends i n.val nz,show endFace i false=i from rfl]
      cases sg <;> norm_num at b ⊢ <;> linarith only [b,p]
  | chord | endpoints =>
    obtain ⟨rows,pathEq⟩ := pocket (by simp)
    first
    | have b := simple _ _ rows.spoke
      have p := line (endFace i l) .H k
      have q := line (endFace (walk i n.val) h) .H k
      change H _ _ + _ ≤ _ at p q
      simp [RowDesc.lhs,RowDesc.angle,RowDesc.arcTerms,RowDesc.kind,RowDesc.rhs,Lin.value,repr,real_path A s9 cap,pathEq]
      split_ifs at * <;> linarith
    | have b := simple _ _ rows.witnesses
      have p := line (endFace i l) .C k
      have q := line (endFace (walk i n.val) h) .C k
      change Energy.SupportCapacity.C _ _ + _ ≤ _ at p q
      simp [RowDesc.lhs,RowDesc.angle,RowDesc.arcTerms,RowDesc.kind,RowDesc.rhs,Lin.value,repr,
        real_witnesses A s9 cap,pathEq,rows.extendedArc]
      split_ifs at * <;> linarith

include cap in
theorem actual_row (hm : D.m=26) (hb : D.B=16) (ten : (originalBlock A.root).card=10)
    (r : Role) (fit : r.fits A s9) (d : RowDesc) (ad : d.allowed r=true) :
    (d.lhs r).value (coord A s9)≤(d.rhs r:ℝ) := by
  apply actual_row_on A s9 cap hb r ⟨rfl,fit.2⟩ d ad
  intro k
  have span : gap (neighborMask (actualFaces A s9)) d.i d.span.val=true := by
    rw [←fit.1]
    rcases k with k|k <;> simpa only [RowDesc.allowed,k] using ad
  exact pocket_rows A s9 cap hm hb ten d.i d.span _ _ span (faces_touch _ _) (faces_touch _ _)

def RowDesc.usedFaces (d : RowDesc) (c : Nat) : Bool :=
  match d.rowKind with
  | .chord | .endpoints => decide (d.i≠walk d.i d.span.val) &&
    shellEdge c d.i (walk d.i d.span.val) && cut c 9 d.i d.span.val
  | _ => true

include cap in
theorem on_faces (d : RowDesc) (ok : d.usedFaces (code (actualFaces A s9))=true)
    (used : d.rowKind=.chord ∨ d.rowKind=.endpoints) : d.pocketPrice A s9 := by
  have total : (decide (d.i≠walk d.i d.span.val) && shellEdge (code (actualFaces A s9)) d.i
      (walk d.i d.span.val) && cut (code (actualFaces A s9)) 9 d.i d.span.val)=true := by
    rcases used with e|e <;> simpa only [RowDesc.usedFaces,e] using ok
  obtain ⟨h,cutProof⟩ := Bool.and_eq_true_iff.mp total
  obtain ⟨ne,edge⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨actual_rows A s9 cap (faces_touch _ _) (faces_touch _ _)
    (adjacent_of_code A s9 (of_decide_eq_true ne) edge),cut_sound A s9 cap 9 _ _ cutProof⟩

include cap in
theorem coordinate_bound (i : V) (d : ℚ) :
    (d:ℝ)*coord A s9 i ≤ (correction i d:ℝ) := by
  by_cases h : i.val<18
  · let j : Shell := ⟨i.val/2,by omega⟩
    have hF := real_line A s9 cap j .F 0
    have height : F workingUpper (share A s9 j)≤(18231:ℝ)/125000 := by
      simpa [lineFor,Classification.SupportTangents.linesF] using hF
    have halves := half_bounds A s9 cap j
    have limit : |coord A s9 i|≤1/12 := by
      change |coords _ _ _ i|≤_
      simp only [coords,dite_eq_left h]
      split
      · dsimp only [j] at halves
        linarith only [halves.1,height]
      · dsimp only [j] at halves
        linarith only [halves.2,height]
    have b := mul_le_mul_of_nonneg_left limit (abs_nonneg (d:ℝ))
    rw [correction,ite_eq_left h]
    push_cast
    calc (d:ℝ)*coord A s9 i ≤ |(d:ℝ)*coord A s9 i| := le_abs_self _
         _ ≤ _ := by rw [abs_mul]; linarith
  · let j : Shell := ⟨i.val-18,by omega⟩
    have eq : coord A s9 i=share A s9 j := by simp [coord,coords,h,j]
    have low := ((Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_pos D.boundary) (owner A s9 j)).le
    have high := share_cap (D:=D) cap (owner A s9 j)
    change 0≤share A s9 j at low
    change share A s9 j≤_ at high
    rw [eq,correction,ite_eq_right h]
    rcases le_total 0 d with hd|hd
    · rw [max_eq_right hd]; push_cast
      exact mul_le_mul_of_nonneg_left high (by exact_mod_cast hd)
    · rw [max_eq_left hd]; push_cast; simp
      exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hd) low

include cap in
theorem excludes (hm : D.m=26) (hb : D.B=16) (ten : (originalBlock A.root).card=10)
    (p : Packet) (check : p.check=true) (fit : p.role.fits A s9) : False := by
  let x := coord A s9
  let diff (i : V) := allTurns.vector i-p.expression.vector i
  have h := Bool.and_eq_true_iff.mp check
  have upper := weighted_sound p.role x p.rows (fun q _ => actual_row A s9 cap hm hb ten p.role fit q.1) h.1
  have strictQ := of_decide_eq_true h.2
  have strict : (p.cost:ℝ)+∑i,(correction i (diff i):ℝ)<1 := by exact_mod_cast strictQ
  have estimate := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => coordinate_bound A s9 cap i (diff i))
  have exactSum : allTurns.value x-p.expression.value x=∑i,(diff i:ℝ)*x i := by
    simp only [Lin.linear,diff,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]
  have wind := real_total A s9 cap hm hb
  change 1≤allTurns.value x at wind
  change p.expression.value x≤(p.cost:ℝ) at upper
  change ∑i,(diff i:ℝ)*x i≤_ at estimate
  linarith

end
end DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.WindingLinear
