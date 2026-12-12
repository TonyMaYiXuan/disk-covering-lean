module

public import DiskCovering.N26.Lower.B16.K9.Radial.Cells

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Radial.Residual.B16NineRadial
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open DiskCovering.N26.Lower.Residual (price)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq)

open DiskCovering.N26.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Ring.Residual.B16Ring.AttachmentDomain Ring.Residual.B16Ring.AttachmentCosts
open DiskCovering.N26.Lower.Residual.Star.Envelope (Q)
open DiskCovering.N26.Lower.Residual.Star DiskCovering.Geometry.Basic.VectorAngle DiskCovering.N26.Lower.Residual.ShellTurns DiskCovering.Geometry.Circle.HarmonicCircleMass
open scoped BigOperators Classical
noncomputable section

variable {D : RadialStrictVoronoiCover 26 workingUpper} (C : (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D))

private theorem commute {ι : Type*} [Fintype ι] {κ : Type*} (cs : List κ)
    (f : κ → ι → ℝ) : (cs.map (fun q => ∑ i,f q i)).sum=∑ i,(cs.map (fun q => f q i)).sum := by
  induction cs with
  | nil => simp
  | cons q cs ih => simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]

private theorem circle_parts (r : Row) (ok : CircleInputs r) {z : Fin D.m}
    (single : deepSites D.center={z}) (shell : Finset.univ.image C.cycle.vertex=shellSites D.center)
    (hx : length (scaledSite D.center z)∈Set.Icc (r.lo:ℝ) (r.hi:ℝ))
    (q : Nat × Nat) (hq : q∈r.price.circles) :
    Real.pi ≤ (∑ o : Fin D.B,testAperture ((q.1:ℝ)/40) (ownerRadius (D:=D) o))+
      ∑ i : Fin C.cycle.length,testAperture ((q.1:ℝ)/40) (shellRadius C i) := by
  obtain ⟨rr,hi,wall⟩ := ok.measures q hq
  let v : ℝ := (q.1:ℝ)/40
  have rad : 1<v := by
    have h : (40:ℝ)<q.1 := by exact_mod_cast rr
    dsimp [v]; linarith only [h]
  have bound : v≤(Q:ℝ) := by
    simpa only [v,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).2 wall
  have Qeq : (Q:ℝ)=1/workingUpper := by norm_num [Q,workingUpper]
  rw [Qeq] at bound
  have physical : workingUpper*v≤1 := by
    rw [mul_comm]
    exact (le_div_iff₀ workingUpper_pos).mp bound
  have h := test_circle D le_rfl rad physical
  rw [site_sum C single shell] at h
  let x := length (scaledSite D.center z)
  have bound : (r.hi:ℝ)≤v-1 := by
    simpa only [v,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one] using
      (Rat.cast_le (K:=ℝ)).2 hi
  have zero : testAperture v x=0 := by
    unfold testAperture
    split_ifs with hx0
    · rfl
    · apply Real.arccos_of_one_le
      have pos : 0<x := lt_of_le_of_ne (length_nonneg _) (Ne.symm hx0)
      have vp : 0<v := by linarith
      apply (le_div_iff₀ (by positivity)).2
      have sep : 1≤v-x := by linarith only [bound,hx.2]
      nlinarith only [mul_self_le_mul_self zero_le_one sep]
  change Real.pi≤_+_+testAperture v x at h
  simpa only [zero,add_zero,ownerRadius,shellRadius,v] using h

private theorem all_circles (r : Row) (ok : CircleInputs r) {z : Fin D.m}
    (single : deepSites D.center={z}) (shell : Finset.univ.image C.cycle.vertex=shellSites D.center)
    (hx : length (scaledSite D.center z)∈Set.Icc (r.lo:ℝ) (r.hi:ℝ)) :
    Real.pi*(r.price.circles.map (fun q => (q.2:ℝ))).sum ≤
      (∑ o : Fin D.B,circleCost r.price (ownerRadius (D:=D) o))+
      ∑ i : Fin C.cycle.length,circleCost r.price (shellRadius C i) := by
  let F := fun (q : Nat × Nat) (x : ℝ) => (q.2:ℝ)*testAperture ((q.1:ℝ)/40) x
  let s := fun (q : Nat × Nat) => ∑ o : Fin D.B,F q (ownerRadius (D:=D) o)
  let t := fun (q : Nat × Nat) => ∑ i : Fin C.cycle.length,F q (shellRadius C i)
  have each (q : Nat × Nat) (hq : q∈r.price.circles) : Real.pi*(q.2:ℝ)≤s q+t q := by
    have h := mul_le_mul_of_nonneg_left (circle_parts C r ok single shell hx q hq)
      (Nat.cast_nonneg q.2 : (0:ℝ)≤q.2)
    simpa only [F,s,t,mul_add,Finset.mul_sum,mul_comm (q.2:ℝ) Real.pi] using h
  have total (cs : List (Nat × Nat)) (sub : ∀q∈cs,q∈r.price.circles) :
      Real.pi*(cs.map (fun q => (q.2:ℝ))).sum≤(cs.map s).sum+(cs.map t).sum := by
    induction cs with
    | nil => simp
    | cons q cs ih =>
      have first := each q (sub q List.mem_cons_self)
      have rest := ih (fun j hj => sub j (List.mem_cons_of_mem _ hj))
      simp only [List.map_cons,List.sum_cons,mul_add]
      linarith only [first,rest]
  have h := total r.price.circles (fun _ h => h)
  dsimp only [s,t] at h
  rw [commute,commute] at h
  exact h

def charge (r : Row) (z : Fin D.m) (i : Fin C.cycle.length) : ℝ :=
  circleCost r.price (shellRadius C i)+(r.price.star:ℝ)*r.starRow.mass (D:=D) z (C.cycle.vertex i)

theorem paid (r : Row) (ok : CircleInputs r) {z : Fin D.m}
    (single : deepSites D.center={z}) (shell : Finset.univ.image C.cycle.vertex=shellSites D.center)
    (hx : length (scaledSite D.center z)∈Set.Icc (r.lo:ℝ) (r.hi:ℝ)) :
    Real.pi*((r.price.outer:ℝ)+(r.price.star:ℝ)+(r.price.circles.map (fun q => (q.2:ℝ))).sum) ≤
      (∑ o : Fin D.B,Ring.Residual.B16Ring.AttachmentCosts.ownerCost r.price (ownerRadius (D:=D) o))+∑ i,charge C r z i := by
  have zin : z∈deepSites D.center := by rw [single]; simp
  have near : neighbors D.center z⊆Finset.univ.image C.cycle.vertex := by
    rw [shell]
    intro v hv
    have adj := mem_neighbors.mp hv
    have vint : v∈interiorSites D.center := mem_interiorSites.mpr (DiskCovering.N26.Lower.Residual.Star.deep_neighbor_interior zin adj)
    by_contra off
    have vd : v∈deepSites D.center := Finset.mem_sdiff.mpr ⟨vint,off⟩
    rw [single,Finset.mem_singleton] at vd
    exact adj.1 vd.symm
  have sh := mul_le_mul_of_nonneg_left (DiskCovering.N26.Lower.Residual.Star.Six.mass_lower C r.starRow ok.positive single near hx)
    (Nat.cast_nonneg r.price.star : (0:ℝ)≤r.price.star)
  have ow := mul_le_mul_of_nonneg_left (DiskCovering.N26.Lower.Residual.Star.outer_apertures (D:=D))
    (Nat.cast_nonneg r.price.outer : (0:ℝ)≤r.price.outer)
  have Qeq : (Q:ℝ)=1/workingUpper := by norm_num [Q,workingUpper]
  rw [Qeq] at ow
  have co := all_circles C r ok single shell hx
  simp only [charge,Ring.Residual.B16Ring.AttachmentCosts.ownerCost,Finset.sum_add_distrib,←Finset.mul_sum]
  nlinarith only [co,ow,sh]

private theorem each (r : Row) (ok : Accepted r) {z : Fin D.m} (single : deepSites D.center={z})
    (hx : length (scaledSite D.center z)∈Set.Icc (r.lo:ℝ) (r.hi:ℝ))
    (i : Fin C.cycle.length) (d : Bool) :
    let j := shellSlot C i d
    1000000*angle (witness C i) (site C j)+charge C r z j+
      Ring.Residual.B16Ring.AttachmentCosts.ownerCost r.price (ownerRadius (D:=D) (ownerLabel C i))≤r.limit (nearFlag C z j) := by
  have row := ok.association (originalAssociation C single i d) hx
  dsimp only [associationCost,originalAssociation,charge,DiskCovering.N26.Lower.Residual.Star.Six.Row.mass,Row.starRow,deepDist,
    shellRadius,nearFlag] at row ⊢
  rw [length_sq] at row
  simpa only [Bool.false_eq_true,ite_false,decide_eq_true_eq,add_assoc] using row

theorem limit_count (r : Row) (higher : r.far≤r.near) {z : Fin D.m}
    (nine : C.cycle.length=9) (k : Nat) (degree : (neighbors D.center z).card≤k) :
    (∑ i,r.limit (nearFlag C z i))≤(k:ℝ)*(r.near:ℝ)+(9-(k:ℝ))*(r.far:ℝ) := by
  let M := Finset.univ.filter (fun i : Fin C.cycle.length => C.cycle.vertex i∈neighbors D.center z)
  have sub : M.image C.cycle.vertex⊆neighbors D.center z := by
    intro x h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hi).2
  have card := (Finset.card_le_card sub).trans degree
  rw [Finset.card_image_of_injective _ C.cycle.vertex_injective] at card
  have eq (i : Fin C.cycle.length) : r.limit (nearFlag C z i)=
      (r.far:ℝ)+(if i∈M then (r.near:ℝ)-r.far else 0) := by
    by_cases h : C.cycle.vertex i∈neighbors D.center z <;> simp [h,M,nearFlag,Row.limit]
  simp_rw [eq]
  rw [Finset.sum_add_distrib,←Finset.sum_filter]
  have id : (Finset.univ.filter (fun i => i∈M))=M := by ext i; simp
  rw [id]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nine,nsmul_eq_mul,Nat.cast_ofNat]
  have small : (M.card:ℝ)≤k := by exact_mod_cast card
  have order : (r.far:ℝ)≤r.near := by exact_mod_cast higher
  nlinarith only [mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr order)]

theorem weight_cast (cs : List (Nat × Nat)) : (weight cs:ℝ)=(cs.map (fun q => (q.2:ℝ))).sum := by
  induction cs with
  | nil => simp [weight]
  | cons q cs ih => simpa [weight] using congrArg (fun x : ℝ => (q.2:ℝ)+x) ih

/-- Winding, radius-dependent star, and all sampled circles use the same
nine angular support faces and the same deep center. -/
theorem excludes (r : Row) (ok : Accepted r) (hb : D.B=16) (nine : C.cycle.length=9)
    {z : Fin D.m} (single : deepSites D.center={z}) (shell : Finset.univ.image C.cycle.vertex=shellSites D.center)
    (five : (neighbors D.center z).card≤5) (distinct : (used (ownerLabel C)).card=9)
    (hx : length (scaledSite D.center z)∈Set.Icc (r.lo:ℝ) (r.hi:ℝ)) : False := by
  let O := ownerLabel C
  let f := fun o : Fin D.B => Ring.Residual.B16Ring.AttachmentCosts.ownerCost r.price (ownerRadius (D:=D) o)
  let H := fun (i : Fin C.cycle.length) => r.limit (nearFlag C z i)
  have mult : (Finset.univ.image O).card=(Finset.univ : Finset (Fin C.cycle.length)).card := by
    change (used (ownerLabel C)).card=(Finset.univ : Finset (Fin C.cycle.length)).card
    simp only [distinct,Finset.card_univ,Fintype.card_fin,nine]
  have own : (∑ i,f (O i))=∑ o∈used O,f o := (Finset.sum_image (Finset.card_image_iff.mp mult)).symm
  have both (i : Fin C.cycle.length) :
      1000000*(angle (witness C i) (site C i)+angle (witness C i) (site C (finRotate _ i)))+
      (charge C r z i+charge C r z (finRotate _ i))+2*f (O i)≤H i+H (finRotate _ i) := by
    have l := each C r ok single hx i false
    have h := each C r ok single hx i true
    simp only [shellSlot,Bool.false_eq_true,ite_false,ite_true] at l h
    dsimp only [H,O,f]
    linarith only [l,h]
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => both i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Equiv.sum_comp,own] at sum
  have low := paid C r ok.toCircleInputs single shell hx
  change _≤(∑ o,f o)+_ at low
  have winding := endpoint_winding C
  rw [Finset.sum_add_distrib] at winding
  have cap := limit_count C r ok.higher nine 5 five
  norm_num1 at cap
  change (∑ i,H i)≤_ at cap
  have unused : (∑ o∈Finset.univ \ used O,f o)≤7*(r.unused:ℝ) := by
    calc
      _ ≤ ∑ _o∈Finset.univ \ used O,(r.unused:ℝ) := Finset.sum_le_sum (fun o _ => ok.owner _ (original_owner_range (D:=D) o))
      _ = _ := by simp [Finset.card_sdiff_of_subset (Finset.subset_univ (used O)),O,distinct,hb]
  have partition := Finset.sum_sdiff (f:=f) (Finset.subset_univ (used O))
  let w := 1000000+r.price.outer+r.price.star+weight r.price.circles
  have strict : 5*(r.near:ℝ)+4*(r.far:ℝ)+7*(r.unused:ℝ)<(piLower:ℝ)*(w:ℝ) := by dsimp [w]; exact_mod_cast ok.gap
  have pi : (piLower:ℝ)≤Real.pi := by norm_num [piLower]; linarith only [Real.pi_gt_d20]
  have final := strict.trans_le (mul_le_mul_of_nonneg_right pi (Nat.cast_nonneg w))
  have ww : (w:ℝ)=1000000+(r.price.outer:ℝ)+(r.price.star:ℝ)+(r.price.circles.map (fun q => (q.2:ℝ))).sum := by simp [w,weight_cast]
  rw [ww] at final
  nlinarith only [sum,low,winding,cap,unused,partition,final]

end
end DiskCovering.N26.Lower.B16.K9.Radial.Residual.B16NineRadial
