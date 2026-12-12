module

public import DiskCovering.N30.Lower.B16.Individual.ReflectedSlack
public import DiskCovering.N30.Lower.B16.Individual.StarPayments

@[expose] public section

namespace DiskCovering.N30.Lower.B16.Individual.WeightedContacts
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length sqNorm)

open DiskCovering.N30.Lower.B16.Individual.PhysicalFloor DiskCovering.N30.Lower.B16.Individual.OriginalRim DiskCovering.N30.Lower.B16.Individual.ReflectedSlack DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification DiskCovering.N30.Lower.B16.Individual.Hermitian DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped BigOperators Classical
noncomputable section

def charge (r : Row) (z : Site→Point) (s : ℝ) (t : RodRole) : ℝ :=
  (r.weight t:ℝ)*(normCost z (t.vector r.k r.code)-s^2)

private theorem grouped (k : ℕ) (v : RodRole→ℝ) : ((roles k).map v).sum =
    (∑ j : Fin 16, (v (.first j.val) + v (.second j.val) + v (.reflected j.val))) +
    ∑ i : Fin k, (v (.faceFirst i.val) + v (.faceSecond i.val) + v (.faceOwner i.val)) := by
  have pair (L : List ℕ) :
      ((L.flatMap (fun j => [RodRole.first j,.second j])).map v).sum=
        (L.map (fun j => v (.first j)+v (.second j))).sum := by
    induction L with
    | nil => rfl
    | cons x xs ih => simp [ih,add_assoc]
  have triple (L : List ℕ) :
      ((L.flatMap (fun i => [RodRole.faceFirst i,.faceSecond i,.faceOwner i])).map v).sum=
        (L.map (fun i => v (.faceFirst i)+v (.faceSecond i)+v (.faceOwner i))).sum := by
    induction L with
    | nil => rfl
    | cons x xs ih => simp [ih,add_assoc]
  simp only [roles,List.map_append,List.sum_append,pair,triple,List.map_map,range_sum,Finset.sum_add_distrib]
  simp only [Function.comp_apply]
  ring

private theorem energy_formula (r : Row) (ok : r.roleData) (z : Site→Point) (s : ℝ) :
    lengthEnergy r.rods z-8*(r.rodPrices.sum:ℝ)*s^2=8*((roles r.k).map (charge r z s)).sum := by
  rw [rod_energy,priced,ok.2.1,ok.1,List.zip_map',List.map_map]
  generalize roles r.k=L
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Function.comp_apply,Int.cast_add] at *
    dsimp only [charge] at *
    linarith only [ih]

private theorem positive (r : Row) (ok : r.roleData) (t : RodRole) (ht : t∈roles r.k) : 0≤r.weight t := by
  have hp : r.weight t∈r.rodPrices := by rw [ok.1]; exact List.mem_map_of_mem ht
  exact of_decide_eq_true ((List.all_eq_true.mp ok.2.2.1) _ hp)

theorem bill (r : Row) (ok : r.roleData) (z : Site→Point) (s : ℝ)
    (switches : ∀ j : Fin 16,charge r z s (.first j.val)+charge r z s (.second j.val)+charge r z s (.reflected j.val)≤0)
    (faces : ∀ i : Fin r.k,charge r z s (.faceFirst i.val)+charge r z s (.faceSecond i.val)+charge r z s (.faceOwner i.val)≤0) :
    lengthEnergy r.rods z≤8*(r.rodPrices.sum:ℝ)*s^2 := by
  have h:=energy_formula r ok z s
  rw [grouped] at h
  linarith only [h,Finset.sum_nonpos (s:=Finset.univ) (fun j _ => switches j),
    Finset.sum_nonpos (s:=Finset.univ) (fun i _ => faces i)]

/-- Only switches for which five copies of the reflected price exceed the
sum of the two actual anchor prices can need an equality. -/
def Needs {n : Nat} (D : RadialStrictVoronoiCover n radius) (hB : D.B=16) (r : Row) : Prop :=
  ∀ j : Fin 16,r.weight (.first j.val)+r.weight (.second j.val)<5*r.weight (.reflected j.val) →
    sqDist (D.boundary.switch (j.cast hB.symm)) (D.center (D.boundary.owner (j.cast hB.symm)))=D.rho^2

private theorem pay {r a b x w l f : ℝ} (hr : 1/5≤r) (hx : 0≤x) (hw : 0≤w)
    (hl : l≤r^2) (cap : r*(f-r^2)≤r^2-l) (sum : x=a+b)
    (saturates : x<5*w → l=r^2) : a*(l-r^2)+b*(l-r^2)+w*(f-r^2)≤0 := by
  have rp : 0<r := by linarith
  by_cases rare : x<5*w
  · have eq:=saturates rare
    rw [eq] at cap ⊢
    have hf : f-r^2≤0 := nonpos_of_mul_nonpos_right (by linarith only [cap]) rp
    linarith only [mul_nonpos_of_nonneg_of_nonpos hw hf]
  · have wx : w≤r*x := by
      linarith only [le_of_not_gt rare,mul_le_mul_of_nonneg_right hr hx]
    have H:=mul_le_mul_of_nonneg_left cap hw
    have H':=mul_le_mul_of_nonneg_right wx (sub_nonneg.mpr hl)
    have fin : r*(w*(f-r^2))≤r*(x*(r^2-l)) := by linarith only [H,H']
    have paid := (mul_le_mul_iff_right₀ rp).mp fin
    rw [sum] at paid
    linarith only [paid]

/-- The slack transfer is invariant under the chart used for the labelled rods.
Each reflected inequality is charged to the two owner legs at its own switch. -/
theorem bill_of_measurements (r : Row) (ok : r.roleData) (z : Site→Point) (s : ℝ) (hr : 1/5≤s)
    (switches : ∀ j : Fin 16,
      let l:=fun t : RodRole=>normCost z (t.vector r.k r.code)
      l (.second j.val)=l (.first j.val) ∧ l (.first j.val)≤s^2 ∧
      s*(l (.reflected j.val)-s^2)≤s^2-l (.first j.val) ∧
      (r.weight (.first j.val)+r.weight (.second j.val)<5*r.weight (.reflected j.val) →
        l (.first j.val)=s^2))
    (carriers : ∀ i : Fin r.k,
      let l:=fun t : RodRole=>normCost z (t.vector r.k r.code)
      l (.faceFirst i.val)≤s^2 ∧ l (.faceSecond i.val)≤s^2 ∧ l (.faceOwner i.val)≤s^2) :
    lengthEnergy r.rods z≤8*(r.rodPrices.sum:ℝ)*s^2 := by
  apply bill r ok z s
  · intro j
    obtain ⟨tie,bound,slack,rare⟩:=switches j
    have member (t : RodRole) (ht : t=.first j.val ∨ t=.second j.val ∨ t=.reflected j.val) : t∈roles r.k := by
      rcases ht with rfl|rfl|rfl <;> simp [roles,List.mem_flatMap,List.mem_map,j.isLt]
    have pa:=positive r ok _ (member _ (Or.inl rfl))
    have pb:=positive r ok _ (member _ (Or.inr (Or.inl rfl)))
    have pc:=positive r ok _ (member _ (Or.inr (Or.inr rfl)))
    dsimp only [charge]
    dsimp only at tie
    rw [tie]
    apply pay hr (add_nonneg (Int.cast_nonneg pa) (Int.cast_nonneg pb))
      (Int.cast_nonneg pc) bound slack rfl
    intro costly
    apply rare
    exact_mod_cast costly
  · intro i
    obtain ⟨a,b,c⟩:=carriers i
    have member (t : RodRole) (ht : t=.faceFirst i.val ∨ t=.faceSecond i.val ∨ t=.faceOwner i.val) : t∈roles r.k := by
      rcases ht with rfl|rfl|rfl <;> simp [roles,List.mem_flatMap,i.isLt]
    have low (t : RodRole) (ht : t∈roles r.k) (lim : normCost z (t.vector r.k r.code)≤s^2) :
        charge r z s t≤0 :=
      mul_nonpos_of_nonneg_of_nonpos (Int.cast_nonneg (positive r ok t ht)) (sub_nonpos.mpr lim)
    exact add_nonpos (add_nonpos (low _ (member _ (Or.inl rfl)) a)
      (low _ (member _ (Or.inr (Or.inl rfl))) b)) (low _ (member _ (Or.inr (Or.inr rfl))) c)

variable {n : Nat} {D : RadialStrictVoronoiCover n radius} {hB : D.B=16}
variable {Q : Finset (Fin D.m)} (P : Data D.center Q)
variable (r : Row) (hk : r.k=P.size) (hk12 : P.size≤12) (ok : r.roleData)
variable (mark : Incidences D hB P r.code)

include hk hk12 ok mark in
private theorem switch_payments (hr : 1/5≤D.rho) (need : Needs D hB r) (j : Fin 16) :
    let z := realization D hB (free D P)
    charge r z D.rho (.first j.val)+charge r z D.rho (.second j.val)+charge r z D.rho (.reflected j.val)≤0 := by
  let z:=realization D hB (free D P)
  let fidx:=j.cast hB.symm
  let a:=D.center (D.boundary.owner fidx)
  let b:=D.center (D.boundary.owner (D.boundary.next fidx))
  let q:=D.boundary.switch fidx
  let v:=P.vertex (index P (receiver (digits P.size r.code) j.val))
  have ho : ownerIndex D hB j.val=fidx := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have rod₁ : normCost z ((RodRole.first j.val).vector r.k r.code)=sqDist q a := by
    change normCost z (diff (site j.val) (owner j.val))=_
    dsimp only [z]
    rw [diff_cost,realization_pin,owner_at,ho]
  have rod₂ : normCost z ((RodRole.second j.val).vector r.k r.code)=sqDist q a := by
    change normCost z (diff (site j.val) (owner (j.val+1)))=_
    dsimp only [z]
    rw [diff_cost,realization_pin,owner_at,next_owner]
    exact (D.boundary.switch_equidistant fidx).symm
  have rod₃ : normCost z ((RodRole.reflected j.val).vector r.k r.code)=sqDist (D.center v) (other a b q) := by
    change normCost z (inwardRow r.k r.code j.val)=_
    dsimp only [z]
    rw [hk,inward_cost,shell_at D hB P hk12,realization_pin,owner_at,owner_at,ho,next_owner]
    dsimp [fourPoint,other,sqDist,sqNorm,a,b,q,v]; ring
  obtain ⟨f,ha,hb,hv⟩:=mark.receiver_face j
  have iz : v∈DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp (P.vertex_mem _)).2).1
  have ne (k : Fin D.B) : v≠D.boundary.owner k := fun e =>
    DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp iz (e ▸ D.boundary.owner_boundary k)
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have r3 : 3*D.rho≤1 := by
    have upper : upperRadius < 1/3 := by norm_num [upperRadius,upperRadiusQ]
    linarith only [hU, upper]
  have H:=physical D (by linarith) r3 fidx f ha hb hv (ne _) (ne _)
  have member (t : RodRole) (h : t=.first j.val ∨ t=.second j.val ∨ t=.reflected j.val) : t∈roles r.k := by
    rcases h with rfl|rfl|rfl <;> simp [roles,List.mem_flatMap,List.mem_map,j.isLt]
  have pa:=positive r ok _ (member _ (Or.inl rfl))
  have pb:=positive r ok _ (member _ (Or.inr (Or.inl rfl)))
  have pc:=positive r ok _ (member _ (Or.inr (Or.inr rfl)))
  dsimp only [charge]
  rw [rod₁,rod₂,rod₃]
  apply pay hr (add_nonneg (Int.cast_nonneg pa) (Int.cast_nonneg pb)) (Int.cast_nonneg pc)
    (D.anchor_rods fidx).2 H rfl
  intro must
  apply need j
  exact_mod_cast must

include hk hk12 ok mark in
private theorem face_payments (i : Fin r.k) :
    let z:=realization D hB (free D P)
    charge r z D.rho (.faceFirst i.val)+charge r z D.rho (.faceSecond i.val)+charge r z D.rho (.faceOwner i.val)≤0 := by
  let z:=realization D hB (free D P)
  let j:=i.cast hk
  have hindex : index P j.val=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have howner := mark.support j
  have H:=DiskCovering.N30.Lower.Classification.PhysicalRim.carrier_rods D P j
  have cost₁ : normCost z ((RodRole.faceFirst i.val).vector r.k r.code)≤D.rho^2 := by
    change normCost z (diff (witness r.k j.val) (shell r.k j.val))≤_
    dsimp only [z]
    rw [hk,diff_cost,face_at D hB P hk12,shell_at D hB P hk12,hindex]; exact H.1
  have cost₂ : normCost z ((RodRole.faceSecond i.val).vector r.k r.code)≤D.rho^2 := by
    change normCost z (diff (witness r.k j.val) (shell r.k (j.val+1)))≤_
    dsimp only [z]
    rw [hk,diff_cost,face_at D hB P hk12,shell_at D hB P hk12,index_next]; exact H.2.1
  have cost₃ : normCost z ((RodRole.faceOwner i.val).vector r.k r.code)≤D.rho^2 := by
    change normCost z (diff (witness r.k j.val) (owner (prefixSum (digits r.k r.code) (j.val+1))))≤_
    dsimp only [z]
    rw [hk,diff_cost,face_at D hB P hk12,owner_at,←howner]; exact H.2.2
  have pay' (t : RodRole) (ht : t∈roles r.k) (h : normCost z (t.vector r.k r.code)≤D.rho^2) :
      charge r z D.rho t≤0 := mul_nonpos_of_nonneg_of_nonpos (Int.cast_nonneg (positive r ok t ht)) (sub_nonpos.mpr h)
  have mem (t : RodRole) (h : t=.faceFirst i.val ∨ t=.faceSecond i.val ∨ t=.faceOwner i.val) : t∈roles r.k := by
    rcases h with rfl|rfl|rfl <;> simp [roles,List.mem_flatMap,i.isLt]
  exact add_nonpos (add_nonpos (pay' _ (mem _ (Or.inl rfl)) cost₁) (pay' _ (mem _ (Or.inr (Or.inl rfl))) cost₂))
    (pay' _ (mem _ (Or.inr (Or.inr rfl))) cost₃)

include hk hk12 ok mark in
theorem actual_bill (hr : 1/5≤D.rho) (need : Needs D hB r) :
    lengthEnergy r.rods (realization D hB (free D P))≤8*(r.rodPrices.sum:ℝ)*D.rho^2 :=
  bill r ok _ _ (switch_payments P r hk hk12 ok mark hr need) (face_payments P r hk hk12 ok mark)

theorem excludes {ρ : ℝ} (M : StrictModel ρ) (hm : M.diagram.m≤30) (hb : M.diagram.B=16)
    (P : Data M.diagram.center (originalBlock M.root)) (i : Fin 6513) (hk : (entry i).k=P.size)
    (mark : Incidences M.diagram hb P (entry i).code) (need : Needs M.diagram hb (entry i))
    (pay : DiskCovering.N30.Lower.B16.Individual.RimFlux.Pays M.diagram (originalBlock M.root) (entry i).debit) : False := by
  let D:=M.diagram
  have lower : optimalRadius D.m≤D.rho := csInf_le (feasible_bddBelow _) (show feasible D.m D.rho from ⟨D.center,D.covering⟩)
  have strict:=M.above_fifth
  have ht : optimalRadius D.m=optimalRadius M.count := congrArg optimalRadius M.same_count
  have hr : 1/5≤D.rho := by linarith only [lower,strict,ht]
  have checked := table.property (i.cast table_size.symm)
  change checkRow (entry i)=true at checked
  obtain ⟨_,hk12,_,_,_,_,_,ok,_⟩:=of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1
  have small : P.size≤12 := hk ▸ hk12
  have use:=actual_bill P (entry i) hk small ok mark hr need
  have big:=M.block_size
  have block : (originalBlock M.root).card ≤ (interiorSites M.diagram.center).card :=
    Finset.card_le_card (originalBlock_subset M.root)
  have total := owner_partition M.diagram
  have thin : M.diagram.m < M.diagram.B + (originalBlock M.root).card + 4 := by omega
  have deep := DiskCovering.N30.Lower.Classification.PhysicalRim.deep_in_block M.diagram M.root thin
  have faces := DiskCovering.Geometry.CentralPatch.CentralPatchEuler.face_count M.diagram.normalizedCover M.root M.deep deep
    ((by decide : 3 ≤ 11).trans big) P
  have hc : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)).card +
      P.size ≤ 26 := by omega
  have core:=DiskCovering.N30.Lower.B16.Individual.RimFlux.budget D P hc pay
  have hcore : cycleFlux (entry i).k (shell (entry i).k) (realization D hb (free D P)) ≤
      2*D.rho^2*((26-((entry i).k:ℝ))*(triangleCap:ℝ)-((entry i).debit:ℝ)/1000) := by
    rw [hk,cycle_eq D hb P small]; exact core
  apply exclude_entry D hb i (originalOwners D hb (free D P))
  exact shape_bound_of_bill _ _ _ (pow_le_pow_left₀ D.radius_nonneg (D.rho_lt.trans radius_lt_upperRadius).le 2)
    use (physical_outer D hb hm _) hcore

theorem limited (i : Fin 6513) : (entry i).demand.length≤10 := by
  have checked:=table.property (i.cast table_size.symm)
  change checkRow (entry i)=true at checked
  obtain ⟨_,_,_,_,_,_,_,ok,_⟩:=of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1
  exact ok.2.2.2.1

theorem compensated {n : Nat} (D : RadialStrictVoronoiCover n radius) (hb : D.B=16)
    (i : Fin 6513) (code : (entry i).key∈compensatedKeys) : Needs D hb (entry i) := by
  have checked:=table.property (i.cast table_size.symm)
  change checkRow (entry i)=true at checked
  obtain ⟨_,_,_,_,_,_,_,ok,_⟩:=of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1
  intro j must
  have mem : j.val∈(entry i).demand := List.mem_filter.mpr ⟨List.mem_range.mpr j.isLt,decide_eq_true must⟩
  rw [ok.2.2.2.2 code] at mem
  exact (List.not_mem_nil mem).elim

end
end DiskCovering.N30.Lower.B16.Individual.WeightedContacts
