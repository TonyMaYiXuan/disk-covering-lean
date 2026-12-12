module

public import DiskCovering.N29.Lower.B17.K10.DeepAdjacency
public import DiskCovering.N29.Lower.B17.K11.Price
meta import DiskCovering.N29.Lower.B17.K10.DeepAdjacency
meta import DiskCovering.N29.Lower.B17.K11.Price

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length)
open K11.Classification.SeventeenEleven B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Circle.HarmonicCircleMass
open scoped Classical BigOperators

/-- The actual two weighted inner observations, with an outward radian
upper bound on each possible footprint for every positive radial position. -/
theorem inner_foot_checks : Exact.Interval.InverseTrigUpper.asinCheck (1/R 0) (4934889/12500000)=true ∧
    Exact.Interval.InverseTrigUpper.asinCheck (1/R 1) (3731849/10000000)=true ∧ w 0*(4934889/12500000)+w 1*(3731849/10000000)<508143/500000 := by native_decide

noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

private theorem foot {R v : ℝ} (hr : 1<R) (hv : 0<v) : beta R v≤Real.arcsin (1/R) := by
  have R0 : 0<R := by linarith only [hr]
  have orig := DiskCovering.N29.Lower.Classification.NineDisk.width_le (r:=1/R) (d:=v/R) (by positivity) ((div_lt_one R0).mpr hr) (div_pos hv R0)
  have arg : ((v/R)^2+1^2-(1/R)^2)/(2*(v/R)*1)=(v^2+R^2-1^2)/(2*v*R) := by field_simp [hv.ne',R0.ne']
  unfold Geometry.Circle.CircleDiskCapacity.width at orig;rw [arg] at orig
  simpa only [beta,Geometry.Circle.CircleDiskCapacity.width,div_mul_cancel₀ _ Real.pi_ne_zero] using
    (div_le_div_iff_of_pos_right Real.pi_pos).mp orig

theorem extra_price {v : ℝ} (v0 : 0<v) : shellPay v<508143/500000 := by
  have a := Exact.Interval.InverseTrigUpper.asin_sound inner_foot_checks.1 (le_rfl : ((1/R 0:ℚ):ℝ)≤_)
  have b := Exact.Interval.InverseTrigUpper.asin_sound inner_foot_checks.2.1 (le_rfl : ((1/R 1:ℚ):ℝ)≤_)
  have a0 : Real.arcsin (1/(R 0:ℝ))≤(4934889/12500000:ℝ) := by simpa using a
  have b0 : Real.arcsin (1/(R 1:ℝ))≤(3731849/10000000:ℝ) := by simpa using b
  have l := mul_le_mul_of_nonneg_left ((foot (by change (1:ℝ)<((260000/100000:ℚ):ℝ); norm_num) v0).trans a0)
    (show 0≤(w 0:ℝ) by exact_mod_cast (price_checks.1 0).1)
  have h := mul_le_mul_of_nonneg_left ((foot (by change (1:ℝ)<((274286/100000:ℚ):ℝ); norm_num) v0).trans b0)
    (show 0≤(w 1:ℝ) by exact_mod_cast (price_checks.1 1).1)
  have total : (w 0:ℝ)*(4934889/12500000)+(w 1:ℝ)*(3731849/10000000)<508143/500000 := by
    have h := Rat.cast_lt (K:=ℝ).mpr inner_foot_checks.2.2
    push_cast at h
    norm_num at h ⊢
    exact h
  exact (add_le_add l h).trans_lt total

/-- A nonadjacent far deep site contributes only to the two inner fixed
circles. The near marked site pays its moving demand with genuine shell
neighbours, and the target circle is supplied only by the seventeen owners. -/
def Unmarked (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (x y : Fin n) :=
  let O := positiveOwners d
  let S := shell Q O D.labels.1
  let N := neighbors D.labels.1 x
  let Z := scaled d
  length (Z x)≤(eccentricity:ℝ) ∧ (shellR:ℝ)<length (Z y) ∧ N⊆S ∧
    Supply d (insert y S) O N x ∧ Real.pi*(demand:ℝ)<totalPay d S O N x+508143/500000

theorem unmarked (M : CappedMinimum 29 n r d) (W : CountWindow d r) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    {x y : Fin n} (ne : x≠y) (full : Q=Finset.univ \ positiveOwners d)
    (deep : Q \ shell Q (positiveOwners d) D.labels.1={x,y}) (p : Pair d D.labels.1 x y)
    (no : y∉neighbors D.labels.1 x) : Unmarked D Q x y := by
  let O := positiveOwners d
  let S := shell Q O D.labels.1
  let N := neighbors D.labels.1 x
  let Z := scaled d
  have core : x∈Q\S ∧ y∈Q\S := ⟨deep.symm ▸ (by simp),deep.symm ▸ (by simp)⟩
  have xc := Finset.mem_sdiff.mp core.1
  have yc := Finset.mem_sdiff.mp core.2
  have xno := (Finset.mem_sdiff.mp (full ▸ xc.1)).2
  have yno := (Finset.mem_sdiff.mp (full ▸ yc.1)).2
  obtain ⟨xe,yh⟩ := nonedge_radii M W cap ne full deep p no
  have sep {i : Fin n} (ix : i≠x) (iy : i≠y) : i∈S∪O := by
    by_cases own : i∈O
    · exact Finset.mem_union_right _ own
    apply Finset.mem_union_left
    by_contra miss
    have iq : i∈Q := full.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,own⟩
    have tag : i∈({x,y}:Finset (Fin n)) := deep ▸ Finset.mem_sdiff.mpr ⟨iq,miss⟩
    simp [ix,iy] at tag
  have mark : N⊆S := by
    intro i h
    rcases Finset.mem_union.mp (sep (fun eq => not_self _ x (eq ▸ h)) (fun eq => no (eq ▸ h))) with s|o
    · exact s
    · exact (xc.2 (Finset.mem_filter.mpr ⟨xc.1,i,o,mem_neighbors.mp h⟩)).elim
  have partition (i : Fin n) (ix : i≠x) : i∈insert y S∪O := by
    by_cases iy : i=y
    · exact Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inl iy))
    rcases Finset.mem_union.mp (sep ix iy) with s|o
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem s)
    · exact Finset.mem_union_right _ o
  have low (i : Fin n) (mem : i∈insert y S∪O) : (B18.Classification.Eighteen.Chord.q:ℝ)-3≤length (Z i) := by
    rw [show (B18.Classification.Eighteen.Chord.q:ℝ)-3=(shellR:ℝ) by norm_num [B18.Classification.Eighteen.Chord.q,shellR]]
    rcases Finset.mem_union.mp mem with s|o
    · rcases Finset.mem_insert.mp s with rfl|m
      · exact yh.le
      · exact far D M W cap (Q:=Q) (S:=S) rfl i (Finset.mem_union_left _ m)
    · exact far D M W cap (Q:=Q) (S:=S) rfl i (Finset.mem_union_right _ o)
  have H := supply_of_partition D M W coarse cap (S:=insert y S) xno xe partition (fun i h => Finset.mem_insert_of_mem (mark h)) low
  have disj : Disjoint (insert y S) O := by
    apply Finset.disjoint_left.mpr
    intro i mem hi
    rcases Finset.mem_insert.mp mem with rfl|s
    · exact yno hi
    · exact (Finset.mem_sdiff.mp (full ▸ (Finset.mem_filter.mp s).1)).2 hi
  have paid := needed H disj
  change Real.pi*(demand:ℝ)≤(∑ i∈insert y S,shellPay (length (Z i)))+_+_ at paid
  rw [Finset.sum_insert yc.2] at paid
  have bound := extra_price ((by norm_num [shellR,B18.Classification.Eighteen.Chord.q] : (0:ℝ)<(shellR:ℝ)).trans yh)
  refine ⟨xe,yh,mark,H,?_⟩
  change Real.pi*(demand:ℝ)<(∑ i∈S,shellPay (length (Z i)))+_+_+508143/500000
  linarith only [paid,bound]

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
