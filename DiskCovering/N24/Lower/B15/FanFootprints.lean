module

public import DiskCovering.N24.Lower.B15.GuardRuns
public import DiskCovering.N24.Lower.B14.NoAttachment

@[expose] public section

namespace DiskCovering.N24.Lower.B15.FanFootprints
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B14 B14.OwnerFan B14.Footprint B14.NoAttachment DiskCovering.N24.Lower.B15.GuardRuns DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D)
variable (H : ActualLayer D C)

include H in
theorem cover (hr : R≤comparisonRadius) (hb : D.B=15) (s : Fin C.rim.size) :
    Covers D (block D C s) (D.center (C.rim.vertex s)) (3*comparisonRadius) := by
  apply block_cover_four_steps D hr _ _ _
    (DiskCovering.N24.Lower.B15.OriginalFans.span_le D hr hb C H (DiskCovering.N24.Lower.B15.OriginalFans.no_attachment D C H) s) (neighbors D C s).1
  rw [span,run_forward]
  exact (neighbors D C s).2

include H in
theorem two_sites (hr : R≤comparisonRadius) (hb : D.B=15) (s t : Fin C.rim.size) :
    (block D C s ∪ block D C t).card≤8 := by
  let A:=block D C s
  let B:=block D C t
  have left:=center_pays D A _ (cover D C H hr hb s)
  have right:=center_pays D B _ (cover D C H hr hb t)
  have total:=(DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.subset_arc_lower D.boundary) (A∪B) (fun i _=>B14.Footprint.arc_cap D hr i)
  change 1-((D.B:ℝ)-((A∪B).card:ℝ))*(789/10000)≤ (∑ i ∈ A ∪ B, (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) i) at total
  have boundarySize : (D.B : ℝ) = 15 := by exact_mod_cast hb
  rw [boundarySize] at total
  have residual : (∑ i∈B \ A,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) i)≤∑ i∈B,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) i :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun i _ _=>((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) i).le)
  have add : (∑ i∈A∪B,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) i)=(∑ i∈A,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) i)+∑ i∈B\A,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) i := by
    rw [←Finset.union_sdiff_self_eq_union,Finset.sum_union Finset.disjoint_sdiff]
  by_contra! large
  have cnt : (9:ℝ)≤((A∪B).card:ℝ) := by exact_mod_cast large
  linarith only [cnt,left,right,total,residual,add]

private def interval15 (start d : ℕ) : Finset (Fin 15) :=
  (Finset.range (d+1)).image (fun k=>⟨(start+k)%15,by omega⟩)

/-- Check the displacement of the second interval with the first at zero. -/
private theorem intervals : ∀ q : Fin 15,
    (4≤q.val → q.val+4≤15 → 8<(interval15 0 4∪interval15 q.val 4).card) ∧
    (4<q.val → q.val+3<15 → 8<(interval15 0 4∪interval15 q.val 3).card) := by
  decide +kernel

private theorem transfer (hb : D.B=15) (a b : Fin D.B) (m n : ℕ) :
    (chunk D a m ∪ chunk D b n).card =
      (interval15 0 m ∪ interval15 (forward a b) n).card := by
  let lab (j : Fin 15) := run D a j.val
  have val (u : Fin D.B) (k : ℕ) : (run D u k).val=(u.val+k)%15 := by
    rw [run, DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
    exact congrArg (fun n => (u.val + k) % n) hb
  have inj : Function.Injective lab := by
    intro i j eq
    have e:=congrArg Fin.val eq
    change (run D a i.val).val=(run D a j.val).val at e
    rw [val,val] at e
    apply Fin.ext
    have :=i.isLt
    have :=j.isLt
    have ax : a.val<15 := hb ▸ a.isLt
    omega
  have one (u : Fin D.B) (d k : ℕ) (base : run D a k=u) :
      (interval15 k d).image lab=chunk D u d := by
    rw [interval15,Finset.image_image]
    apply Finset.image_congr
    intro j _
    apply Fin.ext
    have b:=congrArg Fin.val base
    rw [val] at b
    change (run D a ((k+j)%15)).val=(run D u j).val
    rw [val,val,←b]
    omega
  rw [←one a m 0 (by simp [run]),←one b n (forward a b) (run_forward D a b),
    ←Finset.image_union,Finset.card_image_of_injective _ inj]

private abbrev prev (i : Fin 8) := (finRotate 8).symm i

private theorem prev_val (i : Fin 8) : (prev i).val=if i.val=0 then 7 else i.val-1 := by
  fin_cases i <;> decide +kernel

private theorem start (V : Cut D C) (i : Fin 8) :
    value D C V (prev i)=guard D C (previous C.rim (V.site i)) := by
  apply congrArg (guard D C)
  apply (finRotate _).injective
  rw [←V.next,Equiv.apply_symm_apply,next_previous]

private theorem advance (hb : D.B = 15) (u v : Fin D.B) :
    forward u v = if u.val ≤ v.val then v.val-u.val else 15-u.val+v.val := by
  unfold forward
  split_ifs
  · rfl
  · exact congrArg (fun n => n-u.val+v.val) hb

private theorem ordered (hb : D.B=15) (V : Cut D C) {i j : Fin 8} (ij : i≠j)
    (hi : 0<span D C (V.site i)) (hj : 0<span D C (V.site j)) :
    let a:=value D C V (prev i)
    let b:=value D C V i
    let c:=value D C V (prev j)
    let d:=value D C V j
    forward a b≤forward a c ∧ forward a c+forward c d≤15 := by
  dsimp only
  have mono {x y : Fin 8} (h : x.val≤y.val) : (value D C V x).val≤(value D C V y).val := V.ordered h
  have pi:=prev_val i
  have pj:=prev_val j
  have il:=i.isLt
  have jl:=j.isLt
  have bound (s) : (value D C V s).val<15 := hb ▸ (value D C V s).isLt
  have bi:=bound i
  have bj:=bound j
  have bpi:=bound (prev i)
  have bpj:=bound (prev j)
  have idx : i.val≠j.val := fun e=>ij (Fin.ext e)
  dsimp only [span] at hi hj
  rw [←start D C V i] at hi
  rw [←start D C V j] at hj
  change 0<forward (value D C V (prev i)) (value D C V i) at hi
  change 0<forward (value D C V (prev j)) (value D C V j) at hj
  let a:=(value D C V (prev i)).val
  let b:=(value D C V i).val
  let c:=(value D C V (prev j)).val
  let d:=(value D C V j).val
  have ht : (a≤b ∧ b≤c ∧ c≤d) ∨ (c≤d ∧ d≤a ∧ a≤b) ∨
      (b≤c ∧ c≤d ∧ d≤a) ∨ (d≤a ∧ a≤b ∧ b≤c) := by
    by_cases x : i.val = 0
    · have y : j.val ≠ 0 := by omega
      rw [ite_eq_left x] at pi
      rw [ite_eq_right y] at pj
      exact Or.inr (Or.inr (Or.inl ⟨mono (by omega), mono (by omega), mono (by omega)⟩))
    rw [ite_eq_right x] at pi
    by_cases y : j.val = 0
    · rw [ite_eq_left y] at pj
      exact Or.inr (Or.inr (Or.inr ⟨mono (by omega), mono (by omega), mono (by omega)⟩))
    rw [ite_eq_right y] at pj
    by_cases z : i.val < j.val
    · exact Or.inl ⟨mono (by omega), mono (by omega), mono (by omega)⟩
    · exact Or.inr (Or.inl ⟨mono (by omega), mono (by omega), mono (by omega)⟩)
  simp only [advance D hb] at hi hj ⊢
  change 0 < (if a ≤ b then b-a else 15-a+b) at hi
  change 0 < (if c ≤ d then d-c else 15-c+d) at hj
  change a < 15 at bpi
  change b < 15 at bi
  change c < 15 at bpj
  change d < 15 at bj
  change (if a ≤ b then b-a else 15-a+b) ≤ (if a ≤ c then c-a else 15-a+c) ∧
    (if a ≤ c then c-a else 15-a+c) + (if c ≤ d then d-c else 15-c+d) ≤ 15
  rcases ht with h | h | h | h <;> obtain ⟨l,m,r⟩ := h <;> split_ifs at hi hj ⊢ <;> omega

def Adjacent (s t : Fin C.rim.size) : Prop :=
  guard D C s=guard D C (previous C.rim t) ∨ guard D C (previous C.rim s)=guard D C t

structure Facts : Prop where
  union_bound : ∀ s t,(block D C s∪block D C t).card≤8
  single_four : ∀ s t,span D C s=4 → span D C t=4 → s=t
  neighboring_three : ∀ s t,span D C s=4 → span D C t=3 → Adjacent D C s t
 
include H in
theorem actual (hr : R≤comparisonRadius) (hb : D.B=15) : Facts D C := by
  obtain ⟨V⟩:=DiskCovering.N24.Lower.B15.GuardRuns.cut D C H hr hb
  have exclusions (i j : Fin 8) (ij : i≠j) (four : span D C (V.site i)=4)
      (pos : 0<span D C (V.site j)) :
      span D C (V.site j)≠4 ∧ (span D C (V.site j)=3 → Adjacent D C (V.site i) (V.site j)) := by
    let a:=guard D C (previous C.rim (V.site i))
    let c:=guard D C (previous C.rim (V.site j))
    let d:=forward a c
    have ab : forward a (guard D C (V.site i))=4 := four
    have gap:=ordered D C hb V ij (by omega) pos
    simp only [start] at gap
    change span D C (V.site i)≤d ∧ d+span D C (V.site j)≤15 at gap
    rw [four] at gap
    have size := two_sites D C H hr hb (V.site i) (V.site j)
    change (chunk D a (span D C (V.site i)) ∪ chunk D c (span D C (V.site j))).card≤8 at size
    rw [transfer D hb,four] at size
    have lim : d<15 := by omega
    have cert := intervals ⟨d, lim⟩
    change (4 ≤ d → d+4 ≤ 15 → 8 < (interval15 0 4 ∪ interval15 d 4).card) ∧
      (4 < d → d+3 < 15 → 8 < (interval15 0 4 ∪ interval15 d 3).card) at cert
    constructor
    · intro eq
      rw [eq] at size
      have upper : d + 4 ≤ 15 := by rw [eq] at gap; exact gap.2
      exact (cert.1 gap.1 upper).not_ge size
    · intro three
      rw [three] at size
      by_contra absent
      have ne:=not_or.mp absent
      have bounds (v : Fin D.B) : v.val<15 := hb ▸ v.isLt
      have left : 4<d := by
        by_contra! le
        apply ne.1
        have eq : forward a c=forward a (guard D C (V.site i)) := by change d=_;omega
        exact (run_forward D a _).symm.trans
          ((congrArg (run D a) eq.symm).trans (run_forward D a _))
      have right : d+3<15 := by
        by_contra! le
        apply ne.2
        apply Fin.ext
        let e:=guard D C (V.site j)
        have cd : forward c e=3 := three
        have ba:=bounds a
        have bc:=bounds c
        have be:=bounds e
        have sum : forward a c+forward c e=15 := by change d+_=15;omega
        change a.val=e.val
        simp only [advance D hb] at sum
        split_ifs at sum <;> omega
      exact (cert.2 left right).not_ge size
  refine ⟨two_sites D C H hr hb,?_,?_⟩
  · intro s t a b
    obtain ⟨i,rfl⟩:=V.site.surjective s
    obtain ⟨j,rfl⟩:=V.site.surjective t
    by_contra ne
    exact (exclusions i j (fun eq=>ne (congrArg V.site eq)) a (by omega)).1 b
  · intro s t a b
    obtain ⟨i,rfl⟩:=V.site.surjective s
    obtain ⟨j,rfl⟩:=V.site.surjective t
    exact (exclusions i j (fun eq=>by subst j;omega) a (by omega)).2 b

end
end DiskCovering.N24.Lower.B15.FanFootprints

