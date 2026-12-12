module

public import DiskCovering.N29.Lower.Candidate.FlowRootGeometry
public import DiskCovering.Energy.Graph.Stationarity

@[expose] public section

/-! Critical-value differentiation on unconstrained physical site velocities.
Only transversality at the given placement is needed. Free witnesses cancel by
their barycentric equation. At a seam, the two forces have zero tangential part. -/
namespace DiskCovering.N29.Lower.Candidate.FlowRoot
open Geometry.Basic (circumcenter cross dot sqNorm)
open Upper.Root Root Filter Set
open scoped BigOperators Topology
noncomputable section

def beta (p : Sites) (c : Contact) : Fin 3 → ℝ :=
  let q := witnessAt p c
  match c with
  | .triangle a b d =>
    let den := cross (Geometry.Basic.vsub (p b) (p a)) (Geometry.Basic.vsub (p d) (p a))
    let u := cross (Geometry.Basic.vsub (p b) q) (Geometry.Basic.vsub (p d) q)/den
    let v := cross (Geometry.Basic.vsub (p d) q) (Geometry.Basic.vsub (p a) q)/den
    ![u,v,1-u-v]
  | .seam a b =>
    let x := cross q (p a)
    let y := cross q (p b)
    let u := -y/(x-y)
    ![u,1-u,0]

theorem beta_sum (p : Sites) (c : Contact) : (∑ j,beta p c j)=1 := by
  cases c <;> simp [beta,Fin.sum_univ_succ]

def pointWork (p d : Sites) (c : Contact) : ℝ :=
  ∑ j, beta p c j*dot (Geometry.Basic.vsub (p (localSite c j)) (witnessAt p c)) (d (localSite c j))

def endForce (p : Sites) (c : Contact) : Point :=
  (∑ j, beta p c j*(Geometry.Basic.vsub (p (localSite c j)) (witnessAt p c)).1,
   ∑ j, beta p c j*(Geometry.Basic.vsub (p (localSite c j)) (witnessAt p c)).2)

private theorem tri_cancel (a b d q : Point) (hn : cross (Geometry.Basic.vsub b a) (Geometry.Basic.vsub d a)≠0) :
    let den := cross (Geometry.Basic.vsub b a) (Geometry.Basic.vsub d a)
    let u := cross (Geometry.Basic.vsub b q) (Geometry.Basic.vsub d q)/den
    let v := cross (Geometry.Basic.vsub d q) (Geometry.Basic.vsub a q)/den
    (u*(a.1-q.1)+v*(b.1-q.1)+(1-u-v)*(d.1-q.1)=0) ∧
    (u*(a.2-q.2)+v*(b.2-q.2)+(1-u-v)*(d.2-q.2)=0) := by
  dsimp only
  constructor <;> field_simp [hn] <;> dsimp [cross,Geometry.Basic.vsub] <;> ring
theorem end_free (p : Sites) (a b d : Fin 29) (h : Regular p (.triangle a b d)) :
    endForce p (.triangle a b d)=(0,0) := by
  have H := tri_cancel (p a) (p b) (p d) (witnessAt p (.triangle a b d)) h
  apply Prod.ext
  · simpa [endForce,beta,localSite,Geometry.Basic.vsub,Fin.sum_univ_succ,add_assoc] using H.1
  · simpa [endForce,beta,localSite,Geometry.Basic.vsub,Fin.sum_univ_succ,add_assoc] using H.2
theorem end_radial (p : Sites) (a b : Fin 29) (h : Regular p (.seam a b)) :
    cross (witnessAt p (.seam a b)) (endForce p (.seam a b))=0 := by
  let q := witnessAt p (.seam a b)
  let u := -(cross q (p b))/(cross q (p a)-cross q (p b))
  have hz : cross q (p a)-cross q (p b) ≠ 0 := h.2.2
  have hu : u*cross q (p a)+(1-u)*cross q (p b)=0 := by dsimp [u]; field_simp [hz]; ring
  change cross q (endForce p (.seam a b))=0
  calc
    _ = u*cross q (p a)+(1-u)*cross q (p b) := by
      simp [q,u,endForce,beta,localSite,cross,Geometry.Basic.vsub,Fin.sum_univ_succ]; ring
    _ = _ := hu

def Admissible (p : Sites) : Contact → Prop
  | .triangle a b c => cross (Geometry.Basic.vsub (p b) (p a)) (Geometry.Basic.vsub (p c) (p a))≠0
  | .seam a b => 0<sqDist (p a) (p b) ∧
      0<sqDist (p a) (p b)-((sqNorm (p b)-sqNorm (p a))/2)*((sqNorm (p b)-sqNorm (p a))/2)

private theorem regular_admissible {p : Sites} {c : Contact} (h : Regular p c) : Admissible p c := by
  cases c with
  | triangle => exact h
  | seam => exact ⟨h.1,h.2.1⟩

private theorem distance_of_admissible (p : Sites) (c : Contact) (h : Admissible p c) (j : Fin 3) :
    sqDist (p (localSite c j)) (witnessAt p c)=contactAt p c := by
  cases c with
  | triangle a b d =>
    exact critical_distance p (.triangle a b d) (by simpa only [Regular, Admissible] using h) j
  | seam a b =>
    have he := Upper.outer_incidence (p a) (p b) h.1 h.2.le
    have sw (x y : Point) : sqDist x y=sqDist y x := by dsimp [sqDist]; ring
    rw [sw]
    by_cases eq : j=0
    · simpa [localSite,witnessAt,contactAt,eq] using he.2.1
    · simpa [localSite,witnessAt,contactAt,eq] using he.2.2

abbrev Motion := ℝ → Sites
private theorem admissible_near (p : Motion) (c : Contact) (h : Regular (p 0) c)
    (hp : ∀ i, ContinuousAt (p · i) 0) : ∀ᶠ t in 𝓝 0, Admissible (p t) c := by
  cases c with
  | triangle a b d =>
    have hc : ContinuousAt (fun t => cross (Geometry.Basic.vsub (p t b) (p t a)) (Geometry.Basic.vsub (p t d) (p t a))) 0 := by
      unfold cross Geometry.Basic.vsub; fun_prop (disch := solve_by_elim)
    exact hc.eventually_ne h
  | seam a b =>
    have hd : ContinuousAt (fun t => sqDist (p t a) (p t b)) 0 := by unfold sqDist; fun_prop (disch := solve_by_elim)
    have hr : ContinuousAt (fun t => sqDist (p t a) (p t b)-
        ((sqNorm (p t b)-sqNorm (p t a))/2)*((sqNorm (p t b)-sqNorm (p t a))/2)) 0 := by
      unfold sqNorm sqDist; fun_prop (disch := solve_by_elim)
    exact (hd.eventually <| lt_mem_nhds h.1).and (hr.eventually <| lt_mem_nhds h.2.1)

private theorem witness_diff (p : Motion) (c : Contact) (h : Regular (p 0) c)
    (hp : ∀ i, DifferentiableAt ℝ (p · i) 0) :
    DifferentiableAt ℝ (fun t => witnessAt (p t) c) 0 := by
  cases c with
  | triangle a b d =>
    have hn : 2*cross (Geometry.Basic.vsub (p 0 b) (p 0 a)) (Geometry.Basic.vsub (p 0 d) (p 0 a))≠0 := mul_ne_zero (by norm_num) h
    dsimp only [witnessAt,Geometry.Basic.circumcenter]
    apply DifferentiableAt.prodMk <;> apply DifferentiableAt.add <;> try fun_prop (disch := solve_by_elim)
    all_goals apply DifferentiableAt.div <;> first | exact hn | simp only [sqNorm, Geometry.Basic.vsub, cross]; fun_prop (disch := solve_by_elim)
  | seam a b =>
    have hd : sqDist (p 0 a) (p 0 b)≠0 := h.1.ne'
    have hr : sqDist (p 0 a) (p 0 b)-((sqNorm (p 0 b)-sqNorm (p 0 a))/2)*
        ((sqNorm (p 0 b)-sqNorm (p 0 a))/2)≠0 := h.2.1.ne'
    dsimp only [witnessAt,Upper.outerPoint]
    apply DifferentiableAt.prodMk <;> apply DifferentiableAt.div <;> try exact hd
    all_goals simp only [sqNorm, sqDist, Geometry.Basic.vsub] at hr ⊢; fun_prop (disch := solve_by_elim)

theorem contact_velocity (p : Motion) (d : Sites) (c : Contact) (h : Regular (p 0) c)
    (hx : ∀ i,HasDerivAt (fun t => (p t i).1) (d i).1 0)
    (hy : ∀ i,HasDerivAt (fun t => (p t i).2) (d i).2 0) :
    HasDerivAt (fun t => contactAt (p t) c) (2*pointWork (p 0) d c) 0 := by
  let q := fun t => witnessAt (p t) c
  let v := (deriv (fun t => (q t).1) 0,deriv (fun t => (q t).2) 0)
  have hp (i : Fin 29) : DifferentiableAt ℝ (p · i) 0 :=
    (hx i).differentiableAt.prodMk (hy i).differentiableAt
  have hq := witness_diff p c h hp
  have qx : HasDerivAt (fun t => (q t).1) v.1 0 := hq.fst.hasDerivAt
  have qy : HasDerivAt (fun t => (q t).2) v.2 0 := hq.snd.hasDerivAt
  have ha := admissible_near p c h (fun i => (hp i).continuousAt)
  let D := fun j => 2*dot (Geometry.Basic.vsub (p 0 (localSite c j)) (q 0)) (Geometry.Basic.vsub (d (localSite c j)) v)
  have derivatives (j : Fin 3) : HasDerivAt (fun t => contactAt (p t) c) (D j) 0 := by
    have hd := (((hx (localSite c j)).sub qx).pow 2).add (((hy (localSite c j)).sub qy).pow 2)
    have hd' : HasDerivAt (fun t => sqDist (p t (localSite c j)) (q t)) (D j) 0 := by
      convert hd using 1 <;> first | rfl | dsimp [D,Geometry.Basic.vsub,dot,sqDist]; ring
    exact hd'.congr_of_eventuallyEq (ha.mono fun t ht => (distance_of_admissible _ _ ht j).symm)
  have common (j : Fin 3) : D j=D 0 := (derivatives j).unique (derivatives 0)
  have work : dot (endForce (p 0) c) v=0 := by
    cases c with
    | triangle a b d => rw [end_free _ _ _ _ h]; simp [dot]
    | seam a b =>
      have hu : (fun t => sqNorm (q t)) =ᶠ[𝓝 0] (fun _ : ℝ => (1:ℝ)) :=
        ha.mono (fun t ht => (Upper.outer_incidence _ _ ht.1 ht.2.le).1)
      have hv : HasDerivAt (fun t => sqNorm (q t)) (2*dot (q 0) v) 0 := by
        convert (qx.pow 2).add (qy.pow 2) using 1 <;> first | rfl | dsimp [sqNorm,dot]; ring
      have hc := (hv.congr_of_eventuallyEq hu.symm).unique (hasDerivAt_const (0:ℝ) (1:ℝ))
      have t : dot (q 0) v=0 := by linarith
      let w := endForce (p 0) (.seam a b)
      have r : cross (q 0) w=0 := end_radial _ _ _ h
      have un : sqNorm (q 0)=1 := hu.eq_of_nhds
      have eq : sqNorm (q 0)*dot w v=dot (q 0) w*dot (q 0) v+cross (q 0) w*cross (q 0) v := by
        dsimp [sqNorm,dot,cross]; ring
      rwa [un,t,r,one_mul,mul_zero,zero_mul,add_zero] at eq
  have he : (∑ j,beta (p 0) c j*D j)=2*pointWork (p 0) d c-2*dot (endForce (p 0) c) v := by
    dsimp only [pointWork,D,endForce,dot,Geometry.Basic.vsub,q]; simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
  simp_rw [common] at he
  rw [← Finset.sum_mul,beta_sum,one_mul,work,mul_zero,sub_zero] at he
  rw [← he]; exact derivatives 0

end
end DiskCovering.N29.Lower.Candidate.FlowRoot
