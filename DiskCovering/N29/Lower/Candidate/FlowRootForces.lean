module

public import DiskCovering.N29.Lower.Candidate.FlowRootSiteBalance
public import DiskCovering.N29.Lower.Candidate.FlowRootResponse
meta import DiskCovering.N29.Lower.Candidate.FlowRootSiteBalance
meta import DiskCovering.N29.Lower.Candidate.FlowRootResponse

@[expose] public section

/-! The virtual work derived from the KKT slice is transferred to the actual
106 labelled rods and the 70 physical nodes. -/
namespace DiskCovering.N29.Lower.Candidate.FlowRoot
open Geometry.Basic (cross dot sqNorm vsmul vsub)
open Energy.Graph (divergence force_work_identity weightedForce)
open Root Upper.Root Root.Contraction.Jets DiskCovering.N29.Lower.Candidate.FlowRootData DiskCovering.N29.Lower.Candidate.FlowVariance
open scoped BigOperators

def role (e : Edge) := (contactId e,corner e)
def validRole (u : Fin 41 × Fin 3) : Bool :=
  match contact u.1 with
  | .triangle _ _ _ => true
  | .seam _ _ => decide (u.2.val<2)
def standardCoeffs (c : Contact) (i : Fin 3) : Int × Int × Int :=
  match c with
  | .triangle _ _ _ => ![(0,1,0),(0,0,1),(1,-1,-1)] i
  | .seam _ _ => ![(0,1,0),(1,-1,0),(0,0,0)] i

theorem force_roles : Function.Injective role ∧ Finset.univ.image role=Finset.univ.filter (fun u => validRole u = true) ∧
    ∀ e,splitCoeffs e=standardCoeffs (contact (contactId e)) (corner e) := by native_decide

noncomputable section

private theorem coeffval (c : Int) (v : JetExpr) (z : State) : (coeff c v).val z=(c:ℝ)*v.val z := by
  by_cases h : c=0
  · simp [h,coeff,val_nat]
  · by_cases h' : c=1
    · simp [h',coeff]
    · simp [coeff,h,h',val_mul,Expr.val]

private def uv (p : Sites) (c : Contact) : Point :=
  let q := witnessAt p c
  match c with
  | .triangle a b d =>
    let den := cross (vsub (p b) (p a)) (vsub (p d) (p a))
    (cross (vsub (p b) q) (vsub (p d) q)/den,cross (vsub (p d) q) (vsub (p a) q)/den)
  | .seam a b =>
    let x := cross q (p a)
    let y := cross q (p b)
    (-y/(x-y),0)

private theorem uv_exact (f : Fin 41) : ptVal (reaction f) exactRoot=uv centers (contact f) := by
  cases h : contact f with
  | triangle a b d =>
    apply Prod.ext <;> simp only [reaction,h,ptVal,uv] <;>
      simp only [val_div,val_area,ptVal_sub,ptVal_site,witness_at,h,centers]
  | seam a b =>
    apply Prod.ext <;> simp only [reaction,h,ptVal,uv] <;>
      simp only [val_div,val_sub,val_area,ptVal_site,witness_at,h,centers,val_nat,Nat.cast_zero]; simp [Expr.val, val_area, ptVal_site, witness_at, h]

private def combine (t : Int × Int × Int) (w : Point) : ℝ :=
  (t.1:ℝ)+(t.2.1:ℝ)*w.1+(t.2.2:ℝ)*w.2

private theorem combine_beta (c : Contact) (j : Fin 3) :
    combine (standardCoeffs c j) (uv centers c)=beta centers c j := by
  cases c <;> fin_cases j <;> norm_num [standardCoeffs,uv,beta,combine] <;> ring

theorem mass_role (e : Edge) : mass e=contactMass (contactId e)*beta centers (contact (contactId e)) (corner e) := by
  have h (f : Fin 41) : (lambdaExpr f).val exactRoot=contactMass f := by
    simp [lambdaExpr,contactMass,val_div,Expr.val]
  have split : (splitExpr e).val exactRoot=
      combine (splitCoeffs e) (ptVal (reaction (contactId e)) exactRoot) := by
    simp only [splitExpr,combine,ptVal,Expr.plus_val,coeffval,Expr.val,Rat.cast_intCast]
  simp only [mass,massExpr,val_mul,h,split,uv_exact,force_roles.2.2,combine_beta]

private theorem sum_roles (G : Fin 41 → Fin 3 → ℝ)
    (hz : ∀ f j,validRole (f,j)=false → G f j=0) :
    ∑ e,G (contactId e) (corner e) = ∑ f,∑ j,G f j := by
  let H : Fin 41 × Fin 3 → ℝ := fun u => G u.1 u.2
  change (∑ e,H (role e)) = _
  rw [← Finset.sum_image (fun _ _ _ _ h => force_roles.1 h),force_roles.2.1,Finset.sum_filter]
  have he (x : Fin 41 × Fin 3) : (if validRole x then H x else 0)=H x := by
    cases hb : validRole x with
    | true => simp
    | false => simpa [hb,H] using (hz x.1 x.2 hb).symm
  simp_rw [he]
  exact Fintype.sum_prod_type _

private theorem beta_invalid (f : Fin 41) (j : Fin 3) (h : validRole (f,j)=false) :
    beta centers (contact f) j=0 := by
  cases hc : contact f <;> fin_cases j <;> simp [validRole,hc] at h; simp [beta]

def nodeNet (p : Node → Point) := divergence (fun e => (edge e).1) (fun e => (edge e).2) (weightedForce edge mass p)

theorem root_nodal_work (v : Node → Point)
    (tangent : ∀ i : Anchor,dot (Upper.anchor exactRoot i) (v ⟨53+i.val,by omega⟩)=0) :
    (∑ i,dot (nodeNet rootNodes i) (v i))=0 := by
  let force (f : Fin 41) (j : Fin 3) := vsub (centers (localSite (contact f) j)) (witnessAt centers (contact f))
  let tailV := fun i : Fin 29 => v (centreNode i)
  let term (f : Fin 41) (j : Fin 3) := contactMass f *
    (beta centers (contact f) j*(dot (force f j) (tailV (localSite (contact f) j))-
                                  dot (force f j) (v (surface f))))
  have root_term (e : Edge) : dot (weightedForce edge mass rootNodes e)
      (vsub (v (edge e).1) (v (edge e).2)) = term (contactId e) (corner e) := by
    unfold weightedForce
    rw [node_start, node_finish, critical_labels.1 e, mass_role]
    change dot (vsmul _ (vsub (centers (site e)) _)) (vsub (v (centreNode (site e))) _) = _
    have hl : site e=localSite (contact (contactId e)) (corner e) := critical_labels.2.2.1 e
    rw [hl]; dsimp [term,force,tailV,vsmul,dot,vsub]; ring
  have cancel (f : Fin 41) : dot (endForce centers (contact f)) (v (surface f))=0 := by
    by_cases hf : f.val<24
    · obtain ⟨a,b,d,h⟩ := critical_labels.2.2.2.1 (⟨f.val,hf⟩ : Fin 24)
      change contact f=.triangle a b d at h
      rw [h,end_free _ _ _ _ (h ▸ root_regular f)]
      simp [dot]
    · let i : Anchor := ⟨f.val-24,by omega⟩
      have he : f=⟨24+i.val,by omega⟩ := Fin.ext (by dsimp [i]; omega)
      have c := critical_labels.2.2.2.2 i
      rw [← he] at c
      let q := Upper.anchor exactRoot i
      let w := endForce centers (contact f)
      have hr := root_regular f
      rw [c] at hr
      have hx : cross q w=0 := by
        dsimp [w];rw [c];exact end_radial _ _ _ hr
      have hu : sqNorm q=1 := (Upper.anchor_incidence exactRoot_spec.1 exactRoot_spec.2 i).1
      have hn : surface f=⟨53+i.val,by omega⟩ := by
        apply Fin.ext
        change 29 + f.val = 53 + i.val
        have hi := congrArg Fin.val he
        change f.val = 24 + i.val at hi
        omega
      have hy : dot q (v (surface f))=0 := by rw [hn]; exact tangent i
      have id : sqNorm q*dot w (v (surface f))=dot q w*dot q (v (surface f))+cross q w*cross q (v (surface f)) := by
        dsimp [sqNorm,dot,cross]; ring
      simpa only [hu,hy,hx,one_mul,zero_mul,mul_zero,add_zero] using id
  have byface (f : Fin 41) : (∑ j,term f j)=contactMass f*pointWork centers tailV (contact f) := by
    have ep : (∑ j,beta centers (contact f) j*dot (force f j) (v (surface f)))=0 := by
      rw [← cancel f]
      dsimp [endForce,force,dot]
      simp only [Finset.sum_mul,← Finset.sum_add_distrib,mul_add,mul_assoc]
    unfold term; rw [← Finset.mul_sum]
    simp only [mul_sub,Finset.sum_sub_distrib,ep,sub_zero]; rfl
  rw [nodeNet]
  rw [force_work_identity]
  simp_rw [root_term]
  rw [sum_roles term (fun f j h => by dsimp [term]; rw [beta_invalid f j h]; ring)]
  simp_rw [byface]
  exact work_zero tailV

theorem root_free_balance (v : Node) (hv : v ∉ DiskCovering.N29.Lower.Candidate.FlowVariance.anchors) : nodeNet rootNodes v=(0,0) := by
  have ne (i : Anchor) : (⟨53+i.val,by omega⟩:Node)≠v := by
    intro eq; apply hv
    rw [← eq]; simp [DiskCovering.N29.Lower.Candidate.FlowVariance.anchors]
  let atNode (p : Point) (i : Node) : Point := if i = v then p else (0, 0)
  have h (p : Point) := root_nodal_work (atNode p) (fun i => by simp [atNode, ne i, dot])
  have one (p : Point) : dot (nodeNet rootNodes v) p=0 := by
    have he (i : Node) : dot (nodeNet rootNodes i) (atNode p i) =
        if i=v then dot (nodeNet rootNodes v) p else 0 := by
      by_cases eq : i=v <;> simp [atNode,eq,dot]
    simpa only [he,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using h p
  apply Prod.ext
  · simpa [dot] using one (1,0)
  · simpa [dot] using one (0,1)

end
end DiskCovering.N29.Lower.Candidate.FlowRoot
