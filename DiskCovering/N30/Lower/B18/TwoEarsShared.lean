module

public import DiskCovering.N30.Lower.B18.TwoEarsEndpointLedger

@[expose] public section

namespace DiskCovering.N30.Lower.B18.TwoEars.Endpoints
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_sq)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B18.OriginalEars
open B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi
open scoped Classical BigOperators
noncomputable section

private theorem small_credit {s : ℝ} (h : (3.76:ℝ)^2<s) : credit thresholds s≤0.028:=by
  have below (b : ℝ) (hb : b≤(3.76:ℝ)^2) : ¬s≤b:=not_le.mpr (lt_of_le_of_lt hb h)
  simp only [credit,thresholds,Rat.cast_ofScientific]
  rw [ite_eq_right (below ((3.61:ℝ)^2) (by norm_num)),
    ite_eq_right (below ((3.64:ℝ)^2) (by norm_num)),
    ite_eq_right (below ((3.67:ℝ)^2) (by norm_num)),
    ite_eq_right (below ((3.70:ℝ)^2) (by norm_num)),
    ite_eq_right (below ((3.73:ℝ)^2) (by norm_num)),
    ite_eq_right (below ((3.76:ℝ)^2) (by norm_num))]
  split <;> norm_num

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem ten_shared (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (size : P.size=10)
    {x y : Fin M.diagram.m} (xy : x≠y) (deep : deepSites M.diagram.center={x,y})
    {span : MixedSpan M.diagram} (A : TwoCuts M.diagram span) :
    let D:=M.diagram
    ∃ z : Fin D.B,((N D (N D A.i)=A.j ∧ z=A.j) ∨ (N D (N D A.j)=A.i ∧ z=A.i)) ∧
      common D A.i A.j={z} ∧ 0.048≤value D z ∧ (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)*length (D.center (O D z))≤3.76:=by
  let D:=M.diagram
  let F:=layer D (Q D) 3
  let G:=layer D (Q D) 2
  let S:=layer D (Q D) 1
  let O₀:=layer D (Q D) 0
  let v:=value D
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have count:=(ten_shape M P hm hb two whole size xy deep).2.2.1
  have cap:=core_limit M P hm hb whole size count
  change (∑ f∈F,area f upperRadius)+(∑ f∈G,collarDue D f)≤23.632 at cap
  simp only [collarDue,Finset.sum_sub_distrib,←Finset.mul_sum] at cap
  have lower:=boundary D A hb hU
  change 19*Real.pi-14*2.3245-2*3.28-2*(∑t∈common D A.i A.j,v t)+(∑f∈S,H D f)+
      (∑f∈O₀,area f upperRadius)≤_ at lower
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have soo:=Finset.sum_le_sum (s:=S) (fun f hf=>one_face D (1/2) ur hU.le hf)
  change (∑f∈S,(area f upperRadius+(1/2)*sector D (Q D) f))≤∑f∈S,H D f at soo
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at soo
  have land:=layers D (fun f=>area f upperRadius)
  change (∑ f∈O₀,area f upperRadius)+(∑ f∈S,area f upperRadius)+(∑ f∈G,area f upperRadius)+
    (∑ f∈F,area f upperRadius)=_ at land
  have turn:=flux M P whole
  dsimp only at turn
  rw [whole] at turn
  change (∑ f∈S,sector D (Q D) f)-(∑ f∈G,sector D (Finset.univ\Q D) f)=2*Real.pi at turn
  have must : 0.048≤∑t∈common D A.i A.j,v t:=by linarith only [cap,lower,soo,land,turn,Real.pi_gt_d6]
  have rsmall (t : Fin D.B) (credit0 : 0.048≤v t) : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)*length (D.center (O D t))≤3.76:=by
    by_contra! big
    have square:=sq_lt_sq' (show -((Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)*length (D.center (O D t)))<(3.76:ℝ) by linarith only [big]) big
    rw [mul_pow,length_sq] at square
    have val : v t≤0.028:=small_credit square
    linarith only [val,credit0]
  rcases intersections D A hb with empty|⟨touch,single⟩|⟨touch,single⟩
  · rw [empty,Finset.sum_empty] at must
    norm_num at must
  · rw [single,Finset.sum_singleton] at must
    exact ⟨A.j,Or.inl ⟨touch,rfl⟩,single,must,rsmall _ must⟩
  · rw [single,Finset.sum_singleton] at must
    exact ⟨A.i,Or.inr ⟨touch,rfl⟩,single,must,rsmall _ must⟩

end
end DiskCovering.N30.Lower.B18.TwoEars.Endpoints
