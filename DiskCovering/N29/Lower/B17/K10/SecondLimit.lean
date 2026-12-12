module

public import DiskCovering.N29.Lower.B17.K10.SecondConvex
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (blend cross dot length length_nonneg length_sq sqNorm sqNorm_nonneg vsub)
open Geometry.Radial (sqDist_swap)
open Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SecondFrontier Filter Topology
open scoped BigOperators Classical
noncomputable section

theorem unique_time {u v : Point} {j t R : ℝ} (small : length u<R)
    (jp:0<j) (tp:0<t) (rj:length (blend j v u)=R) (rt:length (blend t v u)=R) : j=t:=by
  let a:=sqNorm (vsub v u)
  let b:=2*(dot u v-sqNorm u)
  have q (s:ℝ):length (blend s v u)^2=a*s^2+b*s+sqNorm u:=by
    rw [length_sq];dsimp [a,b,dot,vsub,sqNorm,blend];ring
  have atj:=q j;have att:=q t;rw [rj] at atj;rw [rt] at att
  have sr : sqNorm u<R^2:=by rw [←length_sq];exact (sq_lt_sq₀ (length_nonneg _) ((length_nonneg _).trans small.le)).mpr small
  have zero : (j-t)*(a*(j+t)+b)=0:=by nlinarith only [atj,att]
  rcases mul_eq_zero.mp zero with equal|sum
  · exact sub_eq_zero.mp equal
  · have non:0≤a:=sqNorm_nonneg _
    nlinarith only [sum,mul_eq_zero_of_left sum j,sr,atj,mul_nonneg (mul_nonneg non jp.le) tp.le]


variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {S : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {F : Frame D S} {C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}

theorem limit_cross (W : Winding F C) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) :
    ∀ i j,let g:=fun k=>cross (W.point k) (W.point (finRotate W.row.walk.length k))
      0≤g i*g j := by
  let R:=W.toRealized
  let J:=Fin R.row.walk.length
  let t:=finRotate R.row.walk.length
  let lo:=fun l : Nat=>boundary-1/((l:ℝ)+1)
  have lower (l) : max 1 (lo l)<boundary:=by
    apply max_lt (by norm_num [boundary]);dsimp only [lo];exact sub_lt_self _ (by positivity)
  choose s bounds regular packages using fun l=>approximate R M (lower l)
  let V : (l : Nat)→AtRadius R (s l):=fun l=>(packages l).some
  let e:=fun i : J=>R.row.walk.get i
  let u:=fun i : J=>F.center (coreFace C (e i).inner)
  let v:=fun i : J=>F.center (realizedFace C (e i).outer)
  let xp:=fun (z : J→ℝ) (i : J)=>blend (z i) (v i) (u i)
  choose tau inside hit using fun l (i : J)=>(V l).cut i
  have box (l) : tau l∈Set.Icc (0:J→ℝ) 1:=⟨fun i=>(inside l i).1.le,fun i=>(inside l i).2⟩
  obtain ⟨b,bmem,φ,mono,bconv⟩:=isCompact_Icc.tendsto_subseq box
  have continuousX (i : J) : Continuous (fun z:J→ℝ=>xp z i):=by unfold xp;fun_prop [blend]
  have xconv (i : J) : Tendsto (fun l=>(V (φ l)).point i) atTop (𝓝 (xp b i)):=by
    have c:=(continuousX i).continuousAt.tendsto.comp bconv
    exact c.congr (fun l=>(hit (φ l) i).1.symm)
  have sequence : Tendsto s atTop (𝓝 boundary):=by
    have left : Tendsto lo atTop (𝓝 boundary):=by
      simpa [lo] using (tendsto_const_nhds (x:=boundary)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le left tendsto_const_nhds
      (fun l=>(le_max_right 1 (lo l)).trans (bounds l).1.le) (fun l=>(bounds l).2.le)
  have dist (i : J) : length (xp b i)=boundary:=by
    have d : Continuous length:=by fun_prop [length,sqNorm]
    have a:=d.continuousAt.tendsto.comp (xconv i)
    have c:=sequence.comp mono.tendsto_atTop
    exact tendsto_nhds_unique a (c.congr fun l=>((V (φ l)).length_eq i).symm)
  have exactPoint (i : J) : xp b i=W.point i:=by
    obtain ⟨ξ,hm,ξeq,_⟩:=W.cut i
    have low : length (u i)<boundary:=(R.contact (e i) (List.get_mem ..)).1
    have pos : 0<b i:=by
      apply lt_of_le_of_ne (bmem.1 i);intro z
      have same:=dist i
      change length (blend (b i) (v i) (u i))=boundary at same
      rw [←z] at same
      exact low.ne (by simpa [blend] using same)
    have wr:=W.onCircle i
    rw [ξeq] at wr
    have id:=unique_time low pos hm.1 (dist i) wr
    dsimp only [xp];rw [id];exact ξeq.symm
  intro i j
  let g:=fun (z:J→ℝ) (i:J)=>cross (xp z i) (xp z (t i))
  have cont : Continuous fun z=>g z i*g z j:=by dsimp [g,xp];fun_prop [cross,blend]
  have pos (l) : 0≤g (tau l) i*g (tau l) j:=by
    have s1:= (le_max_left 1 (lo l)).trans_lt (bounds l).1
    have dir:=regular_order (V l) M s1 (fee M cap)
    have eq (k) : xp (tau l) k=(V l).point k:=(hit l k).1.symm
    dsimp only [g];simp_rw [eq]
    rcases dir with plus|minus
    · exact mul_nonneg (plus i) (plus j)
    · exact mul_nonneg_of_nonpos_of_nonpos (minus i) (minus j)
  have price : 0≤g b i*g b j:=ge_of_tendsto (cont.continuousAt.tendsto.comp bconv) (Filter.Eventually.of_forall fun l=>pos (φ l))
  dsimp only [g] at price;simp_rw [exactPoint] at price;exact price

theorem order (W : Winding F C) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) :
    ∀ i,0≤oriented W i := by
  let t:=finRotate W.row.walk.length
  let x:=W.point
  let g:=fun i=>cross (x i) (x (t i))
  let v:=fun i=>Geometry.Basic.SignedAngle.turn (x i) (x (t i))
  have zeros (i) (h:g i=0):v i=0:=by
    let z:=circleSites C (W.row.walk.get i).b
    obtain ⟨_,_,_,_,_,near⟩:=W.cut i
    obtain ⟨_,_,_,_,_,next⟩:=W.cut (t i)
    have lhs : sqDist z (x i)≤(1:ℝ)^2:=by
      rw [sqDist_swap,one_pow]
      exact (near (shellPoint C (W.row.walk.get i).b) (List.mem_cons.mpr (Or.inr List.mem_cons_self))).2.trans (fee M cap)
    have rhs : sqDist z (x (t i))≤(1:ℝ)^2:=by
      rw [sqDist_swap,one_pow];dsimp only [z];rw [W.next i]
      exact (next (shellPoint C (W.row.walk.get (t i)).a) List.mem_cons_self).2.trans (fee M cap)
    have far (j) : 1<length (x j):=by dsimp [x];rw [W.onCircle];norm_num [boundary]
    have anti:=Geometry.Basic.SignedAngle.turn_antisymm_of_common_witness zero_le_one (far i) (far (t i)) lhs rhs
    have rv : cross (x (t i)) (x i)=0:=by
      change cross (x i) (x (t i))=0 at h
      dsimp [cross] at h ⊢;linarith only [h]
    have eq : Geometry.Basic.SignedAngle.turn (x (t i)) (x i)=v i:=by
      change cross (x i) (x (t i))=0 at h
      simp [v,Geometry.Basic.SignedAngle.turn,Geometry.Basic.SignedAngle.value,rv,h,Geometry.Basic.VectorAngle.angle_symm (x (t i)) (x i)]
    rw [eq] at anti;change v i= -(v i) at anti;linarith only [anti]
  have nonneg (i) (h:0≤g i) : 0≤v i:=by
    change 0≤cross (x i) (x (t i)) at h
    simpa only [v,Geometry.Basic.SignedAngle.turn,Geometry.Basic.SignedAngle.value,ite_eq_left h,Geometry.Basic.VectorAngle.angle] using div_nonneg (Real.arccos_nonneg _) (by positivity : 0≤2*Real.pi)
  have nonpos (i) (h:g i≤0) : v i≤0:=by
    rcases h.lt_or_eq with neg|eq
    · change cross (x i) (x (t i))<0 at neg
      simpa only [v,Geometry.Basic.SignedAngle.turn,Geometry.Basic.SignedAngle.value,ite_eq_right (not_le.mpr neg),Geometry.Basic.VectorAngle.angle]
        using div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.arccos_nonneg _)) (by positivity : 0≤2*Real.pi)
    · rw [zeros i eq]
  have signs : (∀ i,0≤v i) ∨ (∀ i,v i≤0):=by
    by_cases hit : ∃ i,0<g i
    · obtain ⟨i,h⟩:=hit
      exact Or.inl fun j=>nonneg j (by
        have price:=limit_cross W M cap i j
        exact le_of_not_gt (fun neg=>price.not_gt (mul_neg_of_pos_of_neg h neg)))
    · exact Or.inr fun j=>nonpos j (le_of_not_gt fun pos=>hit ⟨j,pos⟩)
  have wrong (all : ∀ i,oriented W i≤0) : False:=by
    have z:=Finset.sum_nonpos (s:=Finset.univ) (fun i _=>all i)
    rw [show ∑ i,oriented W i=1 from W.turnSum] at z;norm_num at z
  rcases W.unitSign with hs|hs <;> rcases signs with plus|minus
  · exact fun i=>by simpa [oriented,hs,v,x,t] using plus i
  · exact (wrong fun i=>by simpa [oriented,hs,v,x,t] using minus i).elim
  · exact (wrong fun i=>by simpa [oriented,hs,v,x,t] using neg_nonpos.mpr (plus i)).elim
  · exact fun i=>by simpa [oriented,hs,v,x,t] using neg_nonneg.mpr (minus i)
end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas
