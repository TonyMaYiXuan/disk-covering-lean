module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Five.Physical
public import DiskCovering.N30.Lower.Combinatorics.CappedSimplex

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.Capped
open TwoFan.Prices.Radial TwoFan.Radial.Prices DiskCovering.N30.Lower.Classification.EighteenFan.Five
open scoped Classical BigOperators
noncomputable section

def fraction (r : Role):ℚ:=if r=0 then 3/4 else 153/200

private theorem foot_weight {g a : I→ℝ} {r : Role} (uniform : ∀i,g i≤0.794)
    (G : ∀i,g i≤0.794-1.03*((a (group r i))^2+(a (group r (finRotate 9 i)))^2)) (i : I) :
    1.18*((a (group r i))^2+(a (group r (finRotate 9 i)))^2)≤weights g i:=by
  let sq:=(a (group r i))^2+(a (group r (finRotate 9 i)))^2
  have rad : 0≤sq:=add_nonneg (sq_nonneg _) (sq_nonneg _)
  have den : 0<(span:ℝ):=by norm_num [span,H]
  have unit : 0<2*Real.pi:=by positivity
  have id : weights g i*((span:ℝ)*(2*Real.pi))=(H:ℝ)*(2*Real.pi)-g i:=by
    unfold weights Energy.Analytic.GapSimplex.coordinate
    field_simp [den.ne',Real.pi_ne_zero]
  have maxDen : (span:ℝ)*(2*Real.pi)≤0.866:=by norm_num [span,H];linarith only [Real.pi_lt_d6]
  have h : 0.794≤(H:ℝ)*(2*Real.pi):=by norm_num [H];linarith only [Real.pi_gt_d6]
  have cone:=mul_le_mul_of_nonneg_left maxDen (positive uniform i)
  have price:=G i
  change g i≤0.794-1.03*sq at price
  change 1.18*sq≤weights g i
  linarith only [price,h,id,cone,rad]

def missing (r : Role) (j : I):Finset I:=if r=0 then {j} else {j,repeated r}

theorem upper {g t : I→ℝ} (S : RoleData g t) (uniform : ∀i,g i≤0.794) (turn : ∑i,g i=2*Real.pi) (j : I) :
    residualWeight S.role g j≤(fraction S.role:ℝ):=by
  let r:=S.role;let a:=S.amount
  let q:=fun i=>a (group r i)
  let L:=missing r j
  let T:=(Finset.univ:Finset I)\L
  let v:=fun i=>q i+q (finRotate 9 i)
  let s:=fun i=>(q i)^2+(q (finRotate 9 i))^2
  let w:=residualWeight r g
  have good (i : I) : 0≤w i:=weight_nonneg r S.gaps uniform i
  have q0 (i : I) : 0≤q i:=(S.range _).1
  have groupActive : ∀r : Role,∀i : I,group r i≠i → i∉active r:=by decide +kernel
  have totalA : (supply r:ℝ)≤∑i,q i:=S.budget.trans (Finset.sum_le_sum (fun i _=>by
    by_cases h:group r i=i
    · simp [q,h,a]
    · change a i≤q i
      rw [show a i=0 from S.inactive i (groupActive r i h)]
      exact q0 i))
  have vAll : (∑i,v i)=2*(∑i,q i):=by
    simp only [v,Finset.sum_add_distrib,Equiv.sum_comp (finRotate 9) q,two_mul]
  have lost:=Finset.sum_le_sum (s:=L) (fun i _=>(show v i≤0.439612 by
    dsimp only [v,q];linarith only [(S.range (group r i)).2,(S.range (group r (finRotate 9 i))).2]))
  simp only [Finset.sum_const,nsmul_eq_mul] at lost
  have sumV:=Finset.sum_sdiff (Finset.subset_univ L) (f:=v)
  change (∑i∈T,v i)+(∑i∈L,v i)=∑i,v i at sumV
  rw [vAll] at sumV
  have lostCount : L.card ≤ if r=0 then 1 else 2:=
    (show ∀r : Role,∀j : I,(missing r j).card ≤ if r=0 then 1 else 2 by decide +kernel) r j
  have Tle : T.card≤8:=by
    have pos : 0<L.card:=Finset.card_pos.mpr ⟨j,by by_cases eq:r=0 <;> simp [L,missing,eq]⟩
    dsimp only [T];rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin];omega
  have cone:=Finset.sum_le_sum (s:=T) (fun i _=>foot_weight uniform S.aperture_gap i)
  change (∑i∈T,1.18*s i)≤∑i∈T,weights g i at cone
  rw [←Finset.mul_sum] at cone
  have no (i : I) (hi : i∈T) : (cut r i:ℝ)=0:=by
    have off:=(Finset.mem_sdiff.mp hi).2
    by_cases hr:r=0
    · simp [cut,beta,hr]
    · have ne : i≠repeated r:=fun h=>off (by simp [L,missing,hr,h])
      simp [cut,ne]
  have cleared (i : I) (hi : i∈T) : weights g i=(1-(beta r:ℝ))*w i:=by
    dsimp only [w,residualWeight];rw [no i hi,sub_zero]
    field_simp [sub_ne_zero.mpr (beta_lt r).ne']
  rw [Finset.sum_congr rfl cleared,←Finset.mul_sum] at cone
  have sub : T⊆Finset.univ.erase j:=by
    intro i hi;apply Finset.mem_erase.mpr
    refine ⟨fun eq=>(Finset.mem_sdiff.mp hi).2 ?_,Finset.mem_univ _⟩
    subst i;by_cases hr:r=0 <;> simp [L,missing,hr]
  have bound:=Finset.sum_le_sum_of_subset_of_nonneg (f:=w) sub (fun i _ _=>good i)
  have mass:=Finset.sum_erase_add (Finset.univ:Finset I) w (Finset.mem_univ j)
  rw [show (∑i,w i)=1 from weight_sum r turn] at mass
  have main : 1.18*(∑i∈T,s i)≤(1-(beta r:ℝ))*(1-w j):=cone.trans
    (mul_le_mul_of_nonneg_left (by linarith only [bound,mass]) (sub_nonneg.mpr (beta_lt r).le))
  have tang (a : ℝ) : 2*a*(∑i∈T,v i)-(T.card:ℝ)*(2*a^2)≤∑i∈T,s i:=by
    have each (i : I) : 2*a*v i-2*a^2≤s i:=by
      dsimp only [v,s];linarith only [sq_nonneg (q i-a),sq_nonneg (q (finRotate 9 i)-a)]
    have sum:=Finset.sum_le_sum (s:=T) (fun i _=>each i)
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at sum
    linarith only [sum]
  have eight : (T.card:ℝ)≤8:=by exact_mod_cast Tle
  change w j≤(fraction r:ℝ)
  by_cases hr:r=0
  · simp only [ite_eq_left hr] at lostCount
    have N : (L.card:ℝ)≤1:=by exact_mod_cast lostCount
    norm_num [supply,beta,fraction,hr] at main totalA ⊢
    linarith only [tang 0.1,sumV,totalA,lost,N,eight,main]
  · let u:=repeated r
    have dup : next u≠u:=(show ∀i : I,next i≠i by decide +kernel) u
    have flip : finRotate 9 u=next u:=(show ∀i : I,finRotate 9 i=next i by decide +kernel) u
    have off : next u∉active r:=
      (show ∀r : Role,r≠0 → next (repeated r)∉active r by decide +kernel) r hr
    have copied (i : I) : q i=a i+(if i=next u then a u else 0):=by
      by_cases h:i=next u
      · subst i
        rw [show a (next u)=0 from S.inactive _ off]
        simp [q,group,hr,u]
      · simp [q,group,hr,u,h]
    have sqSum : (∑i,q i)=(∑i,a i)+a u:=by simp only [copied,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    have atU : v u=2*a u:=by
      have h0 : a (next u)=0:=S.inactive _ off
      have q1 : q u=a u:=by simp [copied,dup.symm]
      have q2 : q (next u)=a u:=by simp [copied,h0]
      dsimp only [v];rw [flip,q1,q2,two_mul]
    have lu : v j≤0.439612:=by dsimp only [v,q];linarith only [(S.range (group r j)).2,(S.range (group r (finRotate 9 j))).2]
    have supplyA : 0.943532≤∑i,a i:=by have v0:=S.budget;change (supply r:ℝ)≤∑i,a i at v0;simpa only [supply,ite_eq_right hr,Rat.cast_ofScientific] using v0
    rw [sqSum] at sumV
    norm_num [beta,fraction,hr] at main ⊢
    by_cases same:j=u
    · subst j
      have names : L={u}:=by simp [L,missing,hr,u]
      rw [names,Finset.sum_singleton,atU] at sumV
      linarith only [tang 0.1,sumV,supplyA,eight,main]
    · have names : L={j,u}:=by simp [L,missing,hr,u]
      have seven : T.card=7:=by
        dsimp only [T]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),names,Finset.card_pair same,
          Finset.card_univ,Fintype.card_fin]
      rw [names,Finset.sum_pair same,atU] at sumV
      have eq : (T.card:ℝ)=7:=by exact_mod_cast seven
      linarith only [tang 0.103,sumV,supplyA,lu,eq,main]

end
end DiskCovering.N30.Lower.Classification.EighteenFan.Capped
