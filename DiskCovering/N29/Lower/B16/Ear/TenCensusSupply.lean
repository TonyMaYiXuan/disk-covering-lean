module

public import DiskCovering.N29.Lower.B16.Ear.TenRowPrice
public import DiskCovering.N29.Lower.B16.Ear.QuietPath
public import DiskCovering.N29.Lower.B16.Ear.QuietRadialSkew
public import DiskCovering.N29.Lower.B16.Ear.QuietRoot
public import DiskCovering.N29.Lower.B16.Ear.TenRowRoot

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply
open scoped BigOperators Classical
theorem member (r : Row) (K : Key r.closed r.p r.n r.w) : r∈rows r.closed := by
  have h:=K.faces;have sides:=K.shell;have order:=K.reversed
  have d0:=K.degree 0;have d1:=K.degree 1;have d2:=K.degree 2
  have w0:=K.pairs 0;have w1:=K.pairs 1;have w2:=K.pairs 2
  have sorted:=K.sorted
  simp [Row.p,Row.n,Row.w,Fin.sum_univ_succ] at h sides order d0 d1 d2 w0 w1 w2 sorted
  have two : flag r.closed≤1:=by cases r.closed <;> decide
  have id : 10-r.a-r.b-r.c-r.n0-r.n1=r.n2:=by omega
  have id' : 10-r.b-2*r.c-r.w0-r.w1=r.w2:=by omega
  have good : coreGood r.closed r.n0 r.n1 r.n2=true:=by
    apply decide_eq_true;exact ⟨order,sorted,d0.1,d0.2,d1.1,d1.2,d2.1,d2.2⟩
  unfold rows
  refine List.mem_flatMap.mpr ⟨r.a,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨r.b,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨r.c,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨r.n0,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨r.n1,List.mem_range.mpr (by omega),?_⟩
  dsimp only
  rw [id,ite_eq_left ⟨by omega,by omega,good⟩]
  refine List.mem_flatMap.mpr ⟨r.w0,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨r.w1,List.mem_range.mpr (by omega),?_⟩
  rw [id',ite_eq_left ⟨by omega,w2⟩];simp
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply
namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet.Grid
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed advance fromSlot ordered rimRow side toSlot η)
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open Geometry.Basic (cross length vsub)
open Exact.Interval B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot radii)
open DiskCovering.N29.Lower.Classification.TenInnerRadial (beta)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}

def getRole (P : ShellPatch (positiveOwners d) Q D.labels.1) (hb : (positiveOwners d).card=16) (i : Slot) (j : Fin 15):=decide (j∈quiet hb i P)
def corrected (P : ShellPatch (positiveOwners d) Q D.labels.1) (R : Compressed D hb i) (T : Orientation D.labels) (j : Fin 15) :=
  let x:=z D hb i j;let y:=z D hb i (j+1);let f:=rimRow D hb i R.w j
  cross x y/2-(area T d f+(η:ℝ)*innerAngle d f)-(h:ℝ)*correction R P j-
    ((totalRate-η:ℚ):ℝ)*advance D hb i j+(rebate:ℝ)*(weight (quiet hb i P) j+weight (quiet hb i P) (j+1))/2

theorem paid (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) : (minimum:ℝ)≤∑ k,corrected P R T k := by
  let u:=z D hb i;let v:=fun k=>length (u k);let δ:=advance D hb i;let role:=getRole P hb i
  choose radial hit using fun k:Fin 15=>cover (radii D hb M coarse cap (fromSlot i k))
  let state:=fun k:Fin 15=>(role k,radial k)
  have bitEq (k:Fin 15) : (bval (role k):ℝ)=weight (quiet hb i P) k:=by
    by_cases mem:k∈quiet hb i P <;> simp [role,getRole,bval,weight,mem]
  have each (k : Fin 15) : if k=0 then
      (minimum:ℝ)-line 7 (state k) (v k)-line 7 (state (k+1)) (v (k+1))≤corrected P R T k else
      ∀ s:Fin 7,line (s.val+1) (state k) (v k)-line s.val (state (k+1)) (v (k+1))≤corrected P R T k ∧
        line (s.val+1) (state (k+1)) (v (k+1))-line s.val (state k) (v k)≤corrected P R T k := by
    let b:=decide (k=0);let L:=length (vsub (u k) (u (k+1)));let f:=rimRow D hb i R.w k
    let χ:=left R k (0,0);let ψ:=right R k (0,0)
    obtain ⟨ρ,dp,r0,r1,θr,law,dist,A,flux⟩:=side M coarse cap one R T pos k
    have ord:=ordered M coarse cap one k
    have angle : Geometry.Basic.VectorAngle.angle (u k) (u (k+1))=δ k:=ord.2.1
    have grow : δ k≤beta B18.Classification.Eighteen.Chord.q (v k)+beta B18.Classification.Eighteen.Chord.q (v (k+1))+(DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.bonus b:ℝ):=by
      by_cases start:k=0 <;>
        simpa [b,DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.bonus,start,δ,v,u,z,DiskCovering.N29.Lower.Classification.OriginalArea.p,survivor,toSlot,B17.K11.Classification.SeventeenEleven.scaled,B18.Classification.Eighteen.Chord.q,
          DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q] using ord.2.2.2.1
    have loc : DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.Local (DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.bonus b) (v k) (v (k+1)) (δ k) L ρ (innerAngle d f) (area T d f):=
      ⟨ord.1,angle ▸ (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).2,grow,dp,r0,r1,θr,law,dist,A⟩
    obtain ⟨a,ia⟩:=B17.Classification.SeventeenThreeEars.cover (radii D hb M coarse cap (fromSlot i k))
    obtain ⟨c,ic⟩:=B17.Classification.SeventeenThreeEars.cover (radii D hb M coarse cap (toSlot i k))
    have max : ((DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar.Price.angles false).get a:ℝ)+((DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar.Price.angles false).get c:ℝ)≤45/100:=by
      have h₀ := (Rat.cast_le (K:=ℝ)).2 (DiskCovering.N29.Lower.B16.Classification.SixteenThreeOwner.Price.amounts a c).2.2.2.2
      push_cast at h₀
      exact h₀
    have feet:=add_le_add (DiskCovering.N29.Lower.B16.Classification.SixteenThreeOwner.Price.endpoint false ia) (DiskCovering.N29.Lower.B16.Classification.SixteenThreeOwner.Price.endpoint false ic)
    change beta B18.Classification.Eighteen.Chord.q (v k)+beta B18.Classification.Eighteen.Chord.q (v (k+1))≤_ at feet
    have bonus : (DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.bonus b:ℝ)≤45/100:=by cases b <;> norm_num [DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.bonus]
    have lim : Contains (⟨0,1⟩:Bounds) (δ k) := by
      have nn : 0≤δ k := ord.1
      refine ⟨?_,?_⟩
      · simpa only [Rat.cast_zero] using (show 0≤δ k from nn)
      · norm_num;linarith only [grow,feet,max,bonus]
    have mixed:=original_signed (R:=R) (P:=P) M coarse cap one T pos k h totalRate (by norm_num [h])
    have sk:=radial_skew (R:=R) M coarse cap one k
    have up : actual (role k) (role (k+1)) (v k) (v (k+1)) (δ k) L ((χ-ψ)/2)≤corrected P R T k:=by
      rw [actual_eq,bitEq k,bitEq (k+1)]
      change cross (u k) (u (k+1))=v k*v (k+1)*Real.sin (δ k) at flux
      change _≤cross (u k) (u (k+1))/2-(area T d f+(η:ℝ)*innerAngle d f)-(h:ℝ)*correction R P k-
        ((totalRate-η:ℚ):ℝ)*(δ k)+(rebate:ℝ)*(weight (quiet hb i P) k+weight (quiet hb i P) (k+1))/2
      push_cast;simp only [bitEq,←flux]
      exact add_le_add mixed le_rfl
    refine consume (jump:=b) (k:=64) (v:=v k) (w:=v (k+1)) (t:=δ k) (i:=state k) (j:=state (k+1)) ?_
      (hit k) (hit (k+1)) lim (all_edges b (state k) (state (k+1)))
    intro V W U sv sw st ck
    have paid:=cell_sound loc sk.1 sk.2.1 sv sw st ck
    by_cases start:k=0
    · rw [ite_eq_left start];exact (jump_bound sv sw (state k) (state (k+1))).trans (by simpa [test,b,start] using paid.trans up)
    · rw [ite_eq_right start];intro s
      have bs:=edge_bounds sv sw (state k) (state (k+1)) s
      have yes : (ordinaryFee (state k) (state (k+1)) V W:ℝ)≤corrected P R T k:=by simpa [test,b,start] using paid.trans up
      exact ⟨bs.1.trans yes,bs.2.trans yes⟩
  exact path (v:=v) (state:=state) (by simpa using each 0) (fun k hk=>by simpa [hk] using each k)
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet.Grid
namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}

def makeRow (tri : Bool) (p s w : Fin 3→ℕ) : Row:=⟨tri,p 0,p 1,p 2,s 0,s 1,s 2,w 0,w 1,w 2⟩
theorem source_values (tri : Bool) (p s w : Fin 3→ℕ) :
    let r:=makeRow tri p s w;r.p=p ∧ r.n=s ∧ r.w=w := by
  constructor
  · funext j;fin_cases j <;> rfl
  constructor <;> funext j <;> fin_cases j <;> rfl

def originalRow (H : Observed D Q hb P i R) (O : Ordered H) : Row :=
  makeRow (decide (adj H O.right O.left)) (fun k=>moment (count H) (pureSSS · k))
    (fun j=>solos H (orderedKey O j)) (fun j=>backed H (orderedKey O j))

theorem actual_remaining (A : Autonomous d m r D.labels Q) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r)
    (cap : r≤(Root.cap:ℝ)) (ten : P.size=10) (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i)
    (H : Observed D Q hb P i R) (O : Ordered H) : originalRow H O∈remainder := by
  let tri:=decide (adj H O.right O.left)
  let p:=fun k=>moment (count H) (pureSSS · k)
  let s:=fun j=>solos H (orderedKey O j);let w:=fun j=>backed H (orderedKey O j)
  let source:=originalRow H O
  obtain ⟨a,b,c⟩:=source_values tri p s w
  change source.p=p at a;change source.n=s at b;change source.w=w at c
  apply retained
  · apply member
    change Key tri source.p source.n source.w
    rw [a,b,c];exact physicalKey ten H O
  · apply decide_eq_true;intro W
    change (24264/1000:ℚ)<rowPrice tri source.p source.n source.w W
    rw [a,b,c,←actual_price ten H O W]
    exact survives A M coarse cap ten one H _
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply
namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet.Grid
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed advance angle_total demand identity rimRow η)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open Geometry.Basic (cross)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}

theorem source_floor (A : Autonomous d m r D.labels Q) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r)
    (cap : r≤(Root.cap:ℝ)) (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i) (H : Observed D Q hb P i R)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) : (2465999357/100000000:ℝ)≤demand R T := by
  let U:=quiet hb i P;let g:=weight U;let δ:=advance D hb i
  let a:=fun k=>cross (z D hb i k) (z D hb i (k+1))/2-(area T d (rimRow D hb i R.w k)+(η:ℝ)*innerAngle d (rimRow D hb i R.w k))
  have id:=identity A M coarse cap one H T (-(h:ℝ))
  change (∑ k:Fin 15,(a k+(-(h:ℝ))*correction R P k))+2*(η:ℝ)*Real.pi=demand R T at id
  have ar : (∑ k:Fin 15,g k)=(U.card:ℝ):=by
    change (∑ k:Fin 15,if k∈U then (1:ℝ) else 0)=_
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    rw [Finset.filter_mem_eq_inter,Finset.univ_inter]
  have sh : ∑ k:Fin 15,g (k+1)=∑ k,g k:=Equiv.sum_comp (Equiv.addRight (1:Fin 15)) g
  have count : 5≤(U.card:ℝ):=by exact_mod_cast H.quietOwners
  have cash:=paid (R:=R) (P:=P) M coarse cap one T pos
  change (minimum:ℝ)≤∑ k:Fin 15,(a k-(h:ℝ)*correction R P k-((totalRate-η:ℚ):ℝ)*δ k+(rebate:ℝ)*(g k+g (k+1))/2) at cash
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum,sh,ar] at cash
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at id
  have wind:=mul_le_mul_of_nonneg_left (angle_total (D:=D) (hb:=hb) (i:=i) M)
    (show (0:ℝ)≤((totalRate-η:ℚ):ℝ) by norm_num [totalRate,η])
  change ((totalRate-η:ℚ):ℝ)*(2*Real.pi)≤((totalRate-η:ℚ):ℝ)*(∑ k,δ k) at wind
  have robust : (2465999357/100000000:ℝ)=(minimum:ℝ)+2*(totalRate:ℝ)*(3141592/1000000)-5*(rebate:ℝ):=by norm_num [minimum,rawMinimum,totalRate,rebate]
  norm_num [totalRate,η,h,rebate] at cash wind id robust
  linarith only [cash,wind,id,robust,count,Real.pi_gt_d6]
theorem mixed_floor (A : Autonomous d m r D.labels Q) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r)
    (cap : r≤(Root.cap:ℝ)) (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i) (H : Observed D Q hb P i R)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) : (24645/1000:ℝ)<demand R T := by
  exact lt_of_lt_of_le (by norm_num) (source_floor A M coarse cap one H T pos)
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet.Grid
namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed single)
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}

theorem all_backed (H : Observed D Q hb P i R) (j : Fin 3) (same : solos H j=backed H j)
    {f : Finset (Fin n)} (ff:f∈onBlock D.labels.1 Q) (one : incid H f={j}) : (slots P f).Nonempty := by
  let C:=onBlock D.labels.1 Q;let S:=C.filter (fun g=>(kind H g).1={j})
  let W:=C.filter (fun g=>(kind H g).1={j} ∧ (kind H g).2.val=1)
  have first:S.card=solos H j:=(marked H (fun u=>u.1={j})).symm
  have second:W.card=backed H j:=(marked H (fun u=>u.1={j} ∧ u.2.val=1)).symm
  have sub : W⊆S:=fun _ m=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp m).1,(Finset.mem_filter.mp m).2.1⟩
  have eq : W=S:=Finset.eq_of_subset_of_card_le sub (by rw [first,second,same])
  have mem : f∈W:=eq.symm ▸ Finset.mem_filter.mpr ⟨ff,one⟩
  have cap:= (Finset.mem_filter.mp mem).2.2
  change min (slots P f).card 2=1 at cap
  exact Finset.card_pos.mp (by omega)

theorem no_pure (A : Autonomous d m r D.labels Q) (attach : n<(positiveOwners d).card+Q.card+4)
    (_ten : P.size=10) (H : Observed D Q hb P i R) (all : ∀ j,solos H j=backed H j) :
    ∀ g∈onBlock D.labels.1 Q,(incid H g).Nonempty := by
  let C:=onBlock D.labels.1 Q
  have firstSize : 0<(C.filter (fun f=>H.site 0∈f)).card:=by
    rw [(H.stars 0).1];have deg:= (Finset.mem_Icc.mp (H.degree 0)).1;omega
  obtain ⟨root,hit⟩:=Finset.card_pos.mp firstSize
  obtain ⟨rootIn,siteIn⟩:=Finset.mem_filter.mp hit
  have first : (incid H root).Nonempty:=⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,siteIn⟩⟩
  have next (f) (ff:f∈C) (g) (gg:g∈C) (share : Share f g) (deep : (incid H f).Nonempty) : (incid H g).Nonempty:=by
    by_contra empty
    have avoid (j : Fin 3) : H.site j∉g:=fun hit=>empty ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩⟩
    obtain ⟨u,uf,v,vf,uv,ug,vg⟩:=share
    obtain ⟨j,jm⟩:=deep;have jf:=(Finset.mem_filter.mp jm).2
    have xu : H.site j≠u:=fun eq=>avoid j (eq.symm ▸ ug)
    have xv : H.site j≠v:=fun eq=>avoid j (eq.symm ▸ vg)
    have triple:=pos_three (Finset.mem_filter.mp ff).1 jf uf vf xu xv uv
    have single : incid H f={j}:=by
      ext k;simp only [incid,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · intro kf
        rw [←triple] at kf
        rcases Finset.mem_insert.mp kf with eq|other
        · exact H.injective eq
        rcases Finset.mem_insert.mp other with equ|eqv
        · exact (avoid k (equ.symm ▸ ug)).elim
        · exact (avoid k ((Finset.mem_singleton.mp eqv).symm ▸ vg)).elim
      · rintro rfl;exact jf
    obtain ⟨s,sm⟩:=all_backed H j (all j) ff single
    have fs:=(Finset.mem_filter.mp sm).2
    have ends:=fs ▸ P.inside_edge s
    have miss (s : Fin P.size) : H.site j≠P.vertices s:=fun e=>(Finset.mem_sdiff.mp
      (H.labels ▸ Finset.mem_image_of_mem H.site (Finset.mem_univ j) : H.site j∈B15.Classification.FifteenOuter.deep D Q)).2
      (e.symm ▸ (P.vertex_set ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have other {x : Fin n} (xf:x∈f) (ne : H.site j≠x) : x∈g:=by
      rw [←triple] at xf
      rcases Finset.mem_insert.mp xf with xj|rem
      · exact (ne xj.symm).elim
      rcases Finset.mem_insert.mp rem with eq|eq
      · exact eq.symm ▸ ug
      · exact (Finset.mem_singleton.mp eq).symm ▸ vg
    have id : P.inside s=g:=(Sole.Classification.SixteenSole.RimCounts.iff_inside P s gg).mpr ⟨other ends.1 (miss s),other ends.2 (miss _)⟩
    exact avoid j ((fs.symm.trans id) ▸ jf)
  intro g gg;exact propagate A attach (fun f=>(incid H f).Nonempty) next rootIn gg first

theorem pure_zero (A : Autonomous d m r D.labels Q) (attach : n<(positiveOwners d).card+Q.card+4)
    (ten : P.size=10) (H : Observed D Q hb P i R) (all : ∀ j,solos H j=backed H j) (k : Fin 3) :
    moment (count H) (pureSSS · k)=0 := by
  have eq:=marked H (fun u=>u.1=∅ ∧ u.2=k)
  change moment (count H) (pureSSS · k)=_ at eq
  rw [eq,Finset.card_eq_zero];apply Finset.filter_eq_empty_iff.mpr
  intro f ff h
  exact (no_pure A attach ten H all f ff).ne_empty h.1
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply
