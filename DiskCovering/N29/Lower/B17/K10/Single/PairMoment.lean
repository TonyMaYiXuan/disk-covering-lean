module

public import DiskCovering.N29.Lower.B17.K10.Single.PairDeep
public import DiskCovering.N29.Lower.B17.K10.Twin.Moment
meta import DiskCovering.N29.Lower.B17.K10.Single.PairDeep
meta import DiskCovering.N29.Lower.B17.K10.Twin.Moment

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners repeated singles)
open Geometry.Basic (length_sq sqNorm)
open Geometry.Radial (length_vsmul_nonneg)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven.Ear Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Zero.Classification.SeventeenTen.FanLength.ZeroSource
open Geometry.Basic.OrthogonalPhase
open Residual.Bridge.Receiver.BridgeLeaf (Slot rim17)
open DiskCovering.N29.Lower.Classification.EightPrice (radialAt footprintAt owner_domain_at target_sum_at)
open scoped BigOperators Classical
noncomputable section
variable {n:Nat} {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cover:covers n d r}
variable {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}

theorem sources (C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (M:CappedMinimum 29 n r d) (A:Autonomous d m r D.labels S)
    (hn:n=29) (full:S=Finset.univ\positiveOwners d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) :
    7≤(Finset.univ.image (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose)).card:=by
  let e:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.endAt C C.pose
  let f:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.count C C.pose
  let v:=fun i : Slot=>indexAt C C.pose (Central.Classification.SeventeenCentral.Annular.o i)
  have inj:Function.Injective v:=(indexAt C C.pose).injective.comp (by decide : Function.Injective Central.Classification.SeventeenCentral.Annular.o)
  let H:=Finset.univ.image e
  have support:H=Finset.univ.filter (fun i=>0<f i):=by
    ext i;simp only [H,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_filter]
    change (∃ a,e a=i)↔0<(Finset.univ.filter (fun a=>e a=i)).card
    simp only [Finset.card_pos,Finset.Nonempty,Finset.mem_filter,Finset.mem_univ,true_and]
  have legal:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.original_counts C C.pose M A hn full coarse cap
  let s:=(singles f).card
  let j:=(repeated f).card
  have relation:H.card=s+j:=by
    rw [support];simp only [s,j,singles,repeated,Finset.card_filter,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>by split_ifs <;> omega)
  have bound:s+2*j≤10:=by
    rw [←Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.count_total C C.pose]
    simp only [s,j,singles,repeated,Finset.card_filter,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _=>by change (if f i=1 then 1 else 0)+2*(if 2≤f i then 1 else 0)≤f i;split_ifs <;> omega)
  have finite:∀ a:Fin 11,∀ b:Fin 6,a.val+2*b.val≤10→Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.enough a.val b.val→7≤a.val+b.val:=by native_decide
  have pop:=finite ⟨s,by omega⟩ ⟨j,by omega⟩ bound legal
  have id:Finset.univ.image (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose)=H.image v:=by
    dsimp only [H];rw [Finset.image_image];rfl
  rw [id,Finset.card_image_of_injective _ inj,relation];exact pop

theorem radial_moment (W:Drawn C) (M:CappedMinimum 29 n r d) (A:Autonomous d m r D.labels S)
    (hn:n=29) (full:S=Finset.univ\positiveOwners d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) :
    (653/5:ℝ)≤∑ j:Slot10,sqNorm (W.V (ownerNode j)):=by
  let owner:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose
  let B:=Finset.univ.image owner
  let O:=positiveOwners d
  let rad:=fun v=>radialAt B18.Classification.Eighteen.Chord.q d v
  let foot:=fun v=>footprintAt B18.Classification.Eighteen.Chord.q d v
  let base:=((B18.Classification.Eighteen.Chord.q:ℝ)-1)^2
  have mem (j:Slot10):owner j∈O:=by
    dsimp only [owner,Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner,O]
    rw [owner_at_pose,←(rim17 D hb).2.1]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have sub:B⊆O:=by rintro v h;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h;exact mem j
  have qr:(B18.Classification.Eighteen.Chord.q:ℝ)*r≤1:=(mul_le_mul_of_nonneg_left cap (by norm_num [B18.Classification.Eighteen.Chord.q])).trans (by norm_num [B18.Classification.Eighteen.Chord.q,Root.cap])
  have radii (v) (m:v∈O): (B18.Classification.Eighteen.Chord.q:ℝ)-1≤rad v ∧ rad v≤(B18.Classification.Eighteen.Chord.q:ℝ):=owner_domain_at (by norm_num [B18.Classification.Eighteen.Chord.q]) M qr m
  have band (v) (m:v∈O):=Twin.Classification.SeventeenTen.FanLength.ZeroSource.Moment.local_cap (radii v m).1 (radii v m).2
  have low:7≤B.card:=sources C M A hn full coarse cap
  have remain:((O\B).card:ℝ)=17-(B.card:ℝ):=by
    have eq:=Finset.card_sdiff_add_card_eq_card sub
    change (O\B).card+B.card=(positiveOwners d).card at eq
    rw [hb] at eq;apply eq_sub_of_add_eq;exact_mod_cast eq
  have un:=Finset.sum_le_sum (s:=O\B) (fun v hv=>(band _ (Finset.mem_sdiff.mp hv).1).1)
  change (∑ v∈O\B,foot v)≤∑ _v∈O\B,(Twin.Classification.SeventeenTen.FanLength.ZeroSource.Moment.alpha:ℝ) at un
  rw [Finset.sum_const,nsmul_eq_mul,remain] at un
  have used:=Finset.sum_le_sum (s:=B) (fun v h=>(band _ (sub h)).2 (0:Fin 3))
  change (∑ v∈B,foot v)≤∑ v∈B,((Twin.Classification.SeventeenTen.FanLength.ZeroSource.Moment.c 8:ℝ)+(Twin.Classification.SeventeenTen.FanLength.ZeroSource.Moment.p 8:ℝ)*(rad v)^2) at used
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at used
  have dup : (∑ v∈B,((rad v)^2-base))≤∑ j:Slot10,((rad (owner j))^2-base):=by
    apply Finset.sum_image_le_of_nonneg
    intro v hv
    exact sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num [B18.Classification.Eighteen.Chord.q]) (radii v (sub hv)).1 2)
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.sum_const] at dup
  simp only [nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] at dup
  have total:=Finset.sum_sdiff (f:=foot) sub
  have need:Real.pi≤∑ v∈O,foot v:=target_sum_at (R:=B18.Classification.Eighteen.Chord.q) (by norm_num [B18.Classification.Eighteen.Chord.q]) M qr
  have min:(7:ℝ)≤B.card:=by exact_mod_cast low
  have identity (j:Slot10):sqNorm (W.V (ownerNode j))=(rad (owner j))^2:=by
    have h : (ownerNode j).val<22 := (node_index.1 j).1.trans (by decide : 10<22)
    have raw := W.raw (ownerNode j) h
    have lab := (original_sites C).1 j
    rw [raw,lab,←length_sq,reflected_length]
    have scale_eq : B17Unit22.DeepCircle.Q=(B18.Classification.Eighteen.Chord.q:ℝ):=by norm_num [B17Unit22.DeepCircle.Q,B18.Classification.Eighteen.Chord.q]
    rw [B17Unit22.SecondFrontier.rho,scale_eq,length_vsmul_nonneg _ _ (by norm_num [B18.Classification.Eighteen.Chord.q])]
    rfl
  rw [Finset.sum_congr rfl (fun j _ => identity j)]
  have ha : (Twin.Classification.SeventeenTen.FanLength.ZeroSource.Moment.alpha:ℝ)=223524747157/1000000000000:=by norm_num [Twin.Classification.SeventeenTen.FanLength.ZeroSource.Moment.alpha]
  have hc : (Twin.Classification.SeventeenTen.FanLength.ZeroSource.Moment.c 8:ℝ)= -(472438946233/1000000000000):=by norm_num [Twin.Classification.SeventeenTen.FanLength.ZeroSource.Moment.c]
  have hp : (Twin.Classification.SeventeenTen.FanLength.ZeroSource.Moment.p 8:ℝ)=9/200:=by norm_num [Twin.Classification.SeventeenTen.FanLength.ZeroSource.Moment.p]
  have hbase : base=7890481/640000:=by norm_num [base,B18.Classification.Eighteen.Chord.q]
  rw [ha] at un
  rw [hc,hp] at used
  rw [hbase] at dup
  linarith only [dup,used,un,total,need,Real.pi_gt_d6,min]
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
