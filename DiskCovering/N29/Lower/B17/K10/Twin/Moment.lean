module

public import DiskCovering.N29.Lower.B17.K10.Twin.MomentData
public import DiskCovering.N29.Lower.Classification.RadialGrid

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Moment
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Zero.Classification.SeventeenTen.FanLength.ZeroSource (owner_at_pose receipt)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (limit sound)
open Geometry.Basic (length length_sq sqNorm vsmul)
open Geometry.Radial (length_vsmul_nonneg)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open DiskCovering.N29.Lower.Classification.TenInnerRadial DiskCovering.N29.Lower.Classification.EightPrice Exact.Interval DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Placed Geometry.Basic.OrthogonalPhase
open scoped Classical BigOperators
noncomputable section

theorem local_cap {v : ℝ} (lo : (B18.Classification.Eighteen.Chord.q:ℝ)-1≤v) (hi : v≤(B18.Classification.Eighteen.Chord.q:ℝ)) :
    beta (B18.Classification.Eighteen.Chord.q:ℝ) v≤(alpha:ℝ) ∧
    ∀ u : Fin 3,beta (B18.Classification.Eighteen.Chord.q:ℝ) v≤(c (u.val+8):ℝ)+(p (u.val+8):ℝ)*v^2 := by
  obtain ⟨k,hk,L,H⟩:=DiskCovering.N29.Lower.Classification.RadialGrid.exists_cell 1023 (z:=1024*(v-((B18.Classification.Eighteen.Chord.q:ℝ)-1)))
    (by linarith only [lo]) (by norm_num; linarith only [hi])
  let j : Fin 1024:=⟨k,by omega⟩
  have range : Contains (B16.Classification.SixteenMoment.cell j) v := by
    constructor <;> dsimp only [B16.Classification.SixteenMoment.cell,j] <;> push_cast <;>
      dsimp only [B16.Classification.SixteenMoment.q,B18.Classification.Eighteen.Chord.q] at L H ⊢ <;> linarith only [L,H]
  obtain ⟨valid,h⟩:=Bool.and_eq_true_iff.mp (mesh j)
  obtain ⟨a,slopes⟩:=of_decide_eq_true h
  have ang:=(angleRow (B16.Classification.SixteenMoment.cell j) B18.Classification.Eighteen.Chord.q).sound valid range
  refine ⟨ang.trans (by exact_mod_cast a),?_⟩
  intro u
  have limit : ((angleRow (B16.Classification.SixteenMoment.cell j) B18.Classification.Eighteen.Chord.q).upper:ℝ) ≤
      (c (u.val+8):ℝ)+(p (u.val+8):ℝ)*((B16.Classification.SixteenMoment.cell j).lo:ℝ)^2 := by exact_mod_cast slopes u
  have first : (0:ℝ)≤(B16.Classification.SixteenMoment.cell j).lo := by norm_num [B16.Classification.SixteenMoment.cell,B16.Classification.SixteenMoment.q]; positivity
  have sq:=pow_le_pow_left₀ first range.1 2
  have positive : 0≤(p (u.val+8):ℝ):= by fin_cases u <;> norm_num [p]
  exact (ang.trans limit).trans (add_le_add_right (mul_le_mul_of_nonneg_left sq positive) _)

variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

theorem original {C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover} {t : Ticket} {x y : Fin n} {b : Bool} {s : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row}
    (W : Contacts C t x y b s) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) :
    (s.radialFloor:ℝ)≤∑ j∈Finset.range s.groupCount,sqNorm (W.centers (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.owner j)) := by
  let m:=s.groupCount
  let J:=Finset.range m
  let owner:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C (pose C t)
  let name:=fun i : H=>s.groups.getD i.val 10
  let repr:=representative s
  let who:=fun j=>owner (repr j)
  let rad:=fun v=>radialAt B18.Classification.Eighteen.Chord.q d v
  let foot:=fun v=>footprintAt B18.Classification.Eighteen.Chord.q d v
  have receipt := List.all_eq_true.mp all_rows s W.active
  unfold accepted at receipt
  obtain ⟨size, keys, casesPrice⟩ := of_decide_eq_true receipt
  have qr : (B18.Classification.Eighteen.Chord.q:ℝ)*r≤1 := (mul_le_mul_of_nonneg_left cap (by norm_num [B18.Classification.Eighteen.Chord.q])).trans (by norm_num [B18.Classification.Eighteen.Chord.q,Root.cap])
  have ownerMem (i : H) : owner i∈positiveOwners d := by
    unfold owner Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner;rw [owner_at_pose]
    exact (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have radii (i) (hi : i∈positiveOwners d) : (B18.Classification.Eighteen.Chord.q:ℝ)-1≤rad i ∧ rad i≤(B18.Classification.Eighteen.Chord.q:ℝ) :=
    owner_domain_at (by norm_num [B18.Classification.Eighteen.Chord.q]) M qr hi
  have square (j) (hj : j∈J) : sqNorm (W.centers (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.owner j))=(rad (who j))^2 := by
    have id:=(keys j hj).1
    have h:=Finset.mem_range.mp hj
    have eq : (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.owner j).val<32:=by dsimp only [m,J] at h;omega
    rw [W.site _ (by omega),←length_sq,coord,reflected_length]
    rw [point,ite_eq_left eq,id,show 22+j-22=j by omega]
    change (length (vsmul (B18.Classification.Eighteen.Chord.q:ℝ) (d (who j))))^2=_
    rw [length_vsmul_nonneg _ _ (by norm_num [B18.Classification.Eighteen.Chord.q])];rfl
  rw [Finset.sum_congr rfl square]
  rcases casesPrice with trivial | ⟨once, count, bill⟩
  · have positive : 0≤(B18.Classification.Eighteen.Chord.q:ℝ)-1:=by norm_num [B18.Classification.Eighteen.Chord.q]
    have lower:=Finset.sum_le_sum (s:=J) (fun j _=>pow_le_pow_left₀ positive (radii _ (ownerMem (repr j))).1 2)
    have price : (s.radialFloor : ℝ) ≤ (m : ℝ) * ((B18.Classification.Eighteen.Chord.q : ℝ) - 1)^2 := by
      simpa only [m, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_sub, Rat.cast_one] using
        (Rat.cast_le (K := ℝ)).mpr trivial
    apply price.trans
    simpa [J,nsmul_eq_mul] using lower
  · have inject : Set.InjOn who ↑J := by
      intro i hi j hj eq
      let names:=((Finset.univ : Finset H).filter (fun k=>owner (repr i)=owner k)).image name
      have cap' : names.card≤1:=by simpa only [once,names,owner,repr,name] using W.copies (repr i)
      have member (k) (hk : k∈J) (matched : who i=who k) : k∈names := by
        have key : name (repr k)=k:=(keys k hk).2
        rw [←key]
        exact Finset.mem_image_of_mem name (Finset.mem_filter.mpr ⟨Finset.mem_univ _,matched⟩)
      exact Finset.card_le_one.mp cap' i (member i hi rfl) j (member j hj eq)
    let B:=J.image who
    let O:=positiveOwners d
    have sub : B⊆O:=by rintro i hi;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hi;exact ownerMem (repr j)
    have bc : B.card=m := by
      dsimp only [B]
      rw [Finset.card_image_of_injOn inject]
      exact Finset.card_range m
    have rc : ((O\B).card:ℝ)=17-(m:ℝ) := by
      have z:=Finset.card_sdiff_add_card_eq_card sub
      change (O\B).card+B.card=(positiveOwners d).card at z
      rw [bc,hb] at z
      apply eq_sub_of_add_eq;exact_mod_cast z
    let u : Fin 3:=⟨m-8,by dsimp only [m];omega⟩
    have cast : u.val+8=m:=by dsimp only [u,m];omega
    have capEach (v) (hv : v∈O) := local_cap (radii v hv).1 (radii v hv).2
    have rest:=Finset.sum_le_sum (s:=O\B) (fun v hv=>(capEach v (Finset.mem_sdiff.mp hv).1).1)
    change (∑ v∈O\B,foot v)≤∑ _v∈O\B,(alpha:ℝ) at rest
    rw [Finset.sum_const,nsmul_eq_mul,rc] at rest
    have keeps:=Finset.sum_le_sum (s:=B) (fun v hv=>(capEach v (sub hv)).2 u)
    change (∑ v∈B,foot v)≤ ∑ v∈B,((c (u.val+8):ℝ)+(p (u.val+8):ℝ)*(rad v)^2) at keeps
    have book : (∑ v∈B,(rad v)^2)=∑ j∈J,(rad (who j))^2 := Finset.sum_image inject
    rw [cast,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,bc,←Finset.mul_sum,book] at keeps
    have total:=Finset.sum_sdiff (f:=foot) sub
    have pi : Real.pi≤∑ v∈O,foot v:=target_sum_at (R:=B18.Classification.Eighteen.Chord.q) (by norm_num [B18.Classification.Eighteen.Chord.q]) M qr
    have cost : (s.radialFloor:ℝ)*(p m:ℝ)+(m:ℝ)*(c m:ℝ)+(17-(m:ℝ))*(alpha:ℝ)≤3141592/1000000:= by
      simpa only [m, Rat.cast_mul, Rat.cast_natCast, Rat.cast_add, Rat.cast_sub, Rat.cast_div,
        Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr bill
    have positive : (0 : ℝ) < p m := by
      unfold p
      split_ifs <;> norm_num
    apply le_of_mul_le_mul_left (a:=(p m:ℝ)) _ positive
    linarith only [cost,pi,Real.pi_gt_d6,total,rest,keeps]

end
end DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Moment
