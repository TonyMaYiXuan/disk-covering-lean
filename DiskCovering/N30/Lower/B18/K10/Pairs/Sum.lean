module

public import DiskCovering.N30.Lower.B18.K10.Pairs.Chart

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairSum
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairPlan
open scoped BigOperators Classical
noncomputable section
variable {n : Nat} {B : ℝ} (D : RadialStrictVoronoiCover n B)

theorem distinct3 (f : D.Face) {x y z : Fin D.m} (src : f.val={x,y,z}) : x≠y ∧ x≠z ∧ y≠z:=by
  have low (i j : Fin D.m) : ({i,j}:Finset (Fin D.m)).card≤2:=by
    simpa only [Finset.card_singleton] using Finset.card_insert_le i ({j}:Finset (Fin D.m))
  have count:=f.card
  refine ⟨?_,?_,?_⟩ <;> intro eq
  · subst y; have eq':f.val={x,z}:=by simp [src]
    rw [eq'] at count; have k:=low x z; omega
  · subst z; have eq':f.val={x,y}:=by ext i; simp [src,or_comm]
    rw [eq'] at count; have k:=low x y; omega
  · subst z; have eq':f.val={x,y}:=by simp [src]
    rw [eq'] at count; have k:=low x y; omega

theorem total (hU : D.rho<upperRadius) (g : Fin D.m→ℝ) (J : Site→Fin D.m) (b : Bool)
    (prices : ∀v,g (J v)=(price b v:ℝ)) (C : Finset Tile) (H : Finset D.Face)
    (e : ↥(whole C)≃↥H) (source : ∀i,(e i).val.val=i.val.image J) (limit : ℚ) (ok : checkAt C b limit=true) :
    (∑f∈H,DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairGeometry.cost D g f)<(limit:ℝ):=by
  obtain ⟨base,strict⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨cover,accepted⟩:=Bool.and_eq_true_iff.mp base
  obtain ⟨_,nodup,all⟩:=of_decide_eq_true cover
  let F:=whole C
  let ts:=plan C b
  let bill:=fun f : Tile=>if h:f∈F then DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairGeometry.cost D g (e ⟨f,h⟩).val else 0
  have each (t : Term) (mem : t∈ts) : ((tiles t).map bill).sum≤(fare b t:ℝ):=by
    have used (f : Tile) (hf : f∈tiles t) : f∈F:=by
      rw [show F=(ts.flatMap tiles).toFinset from all.symm]
      exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t,mem,hf⟩)
    have pay:valid b t=true:=List.all_eq_true.mp accepted _ mem
    have fm:first t∈F:=used _ (by by_cases h:t.mode=4 <;> simp [tiles,h])
    let f:=(e ⟨first t,fm⟩).val
    have hit:f.val={J t.x,J t.y,J t.z}:=by simpa [f,first] using source ⟨first t,fm⟩
    obtain ⟨xy,xz,yz⟩:=distinct3 D f hit
    by_cases one:t.mode=4
    · simp only [valid,ite_eq_left one] at pay
      obtain ⟨hx,hy,hz⟩:=of_decide_eq_true pay
      have out:=DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairGeometry.one D hU g f _ _ _ hit xy xz yz
        (by rw [prices,hx];norm_num) (by rw [prices,hy];norm_num) (by rw [prices,hz];norm_num)
      simpa [fare,tiles,one,bill,fm,f] using out
    · have gm:second t∈F:=used _ (by simp [tiles,one])
      let k:=(e ⟨second t,gm⟩).val
      have kh:k.val={J t.u,J t.y,J t.z}:=by simpa [k,second] using source ⟨second t,gm⟩
      obtain ⟨uy,uz,_⟩:=distinct3 D k kh
      simp only [valid,ite_eq_right one] at pay
      obtain ⟨hx,hu,hy,hz,positive⟩:=of_decide_eq_true pay
      have out:=DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairGeometry.pair D hU g b (j t) _ _ _ _ f k hit kh xy xz uy uz yz (h b t)
        (by rw [prices,hx];push_cast;rfl) (by rw [prices,hu];push_cast;rfl)
        ((prices _).trans (congrArg (fun q:ℚ=>(q:ℝ)) hy)) ((prices _).trans (congrArg (fun q:ℚ=>(q:ℝ)) hz))
      have rounding:=mul_le_mul_of_nonneg_left Real.pi_lt_d6.le
        (mul_nonneg (by norm_num : (0:ℝ)≤2) (by exact_mod_cast positive : 0≤(h b t:ℝ)))
      simp only [fare,tiles,ite_eq_right one,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
        bill,dite_eq_left fm,dite_eq_left gm,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_ofScientific]
      change DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairGeometry.cost D g f+DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairGeometry.cost D g k≤_
      linarith only [out,rounding]
  have aggregate (s : List Term) (on : ∀t∈s,t∈ts) :
      ((s.flatMap tiles).map bill).sum≤(((s.map (fare b)).sum:ℚ):ℝ):=by
    induction s with
    | nil=>simp
    | cons t s ih=>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,Rat.cast_add]
      exact add_le_add (each t (on t (by simp))) (ih (fun v hv=>on v (List.mem_cons_of_mem _ hv)))
  have acc:=aggregate ts (fun _ h=>h)
  have exactSum : ((ts.flatMap tiles).map bill).sum=∑f∈H,DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairGeometry.cost D g f:=by
    calc
      _=∑t∈(ts.flatMap tiles).toFinset,bill t:=(List.sum_toFinset _ nodup).symm
      _=∑t : ↥F,bill t.val:=by rw [all,Finset.sum_subtype F (fun _=>Iff.rfl)]
      _=∑t : ↥H,DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairGeometry.cost D g t.val:=by simpa only [bill,dite_eq_left (Subtype.property _)] using
          (e.sum_comp (fun t=>DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairGeometry.cost D g t.val))
      _=∑f∈H,DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairGeometry.cost D g f:=(Finset.sum_subtype H (fun _=>Iff.rfl) _).symm
  rw [exactSum] at acc
  exact acc.trans_lt (by exact_mod_cast of_decide_eq_true strict)
end
end DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairSum
