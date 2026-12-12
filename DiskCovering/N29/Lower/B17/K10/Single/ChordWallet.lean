module

public import DiskCovering.N29.Lower.B17.K10.Single.ChordAtlas
public import DiskCovering.N29.Lower.B17.K10.Single.Triangle

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.Physical
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Inner inner innerRows)
open Geometry.Radial (sqDist_swap)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Central.Classification.SeventeenCentral Zero.Classification.SeventeenTen.FanLength.ZeroSource Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight
open Fan.B17Unit22.FanScalar
open scoped BigOperators Classical
noncomputable section
theorem rod_cancel (t : FeeModel) (cost : Node×Node→ℝ) :
    (∑ j,∑ h : Fin 3,(w t j h:ℝ)*cost (edge t j h))= -(rate t.val:ℝ)*cost (10,11) := by
  have one (j : Face) (h : Fin 3) :
      ((w t j h:ℝ)*cost (edge t j h))=∑ e : Node×Node,
        (if edge t j h=e then (w t j h:ℝ) else 0)*cost e := by
    simp [ite_mul,Finset.sum_ite_eq]
  let costAt (e : Node×Node) (j : Face) (h : Fin 3) :=
    (if edge t j h=e then (w t j h:ℝ) else 0)*cost e
  have inner (j : Face) :
      (∑ h : Fin 3,∑ e : Node×Node,costAt e j h)=∑ e,∑ h : Fin 3,costAt e j h := Finset.sum_comm
  calc
    _ = ∑ j,∑ h : Fin 3,∑ e : Node×Node,costAt e j h :=
      Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun h _ => one j h))
    _ = ∑ j,∑ e,∑ h : Fin 3,costAt e j h := Finset.sum_congr rfl (fun j _ => inner j)
    _ = ∑ e,∑ j,∑ h : Fin 3,costAt e j h := Finset.sum_comm
    _ = ∑ e : Node×Node,(∑ j,∑ h : Fin 3,if edge t j h=e then (w t j h:ℝ) else 0)*cost e := by
      simp only [costAt,Finset.sum_mul]
    _ = _ := by
      have z (e : Node×Node) : (∑ j,∑ h : Fin 3,if edge t j h=e then (w t j h:ℝ) else 0)=
          if e=(10,11) then -(rate t.val:ℝ) else 0 := by
        have equality:=congrArg (fun q : ℚ => (q : ℝ)) ((ok t).2.2.2 e)
        simpa only [Rat.cast_sum,apply_ite (fun q : ℚ => (q : ℝ)),Rat.cast_zero,Rat.cast_neg] using equality
      simp only [z,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      
variable {n : Nat} {sites : Fin n→Point} {r:ℝ} {mark:Fin n→Rim} {D:PhysicalDiagram sites mark r}
variable {Q:Finset (Fin n)} {hb:(positiveOwners sites).card=17} {cover:covers n sites r}

private theorem lookup {g:Fin 3→Fin n} (inj:Function.Injective g) (i:Fin n) :
    (∑ h:Fin 3,if g h=i then DiskCovering.N29.Lower.Classification.OriginalAngles.corner sites (Finset.univ.image g) (g h) else 0)=
      if i∈Finset.univ.image g then DiskCovering.N29.Lower.Classification.OriginalAngles.corner sites (Finset.univ.image g) i else 0:=by
  by_cases mem : i∈Finset.univ.image g
  · obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp mem
    simp [inj.eq_iff,Finset.sum_ite_eq',Finset.mem_image_of_mem g (Finset.mem_univ k)]
  · have none (k):g k≠i:=fun eq=>mem (eq ▸ Finset.mem_image_of_mem g (Finset.mem_univ _))
    simp [none,mem]

theorem invoice_sum (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (A:Autonomous sites mark r D.labels Q)
    (M:CappedMinimum 29 n r sites) (hn:n=29) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (inner:Inner D Q) (k:FeeModel) (agree:key k=C.key) (T:Orientation D.labels) (pos:∀ f,0<tripleArea sites (T.val f)) :
    (∑ f∈innerRows D,area T sites f)-(9/20:ℝ)*(∑ f∈innerRows D,ownerAngle sites f)≤
      (∑ j:Face,(ceiling k j:ℝ))+2*Real.pi*((deep k false:ℝ)+(deep k true:ℝ))+
      (rate k.val:ℝ)*sqDist (p sites (site C 10)) (p sites (site C 11)) := by
  let F:=imageFace C k;let z:=fun j=>site C∘vertex k j
  let θ:=fun (j:Face) (h:Fin 3)=>DiskCovering.N29.Lower.Classification.OriginalAngles.corner sites (F j) (z j h)
  let e:=fun b:Bool=>DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C (if b then 11 else 10 : Fin 12)
  have fz (j:Face) : Finset.univ.image (z j)=F j:=by simp only [z,F,imageFace,vertsAt,vertices,Finset.image_image,Function.comp_def]
  have geom:=«universe» C k agree A M hn coarse cap
  have faceMem (j) : F j∈D.labels.1:=real C k agree j
  have star (b:Bool) : (∑ j:Face,∑ h:Fin 3,if vertex k j h=(if b then 11 else 10:Node) then θ j h else 0)=2*Real.pi := by
    let x:=e b;let i:Fin 12:=if b then 11 else 10
    have di:10≤ i.val:=by cases b <;> decide
    have deg:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.actual_degree C inner i di
    have notOwn:x∉positiveOwners sites:=Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp deg.1).1
    have test (j h) : vertex k j h=(if b then 11 else 10:Node) ↔ z j h=x:=by
      cases b
      · exact (deep_site C A (vertex k j h) 10).symm
      · exact (deep_site C A (vertex k j h) 11).symm
    have fold (j:Face) : (∑ h:Fin 3,if vertex k j h=(if b then 11 else 10:Node) then θ j h else 0)=
        if x∈F j then DiskCovering.N29.Lower.Classification.OriginalAngles.corner sites (F j) x else 0 := by
      simp_rw [test];have now:=lookup (sites:=sites) (corners C k agree j) x;rw [fz] at now;exact now
    let I:=(Finset.univ : Finset Face).filter (fun j=>x∈F j)
    let U:=D.labels.1.filter (fun f=>x∈f)
    have count : I.card=(neighbors D.labels.1 x).card:=by
      have each (j) : x∈F j ↔ (if b then 11 else 10:Node)∈vertsAt k j:=by
        rw [←fz];simp only [vertsAt,vertices,Finset.mem_image,Finset.mem_univ,true_and];exact exists_congr (fun h=>(test j h).symm)
      change ((Finset.univ :Finset Face).filter (fun j=>x∈F j)).card=_
      simp_rw [each];rw [atlas.2.2.2 k b,agree];exact deg.2
    have subset : I.image F⊆U:=by
      intro f ht;obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp ht
      exact Finset.mem_filter.mpr ⟨faceMem j,(Finset.mem_filter.mp hj).2⟩
    have all : I.image F=U:=Finset.eq_of_subset_of_card_le subset (by
      rw [Finset.card_image_of_injective _ geom.1,count];exact (B18.Classification.Eighteen.Chord.original_degree D notOwn).2.le)
    have angle:=DiskCovering.N29.Lower.Classification.OriginalAngles.star D M x notOwn
    change (∑ f∈U,DiskCovering.N29.Lower.Classification.OriginalAngles.corner sites f x)=_ at angle
    rw [←all,Finset.sum_image geom.1.injOn,Finset.sum_filter] at angle
    simp_rw [fold];exact angle
  have own (j) : (∑ h:Fin 3,if 12≤(vertex k j h).val then θ j h else 0)=ownerAngle sites (F j) := by
    have iff (h:Fin 3):12≤(vertex k j h).val ↔ z j h∈positiveOwners sites := (owner_site C A _).symm
    simp_rw [iff]
    change (∑ h : Fin 3, if z j h ∈ positiveOwners sites then θ j h else 0) = _
    rw [ownerAngle,←fz j]
    have eq : (Finset.univ.image (z j))∩positiveOwners sites=(Finset.univ.filter (fun h=>z j h∈positiveOwners sites)).image (z j):=by
      ext i
      simp only [Finset.mem_inter,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_filter]
      constructor
      · rintro ⟨⟨h,rfl⟩,own⟩
        exact ⟨h,own,rfl⟩
      · rintro ⟨h,own,rfl⟩
        exact ⟨⟨h,rfl⟩,own⟩
    rw [eq,Finset.sum_image (corners C k agree j).injOn,Finset.sum_filter,fz j]
  have weights (j:Face) (h:Fin 3): (d k j h:ℝ)*θ j h=
      (deep k false:ℝ)*(if vertex k j h=(10:Node) then θ j h else 0)+
      (deep k true:ℝ)*(if vertex k j h=(11:Node) then θ j h else 0)+
      (9/20:ℝ)*(if 12≤(vertex k j h).val then θ j h else 0):=by
    unfold d tf;split_ifs <;> simp_all
  have angle : (∑ j:Face,∑ h:Fin 3,(d k j h:ℝ)*θ j h)=
      2*Real.pi*((deep k false:ℝ)+(deep k true:ℝ))+(9/20:ℝ)*(∑ j:Face,ownerAngle sites (F j)):=by
    have lo:=star false;have hi:=star true;simp only [Bool.false_eq_true,ite_false,ite_true] at lo hi
    simp_rw [weights,Finset.sum_add_distrib,←Finset.mul_sum,own,lo,hi]
    ring
  let dist:=fun e:Node×Node=>sqDist (p sites (site C e.1)) (p sites (site C e.2))
  have fee (j:Face):(area T sites (F j))+(∑ h:Fin 3,(w k j h:ℝ)*dist (edge k j h))-(∑ h:Fin 3,(d k j h:ℝ)*θ j h)≤(ceiling k j:ℝ):=by
    have row:=triangle_fee M cap T pos (z j) (corners C k agree j) (by rw [fz];exact faceMem j) (w k j) (d k j) _ (paid k j)
    rw [fz] at row
    have order (h:Fin 3):sqDist (p sites (z j (h+1))) (p sites (z j (h+2)))=dist (edge k j h):=by
      unfold dist edge edgeAt;rcases le_total (vertex k j (h+1)) (vertex k j (h+2)) with u|u
      · simp [min_eq_left u,max_eq_right u,z]
      · simp [min_eq_right u,max_eq_left u,z,sqDist_swap]
    simp_rw [order] at row;exact row
  have paidAll:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>fee j)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,rod_cancel k dist,angle] at paidAll
  rw [←geom.2,Finset.sum_image geom.1.injOn,Finset.sum_image geom.1.injOn]
  change _ ≤ _ + _ + _ * dist (10,11)
  linarith only [paidAll]

attribute [local irreducible] check fees get tc td rate bound in
theorem total (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (A:Autonomous sites mark r D.labels Q)
    (M:CappedMinimum 29 n r sites) (hn:n=29) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (inner:Inner D Q) (k:Model) (agree:key (forget k)=C.key) (T:Orientation D.labels) (pos:∀ f,0<tripleArea sites (T.val f))
    (short:(rate k.val:ℝ)*sqDist (p sites (site C 10)) (p sites (site C 11))≤(rate k.val:ℝ)*(bound k.val:ℝ)^2) :
    (∑ f∈innerRows D,area T sites f)-(9/20:ℝ)*(∑ f∈innerRows D,ownerAngle sites f)<1161/50 := by
  have result:=invoice_sum C A M hn coarse cap inner (forget k)
    agree T pos
  have sumC : 2*Real.pi*((deep (forget k) false:ℝ)+(deep (forget k) true:ℝ))≤
      (2*(deep (forget k) false+deep (forget k) true)*(if 0≤deep (forget k) false+deep (forget k) true then Exact.Interval.ScalarTrigInterval.piBounds.hi else Exact.Interval.ScalarTrigInterval.piBounds.lo):ℚ):=by
    split_ifs with h
    · push_cast;have v:=mul_le_mul_of_nonneg_left Exact.Interval.ScalarTrigInterval.pi_contains.2 (show (0:ℝ)≤2*((deep (forget k) false:ℝ)+(deep (forget k) true:ℝ)) by exact_mod_cast (by linarith : 0≤2*(deep (forget k) false+deep (forget k) true)))
      linarith only [v]
    · push_cast;have v:=mul_le_mul_of_nonpos_left Exact.Interval.ScalarTrigInterval.pi_contains.1 (show 2*((deep (forget k) false:ℝ)+(deep (forget k) true:ℝ))≤0 by exact_mod_cast (by linarith : 2*(deep (forget k) false+deep (forget k) true)≤0))
      linarith only [v]
  have bill : (∑ j : Face,(tc k.val j:ℝ)) +
      (2*(td k.val false+td k.val true)*(if 0≤td k.val false+td k.val true then Exact.Interval.ScalarTrigInterval.piBounds.hi else Exact.Interval.ScalarTrigInterval.piBounds.lo):ℚ) +
      (rate k.val:ℝ)*(bound k.val:ℝ)^2 < (1161/50:ℝ) := by
    have casted := (Rat.cast_lt (K:=ℝ)).mpr (billed k).2.2.2
    rw [Rat.cast_add,Rat.cast_add,Rat.cast_sum,Rat.cast_mul (rate k.val),Rat.cast_pow,
      Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofNat] at casted
    exact casted
  dsimp only [ceiling,deep,forget] at result sumC
  have wrapped := add_le_add (le_refl (∑ j : Face,(tc k.val j:ℝ))) sumC
  exact result.trans_lt ((add_le_add wrapped short).trans_lt bill)
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.Physical
