module

public import DiskCovering.N30.Lower.B18.K10.Bare.OnePairs
meta import DiskCovering.N30.Lower.B18.K10.Joined.Frame
meta import DiskCovering.N30.Lower.B18.K10.Bare.OnePairs

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareOne
open Root (upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices B16.StarFaceGeometry K9.Shell.Ears.NinePath.Ring
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Joined.B18Actual.TenJoined
open scoped BigOperators Fin.NatCast
private theorem first : ∀(s i : Fin 10),Finset.univ.image (corners 4 s (Fin.castAdd 2 i))=
    {deep (decide (4 ≤ i.val)),left s i.val,left s (i.val+1)}:=by native_decide
private theorem last : ∀(s : Fin 10) (j : Fin 2),Finset.univ.image (corners 4 s (Fin.natAdd 10 j))=
    {deep false,deep true,left s (if j=0 then 0 else 4)}:=by native_decide
private theorem sum_prices : (∑i : Fin 10,if 4 ≤ i.val then cap true else cap false)=
    4*(cap false)+6*(cap true):=by decide +kernel

noncomputable section
open scoped Classical
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram

theorem unequal_upper (hm : M.diagram.m=30) (hb : M.diagram.B=18) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (a : T.a=3) (b : T.b=5) :
    (∑f∈layer D (Q D) 3,area f upperRadius)+(∑f∈layer D (Q D) 2,exterior D f)-
      0.86*(2*Real.pi)≤4*2.1462+6*1.3864+2*0.5361:=by
  let I:=interpret M T.P T.ten hb T.x T.y
  have inj : Function.Injective I:=Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge
  obtain ⟨c,live,hc⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.original M hm hb T
  have bare:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare_center T.a T.b (Or.inl ⟨a,b⟩) c live
  rw [a] at bare
  let s:=c.left
  have center:Finset.univ.image (core 4 s)=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y:=
    (shaped 4 (Or.inr (Or.inl rfl)) s).2.2.trans ((congrArg DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center bare).symm.trans hc)
  obtain ⟨inner,insideRows⟩:=inside M T hb hm 4 (Or.inr (Or.inl rfl)) s center
  obtain ⟨outer,outerRows⟩:=outside M T hb hm s
  have insideQ (k : Nat) : I (left s k)∈Q D:=
    (Finset.mem_filter.mp (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCuts.site_mem M T.P T.ten (s+(k : Fin 10)))).1
  let tariff:=fun i : Fin 10=>if 4 ≤ i.val then cap true else cap false
  have pairPay (i : Fin 10) : charge D T.x T.y (inner (Fin.castAdd 2 i)).val+
      exterior D (outer i).val≤(tariff i:ℝ):=by
    let o:=edgeOwner M T s i
    have eq:=insideRows (Fin.castAdd 2 i)
    rw [←Finset.image_image,first] at eq
    simp only [Finset.image_insert,Finset.image_singleton] at eq
    have owner : I o∉Q D:=fun h=>(mem_interiorSites.mp h) (M.diagram.boundary.owner_boundary _)
    have cut : I (deep (decide (4 ≤ i.val)))=(if decide (4 ≤ i.val) then T.y else T.x):=by
      by_cases h : 4 ≤ i.val <;> simp [h,I,deep,interpret,DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.BareGrammar.label]
    have separate : (if decide (4 ≤ i.val) then T.x else T.y)∉(inner (Fin.castAdd 2 i)).val.val:=by
      have neither (c : Bool) (k : Nat) : I (deep c)≠I (left s k):=fun h=>by
        have bad:=inj h
        simp [deep,left,shell] at bad
      have xy:=T.distinct
      have hx : I (deep false) = T.x := rfl
      have hy : I (deep true) = T.y := rfl
      rw [eq]
      by_cases h : 4 ≤ i.val
      · simpa [h,I,deep,interpret,DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.BareGrammar.label] using
          (show I (deep false)∉({I (deep true),I (left s i.val),I (left s (i.val+1))}:Finset (Fin M.diagram.m)) by
            simpa [Finset.mem_insert,Finset.mem_singleton,hx,hy] using
              (show ¬(T.x=T.y ∨ I (deep false)=I (left s i.val) ∨ I (deep false)=I (left s (i.val+1))) by
                simp [xy,neither]))
      · simpa [h,I,deep,interpret,DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.BareGrammar.label] using
          (show I (deep true)∉({I (deep false),I (left s i.val),I (left s (i.val+1))}:Finset (Fin M.diagram.m)) by
            simpa [Finset.mem_insert,Finset.mem_singleton,hx,hy] using
              (show ¬(T.y=T.x ∨ I (deep true)=I (left s i.val) ∨ I (deep true)=I (left s (i.val+1))) by
                simp [Ne.symm xy,neither]))
    dsimp only [I] at cut
    rw [cut] at eq
    have h:=bonded D T.x T.y (I (left s i.val)) (I (left s (i.val+1))) (I o)
      _ _ (decide (4 ≤ i.val)) eq (outerRows i) separate (insideQ _) (insideQ _) owner
    by_cases k : 4 ≤ i.val <;> simpa [k,tariff] using h
  have bridgePay (j : Fin 2) : charge D T.x T.y (inner (Fin.natAdd 10 j)).val≤(0.5361:ℝ):=by
    have eq:=insideRows (Fin.natAdd 10 j)
    rw [←Finset.image_image,last] at eq
    simp only [Finset.image_insert,Finset.image_singleton] at eq
    exact bridge D T.x T.y _ _ eq
  have coreSum:=((inner.sum_comp (fun f=>charge D T.x T.y f.val)).trans
    (Finset.sum_subtype _ (fun _=>Iff.rfl) _).symm)
  have rimSum:=(outer.sum_comp (fun f=>exterior D f.val)).trans
    (Finset.sum_subtype _ (fun _=>Iff.rfl) _).symm
  have pairs:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>pairPay i)
  have bridges:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>bridgePay j)
  have xd : T.x∈deepSites M.diagram.center:=by rw [T.pair];simp
  have yd : T.y∈deepSites M.diagram.center:=by rw [T.pair];simp
  have ledger : (∑f∈layer D (Q D) 3,charge D T.x T.y f)=
      (∑f∈layer D (Q D) 3,area f upperRadius)-0.86*(2*Real.pi):=by
    simp only [charge,Finset.sum_sub_distrib,←Finset.mul_sum,
      Degrees.B18Actual.TenDegreeBill.central_angles M T.y yd]
  rw [Fin.sum_univ_add (a := 10) (b := 2)] at coreSum
  rw [Finset.sum_add_distrib,rimSum] at pairs
  rw [ledger] at coreSum
  have tariffTotal : (∑i : Fin 10,(tariff i:ℝ))=(4:ℝ)*(cap false:ℝ)+6*(cap true:ℝ):=by
    have h := congrArg (Rat.cast (K := ℝ)) sum_prices
    push_cast at h
    exact h
  rw [tariffTotal] at pairs
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at bridges
  norm_num [cap] at pairs
  linarith only [pairs,bridges,coreSum]

theorem impossible_of_lower (hm : M.diagram.m=30) (hb : M.diagram.B=18) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M)
    (a : T.a=3) (b : T.b=5)
    (cycle : (7.85+0.45)*(2*Real.pi)-16*1.65146-2.3345≤
       (∑f∈layer D (Q D) 3,area f upperRadius)+(∑f∈layer D (Q D) 2,exterior D f)) : False:=by
  linarith only [unequal_upper M hm hb T a b,cycle,Real.pi_gt_d6]
end
end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareOne
