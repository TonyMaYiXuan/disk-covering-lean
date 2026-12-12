module

public import DiskCovering.N24.Lower.B15.ZeroFans
public import DiskCovering.N24.Lower.B15.Rings.ActualClock
public import DiskCovering.N24.Lower.B15.Rings.Wedges

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.Admissible
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B14 B14.OwnerFan DiskCovering.N24.Lower.B15.Circle Circle.CoreCatalogue Circle.CoreLabels DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.N24.Lower.B15.Rings.ActualClock
open scoped Classical
noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D) (H : ActualLayer D C)
variable (L : Labels D C) (a : Action) (g : Core)

def masked (j : Fin 8) := (List.range 8).filter (fun k=>(masks.getD (8*g.val+k) 0).toNat.testBit j.val)

theorem zero_core (classified : (family D C L).image vertices=pattern g a) (j : Fin 8)
    (u : guard D C (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous C.rim (order D C H a j))=guard D C (order D C H a j)) :
    2≤(masked g j).length := by
  let s:=order D C H a j
  let v:=Fin.castAdd 1 j
  have tag : L.site (act a v)=C.rim.vertex s :=
    (congrArg L.site (site_act a j)).trans (shell_cast D C L H.shells (sitePort a j))
  have h:=(DiskCovering.N24.Lower.B15.ZeroFans.zero_degree D C s u).2
  obtain ⟨f,hf,k,hk,ne⟩:=Finset.one_lt_card.mp h
  have decode (f : D.Face) (hf : f∈DiskCovering.N24.Lower.B15.ZeroFans.coreFaces D C s) :
      ∃ n : Fin 8,n.val∈masked g j ∧ vertices (encoded D C L f)=(bits g n).image (act a) := by
    obtain ⟨atSite,sub⟩:=(Finset.mem_filter.mp hf).2
    have core : f∈original D C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub⟩
    have matchCore : vertices (encoded D C L f)∈pattern g a := by
      rw [←classified];exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ core)
    obtain ⟨n,_,eq⟩:=Finset.mem_image.mp matchCore
    have occ : act a v∈vertices (encoded D C L f) := (Circle.CoreIncidence.occurs D C L core _).mpr (tag.symm ▸ atSite)
    rw [←eq] at occ
    obtain ⟨z,zs,hit⟩:=Finset.mem_image.mp occ
    have same:=DiskCovering.N24.Lower.B15.Rings.Capacity.central_inj D C L a (congrArg L.site hit)
    subst z
    exact ⟨n,List.mem_filter.mpr ⟨List.mem_range.mpr n.isLt,(Finset.mem_filter.mp zs).2⟩,eq.symm⟩
  obtain ⟨n,nm,N⟩:=decode f hf
  obtain ⟨m,mm,M⟩:=decode k hk
  have different : n.val≠m.val := by
    intro eq
    have id : n=m:=Fin.ext eq
    have equal:=N.trans ((congrArg (fun i=>(bits g i).image (act a)) id).trans M.symm)
    apply ne
    apply Subtype.ext
    ext x
    have sf:=(Finset.mem_filter.mp hf).2.2
    have sk:=(Finset.mem_filter.mp hk).2.2
    have F : f∈original D C:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,sf⟩
    have K : k∈original D C:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,sk⟩
    by_cases belongs : x∈originalBlock C.root
    · have recovered :=recover D C L belongs
      have A:=Circle.CoreIncidence.occurs D C L F (index D C L x)
      have B:=Circle.CoreIncidence.occurs D C L K (index D C L x)
      rw [recovered] at A B
      exact A.symm.trans ((show _↔_ by change _∈vertices (encoded D C L f) ↔ _∈vertices (encoded D C L k);rw [equal]).trans B)
    · exact ⟨fun p=>False.elim (belongs (sf p)),fun p=>False.elim (belongs (sk p))⟩
  have enough : 1<(masked g j).toFinset.card := Finset.one_lt_card.mpr
    ⟨n.val,List.mem_toFinset.mpr nm,m.val,List.mem_toFinset.mpr mm,different⟩
  exact enough.trans_le (masked g j).toFinset_card_le

theorem equal_guards {s : Fin C.rim.size} (zero : DiskCovering.N24.Lower.B15.OuterSizes.steps D C s=0) :
    guard D C (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous C.rim s)=guard D C s := by
  have E:=end_supports D C s
  have id : (⟨1,by have:=(star D C s).length_ge_two;omega⟩ : Fin (star D C s).length)=
      ⟨(star D C s).length-2,by have:=(star D C s).length_ge_two;omega⟩ := by
    apply Fin.ext;change 1=(star D C s).length-2
    change (star D C s).length-3=0 at zero
    have := E.1;omega
  apply D.owner_injective
  rw [guard_label,guard_label,←E.2.1,←E.2.2,id]

theorem active_count (hr : R≤comparisonRadius) (hb : D.B=15) :
    (B14.SupportCircle.used D C.rim).card=((List.finRange 8).filter (fun j=>0<len D C H a j)).length := by
  obtain ⟨V⟩:=DiskCovering.N24.Lower.B15.GuardRuns.cut D C H hr hb
  let Q:=DiskCovering.N24.Lower.B15.Rings.Wedges.order D C H a
  let u (i : Fin 8):=Q.symm (V.site i)
  let p:=(List.finRange 8).filter (fun j=>0<len D C H a j)
  have inj : Function.Injective u:=Q.symm.injective.comp V.site.injective
  have transfer : (DiskCovering.N24.Lower.B15.GuardRuns.first D C V).image u⊆p.toFinset := by
    intro i hi
    obtain ⟨k,yes,rfl⟩:=Finset.mem_image.mp hi
    have pos : 0<len D C H a (u k) := by
      by_contra! h
      have z:=equal_guards D C (s:=order D C H a (u k)) (by change len D C H a (u k)=0;omega)
      have id : order D C H a (u k)=V.site k:=Q.apply_symm_apply _
      rw [id] at z
      have prior : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous C.rim (V.site k)=V.site ((finRotate 8).symm k) := by
        apply (finRotate _).injective
        rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous,←V.next,Equiv.apply_symm_apply]
      rw [prior] at z
      change DiskCovering.N24.Lower.B15.GuardRuns.value D C V ((finRotate 8).symm k)=DiskCovering.N24.Lower.B15.GuardRuns.value D C V k at z
      rcases (Finset.mem_filter.mp yes).2 with zero|different
      · subst k
        have idx : (finRotate 8).symm 0=7 := by decide +kernel
        rw [idx] at z
        exact DiskCovering.N24.Lower.B15.GuardRuns.lasts_different D C H V z
      · exact different z
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true pos⟩)
  have back : p.toFinset⊆(DiskCovering.N24.Lower.B15.GuardRuns.first D C V).image u := by
    intro j hj
    let k:=V.site.symm (Q j)
    have id : V.site k=Q j:=V.site.apply_symm_apply _
    have ok : u k=j := Q.symm_apply_eq.mpr id
    refine Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ?_⟩,ok⟩
    intro e
    have prior : V.site ((finRotate 8).symm k)=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous C.rim (V.site k) := by
      apply (finRotate _).injective
      rw [←V.next,Equiv.apply_symm_apply,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous]
    change guard D C (V.site ((finRotate 8).symm k))=guard D C (V.site k) at e
    rw [prior,id] at e
    have zero:=(DiskCovering.N24.Lower.B15.ZeroFans.zero_degree D C (Q j) e).1
    have positive:=of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hj)).2
    change 0<(star D C (Q j)).length-3 at positive
    omega
  have nd : p.Nodup := (List.nodup_finRange _).filter _
  calc
    (B14.SupportCircle.used D C.rim).card=(DiskCovering.N24.Lower.B15.GuardRuns.first D C V).card:=(DiskCovering.N24.Lower.B15.GuardRuns.first_card D C V).symm
    _=((DiskCovering.N24.Lower.B15.GuardRuns.first D C V).image u).card:=(Finset.card_image_of_injective _ inj).symm
    _=p.toFinset.card:=congrArg Finset.card (Finset.Subset.antisymm transfer back)
    _=p.length:=List.toFinset_card_of_nodup nd

theorem six_positive (hr : R≤comparisonRadius) (hb : D.B=15) :
    6≤((List.finRange 8).filter (fun j=>0<len D C H a j)).length :=
  H.guards.trans_eq (active_count D C H a hr hb)

end
end DiskCovering.N24.Lower.B15.Rings.Admissible
