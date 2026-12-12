module

public import DiskCovering.N30.Lower.B18.K9.Shell.Equal.Angles
public import DiskCovering.N30.Lower.B18.K9.Shell.Score

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualOriginal
open Root (upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.Dominant Classification.EighteenFan.Dominant.Triangle
open B16.StarFaceGeometry Ears.NinePath.Ring DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineDual Zero.B18Actual.NineDual Dual.B18Actual.NineDual DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualChart DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualFacePrices
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)} {hk : P.size=9}
variable (T : Marking M P hk 3 3) (whole : originalBlock M.root=interiorSites M.diagram.center)
local notation "D" => M.diagram

def ang (r : Fin 22) (j : Fin 3):=angleAt (here T whole r j) (actual T whole r)
def boundary (r : Fin 22):=∑j,if 12≤(raw r j).val then ang T whole r j else 0
def areas (r : Fin 22):=area (actual T whole r) upperRadius-boundary T whole r/2

theorem matches_core (r : Fin 22) (j : Fin 3) (v : Fin 12) :
    here T whole r j=siteAt T v ↔ raw r j=Fin.ofNat 21 v.val:=by
  constructor
  · let z:=raw r j
    intro e
    by_cases inside:z.val<12
    · rw [here, site, dite_eq_left inside] at e
      have eq:=congrArg Fin.val (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.siteAt_injective T e)
      exact Fin.ext (by simpa only [Fin.ofNat,Nat.mod_eq_of_lt (show v.val<21 by omega)] using eq)
    · change site T whole z=siteAt T v at e
      rw [site,dite_eq_right inside] at e
      exact False.elim ((mem_interiorSites.mp (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.siteAt_interior T v)) (e ▸ M.diagram.boundary.owner_boundary _))
  · intro h
    exact (congrArg (site T whole) h).trans (core_site T whole v)

theorem summed_corner (few : ears D≤1) (r : Fin 22) (v : Fin 12) :
    (∑j : Fin 3,if raw r j=Fin.ofNat 21 v.val then ang T whole r j else 0)=angleAt (siteAt T v) (actual T whole r):=by
  let z:=here T whole r
  have live:=mounted T whole few r
  by_cases present : ∃j,raw r j=Fin.ofNat 21 v.val
  · obtain ⟨j,eq⟩:=present
    rw [Finset.sum_eq_single j]
    · simp only [eq,ite_true,ang,(matches_core T whole r j v).2 eq]
    · intro w _ diff
      rw [ite_eq_right (fun h : raw r w = Fin.ofNat 21 v.val => diff (distinct r (h.trans eq.symm)))]
    · simp
  · have no (j : Fin 3) : raw r j≠Fin.ofNat 21 v.val:=fun eq=>present ⟨j,eq⟩
    have absent : siteAt T v∉(actual T whole r).val:=by
      have row : (actual T whole r).val=Finset.univ.image z:=by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hx;exact live.1 j
        · rw [Finset.card_image_of_injective _ live.2, Finset.card_univ, Fintype.card_fin, (actual T whole r).card]
      intro mem
      rw [row] at mem
      obtain ⟨j,_,eq⟩:=Finset.mem_image.mp mem
      exact no j ((matches_core T whole r j v).1 eq)
    simp only [no,ite_false,Finset.sum_const_zero,angleAt,absent,dite_false]

theorem cost_split (p : Fin 4) (u : Pose) (few : ears D≤1) (r : Fin 22) :
    (∑j,rate (cangle p u r j)*ang T whole r j)=
      (∑v,rate (iffRate p u v)*angleAt (siteAt T v) (actual T whole r))-boundary T whole r/2:=by
  let z:=raw r
  have one (j : Fin 3) :
      rate (cangle p u r j)*ang T whole r j =
      (∑v : Fin 12,rate (iffRate p u v)*(if z j=Fin.ofNat 21 v.val then ang T whole r j else 0))-
      (if 12≤(z j).val then ang T whole r j else 0)/2:=by
    rw [angle_ok]
    by_cases h : (z j).val<12
    · let v : Fin 12:=⟨(z j).val,h⟩
      have eq : z j=Fin.ofNat 21 v.val:=Fin.ext (by simp [v,Fin.ofNat,Nat.mod_eq_of_lt (z j).isLt])
      rw [Finset.sum_eq_single v]
      · simp only [z] at h
        have hv : Fin.ofNat 12 (raw r j).val = v := Fin.ext (Nat.mod_eq_of_lt h)
        rw [ite_eq_left h, ite_eq_right (show ¬12≤(z j).val by dsimp only [z]; omega), eq, ite_eq_left rfl, hv, zero_div, sub_zero]
      · intro i _ diff
        have ne : z j≠Fin.ofNat 21 i.val:=fun x=>diff (Fin.ext (by
          have h':=congrArg Fin.val (eq.symm.trans x)
          simpa [Fin.ofNat,Nat.mod_eq_of_lt (show v.val<21 by omega),Nat.mod_eq_of_lt (show i.val<21 by omega)] using h'.symm))
        rw [ite_eq_right ne, mul_zero]
      · simp
    · have ne (i : Fin 12) : z j≠Fin.ofNat 21 i.val:=fun x=>h (by
        have q:=congrArg Fin.val x
        simp [Fin.ofNat,Nat.mod_eq_of_lt (show i.val<21 by omega)] at q;omega)
      simp only [show ¬(raw r j).val<12 from h,ite_false,ite_eq_left (Nat.le_of_not_gt h),ne,
        mul_zero,Finset.sum_const_zero,zero_sub]
      norm_num [rate]; ring
  simp_rw [one]
  dsimp only [z]
  rw [Finset.sum_sub_distrib,←Finset.sum_div,Finset.sum_comm]
  simp_rw [←Finset.mul_sum,summed_corner T whole few r]
  rfl

theorem original_area (hm : M.diagram.m=30) (hb : M.diagram.B=18) (few : ears D≤1) :
    (∑r,areas T whole r)=(∑f∈layer D (Q D) 3,area f upperRadius)+∑f∈layer D (Q D) 2,rimBill f:=by
  let c:=centralEquiv T whole hm hb (by decide) few
  let e:=rimEquiv T whole hm hb (by decide) few
  have central : (∑i : Fin 13,area (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.originalFace T whole (.inl i)) upperRadius)=∑f∈layer D (Q D) 3,area f upperRadius:=
    (c.sum_comp (fun f=>area f.val upperRadius)).trans (Finset.sum_subtype _ (fun _=>Iff.rfl) (fun f=>area f upperRadius)).symm
  have ext : (∑i : Fin 9,rimBill (outside T whole i))=∑f∈layer D (Q D) 2,rimBill f:=
    (e.sum_comp (fun f=>rimBill f.val)).trans (Finset.sum_subtype _ (fun _=>Iff.rfl) rimBill).symm
  rw [Fin.sum_univ_add (a:=13) (b:=9),←central,←ext]
  congr 1 <;> apply Finset.sum_congr rfl
  · intro i _
    have eq : ∀(i : Fin 13) (j : Fin 3),¬12≤(raw (Fin.castAdd 9 i) j).val:=by decide +kernel
    simp only [areas,boundary,eq,ite_false,Finset.sum_const_zero,zero_div,sub_zero,actual,Fin.addCases_left]
  · intro i _
    have eq : ∀(i : Fin 9) (j : Fin 3),12≤(raw (Fin.natAdd 13 i) j).val ↔ j=2:=by decide +kernel
    simp [areas,boundary,ang,actual,eq,(on_rim T whole i).2.2,rimBill,outside_sector T whole few]; ring

end
end DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualOriginal
