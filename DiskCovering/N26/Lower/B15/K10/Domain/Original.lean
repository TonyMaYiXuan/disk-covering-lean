module

public import DiskCovering.N26.Lower.B15.K10.Domain.Data

@[expose] public section

namespace DiskCovering.N26.Lower.B15.K10.Domain.Residual.B15TenDomain
open DiskCovering.N26.Lower.Exact (workingUpper)
open Blocks.Residual.B15TenDomain (openWords)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)

open Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N26.Lower.Minimality Macro.Residual.B15Macro

/-- The actual ten-shell support order admits an explicit cut in a surviving directed word. -/
theorem original {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=15) (cap : R≤workingUpper) (ten : A.rim.size=10) (b : Fin A.rim.size) :
    ∃ cut : Fin A.rim.size, Minimality.NineRings.word D A hb cut∈openWords := by
  let w := Minimality.NineRings.word D A hb b
  have mem := Minimality.WordDomain.membership D A hb cap hm b
  have admitted : Minimality.WordDomain.admitted w=true := (List.mem_filter.mp mem).2
  have len : w.length=10 := (Minimality.NineRings.length D A hb b).trans ten
  have sum : w.sum=15 := Minimality.NineRings.sum D A hb cap hm b
  have small (a : Nat) (ha : a∈w) : a≤4 := by
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp ha
    have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp admitted).2 ⟨i,hi⟩ (List.mem_finRange _)
    exact e ▸ (of_decide_eq_true ok).1
  obtain ⟨d,tail,hw⟩ : ∃ d tail,w=d::tail := by cases h : w with
    | nil => simp [h] at len
    | cons d tail => exact ⟨d,tail,rfl⟩
  have bound := small d (by rw [hw]; exact List.mem_cons_self)
  have ingroup : w∈group d := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨tail,?_,hw.symm⟩,admitted⟩
    have ht := bounded_mem tail (fun a ha => small a (by rw [hw]; exact List.mem_cons_of_mem d ha))
    rw [hw,List.length_cons] at len
    rw [hw,List.sum_cons] at sum
    simpa only [show tail.length=9 by omega,show tail.sum=15-d by omega] using ht
  obtain ⟨data,ok⟩ := served ⟨d,by omega⟩
  obtain ⟨x,found⟩ := selected ok ingroup
  let j := x/3%10
  let c := Minimality.FullRim.sector A b j
  have rotate : w.rotate j=Minimality.NineRings.word D A hb c := rotate_supports (D:=D) (A:=A) (steps:=Minimality.EightSteps.step D A hb) (b:=b) (j:=j)
  rw [show w.rotate (x/3%10)=Minimality.NineRings.word D A hb c from rotate] at found
  unfold target at found
  split at found
  · have inside := List.mem_toArray.mp (Array.mem_of_getElem? found)
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp (show _∈macroTable from inside)
    obtain ⟨listed,flags⟩ := List.mem_filter.mp hp
    obtain ⟨_,kind,indices⟩ := of_decide_eq_true flags
    have m : (⟨Minimality.NineRings.word D A hb c,0,[]⟩ : Pattern)∈refuted := by
      cases p with
      | mk word k ix => simp_all
    exact (Minimality.NineRings.excludes D A hb (by omega) c m cap).elim
  · split at found
    · have inside := List.mem_toArray.mp (Array.mem_of_getElem? found)
      obtain ⟨p,hp,same⟩ := List.mem_map.mp (show _∈priceTable from inside)
      obtain ⟨listed,flags⟩ := List.mem_filter.mp hp
      obtain ⟨size,mode⟩ := of_decide_eq_true flags
      have within : Priced.Residual.B15Priced.Within D A p.spec :=
        ⟨Or.inr size,size.trans ten.symm,fun h => by omega,fun h => by omega⟩
      exact (Priced.Residual.B15Priced.excludes_actual D A hm hb cap c p listed same within).elim
    · exact ⟨c,List.mem_toArray.mp (Array.mem_of_getElem? found)⟩

end DiskCovering.N26.Lower.B15.K10.Domain.Residual.B15TenDomain
