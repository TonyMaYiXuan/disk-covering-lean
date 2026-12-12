module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.ExteriorBudget
public import DiskCovering.N28.Lower.B18.PortArea

@[expose] public section

/-! The retained 17-owner polygon removes the signed area of its actual
owner triangle on positions 16, 17 and 0. Its remaining 35 faces still
contain every face incident to an interior deep site. -/

namespace DiskCovering.N28.Lower.B18.OriginalDeployment.Chart
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.N28.Lower.B18.PortShape DiskCovering.N28.Lower.Energy.Area.Network
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (cycle siteAt triangleCap)
open Classification.AnnularReading Geometry.Basic.OrthogonalPhase
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.Radial.BoundaryFaceOrientation Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral
open scoped Classical BigOperators
noncomputable section

variable {d : Fin 28 → Point} {C : BoundaryCycle d} {s : Shape} {rev : Bool}
variable (L : Chart s C rev)

theorem cycle_value {n t : Nat} (P : Fin n → Point)
    (h : ∀ i : Fin n,L.point (siteAt (t+i.val))=P i) :
    area (cycle t n) L.point=(∑ i,cross (P i) (P (finRotate n i)))/2 := by
  unfold area cycle
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,Int.cast_one,one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [←Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i,h,h]

private theorem clip_last (p : Fin 18→Point) :
    (∑ i : Fin 17,cross (p i.castSucc) (p (finRotate 17 i).castSucc))/2=
    (∑ i : Fin 18,cross (p i) (p (finRotate 18 i)))/2-
    (cross (p 16) (p 17)+cross (p 17) (p 0)+cross (p 0) (p 16))/2 := by
  simp [Fin.sum_univ_succ,finRotate_apply,cross]
  ring

private abbrev owner (i : Fin 18) := C.owner (L.owners.map i)

private theorem ear_face (hcut : s.cut.isSome=true) :
    ∃ E : VoronoiFace d, E.val={L.owner 16,L.owner 17,L.owner 0} := by
  have hf : [34,35,18] ∈ faces s := by simp [faces,hcut]
  obtain ⟨E,legs⟩ := L.original _ hf
  have mem (i : Fin 18) (h : 18+i.val ∈ [34,35,18]) : L.owner i ∈ E.val := by
    simpa only [owner,L.owner_eq] using (legs _ h).2.2
  have h₁ := mem 16 (by decide)
  have h₂ := mem 17 (by decide)
  have h₀ := mem 0 (by decide)
  have inj : Function.Injective L.owner := C.owner_injective.comp L.owners.map.injective
  have h₁₂ : L.owner 16 ≠ L.owner 17 := inj.ne (by decide)
  have h₁₀ : L.owner 16 ≠ L.owner 0 := inj.ne (by decide)
  have h₂₀ : L.owner 17 ≠ L.owner 0 := inj.ne (by decide)
  refine ⟨E,(Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact h₁
    · exact h₂
    · exact h₀
  · simp [E.card,h₁₂,h₁₀,h₂₀]

private theorem ear_signed (hn : NormalizedCover d upperRadius)
    (E : VoronoiFace d) (hset : E.val={L.owner 16,L.owner 17,L.owner 0}) :
    let p := fun i => reflected rev (d (L.owner i))
    Geometry.UnitDiskVoronoi.VoronoiStarArea.area E=(cross (p 16) (p 17)+cross (p 17) (p 0)+cross (p 0) (p 16))/2 := by
  dsimp only
  have inj : Function.Injective L.owner := C.owner_injective.comp L.owners.map.injective
  have x : L.owner 16∈E.val := by simp [hset]
  have y : L.owner 17∈E.val := by simp [hset]
  have z : L.owner 0∈E.val := by simp [hset]
  have hh : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  by_cases b : rev=true
  · have st := L.owners.step 17
    have co : C.next (L.owners.map 0)=L.owners.map 17 := by simpa [b,(boundary_next_eq_finRotate C)] using st
    have dir := boundary_face_directed C hn hh (L.owners.map 0) E z (co.symm ▸ y)
    rw [co] at dir
    have hset' : E.val={L.owner 0,L.owner 17,L.owner 16} := by rw [hset]; ext i; simp [or_comm,or_left_comm]
    have h := B16.LowDegree.ElevenShell.face_value_of_edge hn E hset'
      (inj.ne (by decide)) (inj.ne (by decide)) dir
    simp only [b,reflected,ite_true,reflect_cross]
    dsimp only [Geometry.UnitDiskVoronoi.VoronoiStarArea.area,cross] at h ⊢
    linarith only [h]
  · have st := L.owners.step 16
    have co : C.next (L.owners.map 16)=L.owners.map 17 := by
      rw [ite_eq_right b] at st
      simpa [(boundary_next_eq_finRotate C)] using st.symm
    have dir := boundary_face_directed C hn hh (L.owners.map 16) E x (co.symm ▸ y)
    rw [co] at dir
    have h := B16.LowDegree.ElevenShell.face_value_of_edge hn E hset
      (inj.ne (by decide)) (inj.ne (by decide)) dir
    simp [Geometry.UnitDiskVoronoi.VoronoiStarArea.area,reflected,b,h]

theorem clipped_outer (hn : NormalizedCover d upperRadius) (hcut : s.cut.isSome=true)
    {z : Fin 28} (hz : z∉unitBoundaryCells d)
    (hc : DiskCovering.N28.Lower.B18.PortArea.Credit s (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card) :
    area (cycle 18 (ownerCount s)) L.point ≤ (outerCap s:ℝ)*(U:ℝ)^2 := by
  obtain ⟨E,hE⟩ := L.ear_face hcut
  let p (i : Fin 18) := reflected rev (d (L.owner i))
  have seventeen := L.cycle_value (t:=18) (fun i : Fin 17 => p i.castSucc)
    (fun i => L.owner_point i.castSucc)
  have eighteen := L.cycle_value (t:=18) p (fun i => L.owner_point i)
  rw [clip_last p,←eighteen,←L.ear_signed hn E hE,L.owner_area hn] at seventeen
  have sub (f : VoronoiFace d) (hf : z∈f.val) : f∈(Finset.univ.erase E) := by
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    rintro rfl
    rw [hE] at hf
    simp only [Finset.mem_insert,Finset.mem_singleton] at hf
    rcases hf with rfl|rfl|rfl <;> exact hz (C.owner_boundary _)
  have paid := DiskCovering.N28.Lower.B18.PortArea.filled hn hz hc (Finset.univ.erase E) sub
  have hh : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  have h18 : C.count=18 := by simpa using (Fintype.card_congr L.owners.map).symm
  have n : Fintype.card (VoronoiFace d)=36 := by
    rw [Fintype.card_coe]
    have := face_count C hn hh
    omega
  rw [Finset.card_erase_of_mem (Finset.mem_univ E),Finset.card_univ,n] at paid
  have hsum := Finset.sum_erase_add Finset.univ Geometry.UnitDiskVoronoi.VoronoiStarArea.area (Finset.mem_univ E)
  simp only [ownerCount,hcut,ite_true,outerCap,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat]
  change (∑ f ∈ Finset.univ.erase E,Geometry.UnitDiskVoronoi.VoronoiStarArea.area f) ≤
    (35*(triangleCap:ℝ)-(s.credit:ℝ))*upperRadius^2 at paid
  unfold upperRadius at paid
  rw [seventeen]
  linarith only [hsum,paid]

/-- Once the original positive shell filling and its distinct selected ears
are identified, both owner alternatives use the same original deep star. -/
theorem excluded_of_inner_filling {clipped : Bool} {key : Nat}
    (hk : key ∈ (if clipped then DiskCovering.N28.Lower.B18.OneEar.keyGroups else K9.NineShell.keyGroups).flatten)
    (hs : DiskCovering.N28.Lower.B18.PortShape.read clipped key=some s) (hn : NormalizedCover d upperRadius)
    {z : Fin 28} (hz : z∉unitBoundaryCells d)
    (hc : DiskCovering.N28.Lower.B18.PortArea.Credit s (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card)
    (T : Finset (VoronoiFace d)) (count : T.card+s.marks.length=9)
    (contains : ∀ f : VoronoiFace d,z∈f.val → f∈T)
    (boundary : area (rim s) L.point=∑ f∈T,Geometry.UnitDiskVoronoi.VoronoiStarArea.area f) : False := by
  apply L.excluded hk hs hn
  · cases e : s.cut with
    | none => exact L.uncut_outer hn e hz hc
    | some c => exact L.clipped_outer hn (by simp [e]) hz hc
  · rw [boundary]
    have h := DiskCovering.N28.Lower.B18.PortArea.filled hn hz hc T contains
    have card : (T.card:ℝ)=9-(s.marks.length:ℝ) := by
      have h : (T.card:ℝ)+(s.marks.length:ℝ)=9 := by exact_mod_cast count
      linarith
    simpa [innerCap,card,upperRadius] using h

end
end DiskCovering.N28.Lower.B18.OriginalDeployment.Chart
