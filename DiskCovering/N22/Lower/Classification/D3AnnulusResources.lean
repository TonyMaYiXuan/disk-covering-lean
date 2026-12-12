module

public import DiskCovering.N22.Lower.Classification.D3AnnulusOriginalOrder
public import DiskCovering.N22.Lower.Classification.D3WheelResources
meta import DiskCovering.N22.Lower.Classification.D3AnnulusOriginalOrder

@[expose] public section

/-! Actual owner sets for the D3 annulus, and the ear-to-large-fan
adjacency consequence.  The disjointness argument uses the original
support identities and the fact that the deleted ear tip is absent from
the core.  No disjoint-window or resource inequality is assumed. -/

namespace DiskCovering.N22.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle.D3Annulus
open Residual.Classification.StrictVoronoiCover.ActualAngularCycle (fourteen_seven_full_wheel)

variable {D : StrictVoronoiCover} {C : D.ActualAngularCycle} (A : C.D3Annulus)

def fanOwners (i : Fin C.cycle.length) : Finset (Fin D.B) :=
  Finset.univ.image (fun t : Fin (A.gap i+2) => A.fanOwner i t.val)

theorem fan_start (i : Fin C.cycle.length) : A.fanOwner i 0=C.previousOwner i :=
  A.support_owner (C.previous i)

theorem fan_end (i : Fin C.cycle.length) : A.fanOwner i (A.gap i+1)=C.nextOwner i := by
  rw [fanOwner,A.support_successor,A.support_owner]

theorem fan_owners_card (i : Fin C.cycle.length) : (A.fanOwners i).card=A.gap i+2 := by
  have hrotation : ∀ n:ℕ,n=13 ∨ n=14 → ∀ a:Fin n,
      Function.Injective (fun t:Fin n => (finRotate n)^[t.val] a) := by
    intro n hn
    rcases hn with rfl | rfl <;> native_decide
  have hle : A.gap i+2≤A.count := by
    have hg := A.gap_le_two i
    rcases A.count_cases with h | h <;> omega
  have hinj : Function.Injective (fun t : Fin (A.gap i+2) => A.fanOwner i t.val) := by
    intro t u htu
    have he := A.owner_injective htu
    have he' : (⟨t.val,lt_of_lt_of_le t.isLt hle⟩:Fin A.count)=
        ⟨u.val,lt_of_lt_of_le u.isLt hle⟩ :=
      hrotation A.count A.count_cases (A.supportIndex (C.previous i)) he
    exact Fin.ext (congrArg (fun k : Fin A.count => k.val) he')
  rw [fanOwners,Finset.card_image_of_injective _ hinj]
  simp

theorem previous_mem_fan (i : Fin C.cycle.length) : C.previousOwner i∈A.fanOwners i :=
  Finset.mem_image.mpr ⟨⟨0,by omega⟩,Finset.mem_univ _,A.fan_start i⟩

theorem next_mem_fan (i : Fin C.cycle.length) : C.nextOwner i∈A.fanOwners i :=
  Finset.mem_image.mpr ⟨⟨A.gap i+1,by omega⟩,Finset.mem_univ _,A.fan_end i⟩

theorem actual_fan (i : Fin C.cycle.length) :
    D.OwnerFanAt (C.cycle.vertex i) (A.fanOwners i) := by
  intro o ho
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp ho
  by_cases ht : t.val<A.gap i+1
  · let j : Fin (A.gap i+1) := ⟨t.val,ht⟩
    refine ⟨A.face i j,?_,?_⟩
    · rw [A.face_eq]; simp
    · rw [A.face_eq]
      simp [fanOwner,j]
  · have hlast : t.val=A.gap i+1 := by have h := t.isLt; omega
    let j : Fin (A.gap i+1) := ⟨A.gap i,by omega⟩
    refine ⟨A.face i j,?_,?_⟩
    · rw [A.face_eq]; simp
    · rw [A.face_eq]
      simp [fanOwner,j,hlast]

theorem fan_support_set (i : Fin C.cycle.length) :
    A.fanOwners i∩C.supportOwners={C.previousOwner i,C.nextOwner i} := by
  ext o
  constructor
  · intro ho
    obtain ⟨t,_,ht⟩ := Finset.mem_image.mp (Finset.mem_inter.mp ho).1
    have hs := (Finset.mem_inter.mp ho).2
    have hused : A.fanOwner i t.val∈C.supportOwners := ht.symm ▸ hs
    have hle : t.val≤A.gap i+1 := by have h := t.isLt; omega
    rcases A.fan_support_only_endpoints i t.val hle hused with hzero | hlast
    · exact Finset.mem_insert.mpr (Or.inl (ht.symm.trans
        (by simpa only [hzero] using A.fan_start i)))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
        (ht.symm.trans (by simpa only [hlast] using A.fan_end i))))
  · intro ho
    rcases Finset.mem_insert.mp ho with rfl | ho
    · exact Finset.mem_inter.mpr ⟨A.previous_mem_fan i,
        (C.mem_supportOwners _).mpr ⟨C.previous i,rfl⟩⟩
    · have he := Finset.mem_singleton.mp ho
      subst o
      exact Finset.mem_inter.mpr ⟨A.next_mem_fan i,(C.mem_supportOwners _).mpr ⟨i,rfl⟩⟩

theorem fan_support_card (hB : D.B=14) (hk : C.cycle.length=7)
    (i : Fin C.cycle.length) : (A.fanOwners i∩C.supportOwners).card=2 := by
  rw [A.fan_support_set]
  have hK := C.d3_seven_owner_count hB hk
  exact Finset.card_pair (C.equal_count_incident_different (by omega) i)

theorem ear_tip_not_in_fan (o : Fin D.B) (ho : A.ear=some o)
    (i : Fin C.cycle.length) : o∉A.fanOwners i := by
  intro hmem
  obtain ⟨t,_,ht⟩ := Finset.mem_image.mp hmem
  have hr := (A.owner_range o).mp
    ⟨(finRotate A.count)^[t.val] (A.supportIndex (C.previous i)),ht⟩
  exact hr ho

theorem ear_fan_disjoint (hB : D.B=14) (hk : C.cycle.length=7)
    (o : Fin D.B) (ho : A.ear=some o) (e i : Fin C.cycle.length)
    (hp : C.previousOwner e=D.ownerPrevious o)
    (hn : C.nextOwner e=D.boundary.next o)
    (hie : i≠e) (hip : i≠C.previous e) (hin : i≠finRotate C.cycle.length e) :
    Disjoint (D.earOwnerSet o) (A.fanOwners i) := by
  have hK := C.d3_seven_owner_count hB hk
  have hcount : C.cycle.length=C.K := by omega
  have hinj := C.owners_injective_of_equal_count hcount
  apply Finset.disjoint_left.mpr
  intro p hpe hpf
  simp only [DiskCovering.N22.Lower.Classification.StrictVoronoiCover.earOwnerSet,Finset.mem_insert,Finset.mem_singleton] at hpe
  have hsupport (p : Fin D.B) (hpi : p∈A.fanOwners i) (hpU : p∈C.supportOwners) :
      p=C.previousOwner i ∨ p=C.nextOwner i := by
    have h := Finset.mem_inter.mpr ⟨hpi,hpU⟩
    rw [A.fan_support_set] at h
    simpa only [Finset.mem_insert,Finset.mem_singleton] using h
  rcases hpe with heq | heq | heq <;> subst p
  · have hpU : D.ownerPrevious o∈C.supportOwners := by
      rw [← hp]
      exact (C.mem_supportOwners _).mpr ⟨C.previous e,rfl⟩
    rcases hsupport _ hpf hpU with h | h
    · have heq : C.previous e=C.previous i := hinj (hp.trans h)
      have hei := congrArg (finRotate C.cycle.length) heq
      rw [C.next_previous,C.next_previous] at hei
      exact hie hei.symm
    · exact hip (hinj (hp.trans h)).symm
  · exact A.ear_tip_not_in_fan o ho i hpf
  · have hpU : D.boundary.next o∈C.supportOwners := by
      rw [← hn]
      exact (C.mem_supportOwners _).mpr ⟨e,rfl⟩
    rcases hsupport _ hpf hpU with h | h
    · have heq : e=C.previous i := hinj (hn.trans h)
      have hei := congrArg (finRotate C.cycle.length) heq
      rw [C.next_previous] at hei
      exact hin hei.symm
    · exact hie (hinj (hn.trans h)).symm

/-- A true gap-two fan must be adjacent to the actual ear location.
The excluded case supplies two disjoint sets of original arcs to the
already proved full-wheel ear/far-fan resource theorem. -/
theorem ear_adjacent_two (hB : D.B=14) (hk : C.cycle.length=7)
    (o : Fin D.B) (ho : A.ear=some o)
    (e : Fin C.cycle.length) (hge : A.gap e=0)
    (hp : C.previousOwner e=D.ownerPrevious o)
    (hn : C.nextOwner e=D.boundary.next o)
    (i : Fin C.cycle.length) (hi : A.gap i=2) :
    i=finRotate C.cycle.length e ∨ i=C.previous e := by
  by_contra hbad
  push Not at hbad
  have hie : i≠e := by rintro rfl; omega
  have hdis := A.ear_fan_disjoint hB hk o ho e i hp hn hie hbad.2 hbad.1
  have hear := (A.ear_iff o).mp ho
  obtain ⟨f,hf⟩ := hear
  have htip : o∉C.supportOwners := C.outerEar_tip_not_support o ⟨f,hf⟩
  have hends := C.fourteen_outerEar_endpoints_supported hB hk o ⟨f,hf⟩
  have hset : D.earOwnerSet o∩C.supportOwners={D.ownerPrevious o,D.boundary.next o} := by
    ext p
    simp only [Finset.mem_inter,DiskCovering.N22.Lower.Classification.StrictVoronoiCover.earOwnerSet,
      Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨h,hU⟩
      rcases h with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact False.elim (htip hU)
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl,hends.1⟩
      · exact ⟨Or.inr (Or.inr rfl),hends.2⟩
  have hne : D.ownerPrevious o≠D.boundary.next o := by
    rw [← hp,← hn]
    have hK := C.d3_seven_owner_count hB hk
    exact C.equal_count_incident_different (by omega) e
  have hsused : (D.earOwnerSet o∩C.supportOwners).card=2 := by
    rw [hset]
    exact Finset.card_pair hne
  exact C.d3_wheel_ear_far_fan_impossible hB hk ((Residual.Classification.StrictVoronoiCover.ActualAngularCycle.fourteen_seven_full_wheel C) hB hk)
    f i (D.earOwnerSet o) (A.fanOwners i) (D.earOwnerSet_card hB o)
    (by rw [A.fan_owners_card,hi]) hdis (D.ear_face_members hf) (A.actual_fan i)
    hsused (A.fan_support_card hB hk i)

end StrictVoronoiCover.ActualAngularCycle.D3Annulus


end
end DiskCovering.N22.Lower.Classification
