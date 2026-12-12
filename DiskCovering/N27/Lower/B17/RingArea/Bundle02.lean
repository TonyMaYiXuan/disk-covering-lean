module

public import DiskCovering.N27.Lower.B17.RingArea.MarkedCore
public import DiskCovering.N27.Lower.B17.RingArea.Original
public import DiskCovering.N27.Lower.B17.RingArea.ThinMounts.Part00
public import DiskCovering.N27.Lower.B17.RingArea.ThinMounts.Part01
public import DiskCovering.N27.Lower.B17.RingArea.ThinMounts.Part02
public import DiskCovering.N27.Lower.B17.RingArea.ThinMounts.Part03
public import DiskCovering.N27.Lower.B17.RingArea.ThinMounts.Part04

@[expose] public section

section
namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Geometry.Basic (cross length)
open DiskCovering.Geometry.Circle (mirror)

open DiskCovering.N27.Lower.Classification.SupportWordEncoding DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.MarkedTriangle DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.MarkedDisk
open scoped BigOperators

noncomputable def distances (g : List Arm) (z : Port → Point) : ℝ :=
  (g.map fun e => sqDist (z e.1) (z e.2)).sum

private theorem reframe_lengths {n : Nat} (lo : 3≤n) (hi : n≤12) (shift : Fin n) (rev : Bool)
    (z : Fin n → Point) :
    (∑ i : Fin n, sqDist (z (shellVertex shift rev i)) (z (shellVertex shift rev (finRotate n i)))) =
    ∑ i : Fin n,sqDist (z i) (z (finRotate n i)) := by
  let edge := shellEdge shift rev
  let f (i : Fin n) := sqDist (z i) (z (finRotate n i))
  have inj : Function.Injective edge := shellEdge_injective hi shift rev
  have sides (i : Fin n) : sqDist (z (shellVertex shift rev i))
      (z (shellVertex shift rev (finRotate n i))) = f (edge i) := by
    have h := (of_decide_eq_true shellFrame_checked) (⟨n,by omega⟩ : Fin 13) lo shift i rev
    cases hr : rev
    · simp [hr] at h
      simp [hr,h.1,h.2,f,edge,sqDist]
    · simp [hr] at h
      simp [hr,h.1,h.2,f,edge,sqDist]
      ring
  simp only [sides]
  exact Equiv.sum_comp (Equiv.ofBijective edge ⟨inj,Finite.surjective_of_injective inj⟩) f

theorem canonical_core_marks {R : ℝ} {C : ActualCompetitor R} (P : Residual.PhaseClosure.ActualCanonicalParent.Data C)
    (hc : C.ownerCycle.count=17) (hn : 4≤P.word.length) (p : Price) :
    area (rim P.word.length) (point P hc)/2 -
    coeff p/4*distances (rim P.word.length) (point P hc) ≤ cap (18-P.word.length) P.word.length p*C.coveringRadius^2 := by
  let hb : C.owners.card=17 := C.ownerCycle_count.symm.trans hc
  have len : P.word.length = P.D.size := Residual.PhaseClosure.ActualCanonicalTarget.word_length C P.D P.A.f
  have hh := marked_core C P.D hb (len ▸ hn) p
  let z (i : Fin P.D.size) := C.centers (P.D.vertex i)
  let t (i : Fin P.D.size) := z (shellVertex P.A.f.shift P.A.f.reverse i)
  let q (i : Fin P.D.size) := mirror P.A.reverse (t i)
  have at0 (i : Fin P.D.size) : point P hc (.shell i.val)=q i :=
    congrArg (fun x => mirror P.A.reverse (C.centers x)) (shell_label P hc i)
  have at1 (i : Fin P.D.size) : point P hc (.shell ((i.val+1)%P.D.size))=q (finRotate P.D.size i) := by
    rw [←DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    exact at0 _
  have lens : distances (rim P.D.size) (point P hc) =
      ∑ i : Fin P.D.size,sqDist (q i) (q (finRotate P.D.size i)) := by
    simp only [distances,rim,List.map_map,Function.comp_def]
    rw [sum_range,←Fin.sum_univ_eq_sum_range]
    simp only [at0,at1]
  have cp := reframe_lengths P.D.size_ge_three (DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_size_le_twelve C P.D)
    P.A.f.shift P.A.f.reverse z
  have ca := shell_reframe P.D.size_ge_three (DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_size_le_twelve C P.D)
    P.A.f.shift P.A.f.reverse P.A.reverse z
  have hz := DiskCovering.N27.Lower.Classification.Area14.shell_area_nonneg C P.D
  change 0≤∑ i : Fin P.D.size,cross (z i) (z (finRotate P.D.size i))/2 at hz
  rw [←Finset.sum_div] at hh hz
  rw [len,rim_sum,lens]
  simp only [at0,at1,q,mirror_dist,t,cp,ca]
  split <;> linarith only [hh,hz]

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
end

section
namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.ThinMounted

def bank : WordBlock := joinWords [
  ThinMounts.Classification.Area17.Chunk00.block,
  ThinMounts.Classification.Area17.Chunk01.block,
  ThinMounts.Classification.Area17.Chunk02.block,
  ThinMounts.Classification.Area17.Chunk03.block,
  ThinMounts.Classification.Area17.Chunk04.block
]

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.ThinMounted
end

section
namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
open DiskCovering.N27.Lower.Classification (ActualCompetitor)



/-- A matched original support word, with any actual central graph and
any actual outer triangulation, is incompatible with the same radius. -/
theorem excluded {R : ℝ} {C : ActualCompetitor R} (P : Residual.PhaseClosure.ActualCanonicalParent.Data C)
    (hc : C.ownerCycle.count=17) (h : P.word ∈ ThinMounted.bank.val) : False :=
  ThinMounted.bank.property _ h C.coveringRadius (point P hc) C.radius_nonneg
    C.below_upper.le (original P hc)

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
end
