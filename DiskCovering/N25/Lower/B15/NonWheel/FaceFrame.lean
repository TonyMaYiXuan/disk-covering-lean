module

public import DiskCovering.N25.Lower.B15.NonWheel.Coordinates

@[expose] public section

/-! The long empty arc of a group of shoulders reverses with the entire
outer circle. Derive the endpoint in the word's chosen frame. -/
namespace DiskCovering.N25.Lower.B15.NonWheel.FaceFrame
open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.Radial.BoundaryPhase K9.Exterior.NineExterior
open K9.Exterior.NineExterior.SwitchPaths K9.Exterior.NineExterior.WindowReplay K9.Exterior.NineExterior.WindowFrame
open K9.Exterior.NineExterior.WindowProgram K9.Exterior.NineExterior.OccupiedArc K9.Exterior.NineExterior.FaceGap

abbrev I := Fin 15

theorem injective (m : CyclicMap 15) : Function.Injective (image m) := by
  intro x y eqn
  have h := congrArg Fin.val eqn
  have := x.isLt; have := y.isLt; have := m.shift.isLt
  apply Fin.ext
  cases hr : m.reversed <;> simp [image,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,hr] at h <;> omega

private theorem segment (a b z : I) : width a z≤width a b ↔ width z b≤width a b := by
  have := a.isLt; have := b.isLt; have := z.isLt
  simp only [width]
  split_ifs <;> omega

theorem reverseCandidate (m : CyclicMap 15) {S : Finset I} {u v : I}
    (e : (u,v)∈endpoints (S.image (image m))) :
    ∃a b,(a,b)∈endpoints S ∧ u=start m a b ∧ v=stop m a b := by
  have eh := Finset.mem_filter.mp e
  obtain ⟨key,order⟩ := Bool.and_eq_true_iff.mp eh.2
  obtain ⟨diff,um,vm,large⟩ := of_decide_eq_true key
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp um
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp vm
  have ord := (Finset.checkAll_eq_true _ _).mp order
  have distinct : i≠j := fun he=>diff (congrArg (image m) he)
  cases hr : m.reversed
  · have wid (a b : I) : width (image m a) (image m b)=width a b := by
      simpa only [start,stop,hr,Bool.false_eq_true,ite_false] using width_change m a b
    refine ⟨i,j,Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,?_⟩,
      by simp [start,hr],by simp [stop,hr]⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true ⟨distinct,hi,hj,by simpa only [complementWidth,wid] using large⟩,
      (Finset.checkAll_eq_true _ _).mpr ?_⟩
    intro z hz
    have source := of_decide_eq_true (ord (image m z) (Finset.mem_image.mpr ⟨z,hz,rfl⟩))
    exact decide_eq_true (by simpa only [wid] using source)
  · have wid (a b : I) : width (image m a) (image m b)=width b a := by
      simpa only [start,stop,hr,ite_true] using width_change m b a
    refine ⟨j,i,Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj,hi⟩,?_⟩,
      by simp [start,hr],by simp [stop,hr]⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true ⟨Ne.symm distinct,hj,hi,by simpa only [complementWidth,wid] using large⟩,
      (Finset.checkAll_eq_true _ _).mpr ?_⟩
    intro z hz
    have source := of_decide_eq_true (ord (image m z) (Finset.mem_image.mpr ⟨z,hz,rfl⟩))
    exact decide_eq_true ((segment j i z).mpr (by simpa only [wid] using source))

noncomputable section
variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
  (P : K9.Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15)

include P in
theorem extremal (m : CyclicMap 15) (two : TwoSteps C) (f : VoronoiFace C.center)
    (s : ∀i : Fin D.size,Sector C D i) (S : Finset I) (many : 1<S.card)
    (attached : ∀z∈S, ∃i : Fin D.size,D.vertex i∈f.val ∧ K9.Exterior.NineExterior.SwitchPaths.Sector.sees C D (s i)
      (original C hB (image (K9.Exterior.NineExterior.NormalizedWindows.switches m) z))) :
    ∃a b,(a,b)∈endpoints S ∧
      gap (K9.Exterior.NineExterior.NormalizedWindows.angles C hB m) a b≤(ticks 3 : ℝ) := by
  let M := K9.Exterior.NineExterior.NormalizedWindows.switches m
  have move : (S.image (image M)).card=S.card := Finset.card_image_of_injective _ (injective M)
  obtain ⟨⟨u,v⟩,he,small⟩ := K9.Exterior.NineExterior.FaceGap.available C D P hB two f s (S.image (image M))
    (Finset.one_lt_card.mp (by omega)) (fun z hz=>by
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
      exact attached y hy)
  obtain ⟨a,b,ab,pu,pv⟩ := reverseCandidate M he
  refine ⟨a,b,ab,?_⟩
  rw [K9.Exterior.NineExterior.NormalizedWindows.gap_original,ticks_eq]
  rw [pu,pv] at small
  exact mul_le_mul_of_nonneg_left small.le (by norm_num [scale])

end
end DiskCovering.N25.Lower.B15.NonWheel.FaceFrame
