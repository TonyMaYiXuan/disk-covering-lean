module

public import DiskCovering.N29.Lower.B16.RingHighFive
public import DiskCovering.N29.Lower.B16.Whole3205R97
meta import DiskCovering.N29.Lower.B16.RingHighFive
meta import DiskCovering.N29.Lower.B16.Whole3205R97

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.High
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.Classification.OwnerAnnulus OwnerAnnulus.Sixteen OwnerAnnulus.Sixteen.Wide
open scoped Classical BigOperators
open Whole.S3205R97
theorem original_face_id : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Whole.core model=sourceSet none:=by native_decide
variable {n k:ℕ} [NeZero k] {r:ℝ} {d:Fin n→Point} {m:Fin n→Rim} {D:PhysicalDiagram d m r} {Q:Finset (Fin n)}
variable {v o:Fin k→Fin n} {hb:(positiveOwners d).card=16}
def After97 (D:PhysicalDiagram d m r) (Q:Finset (Fin n)) (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (sz:k=10) :=
  ∃ h:Option (Fin 4),∃ (f:Bool) (a:Fin 10) (L:Fin 13↪Fin n),
    (∀ j,L (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Whole.coreShell j)=v (W.perm ((finCongr sz).symm (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell f a j)))) ∧
    (sourceSet h).image (fun t=>t.image L)=onBlock D.labels.1 Q ∧
    (h=none → ∃ j,W.g ((finCongr sz).symm j)≠DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw model.runs f a j)

theorem unpaid97 (M:CappedMinimum 29 n r d) (hu:r≤(Root.cap:ℝ)) (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (sz:k=10)
    (original:Pinned D Q W sz) : After97 D Q W sz:=by
  obtain ⟨h,f,a,L,sites,faces⟩:=original
  refine ⟨h,f,a,L,sites,faces,?_⟩
  rintro rfl
  by_contra! runs
  exact Whole.S3205R97.original M hu W sz ⟨f,a,L,sites,by simpa only [original_face_id] using faces,runs⟩
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.High
