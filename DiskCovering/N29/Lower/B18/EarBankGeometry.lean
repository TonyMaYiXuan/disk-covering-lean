module

public import DiskCovering.N29.Lower.B18.EarPlacement
public import DiskCovering.N29.Lower.B18.PortPaid
meta import DiskCovering.N29.Lower.B18.EarPlacement
meta import DiskCovering.N29.Lower.B18.PortPaid

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.EarBank
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow
open scoped BigOperators Classical
def relative (B : Finset (Fin 9)) (j : Fin 9) := Finset.univ.filter fun i : Fin 9 => slot j i.val∈B
def centerShift (j : Fin 9) (i : Fin 11) : Fin 11 :=
  if i.val<9 then DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.shell (slot j i.val) else i

theorem shifted : ∀ B : Finset (Fin 9),(∀ i∈B,slot i 1∉B) → ∀ j∈live B,∀ k : Fin 5,
    ∀ f a,centerShift j (DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.physicalLabels (relative B j) 0 k.val f a)=
      DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.physicalLabels B j k.val f a := by native_decide

noncomputable section
theorem site_shift {n : ℕ} (v : Fin 9→Fin n) (x y : Fin n) (j : Fin 9) (i : Fin 11) :
    sites v x y j i=DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.labels v x y (centerShift j i) := by
  by_cases h : i.val<9
  · simp [sites,centerShift,h,DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.labels,DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.shell,(slot j i.val).isLt,perm]
  · simp [sites,centerShift,h,DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.labels]

/-- All physical labels and all sixty rods follow one original starting site. -/
theorem placed {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ))
    {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
    (P : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (B : Finset (Fin 9)) (sep : ∀ i∈B,slot i 1∉B)
    (j : Fin 9) (hj : j∈live B) (k : Fin 5) (x y : Fin n)
    (orig : ∀ u : Fin 11,Finset.univ.image (fun h => DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.labels v x y (DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.physicalLabels B j k.val u h))∈D.labels.1)
    (localFaces : Fin 11→Fin 3→Fin 11)
    (eq : localFaces=DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.physicalLabels (relative B j) 0 k.val) :
    let o' := o ∘ perm j
    ∃ (w : Fin 9→Point) (z : Node→Point),(∑ i,turn w i)=2*Real.pi ∧ (∀ i,0<length (w i)) ∧
      (∀ i,|turn w i|≤(capAt o' i:ℝ)) ∧ (∀ i,z (tip i)=anchor (w i)) ∧
      (∀ e : Fin 60,sqDist (z (edgesFor localFaces e).1) (z (edgesFor localFaces e).2)≤rodCap d o' e) ∧
      ∀ i,|turn w i|≤step (radial (d (o' i)))+step (radial (d (o' (finRotate 9 i)))) := by
  intro o'
  have localF (u : Fin 11) : Finset.univ.image (fun c => sites v x y j (localFaces u c))∈D.labels.1 := by
    simpa only [eq,site_shift,shifted B sep j hj k] using orig u
  have realPorts : PhysicalPorts d r (fun i => sites v x y j (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.shell i)) o' := by
    dsimp only [o']
    simpa [sites,DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.shell,Function.comp_def] using rotated (original_ports D L W hu P G) j
  obtain ⟨w,z,wind,hw,lim,tips,raw,_,_,steps⟩ := physical_realization localFaces D L hu _ o' localF realPorts
  exact ⟨w,z,wind,hw,lim,tips,raw,steps⟩
end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.EarBank
