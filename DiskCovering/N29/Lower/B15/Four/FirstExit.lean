module

public import DiskCovering.N29.Lower.B15.Four.FirstBill
public import DiskCovering.N29.Lower.B15.FullArea
meta import DiskCovering.N29.Lower.B15.Four.FirstBill
meta import DiskCovering.N29.Lower.B15.FullArea

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (AreaBounds total)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum FaceSet Orientation PhysicalDiagram Rim cover_radius_pos positiveOwners tripleArea)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (hit)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea
open scoped Classical BigOperators
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def relabel (refl : Bool) (shift : Fin 10) (p : Fin 24) (i : Fin 14) : Fin 14:=
  if h : i.val<10 then shellId (if refl then shift-⟨i.val,h⟩ else shift+⟨i.val,h⟩)
  else deepId (rename p ⟨i.val-10,by omega⟩)

theorem relabel_injective : ∀ f : Bool,∀ a : Fin 10,∀ p : Fin 24,Function.Injective (relabel f a p):=by native_decide

def orbit (G : FaceSet 14) (f : Bool) (a : Fin 10) (p : Fin 24) : FaceSet 14:=
  G.image (fun t=>t.image (relabel f a p))

def «matches» (G : FaceSet 14) : Bool:=decide (∃ f : Bool,∃ a : Fin 10,∃ p : Fin 24,orbit disk f a p=G)

theorem read {v : Fin 10→Fin n} (Z : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour.Named D Q v) (h : «matches» Z.plan.faces=true) : Realizes D Q := by
  unfold «matches» at h
  obtain ⟨f,a,p,eq⟩:=of_decide_eq_true h
  let ρ : Fin 14 ↪ Fin 14:=⟨relabel f a p,relabel_injective f a p⟩
  let b:=ρ.trans Z.label
  have hi (j : Fin 4) : b (deepId j)=Z.label (deepId (rename p j)):=by simp [b,ρ,relabel,deepId]
  refine ⟨b,fun j=>(hi j).symm ▸ Z.deep _,?_⟩
  have mm:=Z.cells
  rw [←eq] at mm
  simp only [orbit,Finset.image_image,Function.comp_def] at mm
  change disk.image (fun t => t.image (fun i => Z.label (relabel f a p i)))=central D Q
  exact mm

theorem shell_mass {v : Fin m→Fin n} (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    (stokes : DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v) : DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.central d v=∑ f∈central D Q,DiskCovering.N29.Lower.Classification.OriginalArea.raw T d f := by
  unfold DiskCovering.N29.Lower.Classification.BlockStokes.Identity at stokes
  rw [DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.central,stokes,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro f hf
  have fm:=(Finset.mem_filter.mp hf).1
  rw [DiskCovering.N29.Lower.Classification.BlockStokes.mass,dite_eq_left fm,abs_of_pos (pos ⟨f,fm⟩),DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left fm]

theorem exclude {v : Fin m→Fin n} (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (all : Q∪positiveOwners d=Finset.univ) (stokes : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
    (lower : 8991/500*r^2<DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.central d v) : ¬Realizes D Q := by
  intro hit
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  have rp:=cover_radius_pos M.covering
  have paid:=bill M A all T pos hit (inv_pos.mpr rp) (by rw [inv_mul_cancel₀ rp.ne'])
  have total : (∑ f∈central D Q,DiskCovering.N29.Lower.Classification.OriginalScaled.value r⁻¹ T d f)=(r⁻¹)^2*DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.central d v:=by
    rw [shell_mass T pos (stokes T),Finset.mul_sum];rfl
  rw [total] at paid
  have low:=(mul_lt_mul_of_pos_left lower (sq_pos_of_pos (inv_pos.mpr rp)))
  have cancel : (r⁻¹)^2*(8991/500*r^2)=8991/500:=by field_simp [rp.ne']
  rw [cancel] at low
  norm_num [budget] at paid
  rw [←inv_pow] at paid
  linarith only [low,paid,Real.pi_gt_d6]

theorem original {v : Fin m→Fin n} (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (hn : n=29) (hb : (positiveOwners d).card=15) (q14 : Q.card=14)
    (stokes : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
    (areas : AreaBounds D Q v) (sz : m=10) : ¬Realizes D Q := by
  have complete : Q∪positiveOwners d=Finset.univ:=Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    rw [Finset.card_union_of_disjoint A.nonowners,q14,hb,Finset.card_univ,Fintype.card_fin,hn])
  exact exclude M A complete stokes (areas.tenLower sz)

theorem other {v : Fin 10→Fin n} (Z : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour.Named D Q v) (h : ¬Realizes D Q) : «matches» Z.plan.faces=false := by
  cases eq : «matches» Z.plan.faces
  · rfl
  · exact (h (read Z eq)).elim

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff
