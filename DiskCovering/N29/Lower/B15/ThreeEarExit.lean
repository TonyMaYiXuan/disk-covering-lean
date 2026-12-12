module

public import DiskCovering.N29.Lower.B15.ThreeEarPolygon
public import DiskCovering.N29.Lower.B15.Four.FirstExit

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.Four.ThreeEars
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim cover_radius_pos positiveOwners)
open Geometry.Basic (cross length_nonneg length_sq sqNorm vsmul vsub)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Eighteen.Chord DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open scoped BigOperators Classical
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

theorem physical {v o : Fin 10→Fin n} (M : CappedMinimum 29 n r d)
    (L : NineLabels (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.shellSet D Q) (positiveOwners d) D.labels.1 v o) (B : Finset (Fin 10))
    (selected : B⊆DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.starts D Q v) (pattern : Pattern B) :
    DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.central d v≤(93187/5200)*r^2 := by
  have rp:=cover_radius_pos M.covering
  let z:=fun i=>vsmul r⁻¹ (d (v i))
  have rot : ∀ i : Fin 10,finRotate 10 i=i+1:=by decide
  have slots : ∀ i : Fin 10,B18.K9.Classification.Eighteen.Chord.slot i 1=i+1 ∧ B18.K9.Classification.Eighteen.Chord.slot i 2=i+2:=by decide
  have dif : ∀ i : Fin 10,i≠i+1 ∧ i+1≠i+2 ∧ i≠i+2:=by decide
  have short (i : Fin 10) : sqDist (z i) (z (i+1))≤4:=by
    have fm:=L.2.2.2 i
    rw [rot] at fm
    have nearby:=adjacent_of_face fm (L.1.ne (dif i).1) (by simp) (by simp)
    have bd:=pow_le_pow_left₀ (length_nonneg _) (edge_length D M.covering nearby) 2
    have T : sqDist (d (v i)) (d (v (i+1)))≤(2*r)^2:=by simpa only [sqDist,length_sq,sqNorm,vsub] using bd
    have eq : sqDist (z i) (z (i+1))=r⁻¹^2*sqDist (d (v i)) (d (v (i+1))):=by dsimp [z,sqDist,vsmul];ring
    rw [eq];apply (mul_le_mul_of_nonneg_left T (sq_nonneg _)).trans
    field_simp [rp.ne']; nlinarith only [sq_nonneg r]
  have ear (i) (h : i∈B) : DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.Chart (z (i+1)) (z (i+2)) (z i):=by
    have central : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval.twoStepFace v i∈DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.central D Q:=(Finset.mem_filter.mp (selected h)).2
    have fm:=(Finset.mem_filter.mp central).1
    change DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval.twoStepFace v i∈D.labels.1 at fm
    unfold DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval.twoStepFace at fm
    rw [(slots i).1,(slots i).2] at fm
    apply DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.actual_scaled M D.incidences.recurs (inv_pos.mpr rp) (by rw [inv_mul_cancel₀ rp.ne']) fm
      (by simp) (by simp) (by simp) (L.1.ne (dif i).2.1) (L.1.ne (dif i).1.symm) (L.1.ne (dif i).2.2.symm)
  have pay:=polygon_bound z B pattern (fun i _=>short i) ear
  have zc (i j) : cross (z i) (z j)=r⁻¹^2*cross (d (v i)) (d (v j)):=by dsimp [z,vsmul,cross];ring
  simp_rw [zc] at pay
  rw [←Finset.mul_sum] at pay
  have id : DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.central d v=(∑ i : Fin 10,cross (d (v i)) (d (v (i+1))))/2:=by simp [DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.central,rot]
  rw [id]
  have ret:=mul_le_mul_of_nonneg_left pay (sq_nonneg r)
  have cancel : r^2*r⁻¹^2=1:=by field_simp [rp.ne']
  nlinarith only [ret,congrArg (fun t : ℝ=>t*(∑ i : Fin 10,cross (d (v i)) (d (v (i+1))))) cancel]

def Few (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v : Fin m→Fin n):Prop:=
  ∀ sz : m=10,(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.starts D Q (fun i : Fin 10=>v (finCongr sz.symm i))).card≤2

theorem original {v o : Fin m→Fin n} (M : CappedMinimum 29 n r d)
    (L : NineLabels (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.shellSet D Q) (positiveOwners d) D.labels.1 v o)
    (trim : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval.Actual D Q v) (areas : AreaBounds D Q v) : Few D Q v := by
  intro sz
  subst m
  let S:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.starts D Q v
  change S.card≤2
  by_contra! h
  obtain ⟨B,sub,card⟩:=Finset.exists_subset_card_eq (show 3≤S.card by omega)
  have sep:= (trim rfl).1.2.1
  have choose : Pattern B:=⟨card,by
    intro i im a
    have adjacent:=sep i (sub im)
    apply adjacent
    have eq : B18.K9.Classification.Eighteen.Chord.slot i 1=i+1:=(by decide : ∀ j : Fin 10,B18.K9.Classification.Eighteen.Chord.slot j 1=j+1) i
    rw [eq];exact sub a⟩
  have paid:=physical M L B sub choose
  have pos:=sq_pos_of_pos (cover_radius_pos M.covering)
  linarith only [areas.tenLower rfl,paid,pos]

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.Four.ThreeEars
