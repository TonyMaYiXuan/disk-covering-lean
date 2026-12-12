module

public import DiskCovering.N29.Lower.B16.JointMatrix

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenJoint
open DiskCovering.N29.Lower.Classification (CappedMinimum PairLabels PhysicalDiagram Rim cycleNext positiveOwners switchPoint)
open Geometry.Basic (cross dot sqNorm vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Shell→Fin n}

def embed (q c : Owner→Point) (s : Shell→Point) (w : Face→Point) (i : Node) : Point :=
  if h : i.val<16 then q ⟨i.val,h⟩ else if h : i.val<32 then c ⟨i.val-16,by omega⟩
  else if h : i.val<41 then s ⟨i.val-32,by omega⟩ else w ⟨i.val-41,by omega⟩

def Matches (hb : (positiveOwners d).card=16) (A : Full D Q v o) (start : Owner) : Prop :=
  (∀ i : Owner,A.third (finCongr hb.symm (i+start))=v (sector i)) ∧
  ∀ j : Shell,o j=D.owner (finCongr hb.symm ((Fin.ofNat 16 (headAt j))+start))

private theorem step {b : ℕ} (h : 16=b) (i : Owner) :
    cycleNext (finCongr h i)=finCongr h (i+1) := by subst b;apply Fin.ext;rfl

private theorem shell_step : ∀ i : Shell,finRotate 9 i=i+1 := by decide +kernel

/-- Exclusion of the specified directed source word at every physical owner origin.
The ordering of the supplied shell loop is the ordering used by its area bound. -/
theorem impossible (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    (hb : (positiveOwners d).card=16) (count : D.labels.1.card=40)
    (A : Full D Q v o) (Y : Measured A)
    (central : (∑ j,cross (d (v j)) (d (v (finRotate 9 j))))/2≤(15*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-1/3)*r^2)
    (whole : (∑ ij∈D.labels.2,cross (d ij.1) (d ij.2)/2)≤(40*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-1/3)*r^2)
    (wind : DiskCovering.N29.Lower.B16.Classification.SixteenWind.form (switchPoint D.turns)≤0) (start : Owner) :
    ¬ Matches hb A start := by
  rintro ⟨label,port⟩
  let p := (Equiv.addRight start).trans (finCongr hb.symm)
  have next (i : Owner) : cycleNext (p i)=p (i+1) := by
    simpa [p,add_assoc,add_comm,add_left_comm] using step hb.symm (i+start)
  have next2 (i : Owner) : cycleNext (cycleNext (p i))=p (i+2) := by rw [next,next];congr 1;abel
  let rowW : Face→Point := fun f => if h : f.val<16 then Y.rimWitness (p ⟨f.val,h⟩) else Y.shellWitness ⟨f.val-16,by omega⟩
  let z := embed (fun i => switchPoint D.turns (p i)) (fun i => d (D.owner (p i))) (fun j => d (v j)) rowW
  have zq (i : Owner) : z (anchor i)=switchPoint D.turns (p i) := by simp [z,embed,anchor,i.isLt]
  have zo (i : Owner) : z (owner i)=d (D.owner (p i)) := by simp [z,embed,owner,show ¬16+i.val<16 by omega,show 16+i.val<32 by omega]
  have zs (i : Shell) : z (shell i)=d (v i) := by simp [z,embed,shell,show ¬32+i.val<16 by omega,show ¬32+i.val<32 by omega,show 32+i.val<41 by omega]
  have zw (f : Face) : z (witness f)=rowW f := by simp [z,embed,witness,show ¬41+f.val<16 by omega,show ¬41+f.val<32 by omega,show ¬41+f.val<41 by omega]
  have rim (i : Owner) := Y.rimRods (p i)
  have inner (i : Shell) := Y.shellRods i
  have leg (f : Face) (b : Fin 3) : sqDist (z (witness f)) (z (vertex f b))≤r^2 := by
    rw [zw]
    by_cases h : f.val<16
    · let i : Owner := ⟨f.val,h⟩
      have eq : A.third (p i)=v (sector i) := label i
      have rods := (rim i).2.1
      simp only [side,next,eq] at rods
      have w : rowW f = Y.rimWitness (p i) := by
        unfold rowW
        rw [dite_eq_left h]
      rw [w]
      have verts : vertex f b =
          if b=0 then owner i else if b=1 then owner (i+1) else shell (sector i) := by
        unfold vertex
        rw [dite_eq_left h]
      rw [verts]
      fin_cases b
      · change sqDist (Y.rimWitness (p i)) (z (owner i)) ≤ r^2
        rw [zo]
        exact rods _ (by simp)
      · change sqDist (Y.rimWitness (p i)) (z (owner (i+1))) ≤ r^2
        rw [zo]
        exact rods _ (by simp)
      · change sqDist (Y.rimWitness (p i)) (z (shell (sector i))) ≤ r^2
        rw [zs]
        exact rods _ (by simp)
    · let j : Shell := ⟨f.val-16,by omega⟩
      have eq : o j=D.owner (p (Fin.ofNat 16 (headAt j))) := port j
      have rods := (inner j).2.1
      simp only [shellSide,shell_step,eq] at rods
      have w : rowW f = Y.shellWitness j := by
        unfold rowW
        rw [dite_eq_right h]
      rw [w]
      have verts : vertex f b =
          if b=0 then shell j else if b=1 then owner (Fin.ofNat 16 (headAt j)) else shell (j+1) := by
        unfold vertex
        rw [dite_eq_right h]
      rw [verts]
      fin_cases b
      · change sqDist (Y.shellWitness j) (z (shell j)) ≤ r^2
        rw [zs]
        exact rods _ (by simp)
      · change sqDist (Y.shellWitness j) (z (owner (Fin.ofNat 16 (headAt j)))) ≤ r^2
        rw [zo]
        exact rods _ (by simp)
      · change sqDist (Y.shellWitness j) (z (shell (j+1))) ≤ r^2
        rw [zs]
        exact rods _ (by simp)
  have rods (l : Leg) : sqDist (z (ends l).1) (z (ends l).2)≤r^2 := by
    unfold ends
    split
    · rename_i h
      let i : Owner := ⟨l.val/2,by omega⟩
      have a := Y.anchor (p i)
      rw [next] at a
      split <;> simp only [zq,zo] <;> first | exact a.2.2 | exact a.2.1.symm.trans_le a.2.2
    · exact leg _ _
  let cr := fun i j : Node => cross (z i) (z j)
  have ringArea : polygon cr owner/2=∑ e∈D.labels.2,cross (d e.1) (d e.2)/2 := by
    rw [←D.listed.2.2,PairLabels,Finset.sum_image (fun _ _ _ _ h => D.listed.1 (congrArg Prod.fst h)),←Finset.sum_div]
    apply congrArg (fun x:ℝ => x/2)
    simpa only [polygon,cr,zo,next] using p.sum_comp (fun i => cross (d (D.owner i)) (d (D.owner (cycleNext i))))
  have fsum : (∑ i : Owner,flux cr i)/2=∑ i,orient (d (D.owner i)) (d (D.owner (cycleNext i))) (d (A.third i))/2 := by
    rw [Finset.sum_div]
    calc
      _ = ∑ i : Owner,orient (d (D.owner (p i))) (d (D.owner (cycleNext (p i)))) (d (A.third (p i)))/2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [next,show A.third (p i)=v (sector i) from label i]
        simp [flux,vertex,i.isLt,cr,zo,zs,orient,cross,vsub]; ring
      _ = _ := p.sum_comp (fun i => orient (d (D.owner i)) (d (D.owner (cycleNext i))) (d (A.third i)) / 2)
  have net := Y.ownerNet
  rw [←ringArea,←fsum,count,hb] at net
  have rimCap := whole
  rw [←ringArea] at rimCap
  have wc : actual z .winding=DiskCovering.N29.Lower.B16.Classification.SixteenWind.form (switchPoint D.turns) := by
    simpa [actual,value,DiskCovering.N29.Lower.B16.Classification.SixteenWind.form,zq,next2] using
      p.sum_comp (fun i => (DiskCovering.N29.Lower.B16.Classification.SixteenWind.diagonal:ℝ)*sqNorm (switchPoint D.turns i)+
        2*(DiskCovering.N29.Lower.B16.Classification.SixteenWind.realPart:ℝ)*Geometry.Basic.dot (switchPoint D.turns i) (switchPoint D.turns (cycleNext (cycleNext i)))-
        2*(DiskCovering.N29.Lower.B16.Classification.SixteenWind.imagPart:ℝ)*cross (switchPoint D.turns i) (switchPoint D.turns (cycleNext (cycleNext i))))
  apply excluded matrix_checked z r (pow_le_pow_left₀ M.covering.1 hu 2)
  intro t
  cases t with
  | rod l => simpa [eqRow,fixedCost,radCost,actual,value] using rods l
  | unit i => simpa [eqRow,fixedCost,radCost,actual,value,zq] using (Y.anchor (p i)).1
  | whole =>
    simp [eqRow,fixedCost,radCost,actual,value]
    change (2:ℝ)⁻¹*polygon cr owner≤_
    nlinarith only [rimCap,sq_nonneg r]
  | rest =>
    simp [eqRow,fixedCost,radCost,actual,value]
    change (2:ℝ)⁻¹*(polygon cr owner-∑ i,flux cr i)≤_
    norm_num at net ⊢
    linarith only [net]
  | central =>
    simpa [eqRow,fixedCost,radCost,actual,value,polygon,zs,shell_step,div_eq_mul_inv,mul_comm] using central
  | winding => simpa only [eqRow,fixedCost,radCost,Bool.false_eq_true,ite_false,Rat.cast_zero,zero_mul,add_zero,wc] using wind

end
end DiskCovering.N29.Lower.B16.Classification.SixteenJoint
