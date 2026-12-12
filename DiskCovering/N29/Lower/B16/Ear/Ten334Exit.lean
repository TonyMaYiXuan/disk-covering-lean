module

public import DiskCovering.N29.Lower.B16.Ear.Ten334Drawing

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.PricedCore
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Ten.Census.Supply.PricedCore (coreRow rimRowId)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed η)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}
variable {H : Observed D Q hb P i R}

private theorem distinct_corners {a b c : Fin n} (h : ({a,b,c}:Finset (Fin n)).card=3) :
    a≠b ∧ a≠c ∧ b≠c:=by
  have pair (x y : Fin n) : ({x,y}:Finset (Fin n)).card≤2:=by
    simpa using Finset.card_insert_le x ({y}:Finset (Fin n))
  constructor
  · intro eq;rw [eq,Finset.insert_idem] at h;have le:=pair b c;omega
  constructor
  · intro eq;rw [eq,Finset.insert_comm c b,Finset.insert_eq_of_mem (Finset.mem_singleton_self c)] at h;have le:=pair b c;omega
  · intro eq;rw [eq,Finset.insert_eq_of_mem (Finset.mem_singleton_self c)] at h;have le:=pair a c;omega

theorem exclude (A : Autonomous d m r D.labels Q) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r)
    (cap : r≤(Root.cap:ℝ)) (ten : P.size=10) (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i)
    (H : Observed D Q hb P i R) (O : Ordered H) (row : originalRow H O=DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond.lastRow)
    (closed : adj H O.right O.left) : False := by
  obtain ⟨B⟩:=matched ten H O row closed
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  obtain ⟨stars,owners,wallet⟩:=readings B T pos A
  let Z : V→Point:=fun v=>p d (B.point v)
  let dist : V×V→ℝ:=fun e=>sqDist (Z e.1) (Z e.2)
  have edge (j k : V) : dist (edgeId j k)=sqDist (Z j) (Z k):=by
    unfold edgeId
    split
    · rfl
    · dsimp [dist,sqDist];ring
  let ang (f : Face) (v : V):=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (B.draw f) (B.point v)
  have per (f : Face) : area T d (B.draw f)+sideCost f dist+angular f (ang f)≤((coupons.get f).roof:ℝ):=by
    let t:=cards.get f
    have eq : B.draw f={B.point t.1,B.point t.2.1,B.point t.2.2}:=by simp [Placement.draw,DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Ten.Census.Supply.PricedCore.raw,t]
    have fm:=faces_real B f
    have three:=(D.incidences.faces _ fm).1
    rw [eq] at three
    obtain ⟨ab,ac,bc⟩:=distinct_corners three
    have cash:=DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond.charge (face_checks f) M cap T pos fm
      (show B.point t.1∈B.draw f by rw [eq];simp)
      (show B.point t.2.1∈B.draw f by rw [eq];simp)
      (show B.point t.2.2∈B.draw f by rw [eq];simp) ab ac bc
    simp only [sideCost,angular,edge,Z,ang,t] at cash ⊢
    linarith only [cash]
  have total:=Finset.sum_le_sum (s:=Finset.univ) (fun f _=>per f)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,cancellation,add_zero] at total
  have center : (∑ t : Fin 14,angular (coreRow t) (ang (coreRow t)))=
      -(∑ j : Fin 3,(deepCoins.get j:ℝ)*(2*Real.pi)):=by
    simp_rw [inner_angles]
    rw [Finset.sum_neg_distrib,Finset.sum_comm]
    simp_rw [←Finset.mul_sum]
    simp only [ang,stars]
  have rim : (∑ j : Fin 10,angular (rimRowId j) (ang (rimRowId j)))=
      -(16/25)*(∑ j : Fin 10,ownerAngle d (B.draw (rimRowId j))):=by
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _
    rw [outer_angles,owners]
  rw [split_faces (fun f=>area T d (B.draw f)),split_faces (fun f=>angular f (ang f)),center,rim] at total
  simp only [charged,Finset.sum_sub_distrib,←Finset.mul_sum] at wallet
  norm_num [η] at wallet
  have lower:=Quiet.Grid.source_floor A M coarse cap one H T pos
  linarith only [lower,total,wallet,budget]
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.PricedCore
