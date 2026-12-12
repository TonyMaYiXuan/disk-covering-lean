module

public import DiskCovering.N29.Lower.B16.Sole.CentralSimplex
public import DiskCovering.N29.Lower.B16.Sole.SevenBoundary

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Central
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.OriginalAngles B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter
open scoped BigOperators Classical

def mu (j : Fin 4) := money (fee j 0).angle
def weight (j : Fin 4) (i : Fin 8) := money (fee j i).w1
def roof (j : Fin 4) (i : Fin 8) := ceiling (fee j i)
def sideRole (i : Fin 8) : Fin 8 := if i=1 then 5 else if i=3 then 6 else 7
def extra (i : Fin 8) : ℕ := if i=1 ∨ i=3 then 1 else if i=4 then 2 else 0
def charge (j : Fin 4) (i : Fin 8) : ℚ := roof j i+(extra i:ℚ)*roof j (sideRole i)
def pureRole (a : ℕ) : Fin 8 := if a=0 then 2 else if a=1 then 3 else 4
def starRole (a : ℕ) : Fin 8 := if a=1 then 1 else 0

private theorem setup : ∀ j : Fin 4,∀ i : Fin 8,
    money (fee j i).w3=0 ∧ money (fee j i).w2=(if i=4 then weight j i else 0) ∧
    money (fee j i).angle=(if i=0 ∨ i=1 then mu j else if 5≤ i.val then 13/20 else 0) ∧
    (extra i=0 ∧ i.val≤4 → weight j i=0) ∧
    (0<extra i → weight j (sideRole i)= -weight j i) := by decide +kernel

noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} (P : ShellPatch (positiveOwners d) Q D.labels.1)
variable (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
variable {s : ℝ} (sp : 0<s) (unit : s*r≤1) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
def chord (s : ℝ) (i : Fin P.size) :=
  sqDist (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d (P.vertices i)) (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d (P.vertices (finRotate P.size i)))
def outsideFee (s : ℝ) (T : Orientation D.labels) (i : Fin P.size) :=
  DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d (outerFace P i)-(13/20)*ownerAngle d (outerFace P i)
def faceCost (s : ℝ) (T : Orientation D.labels) (f : Finset (Fin n)) :=
  DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d f+∑ i∈slots P f,outsideFee P s T i

include M sp unit pos in
theorem faceTriangle (j : Fin 4) (i : Fin 8) {g : Finset (Fin n)} (gm : g∈D.labels.1) {a b c : Fin n}
    (am : a∈g) (bm : b∈g) (cm : c∈g) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    let y:=DiskCovering.N29.Lower.Classification.OriginalScaled.site s d
    DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d g+(weight j i:ℝ)*sqDist (y b) (y c)+
      (if i=4 then (weight j i:ℝ) else 0)*sqDist (y c) (y a)-
      (if i=0 ∨ i=1 then (mu j:ℝ) else if 5≤ i.val then 13/20 else 0)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g a≤(roof j i:ℝ) := by
  have h:=triangle j i sp unit M T pos gm am bm cm ab ac bc
  obtain ⟨wc,wb,ang,_⟩:=setup j i
  simp only [wc,wb,ang,Rat.cast_zero,zero_mul,add_zero,apply_ite (fun q : ℚ => (q:ℝ)),Rat.cast_div,Rat.cast_ofNat] at h
  exact h

include A M sp unit pos in
theorem outside (j : Fin 4) (i : Fin 8) (paid : i=1 ∨ i=3 ∨ i=4) (sz : P.size=12) (k : Fin P.size) :
    outsideFee P s T k-(weight j i:ℝ)*chord P s k≤(roof j (sideRole i):ℝ) := by
  let a:=P.supporter k
  let b:=P.vertices k
  let c:=P.vertices (finRotate P.size k)
  let f:=outerFace P k
  have ne (t : Fin P.size) : a≠P.vertices t:=fun eq=>vertex_not_owner P A t (eq ▸ P.genuine_owner k)
  have bc:=P.vertices.injective.ne ((sz.symm ▸ DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.NinePrice.frame12).1 k).1
  have p:=faceTriangle M sp unit T pos j (sideRole i) (P.outside k)
    (show a∈f by simp [a,f,outerFace]) (show b∈f by simp [b,f,outerFace]) (show c∈f by simp [c,f,outerFace]) (ne k) (ne _) bc
  have oz : ownerAngle d f=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f a:=by rw [ownerAngle,(outer_clip P A k).2,Finset.sum_singleton]
  have credit : weight j (sideRole i)= -weight j i:=(setup j i).2.2.2.2 (by rcases paid with rfl|rfl|rfl <;> decide)
  have probe : sideRole i≠4 ∧ ¬(sideRole i=0 ∨ sideRole i=1) ∧ 5≤(sideRole i).val:=by
    rcases paid with rfl|rfl|rfl <;> decide
  simp only [probe.1,probe.2.1,probe.2.2,ite_false,ite_true,zero_mul,add_zero,credit,Rat.cast_neg] at p
  change DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d f-(13/20)*ownerAngle d f-
    (weight j i:ℝ)*sqDist (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d b) (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d c)≤_
  rw [oz]
  change DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d f+ -(weight j i:ℝ)*sqDist (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d b) (DiskCovering.N29.Lower.Classification.OriginalScaled.site s d c)-
    13/20*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f a≤_ at p
  linarith only [p]

include M sp unit pos in
theorem plain (j : Fin 4) (star : Bool) {a : Fin n} {f : Finset (Fin n)} (mf : f∈D.labels.1) (am : a∈f) :
    DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d f-(if star then (mu j:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f a else 0)≤
      (roof j (if star then 0 else 2):ℝ) := by
  have size : (f.erase a).card=2:=by rw [Finset.card_erase_of_mem am,(D.incidences.faces f mf).1]
  obtain ⟨b,c,bc,eq⟩:=Finset.card_eq_two.mp size
  have bm:=Finset.mem_erase.mp (eq.symm ▸ Finset.mem_insert_self b {c} : b∈f.erase a)
  have cm:=Finset.mem_erase.mp (eq.symm ▸ Finset.mem_insert_of_mem (b := b) (Finset.mem_singleton_self c) : c∈f.erase a)
  cases star
  · have h:=faceTriangle M sp unit T pos j 2 mf am bm.2 cm.2 bm.1.symm cm.1.symm bc
    have zw:=(setup j 2).2.2.2.1 ⟨rfl,by decide⟩
    norm_num [zw] at h ⊢;exact h
  · have h:=faceTriangle M sp unit T pos j 0 mf am bm.2 cm.2 bm.1.symm cm.1.symm bc
    have zw:=(setup j 0).2.2.2.1 ⟨rfl,by decide⟩
    norm_num [zw] at h ⊢;exact h
end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Central
