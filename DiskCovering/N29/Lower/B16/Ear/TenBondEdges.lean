module

public import DiskCovering.N29.Lower.B16.Ear.TenBondMetric
meta import DiskCovering.N29.Lower.B16.Ear.TenBondMetric

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}

def tripleFace (H : Observed D Q hb P i R) : Finset (Fin n):={H.site 0,H.site 1,H.site 2}
def links (u : Finset (Fin 3)) := Finset.univ.filter (fun j : Fin 3=>j∈u ∧ j+1∈u)
def delta : ℚ:=243/100-20776/10000
def saving : ℚ:=13/10-18/100-3*delta
def mass (H : Observed D Q hb P i R) (j : Fin 3) := sqDist (p d (H.site j)) (p d (H.site (j+1)))/8
def extra (H : Observed D Q hb P i R) (j : Fin 3) := mass H j-(delta:ℝ)
def adjustment (H : Observed D Q hb P i R) (f : Finset (Fin n)) :=
  (∑ j∈links (incid H f),extra H j)-(if f=tripleFace H then 2*∑ j,extra H j else 0)

theorem kinds : (∀ u : Finset (Fin 3),u.card<2 → links u=∅) ∧
    (∀ u : Finset (Fin 3),u.card=2 → ∃ j : Fin 3,u={j,j+1} ∧ links u={j}) ∧
    links Finset.univ=Finset.univ:=by native_decide

theorem full_link (H : Observed D Q hb P i R) (O : Ordered H) (closed : adj H O.right O.left) :
    ∀ j : Fin 3,adj H j (j+1) := by
  let t:=fun a b : Fin 3=>decide (adj H a b)
  have tab : ∀ (e : Fin 3→Fin 3→Bool) (x y z : Fin 3),x≠y → x≠z → y≠z →
      (∀ a b,e a b=e b a) → e x y=true → e y z=true → e z x=true → ∀ j,e j (j+1)=true:=by
    native_decide
  have sym (a b : Fin 3) : t a b=t b a:=by
    change decide (adj H a b)=decide (adj H b a)
    rw [show adj H a b ↔ adj H b a from ⟨neighbor_symm,neighbor_symm⟩]
  intro j
  exact of_decide_eq_true (tab t O.left O.middle O.right O.lm O.lr O.mr sym
    (decide_eq_true O.edge1) (decide_eq_true O.edge2) (decide_eq_true closed) j)

theorem actual_triple (H : Observed D Q hb P i R) (all : ∀ j,adj H j (j+1)) :
    tripleFace H∈onBlock D.labels.1 Q:=H.triangle.mpr ⟨all 0,all 1,all 2⟩

theorem marks_triple (H : Observed D Q hb P i R) : incid H (tripleFace H)=Finset.univ:=by
  apply Finset.eq_univ_of_forall;intro j;fin_cases j <;> simp [incid,tripleFace]

theorem triple_iff (H : Observed D Q hb P i R) {f : Finset (Fin n)} (hf : f∈D.labels.1) :
    incid H f=Finset.univ ↔ f=tripleFace H := by
  constructor
  · intro eq
    have mem (j : Fin 3) : H.site j∈f:=(Finset.mem_filter.mp (eq.symm ▸ Finset.mem_univ j : j∈incid H f)).2
    exact (B15.Classification.AnnularPrice.Cluster.pos_three hf (mem 0) (mem 1) (mem 2) (H.injective.ne (by decide))
      (H.injective.ne (by decide)) (H.injective.ne (by decide))).symm
  · rintro rfl;exact marks_triple H

/-- Each of the three actual deep edges has two and only two central faces.
All three occur with the opposite price on their common actual DDD. -/
theorem cancellation (H : Observed D Q hb P i R) (all : ∀ j,adj H j (j+1)) :
    ∑ f∈onBlock D.labels.1 Q,adjustment H f=0 := by
  let C:=onBlock D.labels.1 Q
  have each (j : Fin 3) : (C.filter (fun f=>j∈links (incid H f))).card=2:=by
    have eq : C.filter (fun f=>j∈links (incid H f))=DiskCovering.N29.Lower.B16.Classification.SixteenCore.pairFaces C (H.site j) (H.site (j+1)):=by
      ext f;simp [links,incid,DiskCovering.N29.Lower.B16.Classification.SixteenCore.pairFaces]
    rw [eq,H.pairs _ _ ((show ∀ j : Fin 3,j≠j+1 by decide) j)]
    exact ite_eq_left (show H.site (j+1)∈neighbors D.labels.1 (H.site j) from all j)
  have both : (∑ f∈C,∑ j∈links (incid H f),extra H j)=2*∑ j,extra H j := by
    have fsum (f) : (∑ j∈links (incid H f),extra H j)=∑ j,if j∈links (incid H f) then extra H j else 0:=by
      rw [←Finset.sum_filter];simp
    simp_rw [fsum];rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j _
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,each];norm_num
  unfold adjustment
  rw [Finset.sum_sub_distrib,both,Finset.sum_ite_eq',ite_eq_left (actual_triple H all),sub_self]
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond
