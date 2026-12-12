module

public import DiskCovering.N29.Lower.B16.DeepPair
public import DiskCovering.N29.Lower.B17.K10.DeepExtra
public import DiskCovering.N29.Lower.B17.K10.Product
public import DiskCovering.N29.Lower.B17.DeepDegree

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow FaceSet PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter B17.K10.Classification.SeventeenTen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {P : ShellPatch (positiveOwners d) Q D.labels.1}

def pure (D : PhysicalDiagram d m r) (Q : Finset (Fin n)) :=
  (onBlock D.labels.1 Q).filter fun f=>f⊆shell Q (positiveOwners d) D.labels.1

theorem no_deep_iff {f : Finset (Fin n)} (m : f∈onBlock D.labels.1 Q) :
    (f⊆shell Q (positiveOwners d) D.labels.1) ↔ ∀ x∈deep D Q,x∉f := by
  constructor
  · intro h x hx xf
    exact (Finset.mem_sdiff.mp hx).2 (h xf)
  · intro h x xf
    by_contra out
    exact h x (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp m).2 xf,out⟩) xf

private theorem count_two_sites (F : FaceSet n) (x y : Fin n) :
    (F.filter (fun f=>x∈f)).card+(F.filter (fun f=>y∈f)).card+
    (F.filter (fun f=>x∉f ∧ y∉f)).card=F.card+(DiskCovering.N29.Lower.B16.Classification.SixteenCore.pairFaces F x y).card := by
  let bit (p : Prop) [Decidable p] : ℕ := if p then 1 else 0
  have term (f : Finset (Fin n)) : bit (x∈f)+bit (y∈f)+bit (x∉f ∧ y∉f)=1+bit (x∈f ∧ y∈f) := by
    by_cases a:x∈f <;> by_cases b:y∈f <;> simp [bit,a,b]
  have all:=Finset.sum_congr (s₁:=F) rfl (fun f _=>term f)
  simp only [bit,Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_const,smul_eq_mul,mul_one] at all
  exact_mod_cast all

/-- Original two deep labels, ordered by physical radius. The two alternatives record the true
common deep edge or its absence. The exact 13-face ledger counts every all-shell triangle. -/
structure Two (D : PhysicalDiagram d m r) (Q : Finset (Fin n)) where
  x : Fin n
  y : Fin n
  distinct : x≠y
  labels : deep D Q={x,y}
  pair : Pair d D.labels.1 x y
  «protected» : ∀ p : Point,length p≤(testR:ℝ) → sqDist p (scaled d x)<1 ∨ sqDist p (scaled d y)<1
  central : (onBlock D.labels.1 Q).card=13
  stars : ∀ t∈deep D Q,4≤(neighbors D.labels.1 t).card ∧ (neighbors D.labels.1 t).card≤9 ∧
    (∑ f∈(onBlock D.labels.1 Q).filter (fun f=>t∈f),DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f t)=2*Real.pi
  pairCount : (DiskCovering.N29.Lower.B16.Classification.SixteenCore.pairFaces (onBlock D.labels.1 Q) x y).card=if y∈neighbors D.labels.1 x then 2 else 0
  degreeCount : (neighbors D.labels.1 x).card+(neighbors D.labels.1 y).card+(pure D Q).card=
    13+(if y∈neighbors D.labels.1 x then 2 else 0)
  separated : y∉neighbors D.labels.1 x → Unmarked D Q x y ∧ 5≤(neighbors D.labels.1 x).card ∧ (pure D Q).card≤4
  product : (eccentricity:ℝ)<length (scaled d x) →
    length (scaled d x)*length (scaled d y)≤1-(testR:ℝ)^2 ∧ length (scaled d x)+length (scaled d y)<2

theorem two (M : CappedMinimum 29 n r d) (W : CountWindow d r) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (k : P.size=11) (full : Q=Finset.univ \ positiveOwners d) (q13 : Q.card=13)
    (B : DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P) (high : ∀ x∈deep D Q,(neighbors D.labels.1 x).card≤9) :
    Nonempty (Two D Q) := by
  let F:=onBlock D.labels.1 Q
  have total : F.card=13 := by have count:=P.face_count;change (onBlock D.labels.1 Q).card=13;omega
  have sub : shell Q (positiveOwners d) D.labels.1⊆Q:=Finset.filter_subset _ _
  have sizes:=Finset.card_sdiff_add_card_eq_card sub
  change (deep D Q).card+_=_ at sizes
  have ks : (shell Q (positiveOwners d) D.labels.1).card=P.size:=P.size_eq.symm
  obtain ⟨a,b,ab,eq⟩:=Finset.card_eq_two.mp (show (deep D Q).card=2 by omega)
  have build {x y : Fin n} (xy:x≠y) (lab:deep D Q={x,y}) (order:length (scaled d x)≤length (scaled d y)) :
      Nonempty (Two D Q) := by
    have mem : x∈deep D Q ∧ y∈deep D Q:=by rw [lab];simp
    have edge:=SixteenSingleEar.Ten.deep_pair P mem.1 mem.2 xy
    have pair:=physical_pair D M W cap xy full lab order
    have pureSet : F.filter (fun f=>x∉f ∧ y∉f)=pure D Q := by
      ext f
      simp only [pure,Finset.mem_filter]
      constructor
      · rintro ⟨mf,h⟩
        exact ⟨mf,(no_deep_iff mf).mpr (by simpa [lab] using h)⟩
      · rintro ⟨mf,h⟩
        exact ⟨mf,by simpa [lab] using (no_deep_iff mf).mp h⟩
    have ledger:=count_two_sites F x y
    rw [pureSet,total,(B.star x mem.1).2.1,(B.star y mem.2).2.1,edge] at ledger
    refine ⟨⟨x,y,xy,lab,pair,fun p hp=>inner_disk D M W cap full lab hp,total,
      fun t ht=>⟨(B.star t ht).1,high t ht,(B.star t ht).2.2⟩,edge,ledger,?_,
      product_of_original M W cap full lab pair⟩⟩
    intro miss
    have d5:=(B17.Classification.SeventeenDeepDegree.pair M W cap full lab pair).resolve_left miss
    have d4:=(B.star y mem.2).1
    rw [ite_eq_right miss] at ledger
    exact ⟨unmarked M W coarse cap xy full lab pair miss,d5.1,by omega⟩
  rcases le_total (length (scaled d a)) (length (scaled d b)) with ord|ord
  · exact build ab eq ord
  · exact build ab.symm (eq.trans (Finset.pair_comm _ _)) ord
end
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore
