module

public import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Catalog
public import DiskCovering.N25.Lower.Exact.IntegerLinearCertificate

@[expose] public section

/-! The proposal for a labelled bounded composition is one shell isometry
and one of the 955 already checked entries. No numerical stress is repeated
while rotating a word. -/
namespace DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Enumeration
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.Radial.BoundaryPhase DiskCovering.N25.Lower.Exact.LinearCertificate.IntegerPartition DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing
open DoubleFan.Balanced (Shell)
open scoped BigOperators

def makeFrame (k : Nat) : CyclicMap 8 := ⟨⟨(k/2)%8,by omega⟩,k%2==1⟩
def raw (v : List Nat) : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Word := fun i=>v.getD i.val 0
def excess (w : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Word) : Bool := decide (1<(Finset.univ.filter (fun i=>w i=0)).card)

def ward (w : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Word) (key : Nat) : Bool :=
  excess w || (List.finRange 8).all (fun i=>
    decide (action (makeFrame (key%16)) w i=
      digits (Dispatch.EightAnnulus.spelling ⟨(key/16)%955,by omega⟩).val.key i))

def compareRows : List (List Nat) → List Nat → Bool
  | [],[] => true
  | v::vs,k::ks => ward (raw v) k && compareRows vs ks
  | _,_ => false

def candidates (a b : Nat) : List (List Nat) :=
  ((compositions 6 (15-a-b)).map (fun t=>a::b::t)).filter (fun v=>v.all (fun x=>decide (x≤4)))

def Conclusion (w : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Word) : Prop := ∃ (m : CyclicMap 8) (k : Fin 955),
  action m w=digits (Dispatch.EightAnnulus.spelling k).val.key

def Covers (a b : Nat) := ∀v∈candidates a b, excess (raw v)=false → Conclusion (raw v)

theorem sound (a b : Nat) (ks : List Nat) (ok : compareRows (candidates a b) ks=true) : Covers a b := by
  have loop (vs : List (List Nat)) (js : List Nat) (h : compareRows vs js=true) :
      ∀v∈vs,∃j,ward (raw v) j=true := by
    induction vs generalizing js with
    | nil => simp
    | cons v vs ih =>
      cases js with
      | nil => simp [compareRows] at h
      | cons j js =>
        have hn := Bool.and_eq_true_iff.mp h
        intro t ht
        rcases List.mem_cons.mp ht with rfl | remote
        · exact ⟨j,hn.1⟩
        · exact ih js hn.2 t remote
  intro v hv allowed
  obtain ⟨k,matched⟩ := loop _ _ ok v hv
  simp only [ward,allowed,Bool.false_or] at matched
  exact ⟨makeFrame (k%16),⟨(k/16)%955,by omega⟩,funext
    (fun i=>of_decide_eq_true (List.all_eq_true.mp matched i (List.mem_finRange _)))⟩

def tail (w : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Word) := [w 2,w 3,w 4,w 5,w 6,w 7]
def values (w : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Word) := w 0::w 1::tail w

theorem obtains (all : ∀a b : Fin 5,Covers a.val b.val) (w : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Word)
    (total : ∑i,w i=15) (bound : ∀i,w i≤4) (zeros : (Finset.univ.filter (fun i=>w i=0)).card≤1) :
    Conclusion w := by
  have hraw : raw (values w)=w := by funext i; fin_cases i <;> rfl
  have ht := total
  simp only [Fin.sum_univ_eight] at ht
  have len : (tail w).sum=15-w 0-w 1 := by
    change w 2+(w 3+(w 4+(w 5+(w 6+(w 7+0)))))=15-w 0-w 1
    omega
  have m := compositions_complete (tail w)
  rw [len,show (tail w).length=6 from rfl] at m
  have mem : values w∈candidates (w 0) (w 1) := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨tail w,m,rfl⟩,List.all_eq_true.mpr ?_⟩
    intro x hx
    simp only [values,tail,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact decide_eq_true (bound _)
  have endp := all ⟨w 0,by have := bound 0; omega⟩ ⟨w 1,by have := bound 1; omega⟩ _ mem
  rw [hraw] at endp
  exact endp (by simp [excess,zeros])

end DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Enumeration
