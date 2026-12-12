module

public import DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusReal

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulus.Prices
open DiskCovering.Geometry.Basic (cross dot length sqNorm)
open DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulus.Chart
open scoped BigOperators

structure Gauge where
  outer : Fin 17
  rim : Fin 9
  back : Bool
  deriving DecidableEq,Repr

def shift {n : ℕ} [NeZero n] (a : Fin n) (b : Bool) (j : Fin n) := if b then a-j else a+j
def Gauge.pinBase (G : Gauge) := if G.back then G.outer-1 else G.outer
def Gauge.mark (G : Gauge) : Mark → Mark
  | .inl j => .inl (shift G.outer G.back j)
  | .inr i => .inr (shift G.rim G.back i)
def corners (t : Triple) : Finset Mark := {t.1,t.2.1,t.2.2}
def Fits (w dst : Word) (G : Gauge) : Prop := (faces dst).length=26 ∧
  ∀ f∈faces dst,∃ t∈faces w,(corners f).image G.mark⊆corners t
instance (w dst : Word) (G : Gauge) : Decidable (Fits w dst G) := by unfold Fits;infer_instance

def iso {n : ℕ} [NeZero n] (a : Fin n) (b : Bool) : Fin n ≃ Fin n :=
  if b then ⟨fun i=>a-i,fun i=>a-i,fun i=>sub_sub_cancel a i,fun i=>sub_sub_cancel a i⟩ else Equiv.addLeft a

def mirror (b : Bool) (x : Point) : Point := if b then (x.1,-x.2) else x
theorem mirror_dist (b : Bool) (x y : Point) :
    sqDist (mirror b x) (mirror b y)=sqDist x y:=by cases b <;> dsimp [mirror,sqDist];ring
private theorem mirror_unit (b : Bool) (x : Point) :
    sqNorm (mirror b x)=sqNorm x:=by cases b <;> dsimp [mirror,sqNorm];ring

private theorem pos_same (j : Fin 17) : pos17 j.val=j:=Fin.ext (Nat.mod_eq_of_lt j.isLt)
private theorem pstep (j : Fin 17) : pos17 (j.val+1)=j+1:=by apply Fin.ext;rfl
private theorem sstep (j : Fin 9) : pos9 (j.val+1)=j+1:=by apply Fin.ext;rfl
private theorem osame (j : Fin 17) : owner j.val=.inl j:=congrArg Sum.inl (pos_same j)
private theorem onext (j : Fin 17) : owner (j.val+1)=.inl (j+1):=congrArg Sum.inl (pstep j)
private theorem ssame (j : Fin 9) : shell j.val=.inr j:=congrArg Sum.inr (Fin.ext (Nat.mod_eq_of_lt j.isLt) : pos9 j.val=j)
private theorem snext (j : Fin 9) : shell (j.val+1)=.inr (j+1):=congrArg Sum.inr (sstep j)

theorem circulation {n : ℕ} [NeZero n] (a : Fin n) (b : Bool) (v : Fin n→Point) :
    (∑i,cross (mirror b (v (shift a b i))) (mirror b (v (shift a b (i+1)))))=
      ∑i,cross (v i) (v (i+1)):=by
  let e (i : Fin n):=cross (v i) (v (i+1))
  cases b
  · have adj (i : Fin n) : a+(i+1)=a+i+1:=by abel
    simpa only [mirror,shift,Bool.false_eq_true,ite_false,adj,e] using
      (show (∑i,cross (v (a+i)) (v (a+i+1)))=∑i,e i from Equiv.sum_comp (Equiv.addLeft a) e)
  · calc
      _=∑i,e ((iso (a-1) true) i):=by
        apply Finset.sum_congr rfl;intro i _
        have one : a-(i+1)=a-1-i:=by abel
        have two : a-i=(a-1-i)+1:=by abel
        change cross (mirror true (v (a-i))) (mirror true (v (a-(i+1))))=e (a-1-i)
        rw [one,two]
        dsimp [mirror,e,cross];ring
      _=∑i,e i:=Equiv.sum_comp (iso (a-1) true) e

noncomputable section

/-- A single signed permutation is applied to all three polygons. The mirrored
unit pin between two consecutive owners receives the previous raw edge index. -/
theorem transport_centers {w dst : Word} {t : ℝ} (T : Realized w t) (G : Gauge) (H : Fits w dst G) :
    ∃ S : Realized dst t,∀a,S.center a=mirror G.back (T.center (G.mark a)):=by
  let pin (j : Fin 17):=mirror G.back (T.pin (shift G.pinBase G.back j))
  let site (a : Mark):=mirror G.back (T.center (G.mark a))
  let F (k : Fin 26):=(faces dst).get (k.cast H.1.symm)
  have sub (k : Fin 26) : ∃i : Fin 26,
      (corners (F k)).image G.mark⊆corners ((faces w).get (i.cast T.count.symm)):=by
    obtain ⟨f,m,h⟩:=H.2 (F k) (List.get_mem _ _)
    obtain ⟨i,eq⟩:=List.mem_iff_get.mp m
    exact ⟨i.cast T.count,eq.symm ▸ h⟩
  let I (k : Fin 26):=(sub k).choose
  refine ⟨⟨H.1,pin,site,fun k=>mirror G.back (T.witness (I k)),?_,?_,?_,?_,?_,?_,?_⟩,fun _=>rfl⟩
  · intro j;exact (mirror_unit _ _).trans (T.unit _)
  · intro j
    simp only [pin,site,osame,onext,Gauge.mark,mirror_dist]
    have raw:=T.pins (shift G.pinBase G.back j)
    simp only [osame,onext] at raw
    cases b:G.back
    · simp [b,Gauge.pinBase,shift,add_assoc] at raw ⊢
      exact raw
    · have one : G.outer-(j+1)+1=G.outer-j:=by abel
      have two : G.outer-1-j=G.outer-(j+1):=by abel
      simpa only [b,Gauge.pinBase,shift,ite_true,one,two] using raw.symm
  · intro k f a h
    have h' : a∈([(F k).1,(F k).2.1,(F k).2.2] : List Mark):=h
    change sqDist (mirror G.back (T.witness (I k))) (mirror G.back (T.center (G.mark a)))≤_
    rw [mirror_dist]
    apply T.rods
    have elem : a∈corners (F k):=by simpa [corners] using h'
    have mem:=(sub k).choose_spec (Finset.mem_image.mpr ⟨a,elem,rfl⟩)
    simpa [corners,I] using mem
  · have paid:=T.anchor
    simp only [pin,pstep] at paid ⊢
    rwa [circulation G.pinBase G.back T.pin]
  · have paid:=T.owners
    simp only [site,osame,onext,Gauge.mark] at paid ⊢
    rwa [circulation G.outer G.back (fun i=>T.center (.inl i))]
  · have paid:=T.shells
    simp only [site,ssame,snext,Gauge.mark] at paid ⊢
    rwa [circulation G.rim G.back (fun i=>T.center (.inr i))]

  · obtain ⟨g,period,fee⟩:=T.angles
    cases b:G.back
    · refine ⟨fun j=>g (G.outer+j),(Equiv.sum_comp (Equiv.addLeft G.outer) g).trans period,?_⟩
      intro j
      simpa [pin,Gauge.pinBase,shift,mirror,b,add_assoc] using fee (G.outer+j)
    · let a:=G.outer-2
      refine ⟨fun j=>g (a-j),(Equiv.sum_comp (iso a true) g).trans period,?_⟩
      intro j
      obtain ⟨lo,hi,co,si⟩:=fee (a-j)
      have atHead : G.outer-1-j=(a-j)+1:=by dsimp [a]; omega
      have atTail : G.outer-1-(j+1)=a-j:=by dsimp [a]; omega
      refine ⟨lo,hi,?_,?_⟩ <;> simp only [pin,b,Gauge.pinBase,shift,ite_true,atHead,atTail,mirror]
      · rw [←co]; dsimp [dot]; ring
      · rw [←si]; dsimp [cross]; ring

theorem transport {w dst : Word} {t : ℝ} (T : Realized w t) (G : Gauge) (H : Fits w dst G) :
    Nonempty (Realized dst t):=⟨(transport_centers T G H).choose⟩

end
end DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulus.Prices
