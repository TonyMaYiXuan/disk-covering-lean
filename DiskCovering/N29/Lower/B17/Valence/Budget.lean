module

public import DiskCovering.N29.Lower.B17.StarBalanceExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea Fan.B17Unit22.FanCentral Fan.B17Unit22.FanWords Classification.B17Unit22.FanOuter Fan.B17Unit22.FanOuter Fan.B17Unit22.FanLedger Classification.B17Unit22.FanTriangle
noncomputable section

def weight (μ : Nat→ℝ) (p : Nat→Point) (x : Key) := μ x.1*amt p x
def shell (μ : Nat→ℝ) (w : List Int) (p : Nat→Point) := ((betaFor w).map (weight μ p)).sum
def owners (μ : Nat→ℝ) (w : List Int) (p : Nat→Point) := ((gammaFor (currentRows w)).map (weight μ p)).sum
def corners (μ : Nat→ℝ) (p : Nat→Point) (s : Payment) := (s.keys.map (weight μ p)).sum
def starTotal (μ : Nat→ℝ) (w : List Int) := ((currentStars w).map fun s=>μ s.center).sum
def centerCost (μ : Nat→ℝ) (p : Nat→Point) (s : Payment) := localScore p s-corners μ p s

private theorem weighted_keys (μ : Nat→ℝ) (p : Nat→Point) (s : Link) :
    (s.keys.map (weight μ p)).sum=μ s.center*s.sweep p := by
  rw [←Fan.B17Unit22.FanCentral.Link.eval p s]
  have fixed (k : Key) (m : k∈s.keys) : k.1=s.center := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m;rfl
  have sum (xs : List Key) (h : ∀ k∈xs,k.1=s.center) :
      (xs.map (weight μ p)).sum=μ s.center*(xs.map (amt p)).sum := by
    induction xs with
    | nil => simp
    | cons k ks ih =>
      simp only [List.map_cons,List.sum_cons,weight,h k (by simp),ih (fun z m=>h z (by simp [m])),mul_add]
  exact sum s.keys fixed

private theorem scaled_sum {α : Type} (l : List α) (v : α→ℝ) (p : ℝ) :
    (l.map fun a=>v a*p).sum=(l.map v).sum*p := by
  induction l with
  | nil => simp
  | cons h xs ih=>simp only [List.map_cons,List.sum_cons,ih,add_mul]

theorem transfer (μ : Nat→ℝ) {w : List Int} {p : Nat→Point} (angles : angleBook w (currentRows w) (currentStars w)=true)
    (turns : ∀ s∈currentStars w,s.sweep p=2*Real.pi) :
    shell μ w p+((currentRows w).map (corners μ p)).sum=starTotal μ w*(2*Real.pi)+owners μ w p := by
  have keyEq := ((of_decide_eq_true angles).2.2.2.2.map (weight μ p)).sum_eq
  simp only [List.map_append,List.sum_append,sum_flat] at keyEq
  have st : ((currentStars w).map (fun s=>(s.keys.map (weight μ p)).sum))=
      (currentStars w).map (fun s=>μ s.center*(2*Real.pi)) := by
    apply List.map_congr_left;intro s m;rw [weighted_keys,turns s m]
  rw [st,scaled_sum] at keyEq
  exact keyEq.symm

private theorem subtraction (μ : Nat→ℝ) (p : Nat→Point) (ls : List Payment) :
    (ls.map (centerCost μ p)).sum=(ls.map (localScore p)).sum-(ls.map (corners μ p)).sum := by
  induction ls with
  | nil => simp
  | cons x xs ih=>simp only [List.map_cons,List.sum_cons,centerCost,ih];ring

def adjusted (μ : Nat→ℝ) (w : List Int) (p : Nat→Point) :=
  interior w p+shell μ w p
def ceiling (μ : Nat→ℝ) (w : List Int) (p : Nat→Point) :=
  ((currentRows w).map (centerCost μ p)).sum+starTotal μ w*(2*Real.pi)+owners μ w p-
    (18668+12132)*(2*Real.pi)/100000

noncomputable def addAt (μ : Nat→ℝ) (w : List Int) (p : Nat→Point) (j : Nat) :=
  μ ((fs w j).getD 0 0)*shellAngle w p j

noncomputable def segment (μ : Nat→ℝ) (w : List Int) (p : Nat→Point) (s : Step) :=
  charge w p s+((slots s).map (addAt μ w p)).sum

theorem closed_ring (μ : Nat→ℝ) {w : List Int} {p : Nat→Point} (D : DiskCovering.N29.Lower.B17.B17Unit22.TipChain.Ring w p) (xs : List Step)
    (chain : (xs.flatMap slots).Perm (1::ordinary)) :
    adjusted μ w p=2*(price:ℝ)*Real.pi+(xs.map (segment μ w p)).sum := by
  have one : shell μ w p=((1::ordinary).map (addAt μ w p)).sum := by
    simp only [shell,betaFor,List.map_map,Function.comp_def,weight]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    unfold addAt
    rw [Fan.B17Unit22.FanCentral.key_amount]
    rfl
  have summed (ss : List Step) : (ss.map (segment μ w p)).sum=(ss.map (charge w p)).sum+
      ((ss.flatMap slots).map (addAt μ w p)).sum := by
    induction ss with
    | nil=>simp
    | cons h t ih=>simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,segment,ih];ring
  rw [adjusted,exact_ledger D xs chain,summed,(chain.map (addAt μ w p)).sum_eq,one]
  ring

theorem sound (μ : Nat→ℝ) {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (inside : insideCheck T.word=true)
    (turns : ∀ s∈currentStars T.word,s.sweep (scaled d T.label)=2*Real.pi) :
    adjusted μ T.word (scaled d T.label)≤ceiling μ T.word (scaled d T.label) := by
  let w := T.word
  let p := scaled d T.label
  change (angleBook w (currentRows w) (currentStars w) && scoreBook w (currentRows w) (currentStars w))=true at inside
  obtain ⟨angles,balance⟩ := Bool.and_eq_true_iff.mp inside
  have moves := transfer μ angles turns
  have flux := body_current balance p
  have W := score_current balance p
  have deep := of_decide_eq_true balance
  rw [turns _ deep.2.2.2.2.1,turns _ deep.2.2.2.2.2.1] at W
  have seam := seam_current angles L D.incidences.recurs cap T.faces_mem
  change interior w p+shell μ w p≤((currentRows w).map (centerCost μ p)).sum+
    starTotal μ w*(2*Real.pi)+owners μ w p-(18668+12132)*(2*Real.pi)/100000
  rw [subtraction]
  change shell μ w p+((currentRows w).map (corners μ p)).sum=starTotal μ w*(2*Real.pi)+owners μ w p at moves
  change 2*Real.pi+((gammaFor (currentRows w)).map (amt p)).sum≤((1::ordinary).map (shellAngle w p)).sum at seam
  unfold Fan.B17Unit22.FanLedger.interior
  norm_num only [Fan.B17Unit22.FanLedger.eta,Rat.cast_div,Rat.cast_ofNat] at W ⊢
  linarith only [flux,W,seam,moves]
end
end DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget
