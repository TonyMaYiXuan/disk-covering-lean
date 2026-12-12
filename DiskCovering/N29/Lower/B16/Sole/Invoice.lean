module

public import DiskCovering.N29.Lower.B16.Sole.InvoicePrices

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch cover_radius_pos positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide DiskCovering.N29.Lower.Classification.TenInnerRadial DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff
open scoped BigOperators Classical
noncomputable section
variable {m n : ℕ} [NeZero m] {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin m→Fin n} {hb : (positiveOwners d).card=16}

def work (A : Full D Q v o) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (T : Orientation D.labels) (j : Fin m) :=
  group W.g W.start (step A hb (1/r) T) j

def Zero (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (x : Fin n) (p : Price) : Prop :=
  ∀ j,W.g j=0 → shellMass W x p j-tag W x p j-shellCredit W p j≤allowance W p (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt W.g j)

def Positive (A : Full D Q v o) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (x : Fin n) (p : Price)
    (T : Orientation D.labels) : Prop :=
  ∀ j,0<W.g j → shellMass W x p j-tag W x p j-work A W T j+
    (receipt W x p (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start W.g j)+receipt W x p (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt W.g j))/2≤readFee p.positive 0 (W.g j)

theorem lower (A : Full D Q v o) (B : Autonomous d mark r D.labels Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (M : CappedMinimum 29 n r d)
    (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (size : m=12) (sz : P.size=12) (qn : Q.card=13) (hn : n=29)
    {x : Fin n} (C : Circle D Q x) (measured : Measures W x) (z : Fin 248)
    (address : «matches» (keys.get z).1 W x) (T : Orientation D.labels)
    (zero : Zero W x (prices.get (keys.get z).2)) (positive : Positive A W x (prices.get (keys.get z).2) T) :
    (factor (prices.get (keys.get z).2):ℝ)*Real.pi-(cost (keys.get z).1 (prices.get (keys.get z).2):ℝ)≤
      DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Central.net D Q (1/r) T := by
  let k:=(keys.get z).1
  let i:=(keys.get z).2
  let p:=prices.get i
  let g:=W.g
  let E:=receipt W x p
  let H:=fun j=>if 0<g j then (E (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g j)+E (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt g j))/2 else 0
  let Z:=fun j=>if g j=0 then allowance W p (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt g j) else 0
  let F:=work A W T
  let U:=fun j=>if g j=0 then shellCredit W p j else 0
  have noFee : readFee p.positive 0 0=0:=by
    have first : p.positive.get 0=0:=(by decide : ∀ t : Fin 5,(prices.get t).positive.get 0=0) i
    have atZero : readFee p.positive 0 0 = (price (p.positive.get 0) : ℝ) :=
      read_eq p.positive 0 (0 : Fin 4)
    rw [atZero,first]
    norm_num [price,scale]
  have each (j : Fin m) : shellMass W x p j-tag W x p j-F j+H j-U j≤readFee p.positive 0 (g j)+Z j:=by
    by_cases h : g j=0
    · have noWork : F j=0:=by simp [F,work,group,show W.g j=0 from h]
      have «local»:=zero j h
      simpa [h,H,U,Z,noWork,noFee] using «local»
    · have live : 0<g j:=Nat.pos_of_ne_zero h
      simpa [H,U,Z,live,h] using positive j live
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>each j)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib] at all
  have port : (∑ j,H j)=(∑ b,carry W p b)+(∑ b,portMass W x p b)-(∑ b,readFee p.receiver 1 (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.count g b)):=by
    rw [show (∑ j,H j)=∑ b,if used g b then E b else 0 from halves g W.sum E]
    have keep (b : O) : (if used g b then E b else 0)=E b:=by
      by_cases h : used g b
      · simp [h]
      · rw [ite_eq_right h];exact (unused W x i b h).symm
    simp only [keep]
    simp only [E,receipt,Finset.sum_sub_distrib,Finset.sum_add_distrib,g]
  have zeroes : (∑ j,Z j)=∑ b,(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.zeroCount g b:ℝ)*allowance W p b:=sum_zero g (allowance W p)
  have area : 113/5*Real.pi+(∑ j,F j)≤DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Central.net D Q (1/r) T:=by
    change 113/5*Real.pi+(∑ j,group g W.start (step A hb (1/r) T) j)≤_
    rw [groups g W.sum];exact balance A B P M (1/r) T size sz qn hn
  have credit : (∑ j,U j)≤∑ b,carry W p b:=stored W (cover_radius_pos M.covering) i
  have measure : (price p.mass:ℝ)*Real.pi≤(∑ j,shellMass W x p j)+(∑ b,portMass W x p b):=(measured i).1
  have total:=tariff_total A W C k p address
  rw [port,zeroes] at all
  change (factor p:ℝ)*Real.pi-(cost k p:ℝ)≤_
  rw [show (factor p:ℝ)=113/5+(price p.mass:ℝ) by unfold factor;push_cast;ring,add_mul]
  linarith only [all,area,credit,measure,total]

end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice
