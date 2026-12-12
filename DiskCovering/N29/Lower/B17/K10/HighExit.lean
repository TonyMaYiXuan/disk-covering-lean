module

public import DiskCovering.N29.Lower.B17.K10.HighArea
public import DiskCovering.N29.Lower.B17.K10.DeepRimExit
meta import DiskCovering.N29.Lower.B17.K10.HighArea
meta import DiskCovering.N29.Lower.B17.K10.DeepRimExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf DiskCovering.N29.Lower.Classification.OriginalArea B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter K11.Classification.SeventeenEleven.Ear
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

theorem high_budgets : ∀ (e : Fin 3) (k : Fin 12),10≤k.val+e.val →
    (k.val:ℚ)*HighPair.allowance.get e+HighPair.angleRate.get e*(44/7)+(22-2*(k.val:ℚ))*(13/10)<DeepRim.target.get e := by native_decide

theorem original_upper (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hb : (positiveOwners d).card=17) (hn : n=29)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) {x : Fin n} (deep : x∈Q\shell Q (positiveOwners d) D.labels.1) :
    (neighbors D.labels.1 x).card+(origins D hb).card≤9 := by
  let e : Fin 3:=⟨(origins D hb).card,by have h:=DiskCovering.N29.Lower.B17.Classification.SeventeenThreeEars.at_most_two D hb M coarse cap hn.le;omega⟩
  obtain ⟨S⟩:=paired_star M A deep
  let F:=innerRows D;let U:=StarSet D x∪Finset.univ.image S.opposite;let m:=(neighbors D.labels.1 x).card
  have short : BridgeEars.short D hb:=fun _ _ edge=>DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord.short D hb M coarse cap hn.le edge
  have inside : U⊆F:=S.inside
  have total : F.card=22:=inside_count A P hb hn short
  have used : U.card=2*m:=S.card_union
  have rem:=(Finset.card_sdiff_add_card_eq_card inside)
  let k : Fin 12:=⟨m,by omega⟩
  have hm : m=k.val:=rfl
  have rest : ((F\U).card:ℝ)=22-2*(k.val:ℝ) := by
    have h : (F\U).card+2*k.val=22 := by omega
    have h' : ((F\U).card:ℝ)+2*(k.val:ℝ)=22 := by exact_mod_cast h
    linarith only [h']
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  let a:=area T d
  have phys (f : Finset (Fin n)) (h : f∈F) : f∈D.labels.1 :=
    (Finset.mem_union.mp h).elim (fun l=>(Finset.mem_filter.mp l).1) (fun r=>(Finset.mem_filter.mp r).1)
  have upper := Finset.sum_le_sum (s:=F\U) (fun f h=>absolute_cap T pos M cap (phys f (Finset.mem_sdiff.mp h).1))
  simp only [Finset.sum_const,nsmul_eq_mul,rest] at upper
  have pair:=S.high_area e M cap T pos
  have add:=Finset.sum_sdiff (f:=a) inside
  have lower:=DeepRim.lower_area D M A P hb hn coarse cap T pos e rfl
  by_contra! big
  have fit : 10≤k.val+e.val := big
  have bill : (k.val:ℝ)*(HighPair.allowance.get e:ℝ)+(HighPair.angleRate.get e:ℝ)*(44/7)+
      (22-2*(k.val:ℝ))*(13/10)<(DeepRim.target.get e:ℝ) := by
    have h := (Rat.cast_lt (K:=ℝ)).2 (high_budgets e k fit)
    push_cast at h
    exact h
  have price : 0<(HighPair.angleRate.get e:ℝ) := by exact_mod_cast (HighPair.check e).1
  have pi : (HighPair.angleRate.get e:ℝ)*(2*Real.pi)≤(HighPair.angleRate.get e:ℝ)*(44/7) :=
    mul_le_mul_of_nonneg_left (by linarith only [Real.pi_lt_d4]) price.le
  change (∑ f∈U,a f)≤(k.val:ℝ)*(HighPair.allowance.get e:ℝ)+(HighPair.angleRate.get e:ℝ)*(2*Real.pi) at pair
  change (DeepRim.target.get e:ℝ)<∑ f∈F,a f at lower
  linarith only [lower,pair,add,upper,bill,pi]

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
