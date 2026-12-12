module

public import DiskCovering.N25.Lower.B14.Routes.Block005
public import DiskCovering.N25.Lower.B14.Routes.Block006
public import DiskCovering.N25.Lower.B14.Routes.Block007
public import DiskCovering.N25.Lower.B14.Routes.Block008
public import DiskCovering.N25.Lower.B14.Routes.Block009
public import DiskCovering.N25.Lower.B14.Routes.Block010
public import DiskCovering.N25.Lower.B14.Routes.Block011
public import DiskCovering.N25.Lower.B14.Routes.Block012
public import DiskCovering.N25.Lower.B14.Routes.Block013
public import DiskCovering.N25.Lower.B14.Routes.Block014
public import DiskCovering.N25.Lower.B14.Routes.Block015
public import DiskCovering.N25.Lower.B14.Routes.Block016
public import DiskCovering.N25.Lower.B14.Routes.Block017
public import DiskCovering.N25.Lower.B14.Routes.Block018
public import DiskCovering.N25.Lower.B14.Routes.Block019
public import DiskCovering.N25.Lower.B14.Routes.Block020
public import DiskCovering.N25.Lower.B14.Routes.Block021
public import DiskCovering.N25.Lower.B14.Routes.Block022
public import DiskCovering.N25.Lower.B14.Routes.Block023
public import DiskCovering.N25.Lower.B14.Routes.Block024
public import DiskCovering.N25.Lower.B14.Routes.Block025
public import DiskCovering.N25.Lower.B14.Routes.Block026
public import DiskCovering.N25.Lower.B14.Routes.Block027
public import DiskCovering.N25.Lower.B14.Routes.Block028
public import DiskCovering.N25.Lower.B14.Routes.Block029
public import DiskCovering.N25.Lower.B14.Routes.Block030
public import DiskCovering.N25.Lower.B14.Routes.Block031
public import DiskCovering.N25.Lower.B14.Routes.Block032
public import DiskCovering.N25.Lower.B14.Routes.Block033
public import DiskCovering.N25.Lower.B14.Routes.Block034
public import DiskCovering.N25.Lower.B14.Routes.Block035
public import DiskCovering.N25.Lower.B14.Routes.Block036

@[expose] public section

namespace DiskCovering.N25.Lower.B14.Routes

open Classification.B14WordCover Classification.B14FullDiagram
open scoped BigOperators

private theorem allNine (w : Fin 9 → Nat) (ht : (∑ i,w i)=14) (hs : ∀i,w i≤3) :
    checkRoute families (d:=2) rfl w (choose ticketsNine w)=true := by
  let a := w 0
  let b := w 1
  let t : Fin 7 → Nat := fun i=>w i.succ.succ
  have ht' : a+b+(∑i,t i)=14 := by
    have expanded := ht
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at expanded
    exact (Nat.add_assoc _ _ _).trans expanded
  have tail_total : (∑ i,t i)=14-a-b := by omega
  have ha : a≤3 := hs 0
  have hb : b≤3 := hs 1
  have te : prefixWord a b t=w := by
    funext i
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun l=>?_) j) i <;> rfl
  suffices h : checkTail (n:=7) (d:=2) rfl ticketsNine a b t=true by
    simpa only [checkTail,te] using h
  have ha' : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
  have hb' : b=0 ∨ b=1 ∨ b=2 ∨ b=3 := by omega
  rcases ha' with ha|ha|ha|ha <;> rcases hb' with hb|hb|hb|hb
  · rw [ha,hb]
    exact Block005.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block006.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block007.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block008.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block009.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block010.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block011.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block012.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block013.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block014.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block015.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block016.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block017.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block018.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block019.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block020.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)

theorem coverNine {ρ : ℝ} {C : DiskCovering.N25.Lower.Classification.Prepared25 ρ} (A : Actual C 9 2) :
    ∃ (s : Classification.B14AnnularForm.Shape) (m : Classification.B14Route.Map),
      s∈DiskCovering.N25.Lower.B14.Annulus.shapes ∧ Classification.B14Route.Fits A.g A.graph m s :=
  checkRoute_sound families families_checked (k:=9) (d:=2) rfl A.g A.graph
    (Classification.B14GraphCover.fromActual A rfl) _ (allNine A.g A.total A.small)

private theorem allTen (w : Fin 10 → Nat) (ht : (∑ i,w i)=14) (hs : ∀i,w i≤3) :
    checkRoute families (d:=1) rfl w (choose ticketsTen w)=true := by
  let a := w 0
  let b := w 1
  let t : Fin 8 → Nat := fun i=>w i.succ.succ
  have ht' : a+b+(∑i,t i)=14 := by
    have expanded := ht
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at expanded
    exact (Nat.add_assoc _ _ _).trans expanded
  have tail_total : (∑ i,t i)=14-a-b := by omega
  have ha : a≤3 := hs 0
  have hb : b≤3 := hs 1
  have te : prefixWord a b t=w := by
    funext i
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun l=>?_) j) i <;> rfl
  suffices h : checkTail (n:=8) (d:=1) rfl ticketsTen a b t=true by
    simpa only [checkTail,te] using h
  have ha' : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
  have hb' : b=0 ∨ b=1 ∨ b=2 ∨ b=3 := by omega
  rcases ha' with ha|ha|ha|ha <;> rcases hb' with hb|hb|hb|hb
  · rw [ha,hb]
    exact Block021.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block022.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block023.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block024.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block025.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block026.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block027.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block028.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block029.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block030.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block031.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block032.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block033.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block034.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block035.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)
  · rw [ha,hb]
    exact Block036.covers t (fun i=>hs i.succ.succ) (by simpa only [ha,hb] using tail_total)

theorem coverTen {ρ : ℝ} {C : DiskCovering.N25.Lower.Classification.Prepared25 ρ} (A : Actual C 10 1) :
    ∃ (s : Classification.B14AnnularForm.Shape) (m : Classification.B14Route.Map),
      s∈DiskCovering.N25.Lower.B14.Annulus.shapes ∧ Classification.B14Route.Fits A.g A.graph m s :=
  checkRoute_sound families families_checked (k:=10) (d:=1) rfl A.g A.graph
    (Classification.B14GraphCover.fromActual A rfl) _ (allTen A.g A.total A.small)

end DiskCovering.N25.Lower.B14.Routes
