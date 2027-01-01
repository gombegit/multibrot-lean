/- True physical terminal-support comparison in any finite family of
actual panels. Same target panel uses its actual embedded leaf map;
different targets use four true physical comparison buffer leaves.
The conclusion is exactly the column/roof/height matching needed by
actual grouped terminal QA. -/
module
public import GeneralMultibrot.ActualPlanarHarmonicPanels
public import GeneralMultibrot.ActualTerminalSupportPlane

@[expose] public section
noncomputable section
open Set Function
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.ActualPlanarHarmonicPanels GeneralMultibrot.ActualPlanarLevelArch
open GeneralMultibrot.ActualPlanarMeasuredRouteCells GeneralMultibrot.ActualBufferedRouteOverlap
open GeneralMultibrot.ActualTerminalSupportPlane (terminalSupport actual_same_system_terminal_disjoint)
open GeneralMultibrot.ActualJordanRingHeight
namespace GeneralMultibrot.ActualPanelTerminalSeparation
set_option maxHeartbeats 8000000

/-- True support matching among actual panel core selections from
different disjoint source cells in each fixed panel. -/
theorem actual_panel_terminal_support_match {ι Rows:Type} [Fintype ι]
    {V:Set ℂ} {K:ι→ Set ℂ} (hV:TauCeti.IsJordanDomain V) (D0:∀j,LevelDisk (K j))
    (hNest:∀j,closure (K j)⊆V)
    (hDis:Pairwise (fun i j=>Disjoint (closure (K i)) (closure (K j))))
    {A:Arch ℂ (Option ι)} (C:∀j,RingCoordinates V (closure (K j)))
    (D:∀j,Panel (C j) A j) (target:Rows→ι)
    (E:∀r,BufferedCell (D (target r)).Z (D (target r)).B (C (target r)) none (some (target r)))
    (hSamePanel:∀r s,target r=target s→ r≠s→ Disjoint (E r).core (E s).core)
    {r s:Rows} {i j:ℕ} (hi:1≤ i) (hik:i≤(E r).k) (hj:1≤j) (hjl:j≤(E s).k)
    (hEither:(E r).I ⟨i-1,by omega⟩=(E s).I ⟨j-1,by omega⟩∨(i=1∧j=1))
    (hOverlap:(terminalSupport (D (target r)).Z (E r).core i∩terminalSupport (D (target s)).Z (E s).core j).Nonempty):
    i=j∧(E r).I ⟨i-1,by omega⟩=(E s).I ⟨j-1,by omega⟩∧((E r).k=(E s).k→ r=s):=by
  classical
  have hH(r₀:Rows){n:ℕ}(hn:n≤(E r₀).k)(x:Λ)(hx:x∈(E r₀).core):
      (D (target r₀)).Z.Hits x n:=((E r₀).core_mem hx).1.1.mono hn
  by_cases hTarget:target r=target s
  · have hZ:(D (target r)).Z=(D (target s)).Z:=congrArg (fun j=>(D j).Z) hTarget
    have hHits'(x:Λ)(hx:x∈(E s).core):(D (target r)).Z.Hits x j:=hZ.symm ▸ hH s hjl x hx
    have hOverlap':(terminalSupport (D (target r)).Z (E r).core i∩terminalSupport (D (target r)).Z (E s).core j).Nonempty:=by
      have he:terminalSupport (D (target r)).Z (E s).core j=terminalSupport (D (target s)).Z (E s).core j:=congrArg (fun Z=>terminalSupport Z (E s).core j) hZ
      rw [he];exact hOverlap
    have hrs:r=s:=by
      by_contra hne
      have H:=actual_same_system_terminal_disjoint (D (target r)).Z (E r).core (E s).core hi hj
        (hH r hik) hHits' (Or.inr (hSamePanel r s hTarget hne))
      exact hOverlap'.ne_empty (disjoint_iff_inter_eq_empty.1 H)
    subst s
    have hij:i=j:=by
      by_contra hne
      have H:=actual_same_system_terminal_disjoint (D (target r)).Z (E r).core (E r).core hi hj
        (hH r hik) (hH r hjl) (Or.inl hne)
      exact hOverlap.ne_empty (disjoint_iff_inter_eq_empty.1 H)
    subst j
    exact ⟨rfl,rfl,fun _=>rfl⟩
  · obtain ⟨hij,hRoof,hLast⟩:=actual_buffered_terminal_support_overlap hV (D0 (target r)) (D0 (target s))
      (hNest (target r)) (hNest (target s)) (Or.inr (hDis hTarget))
      (D (target r)).Fc (D (target s)).Fc (D (target r)).FE (D (target s)).FE
      (D (target r)).gamma (D (target s)).gamma (D (target r)).dom (D (target s)).dom
      (E r) (E s) hi hik hj hjl hEither hOverlap
    exact ⟨hij,hRoof,fun he=>False.elim (hTarget (Option.some.inj (hLast he)))⟩

end GeneralMultibrot.ActualPanelTerminalSeparation
