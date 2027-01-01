/- Exact-outer-marker alternative to re-picking both ends.
The true outer ordinary point is kept literally fixed. Only
the actual inner marked interval is re-picked. Thus a rank
representative need never slide across an outer ray cut or
be forced into a fictitious marked outer band.
Recovered source awaiting new kernel verification. -/
module
public import GeneralMultibrot.ActualALMarkedGeodesicPromotion
public import GeneralMultibrot.ActualALVerticalRepickInjective

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualALMarkedGeodesicPromotion
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2000000

theorem actual_HP_foreign_mark_not_in_side {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{S₀:MarkedSidePartition ι}{base:ι}{w:ℝ}
    (m:HPOrdinaryPoint H base w)(V:LiftedHPSide H S₀ base)(he:m.e≠V.e):
    w∉V.ideal:=by
  rintro ⟨x,hx,rfl⟩
  exact he (actual_shared_HP_ordinary_point H m (hpEndOrdinaryPoint H V.L x)).1

/-- A true point of a different ordinary end orders the entire
marked interval. The physical ideal point is not shifted. -/
theorem actual_HP_foreign_mark_compare {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{S₀:MarkedSidePartition ι}{base:ι}{w v:ℝ}
    (Q:OrdinarySidePick S₀)(m:HPOrdinaryPoint H base w)(V:LiftedHPSide H S₀ base)
    (he:m.e≠V.e)(hv:v∈V.ideal):
    (w<V.picked Q→w<v)∧(V.picked Q<w→v<w)∧w≠V.picked Q:=by
  have hw:=actual_HP_foreign_mark_not_in_side m V he
  have hp:=V.picked_mem Q
  refine ⟨?_,?_,fun h=>hw (h.symm ▸ hp)⟩
  · intro h
    rw [V.interval] at hw hp hv
    by_contra! hn
    exact hw ⟨hv.1.trans_le hn,h.trans hp.2⟩
  · intro h
    rw [V.interval] at hw hp hv
    by_contra! hn
    exact hw ⟨hp.1.trans h,hn.trans_lt hv.2⟩

/-- Completely explicit endpoint-order transport; no assertion
that alternating points with fixed order stay fixed under
unrelated choices. Used for a mix of retained singleton
ordinary points and coherently re-picked interval points. -/
theorem actual_HP_nonlink_from_strict_order
    (f g:Fin 4→ℝ)(h₁:f 0≠f 1)(h₂:f 2≠f 3)
    (hOrd : ∀ i j, f i < f j → g i < g j)
    (hn:HPNonlinked (g 0) (g 1) (g 2) (g 3)):
    HPNonlinked (f 0) (f 1) (f 2) (f 3):=by
  rcases lt_or_gt_of_ne h₁ with h01|h10 <;> rcases lt_or_gt_of_ne h₂ with h23|h32
  · have g01:=hOrd 0 1 h01
    have g23:=hOrd 2 3 h23
    simp only [HPNonlinked,min_eq_left h01.le,max_eq_right h01.le,min_eq_left h23.le,max_eq_right h23.le]
    simp only [HPNonlinked,min_eq_left g01.le,max_eq_right g01.le,min_eq_left g23.le,max_eq_right g23.le] at hn
    exact ⟨fun h=>hn.1 ⟨hOrd 0 2 h.1,hOrd 2 1 h.2.1,hOrd 1 3 h.2.2⟩,
      fun h=>hn.2 ⟨hOrd 2 0 h.1,hOrd 0 3 h.2.1,hOrd 3 1 h.2.2⟩⟩
  · have g01:=hOrd 0 1 h01
    have g32:=hOrd 3 2 h32
    simp only [HPNonlinked,min_eq_left h01.le,max_eq_right h01.le,min_eq_right h32.le,max_eq_left h32.le]
    simp only [HPNonlinked,min_eq_left g01.le,max_eq_right g01.le,min_eq_right g32.le,max_eq_left g32.le] at hn
    exact ⟨fun h=>hn.1 ⟨hOrd 0 3 h.1,hOrd 3 1 h.2.1,hOrd 1 2 h.2.2⟩,
      fun h=>hn.2 ⟨hOrd 3 0 h.1,hOrd 0 2 h.2.1,hOrd 2 1 h.2.2⟩⟩
  · have g10:=hOrd 1 0 h10
    have g23:=hOrd 2 3 h23
    simp only [HPNonlinked,min_eq_right h10.le,max_eq_left h10.le,min_eq_left h23.le,max_eq_right h23.le]
    simp only [HPNonlinked,min_eq_right g10.le,max_eq_left g10.le,min_eq_left g23.le,max_eq_right g23.le] at hn
    exact ⟨fun h=>hn.1 ⟨hOrd 1 2 h.1,hOrd 2 0 h.2.1,hOrd 0 3 h.2.2⟩,
      fun h=>hn.2 ⟨hOrd 2 1 h.1,hOrd 1 3 h.2.1,hOrd 3 0 h.2.2⟩⟩
  · have g10:=hOrd 1 0 h10
    have g32:=hOrd 3 2 h32
    simp only [HPNonlinked,min_eq_right h10.le,max_eq_left h10.le,min_eq_right h32.le,max_eq_left h32.le]
    simp only [HPNonlinked,min_eq_right g10.le,max_eq_left g10.le,min_eq_right g32.le,max_eq_left g32.le] at hn
    exact ⟨fun h=>hn.1 ⟨hOrd 1 3 h.1,hOrd 3 0 h.2.1,hOrd 0 2 h.2.2⟩,
      fun h=>hn.2 ⟨hOrd 3 1 h.1,hOrd 1 2 h.2.1,hOrd 2 0 h.2.2⟩⟩

/-- A true vertical with a fixed outer point and another
actual proper horizontal pair. Only the three genuine
inner sides are replaced by the coherent picks. -/
theorem actual_HP_exact_outer_nonlink {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{S₀:MarkedSidePartition ι}{base:ι}{w v a b:ℝ}
    (Q:OrdinarySidePick S₀)(m:HPOrdinaryPoint H base w)
    (V A B:LiftedHPSide H S₀ base)(heV:m.e≠V.e)(heA:m.e≠A.e)(heB:m.e≠B.e)
    (hv:v∈V.ideal)(ha:a∈A.ideal)(hb:b∈B.ideal)
    (hAB:A.picked Q≠B.picked Q)(hNon:HPNonlinked v w a b):
    HPNonlinked (V.picked Q) w (A.picked Q) (B.picked Q):=by
  have hV:=actual_HP_foreign_mark_compare Q m V heV hv
  have hA:=actual_HP_foreign_mark_compare Q m A heA ha
  have hB:=actual_HP_foreign_mark_compare Q m B heB hb
  let f:Fin 4→ℝ:=![V.picked Q,w,A.picked Q,B.picked Q]
  let g:Fin 4→ℝ:=![v,w,a,b]
  apply actual_HP_nonlink_from_strict_order f g (by simpa [f] using hV.2.2.symm) (by simpa [f] using hAB) _ (by simpa [g] using hNon)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [f,g]
  all_goals first
    | exact hV.2.1
    | exact fun h=>actual_picked_order_intervals Q V A h _ hv _ ha
    | exact fun h=>actual_picked_order_intervals Q V B h _ hv _ hb
    | exact hV.1
    | exact hA.1
    | exact hB.1
    | exact fun h=>actual_picked_order_intervals Q A V h _ ha _ hv
    | exact hA.2.1
    | exact fun h=>actual_picked_order_intervals Q A B h _ ha _ hb
    | exact fun h=>actual_picked_order_intervals Q B V h _ hb _ hv
    | exact hB.2.1
    | exact fun h=>actual_picked_order_intervals Q B A h _ hb _ ha


/-- Two proper verticals with fixed (possibly different) exact
outer points and the coherent inner-side re-pick. Used for
every actual deck translate, retaining simplicity of the
geometric vertical after re-picking. -/
theorem actual_HP_two_exact_outer_nonlink {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{S₀:MarkedSidePartition ι}{base:ι}{w w' v v':ℝ}
    (Q:OrdinarySidePick S₀)(m:HPOrdinaryPoint H base w)(m':HPOrdinaryPoint H base w')
    (V V':LiftedHPSide H S₀ base)
    (he:m.e=m'.e)(heV:m.e≠V.e)(heV':m.e≠V'.e)
    (hv:v∈V.ideal)(hv':v'∈V'.ideal)(hNon:HPNonlinked v w v' w'):
    HPNonlinked (V.picked Q) w (V'.picked Q) w':=by
  have hV:=actual_HP_foreign_mark_compare Q m V heV hv
  have hV':=actual_HP_foreign_mark_compare Q m V' heV' hv'
  have hW:=actual_HP_foreign_mark_compare Q m' V (he ▸ heV) hv
  have hW':=actual_HP_foreign_mark_compare Q m' V' (he ▸ heV') hv'
  let f:Fin 4→ℝ:=![V.picked Q,w,V'.picked Q,w']
  let g:Fin 4→ℝ:=![v,w,v',w']
  apply actual_HP_nonlink_from_strict_order f g (by simpa [f] using hV.2.2.symm) (by simpa [f] using hW'.2.2.symm) _ (by simpa [g] using hNon)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [f,g]
  all_goals first
    | exact hV.2.1
    | exact fun h=>actual_picked_order_intervals Q V V' h _ hv _ hv'
    | exact hW.2.1
    | exact hV.1
    | exact hV'.1
    | exact fun h=>h
    | exact fun h=>actual_picked_order_intervals Q V' V h _ hv' _ hv
    | exact hV'.2.1
    | exact hW'.2.1
    | exact hW.1
    | exact fun h=>h
    | exact hW'.1


end GeneralMultibrot.ActualALMeasuredSelection
