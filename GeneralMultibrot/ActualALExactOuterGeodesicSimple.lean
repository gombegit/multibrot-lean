/- Actual geometric vertical after exact-outer re-picking stays
simple. Both true outer marks in the deck comparison are kept
literal; no outer side interval or outer gate-slide is needed.
Recovered source awaiting fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALExactOuterGeodesicAvoidance

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualALMarkedGeodesicPromotion
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3200000

theorem actual_AL_exact_outer_simple_deck_nonlink {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{S₀:MarkedSidePartition ι}{base:ι}
    (Q:OrdinarySidePick S₀)(V:LiftedHPSide H S₀ base)
    {v w:ℝ}(m:HPOrdinaryPoint H base w)(he:m.e≠V.e)(hv:v∈V.ideal)
    (γ:Path (v:ℂ) (w:ℂ))(hγI:Injective γ)(hγ:∀t∈Ioo (0:I) 1,γ t∈upperHP)
    (hPhysI:InjOn (physicalHP (P base) (h base)∘γ) (Ioo (0:I) 1)):
    ∀D:HPDeck (P base) (h base),
      HPNonlinked ((V.transport D.L).picked Q) (D.phase w) (V.picked Q) w:=by
  intro D
  have hMark:D.c*v+D.d≠0∧D.phase v∈(V.transport D.L).ideal:=by
    obtain ⟨r,hr,rfl⟩:=hv
    have h:=hpEndMark_deck_eq H V.L D.L D.M r
    exact ⟨h.1,⟨r,hr,h.2⟩⟩
  obtain ⟨δ,hδI,hδ,hδEq⟩:=D.actual_map_proper_HP_path hMark.1 (HPDeck.phase_den m D) γ hγI hγ
  have hPhys(t:I)(ht:t∈Ioo (0:I) 1):physicalHP (P base) (h base) (δ t)=physicalHP (P base) (h base) (γ t):=by
    rw [hδEq]
    exact D.preserves (H.pos _) (hγ t ht)
  have hNon:HPNonlinked (D.phase v) (D.phase w) v w:=by
    by_cases hd:Disjoint (δ '' Ioo (0:I) 1) (γ '' Ioo (0:I) 1)
    · exact actual_HP_marked_nonlink_one_simple δ γ hδI hδ hγ hd
    · obtain ⟨z,⟨s,hs,hse⟩,⟨t,ht,hte⟩⟩:=not_disjoint_iff.mp hd
      have hst:δ s=γ t:=hse.trans hte.symm
      have hEq:physicalHP (P base) (h base) (γ s)=physicalHP (P base) (h base) (γ t):=
        (hPhys s hs).symm.trans (congrArg _ hst)
      have heq:s=t:=hPhysI hs ht hEq
      have hPin:sl (h base) (δ t)=sl (h base) (γ t):=congrArg _ (heq ▸ hst)
      have hSlδ:MapsTo (sl (h base)∘δ) (Ioo (0:I) 1) (S (h base)):=
        fun u hu=>sl_maps (H.pos _) (hδ u hu)
      have hSlγ:MapsTo (sl (h base)∘γ) (Ioo (0:I) 1) (S (h base)):=
        fun u hu=>sl_maps (H.pos _) (hγ u hu)
      have hUniq:∀u∈Ioo (0:I) 1,sl (h base) (δ u)=sl (h base) (γ u):=
        (H.af base).uniq isPreconnected_Ioo
          ((sl_diff _).continuousOn.comp δ.continuous.continuousOn hδ)
          ((sl_diff _).continuousOn.comp γ.continuous.continuousOn hγ)
          hSlδ hPhys ht hPin
      have hSame(u:I)(hu:u∈Ioo (0:I) 1):δ u=γ u:=by
        have e:=congrArg (se (h base)) (hUniq u hu)
        rwa[se_sl (H.pos _) (hδ u hu),se_sl (H.pos _) (hγ u hu)] at e
      have hClosed:closure (Ioo (0:I) 1)⊆{u|δ u=γ u}:=closure_minimal hSame (isClosed_eq δ.continuous γ.continuous)
      have h0:δ 0=γ 0:=hClosed (by rw[closure_Ioo (by norm_num:(0:I)≠1)];simp)
      have h1:δ 1=γ 1:=hClosed (by rw[closure_Ioo (by norm_num:(0:I)≠1)];simp)
      rw[δ.source,γ.source] at h0
      rw[δ.target,γ.target] at h1
      rw[ofReal_injective h0,ofReal_injective h1]
      simp[HPNonlinked]
  let m':=actual_AL_deck_ordinary_point m D
  have hEnd:m'.e=m.e:=actual_AL_deck_ordinary_end m D
  exact actual_HP_two_exact_outer_nonlink Q m' m (V.transport D.L) V hEnd
    (by rw [hEnd];exact he) (by rw [hEnd];exact he) hMark.2 hv hNon

/-- Original simple complete proper physical vertical, same
actual fixed outer point and the chosen inner ordinary side,
gives an embedded geodesic in the SAME full physical surface. -/
theorem actual_AL_exact_outer_repick_simple {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{S₀:MarkedSidePartition ι}{base:ι}
    (Q:OrdinarySidePick S₀)(V:LiftedHPSide H S₀ base)
    {v w:ℝ}(m:HPOrdinaryPoint H base w)(he:m.e≠V.e)(hv:v∈V.ideal)
    (γ:Path (v:ℂ) (w:ℂ))(hγI:Injective γ)(hγ:∀t∈Ioo (0:I) 1,γ t∈upperHP)
    (hPhysI:InjOn (physicalHP (P base) (h base)∘γ) (Ioo (0:I) 1)):
    InjOn (physicalHP (P base) (h base)) (hpGeodesic (V.picked Q) w):=by
  have hNe:V.picked Q≠w:=fun hh=>actual_HP_foreign_mark_not_in_side m V he (hh ▸ V.picked_mem Q)
  have hNon:=actual_AL_exact_outer_simple_deck_nonlink Q V m he hv γ hγI hγ hPhysI
  rcases lt_or_gt_of_ne hNe with hOrd|hOrd
  · let R:Unit→PickedHPArc H base:=fun _=>⟨V.picked Q,w,hOrd,V.pickedPoint Q,m⟩
    have hN (i j:Unit)(T T':ℂ→ℂ)(L:Lift (P base) (P base) (h base) (h base) T T')
        (a b c d:ℝ)(M:Mob (h base) (h base) T a b c d):
        HPNonlinked ((a*(R i).a+b)/(c*(R i).a+d)) ((a*(R i).b+b)/(c*(R i).b+d)) (R j).a (R j).b:=by
      let D:HPDeck (P base) (h base):=⟨T,T',L,a,b,c,d,M⟩
      have hh:=hNon D
      rw [V.picked_transport Q L M] at hh
      exact hh
    exact (actual_simultaneous_geodesic_representatives H base R hN
      (fun i j hne=>False.elim (hne (Subsingleton.elim _ _)))).1 ()
  · let R:Unit→PickedHPArc H base:=fun _=>⟨w,V.picked Q,hOrd,m,V.pickedPoint Q⟩
    have hN (i j:Unit)(T T':ℂ→ℂ)(L:Lift (P base) (P base) (h base) (h base) T T')
        (a b c d:ℝ)(M:Mob (h base) (h base) T a b c d):
        HPNonlinked ((a*(R i).a+b)/(c*(R i).a+d)) ((a*(R i).b+b)/(c*(R i).b+d)) (R j).a (R j).b:=by
      let D:HPDeck (P base) (h base):=⟨T,T',L,a,b,c,d,M⟩
      have hh:=hNon D
      rw [V.picked_transport Q L M] at hh
      simpa [R,HPDeck.phase,D,HPNonlinked,min_comm,max_comm] using hh
    rw [hpGeodesic_symm]
    exact (actual_simultaneous_geodesic_representatives H base R hN
      (fun i j hne=>False.elim (hne (Subsingleton.elim _ _)))).1 ()

end GeneralMultibrot.ActualALMeasuredSelection
