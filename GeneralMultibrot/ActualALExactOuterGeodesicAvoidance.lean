/- An actual avoiding proper vertical may re-pick its inner
ordinary side while retaining its EXACT outer endpoint.
All fixed horizontal geodesics remain the original ones.
Only true deck-translated physical proper paths are compared.
Reconstructed source pending fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALExactOuterRepickOrder

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualALMarkedGeodesicPromotion
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4000000

/-- The exact ordinary point on a true deck-translated vertical
is the Möbius image of the original point, with the original
ordinary end name. -/
def actual_AL_deck_ordinary_point {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{base:ι}{w:ℝ}
    (m:HPOrdinaryPoint H base w)(D:HPDeck (P base) (h base)):
    HPOrdinaryPoint H base (D.phase w):=by
  have h₀:=hpEndMark_unique H m.L m.mark w m.lim
  have h₁:hpEndMark H (m.L.trans D.L) m.mark=D.phase w:=by
    have he:=(hpEndMark_deck_eq H m.L D.L D.M m.mark).2
    rw [h₀] at he
    exact he
  let R:=hpEndOrdinaryPoint H (m.L.trans D.L) m.mark
  exact ⟨m.e,R.T,R.T',R.L,m.mark,by rw [←h₁];exact R.nz,by rw [←h₁];exact R.lim⟩

theorem actual_AL_deck_ordinary_end {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{base:ι}{w:ℝ}
    (m:HPOrdinaryPoint H base w)(D:HPDeck (P base) (h base)):
    (actual_AL_deck_ordinary_point m D).e=m.e:=by
  rfl

/-- Every deck translate has genuine nonalternating endpoints
after exact-outer, coherent-inner re-picking. -/
theorem actual_AL_exact_outer_all_deck_nonlink {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{S₀:MarkedSidePartition ι}{base:ι}
    (Q:OrdinarySidePick S₀)(V A B:LiftedHPSide H S₀ base)
    {v w a b:ℝ}(m:HPOrdinaryPoint H base w)(hv:v∈V.ideal)
    (ha:a∈A.ideal)(hb:b∈B.ideal)
    (heV:m.e≠V.e)(heA:m.e≠A.e)(heB:m.e≠B.e)(hAB:A.picked Q≠B.picked Q)
    (τ:Path (v:ℂ) (w:ℂ))(γ:Path (a:ℂ) (b:ℂ))
    (hτI:Injective τ)(hτ:∀t∈Ioo (0:I) 1,τ t∈upperHP)
    (hγ:∀t∈Ioo (0:I) 1,γ t∈upperHP)
    (hDis:Disjoint ((physicalHP (P base) (h base)∘τ) '' Ioo (0:I) 1)
      ((physicalHP (P base) (h base)∘γ) '' Ioo (0:I) 1)):
    ∀D:HPDeck (P base) (h base),
      HPNonlinked ((V.transport D.L).picked Q) (D.phase w) (A.picked Q) (B.picked Q):=by
  intro D
  have hMark: D.c*v+D.d≠0∧D.phase v∈(V.transport D.L).ideal:=by
    obtain ⟨r,hr,rfl⟩:=hv
    have he:=hpEndMark_deck_eq H V.L D.L D.M r
    exact ⟨he.1,⟨r,hr,he.2⟩⟩
  obtain ⟨δ,hδI,hδ,hδEq⟩:=D.actual_map_proper_HP_path hMark.1 (HPDeck.phase_den m D) τ hτI hτ
  have hδDis:Disjoint (δ '' Ioo (0:I) 1) (γ '' Ioo (0:I) 1):=by
    rw [disjoint_left]
    rintro z ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
    have hP:physicalHP (P base) (h base) (τ s)=physicalHP (P base) (h base) (γ t):=by
      change P base (sl (h base) (τ s))=P base (sl (h base) (γ t))
      rw [he,hδEq]
      exact (D.preserves (H.pos _) (hτ s hs)).symm
    exact disjoint_left.1 hDis ⟨s,hs,rfl⟩ ⟨t,ht,hP.symm⟩
  have hNon:=actual_HP_marked_nonlink_one_simple δ γ hδI hδ hγ hδDis
  let m':=actual_AL_deck_ordinary_point m D
  have hEnd:m'.e=m.e:=actual_AL_deck_ordinary_end m D
  exact actual_HP_exact_outer_nonlink Q m' (V.transport D.L) A B
    (by rw [hEnd];exact heV) (by rw [hEnd];exact heA) (by rw [hEnd];exact heB)
    hMark.2 ha hb hAB hNon

/-- A whole geodesic avoidance using the unchanged outer
ordinary mark, not a substitute outer marked interval. -/
theorem actual_AL_exact_outer_repick_avoids {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{S₀:MarkedSidePartition ι}{base:ι}
    (Q:OrdinarySidePick S₀)(V A B:LiftedHPSide H S₀ base)
    {w:ℝ}(m:HPOrdinaryPoint H base w)
    (heV:m.e≠V.e)(heA:m.e≠A.e)(heB:m.e≠B.e)(hAB:A.picked Q≠B.picked Q)
    (hNon:∀D:HPDeck (P base) (h base),
      HPNonlinked ((V.transport D.L).picked Q) (D.phase w) (A.picked Q) (B.picked Q)):
    Disjoint (physicalHP (P base) (h base) ''hpGeodesic (V.picked Q) w)
      (physicalHP (P base) (h base) ''hpGeodesic (A.picked Q) (B.picked Q)):=by
  have hVW:V.picked Q≠w:=fun h=>actual_HP_foreign_mark_not_in_side m V heV (h ▸ V.picked_mem Q)
  rw [disjoint_left]
  rintro z ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
  obtain ⟨T,T',a,b,c,d,L,M,hM,hh,hPres,hFree⟩:=actual_hp_deck_between (H.af base) hu.1 hv.1 he.symm
  let D:HPDeck (P base) (h base):=⟨T,T',L,a,b,c,d,M⟩
  let V':=V.transport D.L
  let m':=actual_AL_deck_ordinary_point m D
  have hVe:V'.picked Q=D.phase (V.picked Q):=V.picked_transport Q D.L D.M
  have hdenV:=HPDeck.phase_den (V.pickedPoint Q) D
  have hdenW:=HPDeck.phase_den m D
  have hV':V'.picked Q≠D.phase w:=by rw [hVe];exact D.phase_ne hVW hdenV hdenW
  have hGeo:D.map '' hpGeodesic (V.picked Q) w=hpGeodesic (V'.picked Q) (D.phase w):=by
    rcases lt_or_gt_of_ne hVW with h|h
    · rw [hVe,D.map_geodesic h hdenV hdenW]
    · rw [hpGeodesic_symm,D.map_geodesic h hdenW hdenV,hVe,hpGeodesic_symm]
  have hv':v∈hpGeodesic (V'.picked Q) (D.phase w):=by rw [←hGeo];exact ⟨u,hu,hh⟩
  have hA':m'.e≠A.e:=by rw [actual_AL_deck_ordinary_end m D];exact heA
  have hB':m'.e≠B.e:=by rw [actual_AL_deck_ordinary_end m D];exact heB
  have hNE:¬HPEndsSame (V'.picked Q) (D.phase w) (A.picked Q) (B.picked Q):=by
    rintro (⟨_,h⟩|⟨_,h⟩)
    · exact actual_HP_foreign_mark_not_in_side m' B hB' (h.symm ▸ B.picked_mem Q)
    · exact actual_HP_foreign_mark_not_in_side m' A hA' (h.symm ▸ A.picked_mem Q)
  exact disjoint_left.1 (hpGeodesic_unlinked_any hV' hAB (hNon D) hNE) hv' hv

end GeneralMultibrot.ActualALMeasuredSelection
