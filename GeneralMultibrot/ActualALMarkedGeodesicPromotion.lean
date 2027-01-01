/- AL6.3 promotion from an actual proper avoiding class
representative (not necessarily simple) to coherently picked
accessible geodesic representatives of a marked vertical and
horizontal side pair. Width of the vertical is not assumed.
All deck translates are treated by physical projection and
strict order of genuine entire marked intervals. -/
module
public import GeneralMultibrot.CanonicalActualPathGeodesicStraightening
public import GeneralMultibrot.CanonicalAccessibleWideRepresentatives

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal
noncomputable section
namespace GeneralMultibrot.ActualALMarkedGeodesicPromotion
set_option maxHeartbeats 2500000

/-- Only the forbidden vertical needs to be a simple proper
crosscut. The other proper path may have infinitely many
self-intersections. -/
theorem actual_HP_marked_nonlink_one_simple {a b c d:ℝ}(v:Path (a:ℂ) (b:ℂ))(γ:Path (c:ℂ) (d:ℂ))
    (hvI:Injective v)(hv:∀t∈Ioo (0:I) 1,v t∈upperHP)(hγ:∀t∈Ioo (0:I) 1,γ t∈upperHP)
    (hDis:Disjoint (v '' Ioo (0:I) 1) (γ '' Ioo (0:I) 1)):
    HPNonlinked a b c d:=by
  have hSym(t:I)(ht:t∈Ioo (0:I) 1):unitInterval.symm t∈Ioo (0:I) 1:=by
    change 0<1-(t:ℝ)∧1-(t:ℝ)<1
    exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  obtain ⟨v',hv'I,hv',hvs⟩:=actual_sort_HP_crosscut v hvI hv
  have hSort:∃γ':Path ((min c d:ℝ):ℂ) ((max c d:ℝ):ℂ),
      (∀t∈Ioo (0:I) 1,γ' t∈upperHP)∧∀t∈Ioo (0:I) 1,∃s∈Ioo (0:I) 1,γ' t=γ s:=by
    rcases le_total c d with h|h
    · rw[min_eq_left h,max_eq_right h];exact ⟨γ,hγ,fun t ht=>⟨t,ht,rfl⟩⟩
    · rw[min_eq_right h,max_eq_left h];exact ⟨γ.symm,fun t ht=>hγ _ (hSym t ht),fun t ht=>⟨_,hSym t ht,rfl⟩⟩
  obtain ⟨γ',hγ',hγs⟩:=hSort
  change ¬(min a b<min c d∧min c d<max a b∧max a b<max c d)∧
    ¬(min c d<min a b∧min a b<max c d∧max c d<max a b)
  constructor
  · intro h
    obtain ⟨s,hs,t,ht,he⟩:=alternating_halfplane_crosscuts (h.1.trans h.2.1) h.1 h.2.1
      (fun he=>h.2.2.not_ge he.2) v' γ' hv'I hv' hγ'
    obtain ⟨s',hs',hse⟩:=hvs s hs
    obtain ⟨t',ht',hte⟩:=hγs t ht
    exact disjoint_left.1 hDis ⟨s',hs',rfl⟩ ⟨t',ht',hte.symm.trans (he.symm.trans hse)⟩
  · intro h
    obtain ⟨s,hs,t,ht,he⟩:=alternating_halfplane_crosscuts (h.2.1.trans h.2.2) h.2.1 h.2.2
      (fun he=>h.1.not_ge he.1) v' γ'.symm hv'I hv' (fun t ht=>hγ' _ (hSym t ht))
    obtain ⟨s',hs',hse⟩:=hvs s hs
    obtain ⟨t',ht',hte⟩:=hγs _ (hSym t ht)
    exact disjoint_left.1 hDis ⟨s',hs',rfl⟩ ⟨t',ht',hte.symm.trans (he.symm.trans hse)⟩

/-- Nonlink is independent of the particular actual points picked
within the four marked intervals. -/
theorem actual_picked_nonlink_from_proper_witnesses {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{S₀:MarkedSidePartition ι}{base:ι}(K:OrdinarySidePick S₀)
    (V W A B:LiftedHPSide H S₀ base)
    {v w a b:ℝ}(hv:v∈V.ideal)(hw:w∈W.ideal)(ha:a∈A.ideal)(hb:b∈B.ideal)
    (hVW:V.picked K<W.picked K)(hAB:A.picked K<B.picked K)
    (hNon:HPNonlinked v w a b):
    HPNonlinked (V.picked K) (W.picked K) (A.picked K) (B.picked K):=by
  have hvw:=actual_picked_order_intervals K V W hVW v hv w hw
  have hab:=actual_picked_order_intervals K A B hAB a ha b hb
  change ¬(min v w<min a b∧min a b<max v w∧max v w<max a b)∧
    ¬(min a b<min v w∧min v w<max a b∧max a b<max v w) at hNon
  rw[min_eq_left hvw.le,max_eq_right hvw.le,min_eq_left hab.le,max_eq_right hab.le] at hNon
  change ¬(min (V.picked K) (W.picked K)<min (A.picked K) (B.picked K)∧
    min (A.picked K) (B.picked K)<max (V.picked K) (W.picked K)∧max (V.picked K) (W.picked K)<max (A.picked K) (B.picked K))∧_
  rw[min_eq_left hVW.le,max_eq_right hVW.le,min_eq_left hAB.le,max_eq_right hAB.le]
  constructor
  · rintro ⟨h1,h2,h3⟩
    exact hNon.1 ⟨actual_picked_order_intervals K V A h1 v hv a ha,
      actual_picked_order_intervals K A W h2 a ha w hw,actual_picked_order_intervals K W B h3 w hw b hb⟩
  · rintro ⟨h1,h2,h3⟩
    exact hNon.2 ⟨actual_picked_order_intervals K A V h1 a ha v hv,
      actual_picked_order_intervals K V B h2 v hv b hb,actual_picked_order_intervals K B W h3 b hb w hw⟩

/-- Geodesic preservation of actual marked avoiding pairs in one
global half-plane, allowing shared side endpoints but forbidding
a horizontal to equal an outer vertical. -/
theorem actual_marked_geodesics_avoid_from_nonlink {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{S₀:MarkedSidePartition ι}{base:ι}(K:OrdinarySidePick S₀)
    (V W A B:LiftedHPSide H S₀ base)
    (hVW:V.picked K<W.picked K)(hAB:A.picked K<B.picked K)
    (hNon:∀D:HPDeck (P base) (h base),
      HPNonlinked ((V.transport D.L).picked K) ((W.transport D.L).picked K) (A.picked K) (B.picked K))
    {out:ι}(hout:V.e=out∨W.e=out)(hA:A.e≠out)(hB:B.e≠out):
    Disjoint (physicalHP (P base) (h base) '' hpGeodesic (V.picked K) (W.picked K))
      (physicalHP (P base) (h base) '' hpGeodesic (A.picked K) (B.picked K)):=by
  rw[disjoint_left]
  rintro z ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
  obtain ⟨T,T',a,b,c,d,L,M,hM,hh,hPres,hFree⟩:=actual_hp_deck_between (H.af base) hu.1 hv.1 he.symm
  let D:HPDeck (P base) (h base):=⟨T,T',L,a,b,c,d,M⟩
  let V':=V.transport L
  let W':=W.transport L
  have hVeq:V'.picked K=D.phase (V.picked K):=V.picked_transport K L M
  have hWeq:W'.picked K=D.phase (W.picked K):=W.picked_transport K L M
  have hGeo:=D.map_geodesic hVW (HPDeck.phase_den (V.pickedPoint K) D) (HPDeck.phase_den (W.pickedPoint K) D)
  have hv':v∈hpGeodesic (V'.picked K) (W'.picked K):=by
    rw[hVeq,hWeq,←hGeo];exact ⟨u,hu,hh⟩
  have he' (X Y:LiftedHPSide H S₀ base)(he:X.picked K=Y.picked K):X.e=Y.e:=by
    let x:=X.pickedPoint K
    let y:HPOrdinaryPoint H base (X.picked K):=
      ⟨Y.e,Y.T,Y.T',Y.L,Y.pickedCoordinate K,by rw[he];exact (Y.pickedPoint K).nz,
        by rw[he];exact (Y.pickedPoint K).lim⟩
    obtain ⟨hE,_,_,_⟩:=actual_shared_HP_ordinary_point H x y
    exact hE
  have hNE:¬HPEndsSame (V'.picked K) (W'.picked K) (A.picked K) (B.picked K):=by
    intro hsame
    rcases hsame with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases hout with heV|heW
    · exact hA ((he' _ _ h₁).symm.trans heV)
    · exact hB ((he' _ _ h₂).symm.trans heW)
    · exact hB ((he' _ _ h₁).symm.trans heV)
    · exact hA ((he' _ _ h₂).symm.trans heW)
  have hVne:V'.picked K≠W'.picked K:=by
    rw[hVeq,hWeq]
    exact D.phase_ne hVW.ne (HPDeck.phase_den (V.pickedPoint K) D) (HPDeck.phase_den (W.pickedPoint K) D)
  exact disjoint_left.1 (hpGeodesic_unlinked_any hVne hAB.ne (hNon D) hNE) hv' hv

/-- Actual proper physical avoidance supplies the nonlink of every
real lifted marked pair, irrespective of winding and of which
accessible marks will be picked next. -/
theorem actual_all_deck_nonlink_of_proper_avoidance {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}{H:Sys Y N P h}{S₀:MarkedSidePartition ι}{base:ι}
    (K:OrdinarySidePick S₀)(V W A B:LiftedHPSide H S₀ base)
    (hVW:V.picked K<W.picked K)(hAB:A.picked K<B.picked K)
    {v w a b:ℝ}(hv:v∈V.ideal)(hw:w∈W.ideal)(ha:a∈A.ideal)(hb:b∈B.ideal)
    (vertical:Path (v:ℂ) (w:ℂ))(γ:Path (a:ℂ) (b:ℂ))
    (hvI:Injective vertical)(hvP:∀t∈Ioo (0:I) 1,vertical t∈upperHP)(hγP:∀t∈Ioo (0:I) 1,γ t∈upperHP)
    (hDis:Disjoint ((physicalHP (P base) (h base)∘vertical) '' Ioo (0:I) 1)
      ((physicalHP (P base) (h base)∘γ) '' Ioo (0:I) 1)):
    ∀D:HPDeck (P base) (h base),
      HPNonlinked ((V.transport D.L).picked K) ((W.transport D.L).picked K) (A.picked K) (B.picked K):=by
  intro D
  have hMark(X:LiftedHPSide H S₀ base)(x:ℝ)(hx:x∈X.ideal):
      D.c*x+D.d≠0∧D.phase x∈(X.transport D.L).ideal:=by
    obtain ⟨r,hr,rfl⟩:=hx
    have he:=hpEndMark_deck_eq H X.L D.L D.M r
    refine ⟨he.1,?_⟩
    exact ⟨r,hr,he.2⟩
  have hvD:=hMark V v hv
  have hwD:=hMark W w hw
  obtain ⟨δ,hδI,hδ,hδEq⟩:=D.actual_map_proper_HP_path hvD.1 hwD.1 vertical hvI hvP
  have hδDis:Disjoint (δ '' Ioo (0:I) 1) (γ '' Ioo (0:I) 1):=by
    rw[disjoint_left]
    rintro z ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
    have hP:physicalHP (P base) (h base) (vertical s)=physicalHP (P base) (h base) (γ t):=by
      change P base (sl (h base) (vertical s))=P base (sl (h base) (γ t))
      rw[he,hδEq]
      exact (D.preserves (H.pos _) (hvP s hs)).symm
    exact disjoint_left.1 hDis ⟨s,hs,rfl⟩ ⟨t,ht,hP.symm⟩
  have hNon:=actual_HP_marked_nonlink_one_simple δ γ hδI hδ hγP hδDis
  have hV: (V.transport D.L).picked K=D.phase (V.picked K):=V.picked_transport K D.L D.M
  have hW: (W.transport D.L).picked K=D.phase (W.picked K):=W.picked_transport K D.L D.M
  have hNe:(V.transport D.L).picked K≠(W.transport D.L).picked K:=by
    rw[hV,hW]
    exact D.phase_ne hVW.ne (HPDeck.phase_den (V.pickedPoint K) D) (HPDeck.phase_den (W.pickedPoint K) D)
  rcases lt_or_gt_of_ne hNe with hh|hh
  · exact actual_picked_nonlink_from_proper_witnesses K _ _ A B hvD.2 hwD.2 ha hb hh hAB hNon
  · have hNon':HPNonlinked (D.phase w) (D.phase v) a b:=by simpa[HPNonlinked,min_comm,max_comm] using hNon
    have hh':=actual_picked_nonlink_from_proper_witnesses K _ _ A B hwD.2 hvD.2 ha hb hh hAB hNon'
    simpa[HPNonlinked,min_comm,max_comm] using hh'

/-- Reinsert any coherent accessible choice of marked endpoints
after actual proper avoidance. No quantitative width assumption
for the vertical and no simple horizontal witness are imposed. -/
theorem actual_repick_marked_geodesics_of_proper_avoidance {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}{H:Sys Y N P h}{S₀:MarkedSidePartition ι}{base:ι}
    (K:OrdinarySidePick S₀)(V W A B:LiftedHPSide H S₀ base)
    (hVW:V.picked K<W.picked K)(hAB:A.picked K<B.picked K)
    {v w a b:ℝ}(hv:v∈V.ideal)(hw:w∈W.ideal)(ha:a∈A.ideal)(hb:b∈B.ideal)
    (vertical:Path (v:ℂ) (w:ℂ))(γ:Path (a:ℂ) (b:ℂ))
    (hvI:Injective vertical)(hvP:∀t∈Ioo (0:I) 1,vertical t∈upperHP)(hγP:∀t∈Ioo (0:I) 1,γ t∈upperHP)
    (hDis:Disjoint ((physicalHP (P base) (h base)∘vertical) '' Ioo (0:I) 1)
      ((physicalHP (P base) (h base)∘γ) '' Ioo (0:I) 1))
    {out:ι}(hout:V.e=out∨W.e=out)(hA:A.e≠out)(hB:B.e≠out):
    Disjoint (physicalHP (P base) (h base) '' hpGeodesic (V.picked K) (W.picked K))
      (physicalHP (P base) (h base) '' hpGeodesic (A.picked K) (B.picked K)):=
  actual_marked_geodesics_avoid_from_nonlink K V W A B hVW hAB
    (actual_all_deck_nonlink_of_proper_avoidance K V W A B hVW hAB hv hw ha hb vertical γ hvI hvP hγP hDis) hout hA hB

end GeneralMultibrot.ActualALMarkedGeodesicPromotion
