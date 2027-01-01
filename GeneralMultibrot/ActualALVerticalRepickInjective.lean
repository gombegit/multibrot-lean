/- Actual periodic vertical re-picking preserves physical
simplicity. The previous simple completed vertical may be
replaced by any coherent accessible chosen ordinary marker
pair in its marked class; each actual deck-translated proper
representative is either disjoint or the same, so the marked
pair is self-nonlinked and the repicked geodesic stays simple. -/
module
public import GeneralMultibrot.ActualALMarkedGeodesicPromotion
public import GeneralMultibrot.CanonicalActualPathGeodesicStraightening

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.ActualALMarkedGeodesicPromotion
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualALVerticalRepickInjective
set_option maxHeartbeats 2400000

theorem actual_simple_vertical_all_deck_nonlink {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{S₀:MarkedSidePartition ι}{base:ι}(K:OrdinarySidePick S₀)
    (V W:LiftedHPSide H S₀ base)(hVW:V.picked K<W.picked K)
    {v w:ℝ}(hv:v∈V.ideal)(hw:w∈W.ideal)
    (γ:Path (v:ℂ) (w:ℂ))(hγI:Injective γ)(hγ:∀t∈Ioo (0:I) 1,γ t∈upperHP)
    (hPhysI:InjOn (physicalHP (P base) (h base)∘γ) (Ioo (0:I) 1)):
    ∀D:HPDeck (P base) (h base),
      HPNonlinked ((V.transport D.L).picked K) ((W.transport D.L).picked K) (V.picked K) (W.picked K):=by
  intro D
  have hMark(X:LiftedHPSide H S₀ base)(x:ℝ)(hx:x∈X.ideal):
      D.c*x+D.d≠0∧D.phase x∈(X.transport D.L).ideal:=by
    obtain ⟨r,hr,rfl⟩:=hx
    have he:=hpEndMark_deck_eq H X.L D.L D.M r
    exact ⟨he.1,⟨r,hr,he.2⟩⟩
  have hvD:=hMark V v hv
  have hwD:=hMark W w hw
  obtain ⟨δ,hδI,hδ,hδEq⟩:=D.actual_map_proper_HP_path hvD.1 hwD.1 γ hγI hγ
  have hPhys(t:I)(ht:t∈Ioo (0:I) 1):physicalHP (P base) (h base) (δ t)=physicalHP (P base) (h base) (γ t):=by
    rw[hδEq]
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
        have he:=congrArg (se (h base)) (hUniq u hu)
        rwa[se_sl (H.pos _) (hδ u hu),se_sl (H.pos _) (hγ u hu)] at he
      have hClosed:closure (Ioo (0:I) 1)⊆{u|δ u=γ u}:=closure_minimal hSame (isClosed_eq δ.continuous γ.continuous)
      have h0:δ 0=γ 0:=hClosed (by rw[closure_Ioo (by norm_num:(0:I)≠1)];simp)
      have h1:δ 1=γ 1:=hClosed (by rw[closure_Ioo (by norm_num:(0:I)≠1)];simp)
      rw[δ.source,γ.source] at h0
      rw[δ.target,γ.target] at h1
      rw[ofReal_injective h0,ofReal_injective h1]
      simp[HPNonlinked]
  have hV:(V.transport D.L).picked K=D.phase (V.picked K):=V.picked_transport K D.L D.M
  have hW:(W.transport D.L).picked K=D.phase (W.picked K):=W.picked_transport K D.L D.M
  have hNe:(V.transport D.L).picked K≠(W.transport D.L).picked K:=by
    rw[hV,hW]
    exact D.phase_ne hVW.ne (HPDeck.phase_den (V.pickedPoint K) D) (HPDeck.phase_den (W.pickedPoint K) D)
  rcases lt_or_gt_of_ne hNe with hh|hh
  · exact actual_picked_nonlink_from_proper_witnesses K _ _ V W hvD.2 hwD.2 hv hw hh hVW hNon
  · have hNon':HPNonlinked (D.phase w) (D.phase v) v w:=by simpa[HPNonlinked,min_comm,max_comm] using hNon
    have hh':=actual_picked_nonlink_from_proper_witnesses K _ _ V W hwD.2 hvD.2 hv hw hh hVW hNon'
    simpa[HPNonlinked,min_comm,max_comm] using hh'

theorem actual_repick_simple_vertical {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{S₀:MarkedSidePartition ι}{base:ι}(K:OrdinarySidePick S₀)
    (V W:LiftedHPSide H S₀ base)(hVW:V.picked K<W.picked K)
    {v w:ℝ}(hv:v∈V.ideal)(hw:w∈W.ideal)
    (γ:Path (v:ℂ) (w:ℂ))(hγI:Injective γ)(hγ:∀t∈Ioo (0:I) 1,γ t∈upperHP)
    (hPhysI:InjOn (physicalHP (P base) (h base)∘γ) (Ioo (0:I) 1)):
    InjOn (physicalHP (P base) (h base)) (hpGeodesic (V.picked K) (W.picked K)):=by
  let R:Unit→PickedHPArc H base:=fun _=>⟨V.picked K,W.picked K,hVW,V.pickedPoint K,W.pickedPoint K⟩
  have hN (i j:Unit)(T T':ℂ→ℂ)(L:Lift (P base) (P base) (h base) (h base) T T')
      (a b c d:ℝ)(M:Mob (h base) (h base) T a b c d):
      HPNonlinked ((a*(R i).a+b)/(c*(R i).a+d)) ((a*(R i).b+b)/(c*(R i).b+d)) (R j).a (R j).b:=by
    let D:HPDeck (P base) (h base):=⟨T,T',L,a,b,c,d,M⟩
    have hNon:=actual_simple_vertical_all_deck_nonlink K V W hVW hv hw γ hγI hγ hPhysI D
    rw[V.picked_transport K L M,W.picked_transport K L M] at hNon
    exact hNon
  exact (actual_simultaneous_geodesic_representatives H base R hN
    (fun i j hne=>False.elim (hne (Subsingleton.elim _ _)))).1 ()

end GeneralMultibrot.ActualALVerticalRepickInjective
