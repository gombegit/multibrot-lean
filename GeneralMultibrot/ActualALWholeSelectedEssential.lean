/- AL6.3 no-contact essential case. Both physical endpoints of
the whole source gap are periodic. Complete the one selected
actual aligned inverse, reverse that SAME representative, apply
actual marked periodic endpoint slides at both ends, and use
the exact pinned inclusion square. The resulting whole original
coarse proper class avoids the forbidden physical vertical. -/
module
public import GeneralMultibrot.ActualALReverseSelectedGap
public import GeneralMultibrot.ActualALPeriodicEndpointSlide
public import GeneralMultibrot.CanonicalActualALAlignedInverseCompletion
public import GeneralMultibrot.CanonicalActualWholePinnedAvoidance

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualALSelectedEssentialGap GeneralMultibrot.ActualALReverseSelectedGap
open GeneralMultibrot.ActualALPeriodicEndpointSlide
noncomputable section
namespace GeneralMultibrot.ActualALWholeSelectedEssential
set_option maxHeartbeats 3000000

theorem actual_AL_whole_selected_essential_avoidance {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {ι:Type*}{Y Z:Set ℂ}{A M:ι→Set ℂ}{ξ P:ι→ℂ→ℂ}{h:ι→ℝ}
    (HS:Sys Z (fun i=>𝓝ˢ (A i)) P h)(RF:∀i,ReflectedOrdinaryEnd (ξ i) (P i) (h i))
    (g δ:C(I,ℂ))(D:Selection P h (fun i=>actualRealRayMarks hd c (M i) (RF i)) (criticalIter d c) g δ)
    {Q Q' T T':ℂ→ℂ}{k l e f:ℝ}
    (E₀:Endpoint hd c Y Z (A D.near) (M D.near) (P D.near) Q (h D.near) k (ξ D.near))
    (E₁:Endpoint hd c Y Z (A D.far) (M D.far) (P D.far) Q' (h D.far) l (ξ D.far))
    (hRF₀:E₀.RF=RF D.near)(hRF₁:E₁.RF=RF D.far)
    (C:Lift Q Q' k l T T')
    {J K J' K':Set ℝ}(hJ:Convex ℝ J)(hK:Convex ℝ K)
    (coarse:ProperIdealPath k 0 e J K)(coarseRev:ProperIdealPath l 0 f J' K')
    (hCoarseRev:∀t∈Ioo (0:I) 1,T (coarse.path t)=coarseRev.path (unitInterval.symm t))
    {p q:ℂ}(old:Path p q)(hOld:∀t:I,old t=g t)
    (hp:p∈E₀.K)(hpNo:p∉M D.near)(hq:q∈E₁.K)(hqNo:q∉M D.far)
    (hOldCoarse:∀t∈Ioo (0:I) 1,Q (coarse.path t)=old t)
    {a b a' b':ℝ}
    (hC:a∈actualRealRayMarks hd c E₀.M E₀.RC∧b∈actualRealRayMarks hd c E₀.M E₀.RC∧Disjoint (actualRealRayMarks hd c E₀.M E₀.RC) (Ioo a b))
    (hC':a'∈actualRealRayMarks hd c E₁.M E₁.RC∧b'∈actualRealRayMarks hd c E₁.M E₁.RC∧Disjoint (actualRealRayMarks hd c E₁.M E₁.RC) (Ioo a' b'))
    (hab:a<b)(hb1:b<a+1)(ha'b':a'<b')(hb'1:b'<a'+1)
    (hx:(coarse.path 0).re∈Ioo a b)(hy:(coarseRev.path 0).re∈Ioo a' b')
    (hStartSet:Ioo a b⊆J)
    (hFarSet:∀y∈Ioo a' b',∃z:ℂ,z.re∈K∧z.im=e∧Tendsto T' (𝓝[S l] (y:ℂ)) (𝓝 z))
    {Mtar Ntar Bad Davo:Set ℂ}
    (hMtar:MapsTo (criticalIter d c) (M D.near) Mtar)(hNtar:MapsTo (criticalIter d c) (M D.far) Ntar)
    (hδ₀:δ 0∉Mtar)(hδ₁:δ 1∉Ntar)
    (hSafe:MapsTo (criticalIter d c) (Z\Davo) Bad)(hAvoid:∀v∈Ioo (0:I) 1,δ v∉Bad):
    ∃ζ:ProperIdealPath k 0 e J K,(∀t∈Ioo (0:I) 1,Q (ζ.path t)∈Davo)∧
      ∃H:C(I×I,ℂ),(∀t,H (0,t)=coarse.path t)∧(∀t,H (1,t)=ζ.path t)∧
        (∀s,∀t∈Ioo (0:I) 1,H (s,t)∈S k)∧(∀s,(H (s,0)).re∈J∧(H (s,0)).im=0)∧
        ∀s,(H (s,1)).re∈K∧(H (s,1)).im=e:=by
  obtain ⟨p',hp',q',hq',new,hpNo',hqNo',hNewFine,_⟩:=actual_AL_completed_aligned_inverse hd c E₀.Acompact E₁.Acompact
    E₀.F.af E₁.F.af D.lift D.β D.βfar δ D.physicalNew hMtar hNtar hδ₀ hδ₁
  have hNewAvoid(t:I)(ht:t∈Ioo 0 1):new t∈Davo:=by
    rw[hNewFine t ht]
    by_contra he
    exact hAvoid t ht ((D.physicalNew t ht) ▸ hSafe ⟨(HS.af D.near).maps (D.β.interior t ht),he⟩)
  have hOldFine(t:I)(ht:t∈Ioo 0 1):old t=P D.near (D.α.path t):=(hOld t).trans (D.physicalOrig t ht).symm
  have hS₀:D.lo∈actualRealRayMarks hd c (M D.near) E₀.RF∧D.hi∈actualRealRayMarks hd c (M D.near) E₀.RF∧
      Disjoint (actualRealRayMarks hd c (M D.near) E₀.RF) (Ioo D.lo D.hi):=by
    rw[hRF₀];exact ⟨D.nearMarked.1,D.nearMarked.2.1,D.nearMarked.2.2.symm⟩
  obtain ⟨U,Ud,Um,Ue,hU,x',hx',hUlim⟩:=actual_AL_endpoint_slide hd hc E₀ D.α D.β coarse old new hp hpNo hp' hpNo'
    hOldFine hNewFine hOldCoarse hS₀ hC D.αnear D.βnear hab hb1 hx hNewAvoid
  obtain ⟨R,hnear,hfar,hRT,hRT',hlo,hhi,hlo',hhi',hRev⟩:=actual_AL_reverse_selected_gap HS D
  let αrev:ProperIdealPath (h D.far) 0 R.height univ univ:=
    ⟨R.α.path,fun t ht=>by rw[←hnear];exact R.α.interior t ht,R.α.start,R.α.finish⟩
  let βrev:ProperIdealPath (h D.far) 0 R.height univ univ:=
    ⟨R.β.path,fun t ht=>by rw[←hnear];exact R.β.interior t ht,R.β.start,R.β.finish⟩
  have hRevI(t:I)(ht:t∈Ioo (0:I) 1):unitInterval.symm t∈Ioo (0:I) 1:=by
    change 0<1-(t:ℝ)∧1-(t:ℝ)<1
    exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have hαRev(t:I)(ht:t∈Ioo (0:I) 1):D.T (D.α.path t)=αrev.path (unitInterval.symm t):=(hRev t ht).1.symm
  have hβRev(t:I)(ht:t∈Ioo (0:I) 1):D.T (D.β.path t)=βrev.path (unitInterval.symm t):=(hRev t ht).2.symm
  have hOldFineRev(t:I)(ht:t∈Ioo (0:I) 1):old.symm t=P D.far (αrev.path t):=by
    have he:=hαRev (unitInterval.symm t) (hRevI t ht)
    rw[unitInterval.symm_symm] at he
    change old (unitInterval.symm t)=P D.far (αrev.path t)
    rw[←he,D.lift.c _ (D.α.interior _ (hRevI t ht))]
    exact hOldFine _ (hRevI t ht)
  have hNewFineRev(t:I)(ht:t∈Ioo (0:I) 1):new.symm t=P D.far (βrev.path t):=by
    have he:=hβRev (unitInterval.symm t) (hRevI t ht)
    rw[unitInterval.symm_symm] at he
    change new (unitInterval.symm t)=P D.far (βrev.path t)
    rw[←he,D.lift.c _ (D.β.interior _ (hRevI t ht))]
    exact hNewFine _ (hRevI t ht)
  have hOldCoarseRev(t:I)(ht:t∈Ioo (0:I) 1):Q' (coarseRev.path t)=old.symm t:=by
    have he:=hCoarseRev (unitInterval.symm t) (hRevI t ht)
    rw[unitInterval.symm_symm] at he
    change Q' (coarseRev.path t)=old (unitInterval.symm t)
    rw[←he,C.c _ (coarse.interior _ (hRevI t ht))]
    exact hOldCoarse _ (hRevI t ht)
  have hS₁:D.lo'∈actualRealRayMarks hd c (M D.far) E₁.RF∧D.hi'∈actualRealRayMarks hd c (M D.far) E₁.RF∧
      Disjoint (actualRealRayMarks hd c (M D.far) E₁.RF) (Ioo D.lo' D.hi'):=by
    rw[hRF₁];exact ⟨D.farMarked.1,D.farMarked.2.1,D.farMarked.2.2.symm⟩
  have hαrev₀:(αrev.path 0).re∈Ioo D.lo' D.hi':=by
    change (R.α.path 0).re∈Ioo D.lo' D.hi'
    rw[←hlo,←hhi];exact R.αnear
  have hβrev₀:(βrev.path 0).re∈Ioo D.lo' D.hi':=by
    change (R.β.path 0).re∈Ioo D.lo' D.hi'
    rw[←hlo,←hhi];exact R.βnear
  obtain ⟨V,Vd,Vm,Ve,hV,y',hy',hVlim⟩:=actual_AL_endpoint_slide hd hc E₁ αrev βrev coarseRev old.symm new.symm hq hqNo hq' hqNo'
    hOldFineRev hNewFineRev hOldCoarseRev hS₁ hC' hαrev₀ hβrev₀ ha'b' hb'1 hy (fun t ht=>hNewAvoid _ (hRevI t ht))
  obtain ⟨z,hz,hez,hRlim⟩:=hFarSet y' hy'
  exact actual_whole_essential_two_pinned_sides E₁.C.af D.lift C Ud Um Ue Vd Vm Ve hJ hK coarse coarseRev D.α αrev D.β βrev
    hU hV hαRev hCoarseRev hβRev (hStartSet hx') ⟨hz,hez⟩ hUlim hVlim hRlim (fun t ht=>hNewFine t ht ▸ hNewAvoid t ht)

end GeneralMultibrot.ActualALWholeSelectedEssential
