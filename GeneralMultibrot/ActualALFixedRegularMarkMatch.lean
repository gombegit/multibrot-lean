/- True marked global ray correspondence for the actual finite
regular return of a fixed hybrid chart. Complete ray counts are
products of the true selected marked fibers and their actual
periodic portraits; the homeomorphism identifies the fibers.
No independently chosen normalization or degree-count assumption. -/
module
public import GeneralMultibrot.ActualALGlobalMatchSameChart
public import GeneralMultibrot.ActualFineLocalRayCount
public import GeneralMultibrot.ActualALFinePairMaterial
@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualALGlobalMatchSameChart GeneralMultibrot.ActualALHybridCompleteMarks
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualFineLocalRayCount GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.PrimitiveMarkedContacts GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualALFinePairMaterial GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualMarkedPreimageIsolation
noncomputable section
namespace GeneralMultibrot.ActualALFixedRegularMarkMatch
set_option maxHeartbeats 2700000

theorem actual_fixed_regular_mark_match {d n s p q N:ℕ}(hd:2≤d)(hn:0<n)(hN:0<N)
    {c a y:ℂ}(hc:c∈RepellingInfinite d)(ha:a∈RepellingInfinite d)
    (L:LittleReturn d c n){J:ℂ≃ₜℂ}{V₀:Set ℂ}
    (hVo:IsOpen V₀)(hKV:littleFill L⊆V₀)(hVU:V₀⊆L.U)
    (hConj:∀z∈V₀,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J '' littleFill L=filledJuliaSet d a)
    (hKG:littleFill L⊆filledJuliaSet d c)
    (hy:ExactPeriodicPoint d c y p)(hy':ExactPeriodicPoint d a (J y) q)
    (hPortrait:(phases d hd c y).ncard=(phases d hd a (J y)).ncard)
    (hPhasePeriod:∀u∈phases d hd c y,u^(d^(n*N))=u)
    {K:Set ℂ}(hK:IsCompact K)(hConn:IsPreconnected K)(hKF:K⊆filledJuliaSet d c)(hyK:y∈K)
    (hPair:∀A B:ℝ,A<B→B<A+1→A∈landingAngles d hd c y→B∈landingAngles d hd c y→
      y∈closure (K∩inside hd c y A B)∧y∈closure (K∩outside hd c y A B))
    (z₀:ℂ):
    let F:ℂ→ℂ:=(criticalIter d c)^[n*s]
    let I₀:=connectedComponentIn (F⁻¹'K) z₀
    let M:={z∈I₀|F z=y}
    I₀⊆littleFill L→
    TrueGlobalMarkMatch hd c a J M (J '' M):=by
  intro F I₀ M hI
  let M':=J '' M
  have hM:M⊆littleFill L:=fun z hz=>hI hz.1
  have hF:∀z∈M,((criticalIter d c)^[n*s]) z=y:=fun z hz=>hz.2
  have hF':∀z∈M',(criticalIter d a)^[s] z=J y:=by
    rintro z ⟨w,hw,rfl⟩
    let G:ℂ→ℂ:=(criticalIter d c)^[n]
    have hInv:MapsTo G (littleFill L) (littleFill L):=fun _ hz=>littleFill_return_invariant L hz
    have hE:∀k:ℕ,(criticalIter d a)^[k] (J w)=J (G^[k] w):=by
      intro k;induction k with
      | zero=>rfl
      | succ k ih=>rw[iterate_succ_apply',iterate_succ_apply',ih,hConj _ (hKV ((hInv.iterate k) (hM hw)))]
    rw[hE,←iterate_mul]
    exact congrArg J (hF _ hw)
  have hMFin:M.Finite:=(actual_iterate_finite_fiber hd c (n*s) y).subset (fun z hz=>hz.2)
  have hM'Fin:M'.Finite:=hMFin.image J
  have hQFin:(phases d hd c y).Finite:=(full_phases_finite_nonempty hd hc.1 hy (hc.2.1 y p hy.periodic)).1
  have hQ'Fin:(phases d hd a (J y)).Finite:=(full_phases_finite_nonempty hd ha.1 hy' (ha.2.1 _ _ hy'.periodic)).1
  letI:Finite M:=hMFin
  letI:Finite M':=hM'Fin
  letI:Finite (phases d hd c y):=hQFin
  letI:Finite (phases d hd a (J y)):=hQ'Fin
  obtain ⟨E,_⟩:=actual_regular_inverse_ray_pairs_equiv hd hc hy hF
  obtain ⟨E',_⟩:=actual_regular_inverse_ray_pairs_equiv hd ha hy' hF'
  haveI:Finite (actualRayLandingPairs hd c M):=Finite.of_injective E E.injective
  haveI:Finite (actualRayLandingPairs hd a M'):=Finite.of_injective E' E'.injective
  have hCard:(actualRayLandingPairs hd c M).ncard=(actualRayLandingPairs hd a M').ncard:=by
    rw[actual_regular_inverse_ray_pairs_card hd hc hy hF,actual_regular_inverse_ray_pairs_card hd ha hy' hF',hPortrait]
    rw[Set.ncard_image_of_injective M J.injective]
  apply actual_global_match_fixed_chart hd hn hc.1 ha.1 L hVo hKV hVU hConj hImg hM rfl hKG
    (Set.toFinite _) (Set.toFinite _) hCard
  · intro u hu
    have hLand:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (u.1^(d^(n*s)))) (𝓝[>] 0) (𝓝 y):=by
      have he:= image_ray_lands hd (globalChart d hd) hc.1 hu.1 (n*s) hu.2.2
      rw[show orbitPoint d c u.2 (n*s)=y from hF _ hu.2.1] at he
      exact he
    have hPer:=hPhasePeriod _ ⟨by simp[norm_pow,hu.1],hLand⟩
    exact ⟨s,N,hN,by rw[Nat.mul_add,pow_add,pow_mul,hPer]⟩
  · intro z hz A B hAB hB1 hA hB
    have hSides:=actual_fine_any_pair_material hd hc hy hK hConn hKF hyK (hF z hz) hPair hAB hB1 hA.2.2 hB.2.2
    have hC:I₀=connectedComponentIn (((criticalIter d c)^[n*s])⁻¹' K) z:=connectedComponentIn_eq hz.1
    rw[←hC] at hSides
    have hU:I₀∩inside hd c z A B⊆littleFill L∩inside hd c z A B:=fun w hw=>⟨hI hw.1,hw.2⟩
    have hW:I₀∩outside hd c z A B⊆littleFill L∩outside hd c z A B:=fun w hw=>⟨hI hw.1,hw.2⟩
    exact ⟨closure_nonempty_iff.1 ⟨z,closure_mono hU hSides.1⟩,
      closure_nonempty_iff.1 ⟨z,closure_mono hW hSides.2⟩⟩

end GeneralMultibrot.ActualALFixedRegularMarkMatch
