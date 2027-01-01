/- Private all-degree AL6.3. Actual old marked rays stay distinct
in the fine ordinary exterior: distinct landing points are separated
by actual landed-access uniqueness; rays at one marked vertex have
both real sectors occupied by the old compact set and hence also the
fine compact set. No combinatorial marked-ray injection is assumed. -/
module
public import GeneralMultibrot.ActualALClosedRayFamily
public import GeneralMultibrot.CanonicalActualRayOrdinarySides
public import GeneralMultibrot.ActualArbitraryPairTwoSided

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.PrimitiveExteriorAccess.ExteriorStrip (shifted_fundamental)
noncomputable section
namespace GeneralMultibrot.ActualALOldFineMarkSeparation
set_option maxHeartbeats 2200000

theorem actual_AL_old_rays_separate_in_fine {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {K A M:Set ℂ}(hA:IsCompact A)(hAF:A⊆filledJuliaSet d c)(hMK:M⊆K)(hKA:K⊆A)
    {ψ ξ:ℂ→ℂ}(E:ExteriorPair A ψ ξ)
    (hTwo:∀p∈M,∀a b:ℝ,a<b→b<a+1→
      Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>] 0) (𝓝 p)→
      Tendsto (fun t=>physicalStrip hd c (t,b)) (𝓝[>] 0) (𝓝 p)→
      (K∩connectedComponentIn (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ
        (physicalStrip hd c (1,(a+b)/2))).Nonempty∧
      (K∩connectedComponentIn (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ
        (physicalStrip hd c (1,(b+a+1)/2))).Nonempty):
    ∀v∈actualRayLandingPairs hd c M,∀w∈actualRayLandingPairs hd c M,v≠w→
      ∀q:ℂ,Tendsto (ξ∘rayPt (fun (p:ℂ × ℂ)=>globalChi d hd p.1 p.2) c v.1) (𝓝[>] (0:ℝ)) (𝓝 q)→
        ¬Tendsto (ξ∘rayPt (fun (p:ℂ × ℂ)=>globalChi d hd p.1 p.2) c w.1) (𝓝[>] (0:ℝ)) (𝓝 q):=by
  intro v hv w hw hNe q hV hW
  let χ:=fun (z:ℂ × ℂ)=>globalChi d hd z.1 z.2
  obtain ⟨a,ha⟩:=exists_real_angle hv.1
  obtain ⟨b',hb'⟩:=exists_real_angle hw.1
  obtain ⟨n,hn,hn'⟩:=shifted_fundamental a b'
  let b:=b'-(n:ℝ)
  have hb:phaseAngle b=w.1:=by dsimp[b];rw [sub_eq_add_neg,←Int.cast_neg,phaseAngle_add_int,hb']
  have hab:a≤b:=by dsimp[b];linarith
  have hb1:b<a+1:=by dsimp[b];push_cast at hn';linarith
  have hpv:v.2∈A:=hKA (hMK hv.2.1)
  have hpw:w.2∈A:=hKA (hMK hw.2.1)
  have hLandV:Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>] 0) (𝓝 v.2):=by
    refine hv.2.2.congr' ?_;filter_upwards [self_mem_nhdsWithin] with t ht
    rw [physicalStrip_eq_angle_ray,ha]
  have hLandW:Tendsto (fun t=>physicalStrip hd c (t,b)) (𝓝[>] 0) (𝓝 w.2):=by
    refine hw.2.2.congr' ?_;filter_upwards [self_mem_nhdsWithin] with t ht
    rw [physicalStrip_eq_angle_ray,hb]
  let r:=completedRay hd c a v.2
  let s:=completedRay hd c b w.2
  have hrL:Tendsto (ξ∘r) (𝓝[>] (0:ℝ)) (𝓝 q):=by
    refine hV.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change ξ (rayPt χ c v.1 t)=ξ (r t)
    rw [show r t=physicalStrip hd c (t,a) by simp [r,completedRay,extendLanding,(show 0<t from ht)],physicalStrip_eq_angle_ray,ha] <;> rfl
  have hsL:Tendsto (ξ∘s) (𝓝[>] (0:ℝ)) (𝓝 q):=by
    refine hW.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change ξ (rayPt χ c w.1 t)=ξ (s t)
    rw [show s t=physicalStrip hd c (t,b) by simp [s,completedRay,extendLanding,(show 0<t from ht)],physicalStrip_eq_angle_ray,hb] <;> rfl
  by_cases he:v.2=w.2
  · have hav:a<b:=by
      refine lt_of_le_of_ne hab ?_
      intro h
      exact hNe (Prod.ext (ha.symm.trans (by rw [h];exact hb)) he)
    have hLandW':Tendsto (fun t=>physicalStrip hd c (t,b)) (𝓝[>] 0) (𝓝 v.2):=he.symm ▸ hLandW
    obtain ⟨hU,hW⟩:=hTwo v.2 hv.2.1 a b hav hb1 hLandV hLandW'
    obtain ⟨q₁,q₂,_,_,hq₁,hq₂,hqNe,_,_,_,_,_,_,h₁,h₂,_⟩:=actual_finer_ray_marking hd hc hav hb1 hLandV hLandW' E hA hAF hpv
      (by obtain ⟨z,hz⟩:=hU;exact ⟨z,hKA hz.1,hz.2⟩) (by obtain ⟨z,hz⟩:=hW;exact ⟨z,hKA hz.1,hz.2⟩)
    have e₁:q₁=q:=tendsto_nhds_unique h₁ hrL
    have hsL':Tendsto (ξ∘completedRay hd c b v.2) (𝓝[>] (0:ℝ)) (𝓝 q):=by simpa [s,he] using hsL
    exact hqNe (e₁.trans (tendsto_nhds_unique h₂ hsL').symm)
  · obtain ⟨q₁,hq₁,hL₁⟩:=actual_global_landed_ray_ordinary_phase hd hc E hA hAF hv.1 hpv hv.2.2
    have hq:‖q‖=1:=by rw [←tendsto_nhds_unique hL₁ hV];exact hq₁
    have hrO:∀t∈Ioc (0:ℝ) 1,r t∈Aᶜ:=by
      intro t ht he
      have hG:=greenPotential_zero_of_mem_filled hd (hAF he)
      rw [show greenPotential d c (r t)=t from completedRay_green hd hc hLandV t ht.1.le] at hG
      exact ht.1.ne' hG
    have hsO:∀t∈Ioc (0:ℝ) 1,s t∈Aᶜ:=by
      intro t ht he
      have hG:=greenPotential_zero_of_mem_filled hd (hAF he)
      rw [show greenPotential d c (s t)=t from completedRay_green hd hc hLandW t ht.1.le] at hG
      exact ht.1.ne' hG
    have hr0:r 0=v.2:=by simp [r,completedRay,extendLanding]
    have hs0:s 0=w.2:=by simp [s,completedRay,extendLanding]
    exact actual_landed_arcs_distinct_direction E (completedRay_continuous hd hc hLandV)
      (completedRay_continuous hd hc hLandW) hrO hsO hq hq hrL hsL
      (by change r 0≠s 0;rw [hr0,hs0];exact he) hA rfl

end GeneralMultibrot.ActualALOldFineMarkSeparation
