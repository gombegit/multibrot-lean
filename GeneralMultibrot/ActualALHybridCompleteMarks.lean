/- All ordinary real ray marks on one physical compact flower
transfer exactly to the genuinely marked model flower. Input is
only the already derived complete true global ray correspondence;
nested ordinary phase transfer is proved via actual bounded
univalent collar and completed ray curves. -/
module
public import GeneralMultibrot.ActualALHybridRaySmallMark
public import GeneralMultibrot.ActualALTopologicalEndTransport
public import GeneralMultibrot.CanonicalActualConsecutiveMarkTransport
public import GeneralMultibrot.CanonicalActualMarkedIntervalTransport
public import GeneralMultibrot.CanonicalActualFiniteRayMarks
@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.ActualALTopologicalEndTransport GeneralMultibrot.ActualALHybridCircleExtension
open GeneralMultibrot.ActualALHybridRaySmallMark GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.PrimitiveMarkedContacts GeneralMultibrot.ActualDynamicalRayOrder
noncomputable section
namespace GeneralMultibrot.ActualALHybridCompleteMarks
set_option maxHeartbeats 2600000

theorem actual_small_ray_compare_from_global_match {d:ℕ}(hd:2≤d){c a:ℂ}
    (hc:c∈multibrotSet d)(ha:a∈multibrotSet d)
    {K L:Set ℂ} {φ θ ψ ξ:ℂ→ℂ}
    (A:ExteriorPair K φ θ)(B:ExteriorPair L ψ ξ)(hL:IsCompact L)
    (hKF:K⊆filledJuliaSet d c)(hLF:L⊆filledJuliaSet d a)
    (E:ExteriorPair (filledJuliaSet d a) (globalChi d hd a) (globalPhi d hd a))
    (hF:IsCompact (filledJuliaSet d a))
    {J:ℂ≃ₜℂ}(hJ:J '' K=L)
    (C:OrdinaryCircleTransport (ξ∘J∘φ) (θ∘J.symm∘ψ))
    {u v z q:ℂ}(hu:‖u‖=1)(hv:‖v‖=1)(hz:z∈K)(hq:‖q‖=1)
    (hU:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 z))
    (hV:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>] 0) (𝓝 (J z)))
    (hG:Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 v))
    (hOut:∀t∈Ioc (0:ℝ) 1,J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t)∉filledJuliaSet d a)
    (hSmall:Tendsto (θ∘rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 q)):
    Tendsto (ξ∘rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>] 0) (𝓝 (C.b q)):=by
  let r:=rayPt (fun p=>globalChi d hd p.1 p.2) c u
  let s:=rayPt (fun p=>globalChi d hd p.1 p.2) a v
  let γ:=extendLanding r z
  let η:=extendLanding s (J z)
  have hγ:Continuous γ:=continuous_extendLanding (continuousOn_ray hd (globalChart d hd) hc hu) hU
  have hη:Continuous η:=continuous_extendLanding (continuousOn_ray hd (globalChart d hd) ha hv) hV
  have h0:γ 0=z:=by simp[γ,extendLanding]
  have h1:η 0=J z:=by simp[η,extendLanding]
  have hJL:J z∈L:=hJ ▸ mem_image_of_mem J hz
  have hR:γ=ᶠ[𝓝[>] (0:ℝ)]r:=(show ∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ioi 0 from self_mem_nhdsWithin).mono fun t ht=>by simp[γ,extendLanding,show 0<t from ht]
  have hS:η=ᶠ[𝓝[>] (0:ℝ)]s:=(show ∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ioi 0 from self_mem_nhdsWithin).mono fun t ht=>by simp[η,extendLanding,show 0<t from ht]
  have hJO:∀t∈Ioc (0:ℝ) 1,J (γ t)∈(filledJuliaSet d a)ᶜ:=by
    intro t ht;simpa[γ,extendLanding,ht.1,r] using hOut t ht
  have hSO:∀t∈Ioc (0:ℝ) 1,η t∈(filledJuliaSet d a)ᶜ:=by
    intro t ht;rw[show η t=s t from if_pos ht.1]
    exact ray_not_mem_filledJulia hd (globalChart d hd) ha hv ht.1
  have hGL:Tendsto (globalPhi d hd a∘J∘γ) (𝓝[>] 0) (𝓝 v):=
    hG.congr' (hR.mono fun t ht=>by change globalPhi d hd a (J (r t))=globalPhi d hd a (J (γ t));rw[ht])
  have hVL:Tendsto (globalPhi d hd a∘η) (𝓝[>] 0) (𝓝 v):=by
    have hT:Tendsto (fun t:ℝ=>(Real.exp t:ℂ)*v) (𝓝[>] 0) (𝓝 v):=by
      have hc:Continuous (fun t:ℝ=>Complex.exp (t:ℂ)*v):=(Complex.continuous_exp.comp Complex.continuous_ofReal).mul continuous_const
      have hT:=hc.tendsto (0:ℝ)
      have hz:Complex.exp ((0:ℝ):ℂ)*v=v:=by simp
      change Tendsto (fun t:ℝ=>Complex.exp (t:ℂ)*v) (𝓝 0) (𝓝 (Complex.exp ((0:ℝ):ℂ)*v)) at hT
      rw[hz] at hT
      simpa only [Complex.ofReal_exp] using hT.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    apply hT.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    change (Real.exp t:ℂ)*v=globalPhi d hd a (η t)
    rw[show η t=s t from if_pos ht]
    exact (ray_phi hd (globalChart d hd) ha hv ht).symm
  obtain ⟨q',hq',hγ',hη'⟩:=actual_nested_physical_access_eq E B hLF hF hL
    (J.continuous.comp hγ) hη (by simpa[h0] using hJL) (h1.symm▸hJL) hJO hSO hv hGL hVL
  have hRout:∀t>0,r t∈Kᶜ:=fun t ht hz'=>ray_not_mem_filledJulia hd (globalChart d hd) hc hu ht (hKF hz')
  have hUlim:Tendsto (θ∘r) (𝓝[>] 0) (𝓝[exterior] q):=tendsto_nhdsWithin_iff.mpr
    ⟨hSmall,(show ∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ioi 0 from self_mem_nhdsWithin).mono fun t ht=>A.theta_maps (hRout _ ht)⟩
  have hQlim:Tendsto (ξ∘J∘γ) (𝓝[>] 0) (𝓝 (C.b q)):=by
    apply ((C.lim q hq).comp hUlim).congr'
    filter_upwards [self_mem_nhdsWithin,hR] with t ht hEq
    change ξ (J (φ (θ (r t))))=ξ (J (γ t))
    rw[hEq,A.right _ (hRout t ht)]
  have he:=tendsto_nhds_unique hγ' hQlim
  exact (he ▸ hη').congr' (hS.mono fun t ht=>by change ξ (η t)=ξ (s t);rw[ht])


/-- A genuine complete correspondence of global rays approached from
the physical old level, with all true target marked rays exhausted. -/
def TrueGlobalMarkMatch {d:ℕ}(hd:2≤d)(c a:ℂ)(J:ℂ→ℂ)(M M':Set ℂ):Prop:=
  let A:=actualRayLandingPairs hd c M
  let B:=actualRayLandingPairs hd a M'
  let R : (ℂ × ℂ) → (ℂ × ℂ) → Prop := fun u v => v.2=J u.2∧Tendsto
      (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u.1 t)))
      (𝓝[>] (0:ℝ)) (𝓝 v.1)
  (∀u∈A,∃v∈B,R u v)∧∀v∈B,∃u∈A,R u v

theorem actual_hybrid_complete_real_mark_iff {d:ℕ}(hd:2≤d){c a:ℂ}(hc:c∈multibrotSet d)(ha:a∈multibrotSet d)
    {K L Kbig M M':Set ℂ}{φ θ ψ ξ P Q:ℂ→ℂ}{h k:ℝ}
    (A:ExteriorPair K φ θ)(B:ExteriorPair L ψ ξ)(hK:IsCompact K)(hL:IsCompact L)
    (hKF:K⊆filledJuliaSet d c)(hLF:L⊆filledJuliaSet d a)
    (hMK:M⊆K)(hM'L:M'⊆L)
    (E:ExteriorPair (filledJuliaSet d a) (globalChi d hd a) (globalPhi d hd a))
    (hF:IsCompact (filledJuliaSet d a))
    {J:ℂ≃ₜℂ}(hJ:J '' K=L)(hJbig:J '' Kbig=filledJuliaSet d a)(hKb:Kbig⊆filledJuliaSet d c)
    (C:OrdinaryCircleTransport (ξ∘J∘φ) (θ∘J.symm∘ψ))
    (R:ReflectedOrdinaryEnd θ P h)(R':ReflectedOrdinaryEnd ξ Q k)
    (T:TopologicalEndTransport P Q J h k)
    (hMark:∀x:ℝ,R'.axisPhase (T.b x)=C.b (R.axisPhase x))
    (hCorr:TrueGlobalMarkMatch hd c a J M M') (x:ℝ):
    T.b x∈actualRealRayMarks hd a M' R'↔x∈actualRealRayMarks hd c M R:=by
  have hOut(u:ℂ)(hu:‖u‖=1):∀t∈Ioc (0:ℝ) 1,J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t)∉filledJuliaSet d a:=by
    intro t ht he
    obtain ⟨w,hw,hEq⟩:=hJbig.symm▸he
    exact ray_not_mem_filledJulia hd (globalChart d hd) hc hu ht.1 (hKb (J.injective hEq▸hw))
  have hForward(u z v w q:ℂ)(hu:‖u‖=1)(hv:‖v‖=1)(hz:z∈M)(hm:w∈M')(hw:w=J z)(hq:‖q‖=1)
      (hU:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 z))
      (hV:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>] 0) (𝓝 w))
      (hG:Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 v))
      (hSmall:Tendsto (θ∘rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 q)):
      Tendsto (ξ∘rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>] 0) (𝓝 (C.b q)):=by
    subst w
    exact actual_small_ray_compare_from_global_match hd hc ha A B hL hKF hLF E hF hJ C hu hv (hMK hz) hq
      hU hV hG (hOut u hu) hSmall
  constructor
  · rintro ⟨v,w,hv,hw,hV,hVsmall⟩
    obtain ⟨⟨u,z⟩,⟨hu,hz,hU⟩,hZ,hG⟩:=hCorr.2 ⟨v,w⟩ ⟨hv,hw,hV⟩
    obtain ⟨q,hq,hSmall⟩:=actual_global_landed_ray_ordinary_phase hd hc A hK hKF hu (hMK hz) hU
    have hTarget:=hForward u z v w q hu hv hz hw hZ hq hU hV hG hSmall
    have hMarkEq:C.b (R.axisPhase x)=C.b q:=by rw[←hMark];exact tendsto_nhds_unique hVsmall hTarget
    have hx:‖R.axisPhase x‖=1:=R.axisPhase_norm x
    have he:R.axisPhase x=q:=by
      rw[←C.inv.2 (mem_sphere_zero_iff_norm.mpr hx),hMarkEq,C.inv.2 (mem_sphere_zero_iff_norm.mpr hq)]
    exact ⟨u,z,hu,hz,hU,he.symm ▸ hSmall⟩
  · rintro ⟨u,z,hu,hz,hU,hSmall⟩
    obtain ⟨⟨v,w⟩,⟨hv,hw,hV⟩,hZ,hG⟩:=hCorr.1 ⟨u,z⟩ ⟨hu,hz,hU⟩
    have hTarget:=hForward u z v w (R.axisPhase x) hu hv hz hw hZ (R.axisPhase_norm x) hU hV hG hSmall
    exact ⟨v,w,hv,hw,hV,(hMark x).symm ▸ hTarget⟩

end GeneralMultibrot.ActualALHybridCompleteMarks
