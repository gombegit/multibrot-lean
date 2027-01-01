/-
Private general-degree Multibrot AL6.3. Build the entire genuine
finite old marked-ray family truncated at the first physical exit
of a small real neighborhood O. Both physical ordinary circular
phase marks survive exact positive reparameterization. All old
marks are in the fine actual census when old marked vertices are
among fine ones. No global boundary continuity is required.
-/
module
public import GeneralMultibrot.CanonicalActualFineOneMarkTransfer
public import GeneralMultibrot.CanonicalActualFiniteRayMarks
public import GeneralMultibrot.CanonicalActualFanPrefixExtraction
public import GeneralMultibrot.ActualSectorSimplyConnected

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualSectorSimplyConnected GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualOrbitPortraitUnlink
noncomputable section
namespace GeneralMultibrot.ActualALClosedRayFamily
set_option maxHeartbeats 2300000

def physicalMarkPhases {d:ℕ}(hd:2≤d)(c:ℂ)(M:Set ℂ)(θ:ℂ→ℂ):Set ℂ:=
  {q|∃v∈actualRayLandingPairs hd c M,Tendsto
    (θ∘rayPt (fun (p:ℂ × ℂ)=>globalChi d hd p.1 p.2) c v.1) (𝓝[>] (0:ℝ)) (𝓝 q)}

/-- Exact circular census of all genuine landed physical marks
agrees with the original real mark definition. -/
theorem physical_mark_phase_iff {d:ℕ}(hd:2≤d){c:ℂ}{M:Set ℂ}{θ P:ℂ→ℂ}{h:ℝ}
    (R:ReflectedOrdinaryEnd θ P h)(x:ℝ):
    x∈actualRealRayMarks hd c M R↔R.axisPhase x∈physicalMarkPhases hd c M θ:=by
  constructor
  · rintro ⟨u,p,hu,hp,hL,hPhase⟩;exact ⟨(u,p),⟨hu,hp,hL⟩,hPhase⟩
  · rintro ⟨v,hv,hPhase⟩;exact ⟨v.1,v.2,hv.1,hv.2.1,hv.2.2,hPhase⟩

/-- Actual old marked rays truncated at their own FIRST exit O.
`hSeparate` is a real geometric ray-access property of the fine
continuum (available from occupied two-sided old sectors), not a
chosen abstract injection of marks. Exact complete old mark phase
coverage follows automatically from the complete physical ray list.
-/
theorem actual_AL_closed_ray_family {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {K A O M M':Set ℂ}(hK:IsCompact K)(hA:IsCompact A)(hKF:K⊆filledJuliaSet d c)
    (hAF:A⊆filledJuliaSet d c)(hKA:K⊆A)(hAO:A⊆O)(hO:IsOpen O)(hOb:IsBounded O)
    (hMK:M⊆K)(hMM:M⊆M')
    {φ θ ψ ξ:ℂ→ℂ}(EC:ExteriorPair K φ θ)(EF:ExteriorPair A ψ ξ)
    (hFin:(actualRayLandingPairs hd c M).Finite)(hN:(actualRayLandingPairs hd c M).Nonempty)
    (hSeparate:∀v∈actualRayLandingPairs hd c M,∀w∈actualRayLandingPairs hd c M,v≠w→
      ∀q:ℂ,Tendsto (ξ∘rayPt (fun (p:ℂ × ℂ)=>globalChi d hd p.1 p.2) c v.1) (𝓝[>] (0:ℝ)) (𝓝 q)→
        ¬Tendsto (ξ∘rayPt (fun (p:ℂ × ℂ)=>globalChi d hd p.1 p.2) c w.1) (𝓝[>] (0:ℝ)) (𝓝 q)):
    ∃m:ℕ,∃γ:Fin m→ℝ→ℂ,∃q q':Fin m→ℂ,
      (∀i,Continuous (γ i))∧(∀i,γ i 0∈K)∧(∀i,γ i 1∈frontier O)∧
      (∀i,MapsTo (γ i) (Ioo 0 1) (O\A))∧(∀i,∀t∈Ioc (0:ℝ) 1,γ i t∉A)∧
      (∀i,InjOn (γ i) (Ioo 0 1))∧(∀i,‖q i‖=1)∧(∀i,‖q' i‖=1)∧
      (∀i,Tendsto (ξ∘γ i) (𝓝[>] (0:ℝ)) (𝓝 (q i)))∧
      (∀i,Tendsto (θ∘γ i) (𝓝[>] (0:ℝ)) (𝓝 (q' i)))∧
      Injective q∧(∀i,q i∈physicalMarkPhases hd c M' ξ)∧
      physicalMarkPhases hd c M θ⊆range q':=by
  classical
  let L:=actualRayLandingPairs hd c M
  letI:Finite L:=hFin
  letI:Nonempty L:=hN.coe_sort
  let m:=Nat.card L
  have hm:0<m:=Nat.card_pos
  let e:Fin m≃L:=(Nat.equivFinOfCardPos hm.ne').symm
  let χ:=fun (w:ℂ × ℂ)=>globalChi d hd w.1 w.2
  have hAll(i:Fin m):∃a:ℝ,phaseAngle a=(e i:ℂ × ℂ).1:=
    exists_real_angle (e i).2.1
  choose a ha using hAll
  let p(i:Fin m):ℂ:=(e i:ℂ × ℂ).2
  have hpK(i:Fin m):p i∈K:=hMK (e i).2.2.1
  have hpA(i:Fin m):p i∈A:=hKA (hpK i)
  have hRay(i:Fin m):Tendsto (fun t=>physicalStrip hd c (t,a i)) (𝓝[>] (0:ℝ)) (𝓝 (p i)):=by
    refine ((e i).2.2.2 : Tendsto (rayPt χ c (e i:ℂ × ℂ).1) (𝓝[>] (0:ℝ)) (𝓝 (p i))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [physicalStrip_eq_angle_ray,ha] <;> rfl
  let r(i:Fin m):ℝ→ℂ:=completedRay hd c (a i) (p i)
  have rc(i:Fin m):Continuous (r i):=completedRay_continuous hd hc (hRay i)
  have rg(i:Fin m)(t:ℝ)(ht:0≤t):greenPotential d c (r i t)=t:=completedRay_green hd hc (hRay i) t ht
  have r0(i:Fin m):r i 0=p i:=by simp [r,completedRay,extendLanding]
  have rOutside(i:Fin m)(t:ℝ)(ht:0<t):r i t∉A:=by
    intro he
    have h:=greenPotential_zero_of_mem_filled hd (hAF he)
    rw [rg i t ht.le] at h;exact ht.ne' h
  have rExit(i:Fin m):∃t>0,r i t∉O:=by
    by_contra! h
    apply actual_completed_ray_unbounded hd hc (hRay i)
    apply hOb.subset
    rintro z ⟨t,ht,rfl⟩
    rcases ht.eq_or_lt with he|ht
    · rw [←he];change r i 0∈O;rw [r0];exact hAO (hpA i)
    · exact h _ ht
  have rQ(i:Fin m):∃q:ℂ,‖q‖=1∧Tendsto (ξ∘rayPt χ c (e i:ℂ × ℂ).1) (𝓝[>] (0:ℝ)) (𝓝 q):=
    actual_global_landed_ray_ordinary_phase hd hc EF hA hAF (e i).2.1 (hpA i) (e i).2.2.2
  have rQ'(i:Fin m):∃q:ℂ,‖q‖=1∧Tendsto (θ∘rayPt χ c (e i:ℂ × ℂ).1) (𝓝[>] (0:ℝ)) (𝓝 q):=
    actual_global_landed_ray_ordinary_phase hd hc EC hK hKF (e i).2.1 (hpK i) (e i).2.2.2
  choose q hq hqL using rQ
  choose q' hq' hqL' using rQ'
  have rL(i:Fin m):Tendsto (ξ∘r i) (𝓝[>] (0:ℝ)) (𝓝 (q i)):=by
    refine (hqL i).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change ξ (rayPt χ c (e i:ℂ × ℂ).1 t)=ξ (r i t)
    rw [show r i t=physicalStrip hd c (t,a i) by simp [r,completedRay,extendLanding,(show 0<t from ht)],physicalStrip_eq_angle_ray,ha] <;> rfl
  have rL'(i:Fin m):Tendsto (θ∘r i) (𝓝[>] (0:ℝ)) (𝓝 (q' i)):=by
    refine (hqL' i).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change θ (rayPt χ c (e i:ℂ × ℂ).1 t)=θ (r i t)
    rw [show r i t=physicalStrip hd c (t,a i) by simp [r,completedRay,extendLanding,(show 0<t from ht)],physicalStrip_eq_angle_ray,ha] <;> rfl
  have hEach(i:Fin m):∃γ:ℝ→ℂ,Continuous γ∧γ 0∈K∧γ 1∈frontier O∧
      MapsTo γ (Ioo 0 1) (O\A)∧(∀t∈Ioc (0:ℝ) 1,γ t∉A)∧InjOn γ (Ioo 0 1)∧
      Tendsto (ξ∘γ) (𝓝[>] (0:ℝ)) (𝓝 (q i))∧Tendsto (θ∘γ) (𝓝[>] (0:ℝ)) (𝓝 (q' i)):=by
    obtain ⟨t,ht,htO⟩:=rExit i
    have h0:r i 0∈O:=by rw [r0];exact hAO (hpA i)
    obtain ⟨T,hT,hT0,hTO,hTC,hBefore⟩:=hO.exists_first_exit (rc i).continuousOn h0
      ⟨t,⟨ht.le,le_rfl⟩,htO⟩
    let γ:ℝ→ℂ:=fun s=>r i (s*T)
    have hγc:Continuous γ:=(rc i).comp (continuous_id.mul_const _)
    have hγ0:γ 0∈K:=by simpa [γ,r0] using hpK i
    have hγ1:γ 1∈frontier O:=by rw [frontier,hO.interior_eq];simpa [γ] using (show r i T∈closure O\O from ⟨hTC,hTO⟩)
    have hγm:MapsTo γ (Ioo 0 1) (O\A):=fun s hs=>⟨hBefore _ ⟨(mul_pos hs.1 hT0).le,mul_lt_of_lt_one_left hT0 hs.2⟩,rOutside i _ (mul_pos hs.1 hT0)⟩
    have hγout:∀s∈Ioc (0:ℝ) 1,γ s∉A:=fun s hs=>rOutside i _ (mul_pos hs.1 hT0)
    have hγi:InjOn γ (Ioo 0 1):=by
      intro s hs v hv he
      have he':greenPotential d c (r i (s*T))=greenPotential d c (r i (v*T)):=congrArg (greenPotential d c) he
      rw [rg i _ (mul_pos hs.1 hT0).le,rg i _ (mul_pos hv.1 hT0).le] at he'
      exact mul_right_cancel₀ hT0.ne' he'
    have hScale:Tendsto (fun s:ℝ=>s*T) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
      simpa [mul_comm] using actual_positive_scale_lower_nhds hT0
    exact ⟨γ,hγc,hγ0,hγ1,hγm,hγout,hγi,(rL i).comp hScale,(rL' i).comp hScale⟩
  choose γ γc γzero γone γmap γout γinj γF γC using hEach
  have hQi':Injective q:=by
    intro i j he
    by_contra hn
    have hNe:(e i:ℂ × ℂ)≠(e j:ℂ × ℂ):=fun hh=>hn (e.injective (Subtype.ext hh))
    exact hSeparate _ (e i).2 _ (e j).2 hNe _ (hqL i) (he.symm ▸ hqL j)
  have hFineMark(i:Fin m):q i∈physicalMarkPhases hd c M' ξ:=
    ⟨e i,⟨(e i).2.1,hMM (e i).2.2.1,(e i).2.2.2⟩,hqL i⟩
  have hCoarseMark:physicalMarkPhases hd c M θ⊆range q':=by
    rintro z ⟨w,hw,hL⟩
    let i:=e.symm ⟨w,hw⟩
    have hei:(e i:ℂ × ℂ)=w:=congrArg Subtype.val (e.apply_symm_apply ⟨w,hw⟩)
    refine ⟨i,tendsto_nhds_unique (hqL' i) ?_⟩
    change Tendsto (θ∘rayPt χ c (e i:ℂ × ℂ).1) (𝓝[>] (0:ℝ)) (𝓝 z)
    rwa [hei]
  exact ⟨m,γ,q,q',γc,γzero,γone,γmap,γout,γinj,hq,hq',γF,γC,hQi',hFineMark,hCoarseMark⟩

end GeneralMultibrot.ActualALClosedRayFamily
