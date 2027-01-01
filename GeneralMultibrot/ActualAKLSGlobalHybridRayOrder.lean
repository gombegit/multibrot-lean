/- Positive circular order of actual source rays transferred through a
globally normalized genuine hybrid chart. The entire transformed ray
lies in the target exterior; its lower direction is the actual marked
limit, and its upper direction is determined by the principal slope. -/
module
public import GeneralMultibrot.ActualAKLSGlobalHybridChart
public import GeneralMultibrot.ActualAKLSExteriorPathAngle
public import GeneralMultibrot.ActualCanonicalExteriorPair

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.RigidityExteriorNormalization GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualCanonicalExteriorPair
open GeneralMultibrot.ActualAKLSExteriorPathAngle GeneralMultibrot.ActualAKLSExteriorArcOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ArcOrder
namespace GeneralMultibrot.ActualAKLSGlobalHybridRayOrder
set_option maxHeartbeats 4200000

def rayLogPath (d:ℕ)(hd:2≤d)(a:ℂ)(u:ℂ)(s:ℝ):ℂ:=
  rayPt (fun p=>globalChi d hd p.1 p.2) a u (Real.exp s)

def hybridExteriorPath (d:ℕ)(hd:2≤d)(a c:ℂ)(J:ℂ→ℂ)(u:ℂ)(s:ℝ):ℂ:=
  globalPhi d hd c (J (rayLogPath d hd a u s))

lemma rayLogPath_cobounded {d:ℕ}(hd:2≤d){a u:ℂ}(ha:a∈multibrotSet d)(hu:‖u‖=1):
    Tendsto (rayLogPath d hd a u) atTop (cobounded ℂ):=by
  let w:ℝ→ℂ:=fun s=>(Real.exp (Real.exp s):ℂ)*u
  have hNorm:Tendsto (fun s:ℝ=>‖w s‖) atTop atTop:=by
    simpa only [w,Function.comp_def,norm_mul,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,hu,mul_one] using
      (Real.tendsto_exp_atTop.comp Real.tendsto_exp_atTop)
  have hw:Tendsto w atTop (cobounded ℂ):=tendsto_norm_atTop_iff_cobounded.1 hNorm
  exact (tends_cobounded_of_principal_normalization (globalChi_principal_normalization d hd ha)).comp hw

theorem actual_global_hybrid_exterior_path {d:ℕ}(hd:2≤d)
    {a c:ℂ}(ha:a∈multibrotSet d)(hc:c∈multibrotSet d)
    {K:Set ℂ}(hK:K⊆filledJuliaSet d a)
    {J:ℂ→ℂ}(hJ:IsHomeomorph J)(hImg:J '' K=filledJuliaSet d c)
    {α:ℂ}(hα:α≠0)(hInf:Tendsto (fun z:ℂ=>J z/z) (cobounded ℂ) (𝓝 α))
    {u:ℂ}(hu:‖u‖=1):
    let W:=hybridExteriorPath d hd a c J u
    Continuous W∧(∀s,1<‖W s‖)∧
    Tendsto (fun s=>‖W s‖) atTop atTop∧
    Tendsto (fun s=>W s/(‖W s‖:ℂ)) atTop (𝓝 ((α/(‖α‖:ℂ))*u)):=by
  intro W
  let C:=globalChart d hd
  let γ:=rayLogPath d hd a u
  have hγ:Continuous γ:=(continuousOn_ray hd C ha hu).comp_continuous Real.continuous_exp
    (fun s=>Real.exp_pos s)
  have hDom(s:ℝ):(c,J (γ s))∈dynamicalDomain d:=by
    change greenPotential d c 0<greenPotential d c (J (γ s))
    rw [greenPotential_zero_of_mem hd hc]
    apply greenPotential_pos_of_not_mem_filled hd
    intro he
    obtain ⟨z,hz,heq⟩:=(hImg.symm ▸ he : J (γ s)∈J '' K)
    have hh:γ s∈filledJuliaSet d a:=hJ.injective heq ▸ hK hz
    exact ray_not_mem_filledJulia hd C ha hu (Real.exp_pos s) hh
  have hGc:Tendsto γ atTop (cobounded ℂ):=rayLogPath_cobounded hd ha hu
  let H:=hJ.homeomorph J
  have hJg:Tendsto (J∘γ) atTop (cobounded ℂ):=(tendsto_homeomorph_cobounded H).comp hGc
  have hPhiC:Tendsto (fun s=>globalPhi d hd c (J (γ s))/(J (γ s))) atTop (𝓝 1):=
    (global_ratio_normalization d hd c).comp hJg
  have hPhiA:Tendsto (fun s=>globalPhi d hd a (γ s)/(γ s)) atTop (𝓝 1):=
    (global_ratio_normalization d hd a).comp hGc
  have hJG:Tendsto (fun s=>J (γ s)/(γ s)) atTop (𝓝 α):=hInf.comp hGc
  let R:ℝ→ℝ:=fun s=>Real.exp (Real.exp s)
  have hR(s:ℝ):0<R s:=Real.exp_pos _
  have hΓΦ(s:ℝ):globalPhi d hd a (γ s)=(R s:ℂ)*u:=ray_phi hd C ha hu (Real.exp_pos s)
  have hWratio:Tendsto (fun s=>W s/(R s:ℂ)) atTop (𝓝 (α*u)):=by
    have h:=((hPhiC.mul hJG).div hPhiA one_ne_zero).mul (tendsto_const_nhds (x:=u))
    rw [one_mul,div_one] at h
    refine h.congr' ?_
    filter_upwards [hGc.eventually eventually_ne_zero_cobounded,hJg.eventually eventually_ne_zero_cobounded] with s hs hs'
    change J (γ s)≠0 at hs'
    have hu0:u≠0:=norm_ne_zero_iff.1 (hu.trans_ne one_ne_zero)
    have hR0:(R s:ℂ)≠0:=by exact_mod_cast (hR s).ne'
    change (globalPhi d hd c (J (γ s))/J (γ s)*(J (γ s)/γ s))/
        (globalPhi d hd a (γ s)/γ s)*u=globalPhi d hd c (J (γ s))/(R s:ℂ)
    rw [hΓΦ]
    field_simp [hs,hs',hu0,hR0]
  have hWN:Tendsto (fun s=>‖W s‖/R s) atTop (𝓝 ‖α‖):=by
    have h:=hWratio.norm
    rw [norm_mul,hu,mul_one] at h
    exact h.congr (fun s=>by rw [norm_div,norm_real,Real.norm_of_nonneg (hR s).le])
  have hWNc:Tendsto (fun s=>(‖W s‖/R s:ℝ)) atTop (𝓝 ‖α‖):=hWN
  have hNormC:Tendsto (fun s=>((‖W s‖/R s:ℝ):ℂ)) atTop (𝓝 ((‖α‖:ℝ):ℂ)):=
    continuous_ofReal.continuousAt.tendsto.comp hWN
  have hαN:(‖α‖:ℂ)≠0:=by exact_mod_cast norm_ne_zero_iff.2 hα
  have hTop:Tendsto (fun s=>W s/(‖W s‖:ℂ)) atTop (𝓝 ((α/(‖α‖:ℂ))*u)):=by
    have h:=hWratio.div hNormC hαN
    rw [show α*u/(‖α‖:ℂ)=α/(‖α‖:ℂ)*u by ring] at h
    refine h.congr ?_
    intro s
    change (W s/(R s:ℂ))/((‖W s‖/R s:ℝ):ℂ)=W s/(‖W s‖:ℂ)
    push_cast
    exact div_div_div_cancel_right₀ (by exact_mod_cast (hR s).ne') _ _
  have hPos(s:ℝ):1<‖W s‖:=by
    change 1<‖globalPhi d hd c (J (γ s))‖
    rw [C.phi_norm _ (hDom s)]
    exact Real.one_lt_exp_iff.2 (by
      have h:=hDom s
      change greenPotential d c 0<greenPotential d c (J (γ s)) at h
      rwa [greenPotential_zero_of_mem hd hc] at h)
  have hWc:Continuous W:=C.phi_cont.comp_continuous (continuous_const.prodMk (hJ.continuous.comp hγ)) hDom
  have hG:= (green_at_infinity d hd c).comp hJg
  have hN:=Real.tendsto_exp_atTop.comp hG
  have hHigh:Tendsto (fun s=>‖W s‖) atTop atTop:=hN.congr (fun s=>(C.phi_norm _ (hDom s)).symm)
  exact ⟨hWc,hPos,hHigh,hTop⟩

/-- Pairwise disjointness of the actual global transformed rays,
including arbitrary distinct landing stars. No local connectivity. -/
lemma actual_hybrid_exterior_paths_disjoint {d:ℕ}(hd:2≤d)
    {a c:ℂ}(ha:a∈multibrotSet d)(hc:c∈multibrotSet d)
    {K:Set ℂ}(hK:K⊆filledJuliaSet d a)
    {J:ℂ→ℂ}(hJ:IsHomeomorph J)(hImg:J '' K=filledJuliaSet d c)
    {u v:ℂ}(hu:‖u‖=1)(hv:‖v‖=1)(hne:u≠v):
    ∀s t:ℝ,hybridExteriorPath d hd a c J u s≠hybridExteriorPath d hd a c J v t:=by
  let C:=globalChart d hd
  have hDom(w:ℂ)(hw:‖w‖=1)(s:ℝ):(c,J (rayLogPath d hd a w s))∈dynamicalDomain d:=by
    change greenPotential d c 0<greenPotential d c (J (rayLogPath d hd a w s))
    rw [greenPotential_zero_of_mem hd hc]
    apply greenPotential_pos_of_not_mem_filled hd
    intro he
    obtain ⟨x,hx,heq⟩:=(hImg.symm ▸ he : J (rayLogPath d hd a w s)∈J '' K)
    have hh:rayLogPath d hd a w s∈filledJuliaSet d a:=hJ.injective heq ▸ hK hx
    exact ray_not_mem_filledJulia hd C ha hw (Real.exp_pos s) hh
  intro s t he
  have heJ:J (rayLogPath d hd a u s)=J (rayLogPath d hd a v t):=by
    calc J (rayLogPath d hd a u s)=globalChi d hd c (hybridExteriorPath d hd a c J u s):=
          (C.chi_phi _ (hDom u hu s)).symm
         _=globalChi d hd c (hybridExteriorPath d hd a c J v t):=congrArg (globalChi d hd c) he
         _=_:=C.chi_phi _ (hDom v hv t)
  have heG:=congrArg (globalPhi d hd a) (hJ.injective heJ)
  change globalPhi d hd a (rayPt _ a u (Real.exp s))=globalPhi d hd a (rayPt _ a v (Real.exp t)) at heG
  rw [ray_phi hd C ha hu (Real.exp_pos s),ray_phi hd C ha hv (Real.exp_pos t)] at heG
  have heN:=congrArg norm heG
  simp only [norm_mul,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,hu,hv,mul_one] at heN
  rw [heN] at heG
  exact hne (mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos (Real.exp t)).ne') heG)

end GeneralMultibrot.ActualAKLSGlobalHybridRayOrder
