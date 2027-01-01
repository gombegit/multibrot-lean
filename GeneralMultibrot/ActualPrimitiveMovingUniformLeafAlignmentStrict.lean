/- A fixed physical Green threshold BEFORE the moving noncenter
projectors. At each large base j, any nearby exact-multiplier
sample sequence has a constant actual finite-label subsequence;
the limit is genuinely hybrid to the same base fill, so its
label has the base modulus. The moving uniform cap then gives
full prescribed output cap conjugacy under aligned chart limits.
The final local multiplier-leaf fixedness consumer may select
bad points directly from these genuine aligned subsequences. -/
module
public import GeneralMultibrot.ActualPrimitiveMovingBaseCapUniformity
public import GeneralMultibrot.ActualPrimitiveFixedMultiplierLimitOnCapHybrid
public import GeneralMultibrot.ActualPrimitiveSameCoreModelNorm
public import GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
public import Mathlib.Order.Filter.Finite
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMovingBaseCapUniformity GeneralMultibrot.ActualPrimitiveFixedMultiplierLimitOnCapHybrid
open GeneralMultibrot.ActualPrimitiveSameCoreModelNorm GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
open GeneralMultibrot.ActualPrimitiveSmallQCCompactness
open GeneralMultibrot.ActualUniformGRTubingQC (geom_of_analytic)
namespace GeneralMultibrot.ActualPrimitiveMovingUniformLeafAlignmentStrict
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_moving_uniform_leaf_alignment_strict {d:ℕ}(hd:2≤d)
    {X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)
    (q:ℕ→Tan d X)(L:∀j,Frame d (fn (q j)))
    (hUX:∀j,closure (L j).U⊆X)
    {y:ℕ→ℂ}{y₀:ℂ}(hy:∀j,y j∈multibrotSet d)(hyLim:Tendsto y atTop (𝓝 y₀))
    (hy₀:y₀≠0)(hyN:∀j,y j≠0)
    {x₀:ℂ}(hx₀:x₀≠0)(hxLim:Tendsto (fun j=>fn (q j) 0) atTop (𝓝 x₀))
    (hx:∀j,fn (q j) 0≠0)
    {H:ℕ→ℂ≃ₜℂ}{βH:ℕ→BeltramiCoeff}{Δ₀ Δ:ℝ}(hΔ:1≤Δ)
    (hH:∀j,IsQCAnalytic (H j) (βH j))(hHK:∀j,(βH j).K≤Δ₀)
    (hH0:∀j,H j 0=0)(hMark:∀j,H j (fn (q j) 0)=y j)
    (hMap:∀j,H j ''fill (L j)=filledJuliaSet d (y j))
    {N:ℕ→Set ℂ}(hN:∀j,IsOpen (N j))(hKN:∀j,fill (L j)⊆N j)
    (hConj:∀j z,z∈N j→H j (fn (q j) z)=criticalIter d (y j) (H j z))
    (hAE:∀j,∀ᵐ z:ℂ,z∈fill (L j)→DifferentiableAt ℂ (H j) z)
    {C:Set ℂ}(hC:IsCompact C){η ξ:ℝ}(hη:0<η)(hξ:0<ξ)
    (hRoom:∀j z,z∈C→ greenPotential d (y j) (H j z)≤η→z∈N j):
    ∃e>0,e≤η∧∀ᶠ j in atTop,
      ∀{p:ℕ}(hp:0<p){«λ»:ℂ}(hLambdaArg:‖«λ»‖<1)
      (v:ℕ→Tan d X)(hv:Tendsto v atTop (𝓝 (q j)))
      (T:∀n,Frame d (fn (v n)))(hTU:∀n,(T n).U⊆(L j).U)
      {a:ℕ→ℂ}(ha:∀n,a n∈multibrotSet d)(haN:∀n,a n≠0)
      (hMul:∀n,∃w:ℂ,PeriodicPointOfPeriod d (a n) w p∧cycleMultiplier d (a n) w p=«λ»)
      {J:ℕ→ℂ≃ₜℂ}{β:ℕ→BeltramiCoeff}
      (hJ:∀n,IsQCAnalytic (J n) (β n))(hJK:∀n,(β n).K≤Δ)(hJ0:∀n,J n 0=0)
      (hJMap:∀n,J n ''fill (T n)=filledJuliaSet d (a n))
      (hJAE:∀n,∀ᵐ z:ℂ,z∈fill (T n)→DifferentiableAt ℂ (J n) z)
      (hJC:∀n z,greenPotential d (a n) (J n z)<ξ→z∈(T n).U∧
        J n (fn (v n) z)=criticalIter d (a n) (J n z)),
      ∃s:ℕ→ℕ,StrictMono s∧
        ∃l:Ultrafilter ℕ,(l:Filter ℕ)≤atTop∧
        ∃I:ℕ→ℂ≃ₜℂ,∃γ:ℕ→BeltramiCoeff,
          (∀n,IsQCAnalytic (I n) (γ n))∧(∀n,I n 0=0)∧
          (∀n,∀ᵐ z:ℂ,z∈filledJuliaSet d (y j)→DifferentiableAt ℂ (I n) z)∧
          (∀z:ℂ,Tendsto (fun u:ℕ × ℂ=>I u.1 u.2) (l×ˢ𝓝 z) (𝓝 ((H j).symm z)))∧
          (∀z:ℂ,Tendsto (fun u:ℕ × ℂ=>(I u.1).symm u.2) (l×ˢ𝓝 z) (𝓝 (H j z)))∧
          (∀ᶠ n in l,∀z,(I n) z∈C→ greenPotential d (y j) (H j ((I n) z))≤e→
            fn (v (s n)) ((I n) z)=(I n) (criticalIter d (y j) z)):=by
  have hGeom(j:ℕ):IsQCGeometric (H j) Δ₀:=
    actual_geom_QC_mono (geom_of_analytic (hH j)) (hHK j)
  obtain ⟨t,ht,hT⟩:=actual_uniform_moving_base_multiplier_cap hd hy hyLim hy₀ hyN
    hx hxLim hx₀ hGeom hH0 hMark hMap (D₂:=Δ) hC hξ
  let e:=min t η
  have he:0<e:=lt_min ht hη
  refine ⟨e,he,min_le_right _ _,?_⟩
  filter_upwards[hT] with j hj
  intro p hp «λ» hLambdaArg v hv T hTU a ha haN hMul J β hJ hJK hJ0 hJMap hJAE hJC
  let F:Set ℂ:={a|∃w:ℂ,PeriodicPointOfPeriod d a w p∧cycleMultiplier d a w p=«λ»}
  have hF:F.Finite:=finite_parameters_of_period_multiplier hd hp «λ»
  have hf:∃a₀∈F,∃ᶠ n in atTop,a n=a₀:=hF.frequently_exists.1
    (Eventually.of_forall (fun n=>⟨a n,hMul n,rfl⟩)).frequently
  obtain ⟨a₀,ha₀F,haFreq⟩:=hf
  obtain ⟨s,hs,hEq⟩:=extraction_of_frequently_atTop haFreq
  have ha₀:a₀∈multibrotSet d:=hEq 0 ▸ ha (s 0)
  have ha₀N:a₀≠0:=hEq 0 ▸ haN (s 0)
  obtain ⟨w,hwP,hwMul⟩:=ha₀F
  have hwAtt:‖cycleMultiplier d a₀ w p‖<1:=hwMul.symm ▸ hLambdaArg
  obtain ⟨l,hl⟩:=Filter.exists_ultrafilter_le (atTop:Filter ℕ)
  let v'(n:ℕ):Tan d X:=v (s n)
  have hv':Tendsto v' l (𝓝 (q j)):=(hv.comp hs.tendsto_atTop).mono_left hl
  have hMap':∀n,J (s n) ''fill (T (s n))=filledJuliaSet d a₀:=fun n=>hEq n ▸ hJMap (s n)
  have hJC':∀n z,greenPotential d a₀ (J (s n) z)<ξ→
    z∈(T (s n)).U∧J (s n) (fn (v' n) z)=criticalIter d a₀ (J (s n) z):=by
    intro n z hz
    rw[←hEq n] at hz ⊢
    exact hJC (s n) z hz
  let Cj:=C∩{z:ℂ|greenPotential d (y j) (H j z)≤e}
  have hCj:IsCompact Cj:=hC.inter_right (isClosed_le
    ((continuous_greenPotential d hd).comp (continuous_const.prodMk (H j).continuous)) continuous_const)
  have hCjN:Cj⊆N j:=by
    intro z hz
    exact hRoom j z hz.1 (hz.2.trans (min_le_right _ _))
  have hAllRoom:∀G:ℂ≃ₜℂ,∀γ:BeltramiCoeff,IsQCGeometric G Δ→IsQCAnalytic G γ→
      G 0=0→G (fn (q j) 0)=a₀→G ''fill (L j)=filledJuliaSet d a₀→
      (∀ᵐ z:ℂ,z∈fill (L j)→DifferentiableAt ℂ G z)→
      (∀z,greenPotential d a₀ (G z)<ξ→G (fn (q j) z)=criticalIter d a₀ (G z))→
      ∀z∈Cj,greenPotential d a₀ (G z)<ξ:=by
    intro G γ hG hGQ hG0 hGMark hGMap hGAE hGC z hz
    let O:={z:ℂ|greenPotential d a₀ (G z)<ξ}
    have hO:IsOpen O:=isOpen_lt ((continuous_greenPotential d hd).comp
      (continuous_const.prodMk G.continuous)) continuous_const
    have hKO:fill (L j)⊆O:=by
      intro w hw
      change greenPotential d a₀ (G w)<ξ
      rw[greenPotential_zero_of_mem_filled hd (hGMap ▸ mem_image_of_mem _ hw)]
      exact hξ
    have hNorm:=actual_same_connected_hybrid_core_model_norm hd (hy j) ha₀ (hyN j)
      (hN j) hO (hKN j) hKO (hH j) hGQ (hH0 j) hG0 (hMap j) hGMap (hConj j)
      hGC (hAE j) hGAE
    exact hj a₀ ha₀ hNorm G hG hG0 hGMark hGMap z hz.1 (hz.2.trans (min_le_left _ _))
  obtain ⟨S,γ,τ,hτ,hIQ,hI0,hIMap,hIAE,hIC,hIJ,hII,hCap⟩:=
    actual_fixed_multiplier_limit_aligns_base_hybrid_on_cap_hybrid l hd hX hX0 v' hv' (L j) (hUX j)
      (hx j) ha₀ ha₀N (hy j) hwP hwAtt (fun n=>T (s n)) (fun n=>hTU (s n))
      hΔ (fun n=>hJ (s n)) (fun n=>hJK (s n)) (fun n=>hJ0 (s n))
      hMap' (fun n=>hJAE (s n)) hξ hJC' (hH j) (hH0 j) (hMap j) (hN j) (hKN j)
      (hConj j) (hAE j) hCj hCjN hAllRoom
  let Q(n:ℕ):ℂ≃ₜℂ:=(J (s n)).trans S
  have hEach(n:ℕ):∃γ':BeltramiCoeff,IsQCAnalytic (Q n).symm γ'∧(Q n).symm 0=0∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d (y j)→DifferentiableAt ℂ (Q n).symm z):=by
    obtain ⟨γ',hQc,hAE'⟩:=actual_inverse_hybrid_AE_full_core (hIQ n) (hIMap n) (hIAE n)
    exact ⟨γ',hQc,(Q n).injective (by rw[(Q n).apply_symm_apply,hI0 n]),hAE'⟩
  choose γ' hQ hQ0 hQAE using hEach
  refine ⟨s,hs,l,hl,fun n=>(Q n).symm,γ',hQ,hQ0,hQAE,hII,hIJ,?_⟩
  filter_upwards[hCap] with n hn z hz hzg
  apply (Q n).injective
  have hc:(Q n).symm z∈Cj:=⟨hz,hzg⟩
  have hEq : Q n (fn (v (s n)) ((Q n).symm z)) =
      criticalIter d (y j) (Q n ((Q n).symm z)) := (hn _ hc).2
  simpa only [(Q n).apply_symm_apply] using hEq
end GeneralMultibrot.ActualPrimitiveMovingUniformLeafAlignmentStrict
