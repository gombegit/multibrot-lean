/- Actual local hybrid chart on a real little filled set maps its
d physical return-lift rays into the d distinct external access
roots of the common model ray. This instantiates the finite root
census using exact Böttcher conjugacy. -/
module
public import GeneralMultibrot.ActualPrimitiveFiniteAccessRootCensus
public import GeneralMultibrot.ActualDynamicalBoettcher
public import GeneralMultibrot.ActualLittleReturnStraightening
public import GeneralMultibrot.ActualRayReturnOrder
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualPrimitiveFiniteAccessRootCensus
open GeneralMultibrot.PeriodicParameterExclusion (map_iterate_ray_any)
namespace GeneralMultibrot.ActualPrimitivePhysicalMarkedLiftCensus
set_option maxHeartbeats 3400000

theorem actual_physical_marked_lift_census {d p:ℕ}(hd:2≤d)(hp:0<p)
    {ι:Type*}[Finite ι](hCard:Nat.card ι=d)
    {c a:ℂ}(hc:c∈multibrotSet d)(ha:a∈multibrotSet d)
    {K U:Set ℂ}(hKU:K⊆U)(hU:IsOpen U)(hK:K⊆filledJuliaSet d c)
    (J:ℂ≃ₜℂ)(hJ:J ''K=filledJuliaSet d a)
    (hConj:∀z∈U,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))
    {u v:ℂ}(hu:‖u‖=1)(hv:‖v‖=1)
    {θ z:ι→ℂ}(hθ:∀i,‖θ i‖=1)(hθinj:Injective θ)
    (hLift:∀i,(θ i)^(d^p)=u)(hz:∀i,z i∈K)
    (hLand:∀i,Tendsto (rayPt (fun q=>globalChi d hd q.1 q.2) c (θ i)) (𝓝[>]0) (𝓝 (z i)))
    (hModel:Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun q=>globalChi d hd q.1 q.2) c u t)))
      (𝓝[>]0) (𝓝 v)):
    ∃e:ι≃{w:ℂ//w^d=v},
      ∀i,Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun q=>globalChi d hd q.1 q.2) c (θ i) t)))
        (𝓝[>]0) (𝓝 (e i:ℂ)):=by
  let L:ℝ:=(d:ℝ)^p
  have hL:0<L:=by positivity
  let χ:=fun q:ℂ × ℂ=>globalChi d hd q.1 q.2
  let F:=fun i:ι=>fun t:ℝ=>globalPhi d hd a (J (rayPt χ c (θ i) t))
  let G:=fun t:ℝ=>globalPhi d hd a (J (rayPt χ c u (L*t)))
  have hOut(i:ι)(t:ℝ)(ht:0<t):J (rayPt χ c (θ i) t)∉filledJuliaSet d a:=by
    intro hf
    obtain ⟨w,hw,he⟩:=hJ.symm ▸ hf
    exact ray_not_mem_filledJulia hd (globalChart d hd) hc (hθ i) ht (J.injective he ▸ hK hw)
  have hDom(i:ι)(t:ℝ)(ht:0<t):(a,J (rayPt χ c (θ i) t))∈dynamicalDomain d:=by
    change greenPotential d a 0<greenPotential d a (J (rayPt χ c (θ i) t))
    rw[greenPotential_zero_of_mem hd ha]
    exact greenPotential_pos_of_not_mem_filled hd (hOut i t ht)
  have hFc(i:ι):ContinuousOn (F i) (Ioo 0 1):=by
    have hRayC:ContinuousOn (rayPt χ c (θ i)) (Ioo 0 1):=
      (continuousOn_ray hd (globalChart d hd) hc (hθ i)).mono Ioo_subset_Ioi_self
    exact (globalChart d hd).phi_cont.comp
      (continuousOn_const.prodMk (J.continuous.comp_continuousOn hRayC))
      (fun t ht=>hDom i t ht.1)
  have hPow(i:ι):∀ᶠ t in 𝓝[>] (0:ℝ),F i t^d=G t:=by
    have hEv:∀ᶠ t in 𝓝[>] (0:ℝ),rayPt χ c (θ i) t∈U:=(hLand i).eventually (hU.mem_nhds (hKU (hz i)))
    filter_upwards[hEv,self_mem_nhdsWithin] with t hU' ht
    have ht':0<t:=ht
    have he:=globalPhi_iterate d hd (hDom i t ht') 1
    simp only[iterate_one,pow_one] at he
    change globalPhi d hd a (criticalIter d a (J (rayPt χ c (θ i) t)))=F i t^d at he
    rw[←hConj _ hU'] at he
    have hStep:((criticalIter d c)^[p]) (rayPt χ c (θ i) t)=rayPt χ c u (L*t):=by
      have h:=map_iterate_ray_any hd (globalChart d hd) (hθ i)
        (by rw[greenPotential_zero_of_mem hd hc];exact ht') p
      rw[hLift i] at h
      exact h
    rw[hStep] at he
    exact he.symm
  have hDist(i j:ι)(hij:i≠j):∀ᶠ t in 𝓝[>] (0:ℝ),F i t≠F j t:=by
    filter_upwards[self_mem_nhdsWithin] with t ht
    have ht':0<t:=ht
    intro he
    have hφ:globalPhi d hd a (J (rayPt χ c (θ i) t))=
      globalPhi d hd a (J (rayPt χ c (θ j) t)):=he
    have hPair:globalChi d hd a (globalPhi d hd a (J (rayPt χ c (θ i) t)))=J (rayPt χ c (θ i) t):=
      (globalChart d hd).chi_phi _ (hDom i t ht')
    have hPair':globalChi d hd a (globalPhi d hd a (J (rayPt χ c (θ j) t)))=J (rayPt χ c (θ j) t):=
      (globalChart d hd).chi_phi _ (hDom j t ht')
    have hRay:J (rayPt χ c (θ i) t)=J (rayPt χ c (θ j) t):=by rw[←hPair,←hPair',hφ]
    have hEq:=congrArg (globalPhi d hd c) (J.injective hRay)
    rw[ray_phi hd (globalChart d hd) hc (hθ i) ht',ray_phi hd (globalChart d hd) hc (hθ j) ht'] at hEq
    exact hij (hθinj (mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos t).ne') hEq))
  have hScale:Tendsto (fun t:ℝ=>L*t) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using ht.const_mul L
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos hL ht
  have hG:Tendsto G (𝓝[>] (0:ℝ)) (𝓝 v):=hModel.comp hScale
  obtain ⟨e,he,hRep⟩:=actual_finite_access_root_census (by omega:0<d) hCard one_pos hv hFc hPow hDist hG
  exact ⟨e,he⟩

end GeneralMultibrot.ActualPrimitivePhysicalMarkedLiftCensus
