/- AL6.3 actual fan collar with arbitrary finite forbidden completed
traces (in particular the chosen periodic vertical and one true
old-boundary ray). Both the entire small coarse circular cap and
the original fine fan's low marked sector are retained in ONE
simply connected actual domain. Explicit same noncut tip phase
for every simple actual bounding access, without LC. -/
module
public import GeneralMultibrot.CanonicalActualFanGeometryAssembly
public import GeneralMultibrot.CanonicalActualFanAvoidingCuts
public import GeneralMultibrot.CanonicalExactCuspMarks

@[expose] public section
open Set Filter Topology Complex Function Metric Bornology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ExteriorWinding (exterior)
noncomputable section
namespace GeneralMultibrot.ActualALFanFullAvoidingCaps
set_option maxHeartbeats 2500000

/-- The one-component case of the previously verified arbitrary
actual simple access census. Both rays may be arbitrary simple
physical accesses and need not be radial in the ordinary chart. -/
theorem actual_noncut_simple_access_phase_unique {K:Set ℂ}{φ θ:ℂ→ℂ}
    (E:ExteriorPair K φ θ)(hK:IsCompact K){p:ℂ}(hp:p∈K)
    (hNC:IsPreconnected (K\{p}))(A B:ActualSimpleAccess K θ p):A.phase=B.phase:=by
  let V:Fin 1→Set ℂ:=fun _=>K\{p}
  let R:Fin 1→ActualSimpleAccess K θ p:=fun _=>A
  have hV:(⋃j,V j)=K\{p}:=by ext z;simp[V]
  have hI:Injective (fun j=>(R j).phase):=fun i j _=>Subsingleton.elim _ _
  obtain ⟨j,hj⟩:=actual_cusp_marks_exhaust E hK hp (q:=1) (by omega) V (fun _=>hNC) hV R hI B
  exact hj.symm

theorem actual_fan_sector_full_caps_avoiding_traces {ι:Type*}[Finite ι]{d:ℕ}
    (hd:2≤d){c p:ℂ}(hc:c∈multibrotSet d){a b:ℝ}(hab:a<b)(hb1:b<a+1)
    (ha:Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>] 0) (𝓝 p))
    (hb:Tendsto (fun t=>physicalStrip hd c (t,b)) (𝓝[>] 0) (𝓝 p))
    {K A G W:Set ℂ}{φ θ ψ ξ:ℂ→ℂ}(E:ExteriorPair K φ θ)(E':ExteriorPair A ψ ξ)
    (hK:IsCompact K)(hKF:K⊆filledJuliaSet d c)(hKf:IsPreconnected Kᶜ)
    (hNC:IsPreconnected (K\{p}))(hG:IsCompact G)(hGc:IsPreconnected G)(hGf:IsPreconnected Gᶜ)
    (hGn:G.Nontrivial)(hGF:G⊆filledJuliaSet d c)(hAtt:K∩G={p})
    (hW:IsOpen W)(hKW:K⊆W)(hGW:G⊆W)
    (η:ι→ℝ→ℂ)(hη:∀i,Continuous (η i))(hη0:∀i,η i 0∈K)
    (hηp:∀i,η i 0≠p)(hηout:∀i,∀t∈Ioc (0:ℝ) 1,η i t∈Kᶜ)
    (hηG:∀i,Disjoint G (η i '' Icc 0 1))
    (tip:ActualSimpleAccess K θ p):
    let U:=connectedComponentIn (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ (physicalStrip hd c (1,(a+b)/2))
    closure U∩K⊆{p}→A∩closure U⊆K∪G→G\{p}⊆U→
    ∃D:Set ℂ,IsOpen D∧IsSimplyConnected D∧G\{p}⊆D∧
      D⊆(W\K)\(⋃i,η i '' Icc (0:ℝ) 1)∧
      (∃δ>0,φ '' (ball tip.phase δ\closedBall (0:ℂ) 1)⊆D)∧
      ∃ε>0,∀w∈exterior,‖w‖<Real.exp ε→ψ w∈U → greenPotential d c (ψ w)<2→ψ w∈D:=by
  intro U hKU hAU hGU
  let B:=U∩{z:ℂ|greenPotential d c z<2}
  have hpK:p∈K:=((hAtt.symm ▸ mem_singleton p):p∈K∩G).1
  have hpRay:p∈actualClosedRay hd c a p:=⟨0,le_rfl,by simp[completedRay,extendLanding]⟩
  have hBK:B⊆Kᶜ:=by
    intro z hz hzK
    have hp:z=p:=hKU ⟨subset_closure hz.1,hzK⟩
    exact connectedComponentIn_subset _ _ hz.1 (Or.inl (hp.symm ▸ hpRay))
  have hContact:∀z∈closure B,z∈K→z=p:=fun z hz hzK=>hKU ⟨closure_mono inter_subset_left hz,hzK⟩
  have hAContact:A∩closure B⊆K∪G:=fun z hz=>hAU ⟨hz.1,closure_mono inter_subset_left hz.2⟩
  have hJ:TauCeti.IsJordanDomain B:=actual_truncated_sector_jordan_domain hd hc (by norm_num) hab hb1 ha hb
  have hGB:G\{p}⊆B:=by
    intro z hz
    refine ⟨hGU hz,?_⟩
    change greenPotential d c z<2
    rw [greenPotential_zero_of_mem_filled hd (hGF hz.1)];norm_num
  let γ:=completedRay hd c a p
  have hγ:Continuous γ:=completedRay_continuous hd hc ha
  have hγ0:γ 0=p:=by simp[γ,completedRay,extendLanding]
  obtain ⟨_,_,_,_,hEU,_⟩:=dynamical_ray_pair_two_components hd hc hab hb1 ha hb
  have hγcl:∀t∈Ioc (0:ℝ) 1,γ t∈closure B:=by
    intro t ht
    have hf:Continuous (fun s:ℝ=>physicalStrip hd c (t,s)):=
      (continuousOn_physicalStrip hd hc).comp_continuous (by fun_prop) (fun _=>ht.1)
    have hAcl:a∈closure (Ioo a b):=by rw[closure_Ioo hab.ne];exact ⟨le_rfl,hab.le⟩
    have hsub:(fun s:ℝ=>physicalStrip hd c (t,s)) '' Ioo a b⊆B:=by
      rintro z ⟨s,hs,rfl⟩
      refine ⟨hEU ⟨(t,s),⟨ht.1,hs⟩,rfl⟩,?_⟩
      change greenPotential d c (physicalStrip hd c (t,s))<2
      rw[physicalStrip_green hd hc ht.1];linarith [ht.2]
    have hcl:=closure_mono hsub (mem_closure_image hf.continuousAt hAcl)
    simpa [γ,completedRay,extendLanding,ht.1] using hcl
  have hpB:p∈closure B:=by
    apply isClosed_closure.mem_of_tendsto ha
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    simpa [γ,completedRay,extendLanding,ht.1] using hγcl t ⟨ht.1,ht.2.le⟩
  have hγout:∀t∈Ioc (0:ℝ) 1,γ t∈Kᶜ:=by
    intro t ht hz
    have he:=greenPotential_zero_of_mem_filled hd (hKF hz)
    change greenPotential d c (completedRay hd c a p t)=0 at he
    rw[completedRay_green hd hc ha t ht.1.le] at he
    exact ht.1.ne' he
  obtain ⟨q,hq,_,hside⟩:=actual_bounded_sector_one_circular_attachment E hK hpK hJ.isBounded hBK hpB hContact hJ.isPreconnectedApproachAt
  obtain ⟨q₁,hq₁,hγphase,_⟩:=actual_landed_arc_direction E hK hγ (hγ0.symm ▸ hpK) hγout
  have hq1cl:q₁∈closure (θ '' B):=by
    apply isClosed_closure.mem_of_tendsto hγphase
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    exact (mem_closure_image (E.theta_diff.continuousOn.continuousAt (hK.isClosed.isOpen_compl.mem_nhds (hγout t ⟨ht.1,ht.2.le⟩))) (hγcl t ⟨ht.1,ht.2.le⟩))
  have heq:q₁=q:=hside _ hq1cl hq₁
  have hγinj:InjOn γ (Icc 0 1):=by
    intro s hs t ht he
    have e:=congrArg (greenPotential d c) he
    change greenPotential d c (completedRay hd c a p s)=greenPotential d c (completedRay hd c a p t) at e
    rwa [completedRay_green hd hc ha s hs.1,completedRay_green hd hc ha t ht.1] at e
  let R:ActualSimpleAccess K θ p:=⟨γ,hγ,hγ0,hγout,hγinj,q₁,hq₁,hγphase⟩
  have hTip:tip.phase=q:=(actual_noncut_simple_access_phase_unique E hK hpK hNC tip R).trans heq
  obtain ⟨D,hDo,hDs,hFD,hDavoid,δ,hδ,hCap⟩:=
    actual_fan_avoid_finite_traces E hK hG hGc hGn (attached_union_full hK hG hKf hGf hAtt)
      hAtt hq hGB hBK hside hW hKW hGW hγ hγ0 hγout hγcl η hη hη0 hηp hηout hηG
  obtain ⟨ε,hε,hFine⟩:=marked_sector_actual_low E E' hpK hJ.isBounded hBK subset_rfl hside hDo hFD hδ hCap hAContact
  exact ⟨D,hDo,hDs,hFD,hDavoid,⟨δ,hδ,hTip.symm ▸ hCap⟩,ε,hε,
    fun w hw hwR hwU hwH=>hFine w hw hwR ⟨hwU,hwH⟩⟩

end GeneralMultibrot.ActualALFanFullAvoidingCaps
