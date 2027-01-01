/- The literal strict near-class chart set, and its genuine weak
closure statement for arbitrary degree. The one chart input is
certified sup-norm proximity to the model on the fixed trap; the
fixed trap and its radius are produced in ActualPrimitiveWeakFrameTrap.
No parameter-space MLC and no global pseudo-map MRMT. -/
module
public import GeneralMultibrot.ActualPrimitiveWeakFrameTrap
public import GeneralMultibrot.ActualPrimitiveCompactPhaseFullness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology TauCeti
open scoped Classical
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveLinkedFrequentClosure
open GeneralMultibrot.ActualPrimitiveWeakChartPhases
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveWeakFrameTrap
open GeneralMultibrot.ActualPrimitiveCompactPhaseFullness
namespace GeneralMultibrot.ActualPrimitiveOOWeakClosure
set_option autoImplicit false
set_option maxHeartbeats 5500000

def OO (d p:ℕ)(A:ℂ→ℂ)(nr:ℂ→ℝ)(R L:ℝ)(Uplus Q T:Set ℂ)(a:ℂ):Set ℂ:=
  {c|A c≠0∧‖c‖<4∧nr c<R∧
    (∀z∈closure Uplus,‖normalizedReturn d p A c z‖<L/2)∧
    (∀z∈closure Q,‖z/A c‖<8)∧
    (∀i:ℕ,0 < i → i<p→∀z∈T,
      ‖((criticalIter d c)^[i]) (z/A c)‖<8∧
      A c*((criticalIter d c)^[i]) (z/A c)∉closure Q)∧
    Linked d p c (target A Q c) a}

structure Weak (d p:ℕ)(A:ℂ→ℂ)(nr:ℂ→ℝ)(R L:ℝ)(Uplus Q H T:Set ℂ)(a c:ℂ) where
  scale:A c≠0
  param:‖c‖<4
  near:nr c≤R
  bound:∀z∈closure Uplus,‖normalizedReturn d p A c z‖≤L/2
  source:AdmissibleSource d p c
  targetEq:source.V=target A Q c
  component:source.E=connectedComponentIn (((criticalIter d c)^[p])⁻¹'source.V) 0
  inner:∀z∈H,z/A c∈source.E
  endpoint:criticalOrbit d c p∈source.E
  trap:∀z∈source.E,A c*z∈T
  room:source.V⊆ball (0:ℂ) 8
  phaseRoom:∀i:ℕ,0 < i → i<p→((criticalIter d c)^[i]) ''source.E⊆ball (0:ℂ) 8
  link:Linked d p c source.V a

theorem normalized_return_parameter_continuousAt {d p:ℕ}{A:ℂ→ℂ}{c:ℂ}
    (hA:Continuous A)(hAc:A c≠0)(z:ℂ):
    ContinuousAt (fun x=>normalizedReturn d p A x z) c:=
  hA.continuousAt.mul ((continuous_orbitPoint_joint d p).continuousAt.comp
    (continuousAt_id.prodMk (continuousAt_const.div hA.continuousAt hAc)))

/-- A closed point of this very restricted, same-center OO set
is weakly admissible. In particular the actual critical return
value is inside the TRUE global selected inverse component.
The fixed chart trap gives these data at the limit instead of
assuming weak admissibility as an independent premise. -/
theorem actual_weak_of_OO_closure {d p:ℕ}(hd:2≤d)(hp:3≤p)
    (A:ℂ→ℂ)(hA:Continuous A)(nr:ℂ→ℝ){R L:ℝ}
    (Uplus Q W H T:Set ℂ)(hQ:IsOpen Q)(J:ℂ≃ₜ↥Q)
    {w:ℂ}(hw:w∈closure Q)(hw0:w≠0)
    (hW:IsOpen W)(hH:IsPreconnected H)(hHW:H⊆W)(hWT:W⊆T)(hWQ:W⊆Q)
    (h0:(0:ℂ)∈H)
    (hNrCont:∀c:ℂ,A c≠0→ContinuousAt nr c)
    (hChart:∀c:ℂ,A c≠0→nr c≤R→
      normalizedReturn d p A c 0∈H∧
      MapsTo (normalizedReturn d p A c) H Q∧
      ∀z∈frontier W,normalizedReturn d p A c z∉Q)
    {a c:ℂ}(hc:c∈closure (OO d p A nr R L Uplus Q T a)):
    Nonempty (Weak d p A nr R L Uplus Q H T a c):=by
  let P:=OO d p A nr R L Uplus Q T a
  letI:NeBot (𝓝[P] c):=mem_closure_iff_nhdsWithin_neBot.1 hc
  have hmem:∀ᶠ x in 𝓝[P] c,x∈P:=self_mem_nhdsWithin
  have hle:𝓝[P] c≤𝓝 c:=nhdsWithin_le_nhds
  have hfreq:∃ᶠ x in 𝓝 c,x∈P:=mem_closure_iff_frequently.1 hc
  have hAc:A c≠0:=actual_weak_scale_nonzero hA hw0 (by norm_num:0<(8:ℝ))
    (hfreq.mono fun x hx=>⟨hx.1,hx.2.2.2.2.1 w hw⟩)
  have hNear:nr c≤R:=le_of_tendsto ((hNrCont c hAc).tendsto.mono_left hle)
    (hmem.mono fun x hx=>hx.2.2.1.le)
  have hReturn:∀z∈closure Uplus,‖normalizedReturn d p A c z‖≤L/2:=by
    intro z hz
    exact le_of_tendsto ((normalized_return_parameter_continuousAt (d:=d) (p:=p) hA hAc z).tendsto.mono_left hle).norm
      (hmem.mono fun x hx=>(hx.2.2.2.1 z hz).le)
  have hh:=hChart c hAc hNear
  have hPh:∃ᶠ x in 𝓝 c,∀i:ℕ,0 < i → i<p→∀z∈T,
      A x*((criticalIter d x)^[i]) (z/A x)∉closure Q:=
    hfreq.mono fun x hx i hi hip z hz=>(hx.2.2.2.2.2.1 i hi hip z hz).2
  obtain ⟨D,hV,hE,hInner,hEnd,hTrap⟩:=
    actual_weak_chart_selects_admissible_source hA hAc Q W H T hQ hW hH hHW hWT hWQ
      h0 hh.1 hh.2.1 hh.2.2 hPh
  have hT0:(0:ℂ)∈T:=hWT (hHW h0)
  have hFrLink:∃ᶠ x in 𝓝 c,Linked d p x (target A Q x) a∧
      ∀i:ℕ,0 < i → i<p→∀z∈T,A x*((criticalIter d x)^[i]) (z/A x)∉closure Q:=
    hfreq.mono fun x hx=>⟨hx.2.2.2.2.2.2,fun i hi hip z hz=>(hx.2.2.2.2.2.1 i hi hip z hz).2⟩
  have hMarked:=actual_weak_frequently_link_from_phases A Q T hT0 hFrLink
  have hCfg:=GeneralMultibrot.ActualPrimitiveLinkedAdmissibleContinuation.actual_admissible_config_of_end D hEnd
  have hLink:Linked d p c D.V a:=by
    rw[hV]
    exact actual_scaled_target_link_of_frequently A hA hAc Q hQ J hCfg
      (hV ▸ D.inner D.zero) (hV ▸ D.inner hEnd)
      (hV ▸ GeneralMultibrot.ActualPrimitiveLinkedTargetClosure.actual_admissible_target_avoids_marks D) hMarked
  have hDiv:∀z:ℂ,A c*z/A c=z:=fun z=>by rw[mul_comm (A c) z,mul_div_cancel_right₀ _ hAc]
  have hLim:∀i z,Tendsto (fun x=>((criticalIter d x)^[i]) (z/A x)) (𝓝[P] c)
      (𝓝 (((criticalIter d c)^[i]) (z/A c))):=fun i z=>
    (((continuous_orbitPoint_joint d i).continuousAt.comp
      (continuousAt_id.prodMk (continuousAt_const.div hA.continuousAt hAc))).tendsto).mono_left hle
  have hVC:D.V⊆closedBall (0:ℂ) 8:=by
    intro z hz
    have hw:A c*z∈Q:=by rw [hV] at hz;exact hz
    have hLimz:=hLim 0 (A c*z)
    simp only[iterate_zero,id_eq,hDiv] at hLimz
    exact mem_closedBall_zero_iff.2 (le_of_tendsto hLimz.norm
      (hmem.mono fun x hx=>(hx.2.2.2.2.1 _ (subset_closure hw)).le))
  have hOp:∀{S:Set ℂ},IsOpen S→S⊆closedBall (0:ℂ) 8→S⊆ball 0 8:=by
    intro S ho hsub
    rw[←interior_closedBall _ (by norm_num:(8:ℝ)≠0)]
    exact ho.subset_interior_iff.2 hsub
  have hRoom:=hOp D.openV hVC
  have hPhaseRoom:∀i:ℕ,0 < i → i<p→((criticalIter d c)^[i]) ''D.E⊆ball (0:ℂ) 8:=by
    intro i hi hip
    apply hOp (actual_polynomial_iterate_open hd c i _ D.openE)
    rintro _ ⟨z,hz,rfl⟩
    have hLimz:=hLim i (A c*z)
    rw[hDiv] at hLimz
    exact mem_closedBall_zero_iff.2 (le_of_tendsto hLimz.norm
      (hmem.mono fun x hx=>(hx.2.2.2.2.2.1 i hi hip _ (hTrap z hz)).1.le))
  have hc4:‖c‖≤4:=le_of_tendsto ((continuous_norm.tendsto c).mono_left hle)
    (hmem.mono fun x hx=>hx.2.1.le)
  have hcStrict:‖c‖<4:=by
    rcases hc4.lt_or_eq with h|h
    · exact h
    have h2:‖c^d+c‖<8:=by
      have hIn:=hPhaseRoom 2 (by omega) (by omega) (mem_image_of_mem ((criticalIter d c)^[2]) D.zero)
      simpa[criticalIter,iterate_succ_apply',zero_pow (by omega:d≠0),mem_ball_zero_iff] using hIn
    have hPow:16≤‖c^d‖:=by
      rw[norm_pow,h]
      convert (pow_le_pow_right₀ (by norm_num:(1:ℝ)≤4) hd) using 1 <;> norm_num
    have hTri:=norm_sub_le (c^d+c) c
    rw[add_sub_cancel_right,h] at hTri
    linarith
  exact ⟨⟨hAc,hcStrict,hNear,hReturn,D,hV,hE,hInner,hEnd,hTrap,hRoom,hPhaseRoom,hLink⟩⟩

end GeneralMultibrot.ActualPrimitiveOOWeakClosure
