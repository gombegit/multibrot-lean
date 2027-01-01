/- Boundary-only density of genuine noncenter attracting models.
Every actual center has a persisting exact periodic branch and all
other centers of that fixed period are excluded by a finite algebraic
set; its nearby noncenter perturbations approximate it. Combined
with actual Schottky boundary-center density gives the desired
sequence. No assertion of global hyperbolicity density. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryCenterDensity
public import GeneralMultibrot.Parameters
public import GeneralMultibrot.ParameterFatou
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveBoundaryCenterDensity
namespace GeneralMultibrot.ActualPrimitiveBoundaryNoncenterSequence
set_option autoImplicit false
set_option maxHeartbeats 2200000

def NoncenterAttracting (d:ℕ)(c:ℂ):Prop:=
  ∃p:ℕ,∃z:ℂ,ExactPeriodicPoint d c z p∧
    0<‖cycleMultiplier d c z p‖∧‖cycleMultiplier d c z p‖<1

theorem actual_center_closure_noncenter {d p:ℕ}(hd:2≤d){c:ℂ}
    (hc:IsCenter d c p):
    c∈closure {w:ℂ|NoncenterAttracting d w}:=by
  have hM0:cycleMultiplier d c 0 p=0:=hc.multiplier_zero hd
  obtain ⟨ψ,hψ0,hψ,hExact⟩:=exists_exactPeriodic_branch hc
    (by rw[hM0];exact zero_ne_one)
  have hPair:ContinuousAt (fun t:ℂ=>(t,ψ t)) c:=continuousAt_id.prodMk hψ
  have hMult:ContinuousAt (fun t:ℂ=>cycleMultiplier d t (ψ t) p) c:=
    (continuous_cycleMultiplier_joint d p).continuousAt.comp hPair
  have hSmall:∀ᶠ t in 𝓝 c,‖cycleMultiplier d t (ψ t) p‖<1:=by
    change ∀ᶠ t in 𝓝 c, ‖cycleMultiplier d t (ψ t) p‖ ∈ Iio (1:ℝ)
    apply hMult.norm.tendsto.eventually_mem
    rw[hψ0,hM0,norm_zero]
    exact Iio_mem_nhds zero_lt_one
  let E:Set ℂ:={t:ℂ | IsCenter d t p} \ {c}
  have hE:E.Finite:=(finite_centers hd hc.1).sdiff
  have hNot:c∈Eᶜ:=by simp[E]
  have hGood:∀ᶠ t in 𝓝 c,ExactPeriodicPoint d t (ψ t) p∧
      ‖cycleMultiplier d t (ψ t) p‖<1∧t∉E:=
    hExact.and (hSmall.and (hE.isClosed.isOpen_compl.mem_nhds hNot))
  apply Metric.mem_closure_iff.2
  intro ε hε
  obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.1 hGood
  let s:ℝ:=min r ε/2
  have hs:0<s:=half_pos (lt_min hr hε)
  have hsr:s<r:=by dsimp[s];linarith[min_le_left r ε]
  have hse:s<ε:=by dsimp[s];linarith[min_le_right r ε]
  let t:ℂ:=c+(s:ℂ)
  have htc:t≠c:=by
    dsimp[t]
    intro he
    have hzero:(s:ℂ)=0:=add_left_cancel (he.trans (add_zero c).symm)
    exact hs.ne' (by exact_mod_cast hzero)
  have htR:t∈ball c r:=by
    rw[mem_ball,dist_eq_norm,show t-c=(s:ℂ) from by dsimp[t];ring,
      Complex.norm_real,Real.norm_of_nonneg hs.le]
    exact hsr
  obtain ⟨hPer,hAttr,hN⟩:=hR htR
  have hMul:cycleMultiplier d t (ψ t) p≠0:=by
    intro hz
    exact hN ⟨center_of_zeroMultiplier hd hPer hz,htc⟩
  have ht:t∈{w:ℂ|NoncenterAttracting d w}:=
    ⟨p,ψ t,hPer,norm_pos_iff.2 hMul,hAttr⟩
  have htDist:dist t c<ε:=by
    rw[dist_eq_norm,show t-c=(s:ℂ) from by dsimp[t];ring,
      Complex.norm_real,Real.norm_of_nonneg hs.le]
    exact hse
  exact ⟨t,ht,by simpa [dist_comm] using htDist⟩

theorem actual_boundary_noncenter_sequence {d:ℕ}(hd:2≤d){y:ℂ}
    (hy:y∈frontier (multibrotSet d)):
    ∃c:ℕ→ℂ,(∀j,NoncenterAttracting d (c j))∧
      (∀j,c j∈multibrotSet d)∧Tendsto c atTop (𝓝 y):=by
  let S:={c:ℂ|NoncenterAttracting d c}
  have hCenters:{c:ℂ|∃n:ℕ,0<n∧criticalOrbit d c n=0}⊆closure S:=by
    rintro c ⟨n,hn,hzero⟩
    have hPer:PeriodicPointOfPeriod d c 0 n:=⟨hn,hzero⟩
    exact actual_center_closure_noncenter hd (periodicPoint_minimalPeriod hPer)
  have hyS:y∈closure S:=by
    have he:=closure_mono hCenters (actual_boundary_centers_dense hd hy)
    rwa [closure_closure] at he
  obtain ⟨c,hc,hcT⟩:=mem_closure_iff_seq_limit.1 hyS
  have hcM:∀j,c j∈multibrotSet d:=by
    intro j
    obtain ⟨p,z,hExact,_,hAttr⟩:=hc j
    exact attracting_mem_multibrotSet hd ⟨p,z,hExact.periodic,hAttr⟩
  exact ⟨c,hc,hcM,hcT⟩
end GeneralMultibrot.ActualPrimitiveBoundaryNoncenterSequence
