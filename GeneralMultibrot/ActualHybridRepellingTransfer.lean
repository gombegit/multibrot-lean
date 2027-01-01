/-
Repelling dynamics transfer through the actual open hybrid chart. A
source contracting actual inverse near the marked periodic point is
conjugated to the analytic model inverse; the full inverse iterates
shrink uniformly on an actual model disk, and the Schwarz derivative
bound forces the model fixed-point multiplier to have modulus >1.
-/
module
public import GeneralMultibrot.ActualHybridSatellitePhaseBijection
public import GeneralMultibrot.RepellingMovingInverse
public import Mathlib.Analysis.Complex.Schwarz

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.RepellingMovingInverse
noncomputable section
namespace GeneralMultibrot.ActualHybridRepellingTransfer
set_option maxHeartbeats 2200000

/-- A true neighborhood conjugacy which is an open injective chart
transfers source repelling to model repelling, once noncriticality of
the model fixed point is known. No differentiability at the Julia
boundary of J is required. -/
theorem actual_repelling_transfers_open_conjugacy {d n:ℕ} {c a b:ℂ}
    (hFix:orbitPoint d c b n=b) (hRep:1<‖cycleMultiplier d c b n‖)
    {J:ℂ→ℂ} {V V0:Set ℂ} (hVo:IsOpen V) (hV0o:IsOpen V0) (hb:b∈V0) (hV0V:V0⊆V)
    (hJc:ContinuousOn J V) (hOpen:∀W:Set ℂ,IsOpen W→W⊆V→IsOpen (J '' W))
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hNoncrit:cycleMultiplier d a (J b) 1≠0) :
    1<‖cycleMultiplier d a (J b) 1‖ := by
  let F:=(criticalIter d c)^[n]
  let f:=criticalIter d a
  let y:=J b
  let lam:=cycleMultiplier d a y 1
  have hlam:lam≠0 := hNoncrit
  have hfb:f y=y := by
    change criticalIter d a (J b)=J b
    rw [←hConj b hb]
    change J (orbitPoint d c b n)=J b
    rw [hFix]
  have hfa:AnalyticAt ℂ f y := by unfold f criticalIter;exact (analyticAt_id.pow d).add analyticAt_const
  have hdf:HasDerivAt f lam y := by
    rw [show lam=(d:ℂ)*y^(d-1) from cycleMultiplier_one d a y]
    exact hasDerivAt_criticalIter d a y
  have hDer0:deriv f y≠0 := by rw [hdf.deriv];exact hlam
  let k:=hfa.hasStrictDerivAt.localInverse f (deriv f y) y hDer0
  have hkA:AnalyticAt ℂ k y := by
    rw [←hfb]
    exact hfa.analyticAt_localInverse hDer0
  have hkLeft:∀ᶠ w in 𝓝 y,k (f w)=w := hfa.hasStrictDerivAt.eventually_left_inverse hDer0
  have hkfix:k y=y := by have h:=hkLeft.self_of_nhds; rwa [hfb] at h
  have hkd:HasDerivAt k (lam⁻¹) y := by
    have hh : HasDerivAt k (deriv f y)⁻¹ (f y) := (hfa.hasStrictDerivAt.to_localInverse hDer0).hasDerivAt
    rw [hfb] at hh
    have he:(deriv f y)⁻¹=lam⁻¹ := congrArg Inv.inv hdf.deriv
    exact he ▸ hh
  have hJat:ContinuousAt J b := hJc.continuousAt (hVo.mem_nhds (hV0V hb))
  have hEv0:∀ᶠ z in 𝓝 b,z∈V0 := hV0o.mem_nhds hb
  have hevt:∀ᶠ z in 𝓝 b,z∈V0 ∧ AnalyticAt ℂ k (J z) ∧ k (f (J z))=J z :=
    hEv0.and (hJat.tendsto.eventually (hkA.eventually_analyticAt.and hkLeft))
  obtain ⟨ε,hε,hεB⟩:=Metric.mem_nhds_iff.1 hevt
  obtain ⟨ψ,g0,η,hη,r,hr,L,hL,hrε,hψ,_,_,_,_,hInv,_⟩:=exists_repelling_moving_inverse hFix hRep hε
  let g:ℂ→ℂ:=fun z=>g0 (c,z)
  have hL0:0<L := zero_lt_one.trans hL
  have hGInv (z:ℂ) (hz:z∈closedBall b r):F (g z)=z ∧ ‖g z-b‖≤‖z-b‖/L := by
    have hz':z∈closedBall (ψ c) r := by rw [hψ];exact hz
    have hh:=hInv c (mem_ball_self hη) z hz'
    rw [hψ] at hh
    exact hh
  let U:=ball b r
  let O:=J '' U
  have hUsub:U⊆V0 := fun z hz=>(hεB (ball_subset_ball hrε.le hz)).1
  have hOo:IsOpen O := hOpen _ isOpen_ball (hUsub.trans hV0V)
  have hyO:y∈O := mem_image_of_mem J (mem_ball_self hr)
  have hGMap:MapsTo g U U := by
    intro z hz
    have hbound:‖z-b‖<r := by simpa only [U,mem_ball,dist_eq_norm] using hz
    have h:= (hGInv z (ball_subset_closedBall hz)).2
    have he:‖g z-b‖<r := h.trans_lt ((div_lt_div_of_pos_right hbound hL0).trans (div_lt_self hr hL))
    simpa only [U,mem_ball,dist_eq_norm] using he
  have hkMapEq:∀z∈U,k (J z)=J (g z) := by
    intro z hz
    have hgz:=hGMap hz
    have hh:=(hεB (ball_subset_ball hrε.le hgz)).2.2
    change k (criticalIter d a (J (g z)))=J (g z) at hh
    rw [←hConj _ (hUsub hgz)] at hh
    change k (J (F (g z)))=J (g z) at hh
    rw [(hGInv z (ball_subset_closedBall hz)).1] at hh
    exact hh
  have hkMap:MapsTo k O O := by
    rintro w ⟨z,hz,rfl⟩
    rw [hkMapEq z hz]
    exact mem_image_of_mem J (hGMap hz)
  have hkHolo:DifferentiableOn ℂ k O := by
    rintro w ⟨z,hz,rfl⟩
    exact (hεB (ball_subset_ball hrε.le hz)).2.1.differentiableAt.differentiableWithinAt
  have hkIterHolo:∀j:ℕ,DifferentiableOn ℂ (k^[j]) O := by
    intro j
    induction j with
    | zero=>exact differentiableOn_id
    | succ j ih=>rw [Function.iterate_succ'];exact hkHolo.comp ih (hkMap.iterate j)
  have hGnear:∀j:ℕ,∀z∈U,‖g^[j] z-b‖≤r/L^j := by
    intro j
    induction j with
    | zero=>intro z hz;simpa only [Function.iterate_zero,id_eq,pow_zero,div_one,←dist_eq_norm] using (mem_ball.1 hz).le
    | succ j ih=>
      intro z hz
      rw [Function.iterate_succ_apply']
      have h:= (hGInv (g^[j] z) (ball_subset_closedBall (hGMap.iterate j hz))).2
      exact h.trans (by rw [pow_succ,←div_div];exact div_le_div_of_nonneg_right (ih z hz) hL0.le)
  have hkIter:∀j:ℕ,∀z∈U,k^[j] (J z)=J (g^[j] z) := by
    intro j
    induction j with
    | zero=>intros;rfl
    | succ j ih=>intro z hz;rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih z hz,hkMapEq _ (hGMap.iterate j hz)]
  obtain ⟨ρ,hρ,hρO⟩:=Metric.mem_nhds_iff.1 (hOo.mem_nhds hyO)
  obtain ⟨δ,hδ,hδJ⟩:=Metric.mem_nhds_iff.1 (hJat.tendsto.eventually (ball_mem_nhds y (half_pos hρ)))
  obtain ⟨j,hj⟩:=((tendsto_pow_atTop_atTop_of_one_lt hL).eventually_gt_atTop (r/δ)).exists
  have hsmall:r/L^j<δ := by
    have hh:=(div_lt_iff₀ hδ).1 hj
    exact (div_lt_iff₀ (pow_pos hL0 _)).2 (by linarith)
  have hkIterFix:k^[j] y=y := Function.iterate_fixed hkfix j
  have hImg:MapsTo (k^[j]) (ball y ρ) (closedBall ((k^[j]) y) (ρ/2)) := by
    intro w hw
    obtain ⟨z,hz,rfl⟩:=hρO hw
    rw [hkIterFix,hkIter j z hz]
    apply ball_subset_closedBall
    apply hδJ
    have he:= (hGnear j z hz).trans_lt hsmall
    simpa only [U,mem_ball,dist_eq_norm] using he
  have hDerBound:=Complex.norm_deriv_le_div_of_mapsTo_ball ((hkIterHolo j).mono hρO) hImg hρ
  have hkDer:∀m:ℕ,HasDerivAt (k^[m]) ((lam⁻¹)^m) y := by
    intro m
    induction m with
    | zero=>simpa using hasDerivAt_id y
    | succ m ih=>
      have he:k^[m] y=y := Function.iterate_fixed hkfix m
      have hkd' : HasDerivAt k (lam⁻¹) ((k^[m]) y) := he.symm ▸ hkd
      have hh:=hkd'.comp y ih
      rw [Function.iterate_succ',pow_succ']
      exact hh
  have hB:‖lam⁻¹‖^j≤1/2 := by
    rw [(hkDer j).deriv,norm_pow] at hDerBound
    have he:ρ/2/ρ=1/2 := by field_simp
    rwa [he] at hDerBound
  by_contra! h
  have hNormPos:0<‖lam‖ := norm_pos_iff.2 hlam
  have hInv:1≤‖lam⁻¹‖ := by rw [norm_inv];exact (one_le_inv₀ hNormPos).2 h
  have he:=one_le_pow₀ hInv (n:=j)
  linarith

end GeneralMultibrot.ActualHybridRepellingTransfer
