/- Genuine admissibility under exact physical unicritical return,
and internal radial links. The neighboring-mark input to the
geodesic theorem is furnished by the actual satellite Frame. -/
module
public import GeneralMultibrot.UnboundedActualGeodesicHeights
public import GeneralMultibrot.UnboundedActualFrameUndo
public import GeneralMultibrot.UnboundedFrameAllPhaseSpacing
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real UpperHalfPlane
open GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.UnboundedActualCenterNetLift GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.CenterPhaseJordan GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedActualPairPath GeneralMultibrot.UnboundedActualFrameUndo
open GeneralMultibrot.UnboundedFrameAllPhaseSpacing
open GeneralMultibrot.UnboundedShorten
namespace GeneralMultibrot.UnboundedActualAdmissiblePull
set_option maxHeartbeats 2300000

lemma actual_adm_radius {d n:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c n)
    (G:MarkedPhaseFamily d n c) {j:ℕ} (hj:j<n) {b:ℂ} (hb:‖b‖<1) (hb2:(1:ℝ)/2≤‖b‖):
    PhysicalAdmissible d n c G (G.H j b):=by
  obtain ⟨B,hB⟩:=G.chart j hj.le
  have hBmem:G.H j b∈fatouComponent d c ((criticalIter d c)^[j] 0):=hB.symm ▸ B.bijInner.mapsTo (mem_ball1.2 hb)
  have hK:G.H j b∈filledJuliaSet d c:=interior_subset (connectedComponentIn_subset _ _ hBmem)
  refine ⟨by rw [greenPotential_zero_of_mem_filled hd hK];norm_num,?_⟩
  intro l hl a ha he
  obtain ⟨D,hD⟩:=G.chart l hl.le
  have hDmem:G.H l a∈fatouComponent d c ((criticalIter d c)^[l] 0):=hD.symm ▸ D.bijInner.mapsTo (mem_ball1.2 ha)
  by_cases hlj:l=j
  · subst l
    have he':a=b:=B.bijInner.injOn (mem_ball1.2 ha) (mem_ball1.2 hb) (by rwa [←hB])
    rwa [he']
  · rw [he] at hDmem
    have hComp:fatouComponent d c ((criticalIter d c)^[j] 0)=fatouComponent d c ((criticalIter d c)^[l] 0):=
      (connectedComponentIn_eq hBmem).trans (connectedComponentIn_eq hDmem).symm
    exact (center_actual_phase_distinct hd hc hj hl (Ne.symm hlj) hComp).elim

/-- Pulling back enough full periods converts polynomially bounded
Green/cusp heights to actual admissibility. -/
theorem actual_adm_pull {d n:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c n)
    (G:MarkedPhaseFamily d n c) {τ:ℕ} {E:ℝ} (hE:2*E≤(d:ℝ)^τ)
    {z z':ℂ} (he:(criticalIter d c)^[τ*n] z=z')
    (hG:greenPotential d c z'≤E)
    (hMod:∀ j<n,∀b:ℂ,‖b‖<1→G.H j b=z'→Real.exp (-E)≤‖b‖):
    PhysicalAdmissible d n c G z:=by
  have hdR:(1:ℝ)≤d:=by exact_mod_cast (show 1≤d by omega)
  have hp:0<(d:ℝ)^τ:=by positivity
  have hn:0<n:=hc.periodic.1
  constructor
  · have hh:=greenPotential_iterate d hd c z (τ*n)
    rw [he] at hh
    have hpow:(d:ℝ)^τ≤(d:ℝ)^(τ*n):=pow_le_pow_right₀ hdR (by nlinarith)
    have hh':=(mul_le_mul_of_nonneg_right hpow (greenPotential_nonneg d hd c z)).trans (hh ▸ hG)
    have hmul:(d:ℝ)^τ*greenPotential d c z≤(d:ℝ)^τ*1:=by nlinarith
    exact le_of_mul_le_mul_left hmul hp
  · intro j hj b hb hbz
    have hReturn:=actual_phase_power_return hd hc G hj τ hb.le
    rw [hbz,he] at hReturn
    have hpN:0<d^τ:=pow_pos (by omega) _
    have hb':‖b^(d^τ)‖<1:=by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) hb hpN.ne'
    have h1:=hMod j hj (b^(d^τ)) hb' hReturn.symm
    rw [norm_pow] at h1
    have h2:Real.exp (-(E/(d:ℝ)^τ))≤‖b‖:=by
      refine le_of_pow_le_pow_left₀ (n:=d^τ) hpN.ne' (norm_nonneg _) ?_
      rw [←Real.exp_nat_mul]
      have he' : ((d^τ:ℕ):ℝ) * -(E / (d:ℝ)^τ) = -E:=by push_cast;field_simp
      rwa [he']
    have h3:=Real.add_one_le_exp (-(E/(d:ℝ)^τ))
    have h4:E/(d:ℝ)^τ≤1/2:=by rw [div_le_iff₀ hp];linarith
    linarith

/-- Nearest physical orbit-point realized in a genuine finite Frame.
No abstract spacing premise remains when applying actual geodesic
height estimates. -/
theorem actual_frame_neighbor_spacing [Deg:CuspDegree] {C:ℝ} (hC:1≤C):
    ∃ D:ℝ,1≤D∧∀(F:Frame C) (c:ℂ) (hc:IsCenter Deg.d c F.n)
      (G:MarkedPhaseFamily Deg.d F.n c),
      ((F.S:Set ℂ)=centerMarks Deg.d c)→
      (∀i,F.w i=orbitPoint Deg.d c 0 (idx F.n i))→
      (∀i,F.F i=G.H (idx F.n i))→
      ∀j<F.n,∃l<F.n,l≠j∧‖orbitPoint Deg.d c 0 l-orbitPoint Deg.d c 0 j‖≤D*‖deriv (G.H j) 0‖:=by
  obtain ⟨D,hD,hSep⟩:=actual_frame_all_phase_spacing (Deg:=Deg) hC
  refine ⟨D,hD,?_⟩
  intro F c hc G hS hw hF j hj
  have hidx:idx F.n (j:ℤ)=j:=by
    have hh:=idx_cast F.n_pos (j:ℤ)
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj)] at hh
    exact_mod_cast hh
  let w:=orbitPoint Deg.d c 0 j
  have hnSet:((F.S:Set ℂ)\{w}).Nonempty:=by
    obtain ⟨x,hx,y,hy,hxy⟩:=F.n_ntriv
    by_cases hxw:x=w
    · exact ⟨y,hy,by simpa [hxw] using hxy.symm⟩
    · exact ⟨x,hx,by simpa using hxw⟩
  obtain ⟨v,hv,hvd⟩:=(F.S.finite_toSet.diff (t:={w})).isCompact.exists_infDist_eq_dist hnSet w
  have hvm:v∈centerMarks Deg.d c:=hS ▸ hv.1
  rw [centerMarks_eq hc] at hvm
  obtain ⟨l,hl,he⟩:=hvm
  have hlj:l≠j:=by
    intro h;subst l
    exact hv.2 (by simpa [w] using he.symm)
  refine ⟨l,hl,hlj,?_⟩
  have hB:spacing (F.S:Set ℂ) (F.w j)≤D*‖deriv (F.F j) 0‖:=(hSep F j).1
  rw [hw j,hF j,hidx] at hB
  change spacing (F.S:Set ℂ) w≤D*‖deriv (G.H j) 0‖ at hB
  unfold spacing at hB
  rw [hvd,dist_comm,dist_eq_norm,←he] at hB
  exact hB

end GeneralMultibrot.UnboundedActualAdmissiblePull
