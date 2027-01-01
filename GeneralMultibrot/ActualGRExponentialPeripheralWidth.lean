/- Actual all-depth exponential width (GR) from the true globally
QC shifted bounded satellite tower, the genuine one-hole subring,
and actual peripheral annular projection. No assumed a-priori
bound or local-connectivity premise. -/
module
public import GeneralMultibrot.ActualGRRoundImageTower
public import GeneralMultibrot.ActualGRRingLeafModulus
public import GeneralMultibrot.ActualGRBasePeripheralWidth
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped ENNReal
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualGRRoundImageTower GeneralMultibrot.ActualGRAllFiniteTypesUniform
open GeneralMultibrot.ActualGRRingLeafModulus GeneralMultibrot.ActualGRPeripheralHeightInclusion GeneralMultibrot.ActualGRBasePeripheralWidth
open GeneralMultibrot.ActualUniformGRPrincipal GeneralMultibrot.ActualUniformGRTubingQC
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.RepellingLandingMotion
open NoWanderingDomains
namespace GeneralMultibrot.ActualGRExponentialPeripheralWidth
set_option maxHeartbeats 1800000

/-- The actual physical reservoir of the canonical peripheral cover
at level k: initial Green<1, with every same-level finite flower
removed. All indexing is critical-zero, so K=flower k 0. -/
def flowerReservoir {d:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}{b:ℕ}
    (T:BoundedTower hd E c b)(k:ℕ):Set ℂ:=
  {z|greenPotential d c z<1}\⋃i∈Finset.range (T.period k),T.flower k i

/-- Every actual peripheral annular chart of the central bush obeys
the desired exponential bound, once the actual bush compact/full
geometry has been supplied by the verified Phase A. -/
theorem actual_deep_round_gr_width {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c)
    {c:ℂ}{b k:ℕ}(hk:0<k)(T:BoundedTower hd E c b){Δ:ℝ}
    (G:DeepGR T k Δ)
    {φ θ P:ℂ→ℂ}{h:ℝ}
    (Ext:ExteriorPair (T.flower k 0) φ θ)
    (A:UniversalEnd (flowerReservoir T k) (𝓝ˢ (T.flower k 0)) θ P h)
    (hK:IsCompact (T.flower k 0))(hKn:(T.flower k 0).Nonempty):
    (ENNReal.ofReal h)⁻¹≤ENNReal.ofReal (Δ^k)*ENNReal.ofReal (2*Real.pi/Real.log (6/4)):=by
  let K:=T.flower k 0
  let U:=G.J.symm '' ball (0:ℂ) 8
  have hU:IsOpen U:=G.J.symm.isOpenMap _ isOpen_ball
  have hUs:IsSimplyConnected U:=(G.J.symm.image (ball (0:ℂ) 8)).toHomotopyEquiv.simplyConnectedSpace_iff.mp
    ((convex_ball (0:ℂ) 8).isSimplyConnected ⟨0,mem_ball_self (by norm_num)⟩)
  have hC:closure U=G.J.symm '' closedBall (0:ℂ) 8:=by
    change closure (G.J.symm '' ball (0:ℂ) 8)=G.J.symm '' closedBall (0:ℂ) 8
    rw [←G.J.symm.image_closure,closure_ball _ (by norm_num:(8:ℝ)≠0)]
  have hUc:IsCompact (closure U):=hC.symm ▸ (isCompact_closedBall _ _).image G.J.symm.continuous
  have hUb:Bornology.IsBounded U:=hUc.isBounded.subset subset_closure
  have hKsub:K⊆T.zero (k-1):=ActualGRRoundImageTower.BoundedTower.actual_central_bouquet_subset_previous T hE k hk
  have haN:‖G.a‖≤2:=mem_closedBall_zero_iff.1 (multibrotSet_subset_closedBall hd G.aM)
  have hK4:K⊆G.J.symm '' ball (0:ℂ) 4:=by
    intro z hz
    have hzF:G.J z∈filledJuliaSet d G.a:=G.fillImage ▸ mem_image_of_mem G.J (hKsub hz)
    have hzB:=filledJuliaSet_subset_closedBall hd G.a hzF
    refine ⟨G.J z,closedBall_subset_ball (by linarith) hzB,G.J.symm_apply_apply z⟩
  have hKU:K⊆U:=hK4.trans (image_mono (ball_subset_ball (by norm_num)))
  have hUY:U\K⊆flowerReservoir T k:=by
    intro z hz
    have hzCl₀:z∈closure U:=subset_closure hz.1
    have hzCl:z∈G.J.symm '' closedBall (0:ℂ) 8:=hC ▸ hzCl₀
    have hG:greenPotential d c z<1:=(G.green hzCl).trans (show (3/4:ℝ)<1 by norm_num)
    refine ⟨hG,?_⟩
    intro hzF
    obtain ⟨i,hi,hzi⟩:=mem_iUnion₂.1 hzF
    by_cases h0:i=0
    · subst i
      exact hz.2 hzi
    · exact disjoint_left.1 (G.exclude i (Nat.pos_of_ne_zero h0) (Finset.mem_range.1 hi)) hzCl hzi
  obtain ⟨C,hHeight⟩:=actual_one_hole_height_le_peripheral Ext A hK hKn hU hUs hUb hKU hUY
  have hWidth := actual_ring_height_inverse_le_round_image_modulus hU hUc hK hKU C G.J rfl hK4
  obtain ⟨bI,hInorm,hI⟩:=G.qc.inverse_isQCAnalytic'
  have hJE : G.qc.1.1.homeomorph (⇑G.J)=G.J:=Homeomorph.ext (fun z=>IsHomeomorph.homeomorph_apply _ _ _)
  have hInv : NoWanderingDomains.IsQCAnalytic G.J.symm bI:=by rwa [hJE] at hI
  have hMod := geometric_ring_modulus_transport (geom_of_analytic hInv)
    (z₀:=(0:ℂ)) (r:=4) (R:=6) (by norm_num) (by norm_num)
  have hKB:bI.K≤Δ^k:=(coeffK_mono hInorm).trans G.Kbound
  have hInvH:(ENNReal.ofReal h)⁻¹≤(ENNReal.ofReal C.h)⁻¹:=
    ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hHeight)
  exact hInvH.trans (hWidth.trans (hMod.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hKB) le_rfl)))

/-- Complete degree-and-bound uniform exponential width, in terms of
the genuine peripheral chart at the true bounded-type central bush. -/
theorem actual_bounded_tower_exponential_gr_width {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c)(b:ℕ):
    ∃ Δ≥1,∀{c:ℂ},c∈RepellingInfinite d→∀(T:BoundedTower hd E c b)(k:ℕ),0<k→
      ∀{φ θ P:ℂ→ℂ}{h:ℝ},
        ExteriorPair (T.flower k 0) φ θ →
        UniversalEnd (flowerReservoir T k) (𝓝ˢ (T.flower k 0)) θ P h →
        IsCompact (T.flower k 0)→(T.flower k 0).Nonempty→
        (ENNReal.ofReal h)⁻¹≤ENNReal.ofReal (Δ^k)*ENNReal.ofReal (2*Real.pi/Real.log (6/4)):=by
  obtain ⟨Δ,hΔ,hAll⟩:=actual_all_bounded_three_stage_uniform_tubing hd E hE b
  refine ⟨Δ,hΔ,?_⟩
  intro c hc T k hk φ θ P h Ext A hK hKn
  obtain ⟨G⟩:=actual_all_depth_round_image_tower hd E hE hΔ hAll k hk hc T
  exact actual_deep_round_gr_width hd E hE hk T G Ext A hK hKn
/-- The actual real inverse-height profile, including the sharp
level-zero estimate, satisfies genuine all-depth GR with a single
degree/bound-only dilatation base. -/
theorem actual_bounded_tower_real_exponential_gr_width {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c)(b:ℕ):
    ∃ Δ≥1,∀{c:ℂ},c∈RepellingInfinite d→∀(T:BoundedTower hd E c b)(k:ℕ),
      ∀{φ θ P:ℂ→ℂ}{h:ℝ},
        ExteriorPair (T.flower k 0) φ θ →
        UniversalEnd (flowerReservoir T k) (𝓝ˢ (T.flower k 0)) θ P h →
        IsCompact (T.flower k 0)→(T.flower k 0).Nonempty→
        h⁻¹≤(2*Real.pi/Real.log (6/4))*Δ^k:=by
  obtain ⟨Δ,hΔ,hGR⟩:=actual_bounded_tower_exponential_gr_width hd E hE b
  have hΔn:0≤Δ:=zero_le_one.trans hΔ
  have hL:0<Real.log (6/4:ℝ):=Real.log_pos (by norm_num)
  have hL':Real.log (6/4:ℝ)≤1:=by
    have h:=Real.log_le_sub_one_of_pos (show 0<(6/4:ℝ) by norm_num)
    linarith
  have hC:0<2*Real.pi/Real.log (6/4:ℝ):=by positivity
  refine ⟨Δ,hΔ,?_⟩
  intro c hc T k φ θ P h Ext A hK hKn
  have hW:(ENNReal.ofReal h)⁻¹≤ENNReal.ofReal ((2*Real.pi/Real.log (6/4))*Δ^k):=by
    by_cases hk:k=0
    · subst k
      have hY:flowerReservoir T 0={z|greenPotential d c z<1}\T.flower 0 0:=by
        simp [flowerReservoir,T.first,Finset.range_one]
      have hA:UniversalEnd ({z|greenPotential d c z<1}\T.flower 0 0) (𝓝ˢ (T.flower 0 0)) θ P h:=hY ▸ A
      have hb:=actual_initial_peripheral_width hd hc.1 hK hKn (T.flower_subset_fill hE 0) Ext hA
      have hle:2*Real.pi≤2*Real.pi/Real.log (6/4:ℝ):=(le_div_iff₀ hL).2 (by nlinarith [Real.pi_pos])
      exact hb.trans (by simpa only [pow_zero,mul_one] using ENNReal.ofReal_le_ofReal hle)
    · have hB:=hGR hc T k (Nat.pos_of_ne_zero hk) Ext A hK hKn
      rw [mul_comm,←ENNReal.ofReal_mul hC.le] at hB
      exact hB
  rw [←ENNReal.ofReal_inv_of_pos A.af.h_pos] at hW
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (pow_nonneg hΔn _))).1 hW
end GeneralMultibrot.ActualGRExponentialPeripheralWidth
