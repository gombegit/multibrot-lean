/-
Actual c-free consecutive gap pulls back to a true consecutive angular
gap of the prescribed noncritical predecessor, with length /d and both
phase endpoint equations. This is the geometric predecessor step for
the arbitrary periodic portrait dichotomy.
-/
module
public import GeneralMultibrot.ActualFixedPortraitTransitive
public import GeneralMultibrot.ActualCharacteristicSector

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.PowerCovering GeneralMultibrot.BoundedLocalBranches
open GeneralMultibrot.DynamicalRays GeneralMultibrot.RationalRayLanding GeneralMultibrot.RayPullbackLanding
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.PrimitiveMarkedContacts GeneralMultibrot.ActualSectorSimplyConnected GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualShortestSectorInverse GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualLandingPhasePeriod
noncomputable section
namespace GeneralMultibrot.ActualCFreeGapPullback
set_option maxHeartbeats 2400000

noncomputable def gapSector {d:ℕ} (hd:2≤d) (c q:ℂ) (A B:ℝ) : Set ℂ :=
  connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
    (physicalStrip hd c (1,(A+B)/2))

/-- Exact actual predecessor of a c-free gap, from global root sheet and
connected local physical approach. Both endpoint phases, consecutivity,
and angular length division follow, not only existence of two rays. -/
theorem cfree_sector_gap_pullback {d:ℕ} (hd:2≤d) {c x y:ℂ} (hc:c∈multibrotSet d)
    (hx:x≠0) (hPred:criticalIter d c x=y)
    {A B:ℝ} (hG:NextGap (landingAngles d hd c y) A B) (hB1:B<A+1)
    (hcS:c∉gapSector hd c y A B) :
    ∃ α β:ℝ,NextGap (landingAngles d hd c x) α β ∧ β<α+1 ∧
      β-α=(B-A)/(d:ℝ) ∧ (phaseAngle α)^d=phaseAngle A ∧ (phaseAngle β)^d=phaseAngle B := by
  obtain ⟨hA,hB,hAB,_,hNext⟩ := hG
  let S:=gapSector hd c y A B
  change c∉S at hcS
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y) := by
    simp only [physicalStrip_eq_angle_ray]; exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y) := by
    simp only [physicalStrip_eq_angle_ray]; exact hB
  obtain ⟨hSo,_,_,_,hEU,_⟩ := dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hStrip:∀t>0,∀ θ∈Ioo A B,physicalStrip hd c (t,θ)∈S :=
    fun t ht θ hθ=>hEU ⟨(t,θ),⟨ht,hθ⟩,rfl⟩
  have hSRef:physicalStrip hd c (1,(A+B)/2)∈S := hStrip 1 one_pos _ ⟨by linarith,by linarith⟩
  have hSC:IsSimplyConnected S:=actual_ray_pair_sector_simplyConnected hd hc hAL hBL
    (connectedComponentIn_subset _ _ hSRef)
  have hApproach:=actual_sector_isPreconnectedApproachAt hd hc hAB hB1 hAL hBL
  obtain ⟨L,hLd,hLe⟩ := holomorphic_log hSo hSC
    ((differentiable_id.sub_const c).differentiableOn : DifferentiableOn ℂ (fun z=>z-c) S)
    (fun z hz he=>hcS (sub_eq_zero.1 he ▸ hz))
  let g : ℂ→ℂ := fun z=>exp (L z/(d:ℂ))
  have hg : ContinuousOn g S := (hLd.div_const _).cexp.continuousOn
  have hd0 : (d:ℂ)≠0 := Nat.cast_ne_zero.2 (by omega)
  have hdR : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hInv (z : ℂ) (hz : z∈S) : criticalIter d c (g z)=z := by
    unfold criticalIter g
    rw [← exp_nat_mul,show (d:ℂ)*(L z/(d:ℂ))=L z from by field_simp,hLe z hz]
    simp
  obtain ⟨j,hSheet⟩ := inverse_sheet_angle_on_strip hd hc hAB hg hInv hStrip
  let α := (A+(j:ℝ))/d
  let β := (B+(j:ℝ))/d
  have hPa : phaseAngle α^d=phaseAngle A := by
    rw [← phaseAngle_pow,show (d:ℝ)*α=A+j from by dsimp [α];field_simp,phaseAngle_add_int]
  have hPb : phaseAngle β^d=phaseAngle B := by
    rw [← phaseAngle_pow,show (d:ℝ)*β=B+j from by dsimp [β];field_simp,phaseAngle_add_int]
  have hPullA : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle α^d)) (𝓝[>] 0) (𝓝 y) := by rw [hPa];exact hA
  have hPullB : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle β^d)) (𝓝[>] 0) (𝓝 y) := by rw [hPb];exact hB
  obtain ⟨w,hwy,_,hw⟩ := ray_landing_pullback hd (globalChart d hd) hc (norm_phaseAngle α) hPullA
  obtain ⟨w',hw'y,_,hw'⟩ := ray_landing_pullback hd (globalChart d hd) hc (norm_phaseAngle β) hPullB
  have hClusterA := inverse_boundary_landing_in_cluster hd hc hAB
    (show A∈closure (Ioo A B) by rw [closure_Ioo hAB.ne];exact ⟨le_rfl,hAB.le⟩)
    hStrip hSheet hA hw
  have hClusterB := inverse_boundary_landing_in_cluster hd hc hAB
    (show B∈closure (Ioo A B) by rw [closure_Ioo hAB.ne];exact ⟨hAB.le,le_rfl⟩)
    hStrip hSheet hB hw'
  have hwEq : w=w' := inverse_cluster_subsingleton hd hg hInv hApproach hClusterA hClusterB
  subst w'
  have hwPow : w^d=x^d := by
    have h := hwy.trans hPred.symm
    unfold criticalIter at h
    exact add_right_cancel h
  have hw0 : w≠0 := by intro h;rw [h,zero_pow (by omega)] at hwPow;exact pow_ne_zero _ hx hwPow.symm
  have hR : (x/w)^d=1 := by rw [div_pow,hwPow,div_self (pow_ne_zero _ hx)]
  have hNorm := Complex.norm_eq_one_of_pow_eq_one hR (by omega : d≠0)
  obtain ⟨a,ha⟩ := exists_real_angle hNorm
  have he : phaseAngle ((d:ℝ)*a)=phaseAngle 0 := by rw [phaseAngle_pow,ha,hR,phaseAngle];simp
  obtain ⟨l,hl⟩ := phaseAngle_eq_iff.1 he
  have ha' : a=(l:ℝ)/d := by apply (eq_div_iff hdR.ne').2;linarith
  have hX : phaseAngle ((l:ℝ)/d)*w=x := by rw [← ha',ha,div_mul_cancel₀ _ hw0]
  have hα := landingAngles_rotate hd hc (show α∈landingAngles d hd c w from hw) l
  have hβ := landingAngles_rotate hd hc (show β∈landingAngles d hd c w from hw') l
  rw [hX] at hα hβ
  have hdiff : β+(l:ℝ)/d-(α+(l:ℝ)/d)=(B-A)/d := by dsimp [α,β];ring
  have hlt : α+(l:ℝ)/d<β+(l:ℝ)/d := by have hh := div_pos (sub_pos.2 hAB) hdR;linarith
  have hlt1 : β+(l:ℝ)/d<α+(l:ℝ)/d+1 := by
    have hh : (B-A)/d<1 := (div_lt_iff₀ hdR).2 (by
      have hd2 : (2:ℝ)≤d := by exact_mod_cast hd
      linarith)
    linarith
  let α' := α+(l:ℝ)/d
  let β' := β+(l:ℝ)/d
  have heα:(d:ℝ)*α'=A+(j+l:ℤ) := by
    dsimp [α',α];push_cast;field_simp <;> ring
  have heβ:(d:ℝ)*β'=B+(j+l:ℤ) := by
    dsimp [β',β];push_cast;field_simp <;> ring
  have hPhaseA:(phaseAngle α')^d=phaseAngle A := by
    rw [←phaseAngle_pow,heα,phaseAngle_add_int]
  have hPhaseB:(phaseAngle β')^d=phaseAngle B := by
    rw [←phaseAngle_pow,heβ,phaseAngle_add_int]
  refine ⟨α',β',⟨hα,hβ,hlt,hlt1.le,?_⟩,hlt1,hdiff,hPhaseA,hPhaseB⟩
  intro θ hθ hθI
  have hθ' := phase_lands_iterate hd hc hθ 1
  change (d:ℝ)^1*θ∈landingAngles d hd c (criticalIter d c x) at hθ'
  rw [hPred,pow_one] at hθ'
  have hθ'' := landingAngles_add_int hθ' (-(j+l))
  have hLT:(d:ℝ)*α'<(d:ℝ)*θ := mul_lt_mul_of_pos_left hθI.1 hdR
  have hGT:(d:ℝ)*θ<(d:ℝ)*β' := mul_lt_mul_of_pos_left hθI.2 hdR
  rw [heα] at hLT
  rw [heβ] at hGT
  push_cast at hLT hGT
  exact hNext _ hθ'' ⟨by push_cast;linarith,by push_cast;linarith⟩

end GeneralMultibrot.ActualCFreeGapPullback
