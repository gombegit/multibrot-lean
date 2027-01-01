/- Actual center short-loop construction, all degrees. Quantitative
base-arm length and base injectivity, logarithm variation, and the
actual capped boundary localization are explicit remaining inputs.
Every orbit mark, deep net, universal covering, polynomial winding
multiplicity, geometric disk separation, and physical marked loop is
derived rather than assumed. -/
module
public import GeneralMultibrot.UnboundedActualCenterSeparation
public import GeneralMultibrot.UnboundedActualBaseWireNet
public import GeneralMultibrot.UnboundedPLYMarkedNet

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
open GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedActualCenterSeparation
open GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.UnboundedActualBaseWireNet
open GeneralMultibrot.UnboundedNoWinding
open GeneralMultibrot.UnboundedPLYNetLoop (S₀ Sh)
open GeneralMultibrot.UnboundedPLYLoopMetric
open GeneralMultibrot.UnboundedPLYExterior
open GeneralMultibrot.UnboundedPLYActualAnnulus
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.CenterPhaseDynamics
namespace GeneralMultibrot.UnboundedActualCenterShortLoop
set_option maxHeartbeats 2500000

/-- Actual preimage puncture set contains all center marks, independent
of the depth of the pullback. -/
lemma centerMarks_subset_pre {d:ℕ} (c:ℂ) (n:ℕ):
    centerMarks d c⊆((criticalIter d c)^[n])⁻¹' centerMarks d c:=by
  rintro _ ⟨i,rfl⟩
  exact ⟨n+i,by simp [orbitPoint,iterate_add_apply]⟩

/-- The actual shortest PLY loop at a center, provided the quantitative
base controls and true cap boundary localization hold. The inequality
is explicit, with a degree-d deep spoke count. -/
theorem actual_center_short_loop_from_base {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (hp:2≤p) (G:MarkedPhaseFamily d p c) {j:ℕ} (hj:j<p)
    {K E₀:Set ℂ} {φ Θ:ℂ→ℂ} (X:Ext K φ Θ) (hKn:K.Nonempty)
    {Q A:ℂ→ℂ} (hQ:Univ (centerMarks d c)ᶜ Q)
    (hAc:ContinuousOn A H) (hAm:∀ y∈H,‖A y‖<1)
    (hAe:∀ y∈H,Q (A y)=G.H j (exp (-y)))
    {V:ℝ→ℝ} {L C B ρ:ℝ} (hL:0≤L) (hC:1≤C) (hρ:0≤ρ)
    (hV:∀ t∈Icc (0:ℝ) (Real.log 2),0≤V t∧V t≤L)
    (hVar:∀ s∈Icc (0:ℝ) (Real.log 2),∀ t∈Icc (0:ℝ) (Real.log 2),dd (A s) (A t)≤|V s-V t|)
    (hInj:∀ b∈S₀,∀ P:ℂ→ℂ,Univ (centerMarks d c)ᶜ P→P 0=G.H j b→InjOn P (ball 0 (1/(4*C))))
    (hLog:∀ i<p,i≠j→∀ ℓ:ℂ→ℂ,ContinuousOn ℓ (closedBall 0 1)→
      (∀ b:ℂ, ‖b‖≤1 → exp (ℓ b)=G.H j b-orbitPoint d c 0 i)→∀ x∈S₀,∀ y∈S₀,‖ℓ y-ℓ x‖≤B)
    (h:ℕ) (hLarge₁:4*π*C*Real.exp (ρ+5)<(d:ℝ)^h*Real.log 2)
    (hLarge₂:32/(1/(4*C))*Real.exp (2*ρ+7)+B<2*π*(d:ℝ)^h)
    {Pl:Set ℂ} (hPo:IsOpen Pl) (hPb:Bornology.IsBounded Pl) (hPc:IsConnected Pl) (hK:K⊆closure Pl)
    (hCap:∀ P:ℂ→ℂ,Univ (((criticalIter d c)^[h*p])⁻¹' centerMarks d c)ᶜ P →
      ∀ z∈frontier Pl,∃ b∈Sh (d^h),Near P ρ z (G.H j b))
    {Δ:{i:Fin p // i.val≠j}→Set ℂ}
    (hΔ:∀ i,IsPreconnected (Δ i)) (hΔc:∀ i,IsClosed (Δ i))
    (hΔw:∀ i,orbitPoint d c 0 i.1.1∈Δ i)
    (hΔdisk:∀ i, Δ i⊆G.H i.1.1 '' ball 0 (1/2))
    (hE:E₀⊆⋃ i,Δ i):
    ∃ γ:ℝ→ℂ,PwSmooth γ ∧ MarkedLoop (K∪E₀)ᶜ φ γ ∧
      len (K∪E₀)ᶜ γ≤ENNReal.ofReal (4*(d:ℝ)^h*(L+15)*(2*π*Real.sinh (ρ+3))) := by
  obtain ⟨Ns,hNs,hNsc,hNet⟩:=actual_base_wire_net G hj hQ hAc hAm hAe hL hV hVar
  obtain ⟨N,hN,hNc,hNnet⟩:=actual_center_deep_net hd hc G hj h hQ hAc hAm hAe hNs hNet
  let E:=((criticalIter d c)^[h*p])⁻¹' centerMarks d c
  have hEf:E.Finite:=preMarks_finite hd hc _
  have hEn:E.Nontrivial:=(centerMarks_nontrivial hd hc hp).mono (centerMarks_subset_pre c _)
  obtain ⟨P,hP⟩:=UnboundedPunctureCharts.planeUnif Eᶜ hEf.isClosed.isOpen_compl
    (isPathConnected_compl hEf).isConnected (by simpa using hEn)
  have hgw:∀ i:{i:Fin p // i.val≠j},∀ b:ℂ, ‖b‖≤1→G.H j b≠orbitPoint d c 0 i.1.1:=
    fun i b hb=>actual_phase_chart_avoids_other_marks hd hc G hj i.1.2 i.2.symm b (mem_closedBall_zero_iff.mpr hb)
  have hWY:∀ b∈Sh (d^h),G.H j b∈Eᶜ:=by
    have hj':∃ i<p,i≠j:=by
      by_cases h0:j=0
      · exact ⟨1,by omega,by omega⟩
      · exact ⟨0,by omega,by omega⟩
    obtain ⟨i,hi,hij⟩:=hj'
    exact (actual_center_wind_data hd hc G hi hj hij h).gY
  have hsep:∀ i:{i:Fin p // i.val≠j},∀ z∈Δ i,∀ b∈Sh (d^h),¬Near P (ρ+5) z (G.H j b):=by
    intro i z hz b hb hn
    exact (not_le_of_gt hLarge₁) (actual_center_deep_spoke_separation hd hc hp G i.1.2 hj hC hInj h hP (hΔdisk i hz) hb hn)
  have hnw:∀ i:{i:Fin p // i.val≠j},∀ Φ ℓ:ℂ→ℂ,ContinuousOn Φ (ball 0 1)→
      (∀ z:ℂ,‖z‖<1→exp (Φ z)=P z-orbitPoint d c 0 i.1.1)→ContinuousOn ℓ (closedBall 0 1)→
      (∀ b:ℂ, ‖b‖≤1→exp (ℓ b)=G.H j b-orbitPoint d c 0 i.1.1)→
      ∀ u v b b':ℂ,‖u‖<1→‖v‖<1→b∈Sh (d^h)→b'∈Sh (d^h)→P u=G.H j b→P v=G.H j b'→
        dd u v≤2*ρ+7→Φ v-Φ u=ℓ b'-ℓ b:=by
    intro i Φ ℓ hΦ hΦe hℓ hℓe u v b b' hu hv hb hb' eu ev hdist
    have h0:0<1/(4*C):=by positivity
    have h1:1/(4*C)≤1:=by rw [div_le_one (by positivity)];linarith
    have W:=actual_center_wind_data hd hc G i.1.2 hj i.2 h
    exact no_winding W h0 h1 hInj hP hΦ hΦe hℓ hℓe (hLog i i.1.2 i.2 ℓ hℓ hℓe)
      (by exact_mod_cast hLarge₂) hu hv hb hb' eu ev hdist
  obtain ⟨Cj,hCj⟩:=G.chart j hj.le
  obtain ⟨γ,hγ,hm,hlen⟩:=GeneralMultibrot.UnboundedPLYMarkedNet.marked_loop_of_actual_net X hKn hEf hEn hP
    (show 0<d^h from by positivity) (hCj.symm ▸ Cj.cont) hWY hρ hN (hNnet P hP) hPo hPb hPc hK (hCap P hP)
    (w:=fun i:{i:Fin p // i.val≠j}=>orbitPoint d c 0 i.1.1)
    (fun i=>centerMarks_subset_pre c _ ⟨i.1.1,rfl⟩) hgw hΔ hΔw (isClosed_iUnion_of_finite hΔc) hE hsep hnw
  refine ⟨γ,hγ,hm,hlen.trans ?_⟩
  have hNcr:(N.card:ℝ)≤(d:ℝ)^h*(Ns.card:ℝ):=by exact_mod_cast hNc
  have hNcr':(N.card:ℝ)≤(d:ℝ)^h*(L+15):=hNcr.trans (by gcongr)
  have hs:0≤Real.sinh (ρ+3):=Real.sinh_nonneg_iff.mpr (by linarith)
  rw [show (4:ℝ≥0∞)=ENNReal.ofReal 4 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  calc 4*((N.card:ℝ)*(2*π*Real.sinh (ρ+3)))=4*(N.card:ℝ)*(2*π*Real.sinh (ρ+3)):=by ring
    _≤4*((d:ℝ)^h*(L+15))*(2*π*Real.sinh (ρ+3)):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNcr' (by norm_num)) (by positivity)
    _=_:=by ring

end GeneralMultibrot.UnboundedActualCenterShortLoop
