/- Actual near-strand return bounds for Section 9 in every degree. -/
module
public import GeneralMultibrot.UnboundedActualShortenSetup
public import GeneralMultibrot.UnboundedActualShortenRoom
public import GeneralMultibrot.UnboundedActualCenterWind
public import GeneralMultibrot.UnboundedShortenGoodPiece

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate UpperHalfPlane ENNReal
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedFiniteOrbitArea
namespace GeneralMultibrot.UnboundedShorten
set_option maxHeartbeats 1500000

/-- Actual inverse n-return of a point satisfying the true room
estimate lies inside the smaller actual Green equipotential and
outside every reduced GMap basin disk. -/
theorem actual_shorten_far_of_return {d n:ℕ}(hd:2≤d){c:ℂ}(hc:IsCenter d c n)
    {G:MarkedPhaseFamily d n c}{τ:ℕ}{K C₀ s δ ε₁ ε₂:ℝ}{g:ℕ→ℂ→ℂ}
    (H:PhysicalSetup d n c G τ K C₀ s δ ε₁ ε₂ g)
    {m:ℕ}(hm:τ-1≤m){z:ℂ}
    (hGr:greenPotential d c ((criticalIter d c)^[m*n] z)≤C₀)
    (hRoom:∀j<n,∀b:ℂ,‖b‖<1→G.H j b=(criticalIter d c)^[m*n] z→Real.exp (-C₀)≤‖b‖):
    greenPotential d c z<(d:ℝ)^(-s) ∧ ∀j<n,1-3*ε₁≤‖g j z‖:=by
  have hdR:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
  have hd0:0<(d:ℝ):=by linarith
  have hPow:(d:ℝ)^((τ-1)*n)≤(d:ℝ)^(m*n):=pow_le_pow_right₀ hdR (Nat.mul_le_mul_right _ hm)
  have hG0:0≤greenPotential d c z:=greenPotential_nonneg d hd c z
  have hG:greenPotential d c z<(d:ℝ)^(-s):=by
    apply lt_of_le_of_lt _ H.hs
    rw [le_div_iff₀ (by positivity)]
    rw [greenPotential_iterate d hd] at hGr
    exact (mul_le_mul_of_nonneg_left hPow hG0).trans (by rwa [mul_comm])
  refine ⟨hG,fun j hj=>(H.maps j hj).far ε₁ H.e1 (by linarith [H.e12,H.e2]) H.hδ z hG ?_⟩
  intro b hb hbe
  have hb1:‖b‖<1:=by linarith [H.e1]
  have hReturn:=actual_phase_power_return hd hc G hj m hb1.le
  rw [hbe] at hReturn
  have hPower:‖b^(d^m)‖<1:=by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hb1 (by positivity)
  have hh:=hRoom j hj (b^(d^m)) hPower hReturn.symm
  rw [norm_pow] at hh
  have hExp:Real.exp (-(C₀/(d:ℝ)^m))≤‖b‖:=by
    apply le_of_pow_le_pow_left₀ (n:=d^m) (by positivity) (norm_nonneg _)
    rw [←Real.exp_nat_mul]
    refine le_trans (le_of_eq ?_) hh
    congr 1
    push_cast
    field_simp
  have hExp' := Real.add_one_le_exp (-(C₀/(d:ℝ)^m))
  have hDiv:C₀/(d:ℝ)^m≤C₀/(d:ℝ)^(τ-1):=
    div_le_div_of_nonneg_left (by linarith [H.hC]) (by positivity) (pow_le_pow_right₀ hdR hm)
  linarith [H.hb]

/-- The physical open phase disks never intersect, including when
their boundaries touch at a satellite center. -/
lemma actual_phase_disk_disjoint {d n:ℕ}(hd:2≤d){c:ℂ}(hc:IsCenter d c n)
    (G:MarkedPhaseFamily d n c){i j:ℕ}(hi:i<n)(hj:j<n)(hij:i≠j)
    {u v:ℂ}(hu:‖u‖<1)(hv:‖v‖<1):G.H i u≠G.H j v:=by
  intro he
  obtain ⟨B,hB⟩:=G.chart i hi.le
  obtain ⟨C,hC⟩:=G.chart j hj.le
  have hu':G.H i u∈fatouComponent d c ((criticalIter d c)^[i] 0):=by
    rw [hB]; exact B.bijInner.mapsTo (mem_ball_zero_iff.2 hu)
  have hv':G.H i u∈fatouComponent d c ((criticalIter d c)^[j] 0):=by
    rw [he,hC];exact C.bijInner.mapsTo (mem_ball_zero_iff.2 hv)
  exact center_actual_phase_distinct hd hc hi hj hij ((connectedComponentIn_eq hu').trans (connectedComponentIn_eq hv').symm)

/-- Actual interior phase curve is in the smaller true Green domain. -/
lemma actual_phase_mem_green {d n:ℕ}(hd:2≤d){c:ℂ}
    (G:MarkedPhaseFamily d n c){j:ℕ}(hj:j<n){u:ℂ}(hu:‖u‖<1)(s:ℝ):
    greenPotential d c (G.H j u)<(d:ℝ)^(-s):=by
  obtain ⟨B,hB⟩:=G.chart j hj.le
  have hIn:B.H u∈fatouComponent d c ((criticalIter d c)^[j] 0):=B.bijInner.mapsTo (mem_ball_zero_iff.2 hu)
  have hK:B.H u∈filledJuliaSet d c:=interior_subset (connectedComponentIn_subset _ _ hIn)
  rw [hB,greenPotential_zero_of_mem_filled hd hK]
  positivity

end GeneralMultibrot.UnboundedShorten
