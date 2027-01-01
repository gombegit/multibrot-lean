/- Source-only strict re-entry using the SAME corrected recovery
sample's original analytic polynomial return. Implements the
physical orbit and linked-path fields of the genuine open
hybrid chart. No root isolation of a polynomial lemniscate. -/
module
public import GeneralMultibrot.ActualPrimitiveMeasuredRecoveryRoomSample
public import GeneralMultibrot.ActualPrimitiveChartCriticalScaleRecovery
public import GeneralMultibrot.ActualPrimitiveAdmissibleSourceDisk
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveAdmissibleSourceDisk
open GeneralMultibrot.ActualPrimitiveMeasuredRecoverySample
namespace GeneralMultibrot.ActualPrimitiveRecoveredChartStrictReentry
set_option maxHeartbeats 3500000

/-- Transfer the retained same-center link from the selected recovered
disk to the smaller actual chart target, keeping the original marked
parameter path and changing only the endpoint path inside that disk. -/
theorem actual_recovered_link_on_scaled_chart {d p:ℕ}(hd:2≤d)
    {c Z a A:ℂ}(hA:A≠0)(hZ:Z=criticalOrbit d c p)
    {K Q:Set ℂ}{b B ρ r:ℝ}(S:Sample d p c Z a K b B ρ r)
    (hQp:IsPathConnected Q)(h0:(0:ℂ)∈Q)(hAZ:A*Z∈Q)
    (hQ:∀w∈Q,w/A∈S.source.E):
    Linked d p c ((fun w:ℂ=>A*w)⁻¹'Q) a:=by
  obtain ⟨γ,hγE,hJ⟩:=S.linked
  obtain ⟨η,hη⟩:=hQp.joinedIn 0 h0 (A*Z) hAZ
  let η':C(unitInterval,ℂ):=⟨fun t=>η t/A,η.continuous.div_const _⟩
  have hη'Q:range η'⊆(fun w:ℂ=>A*w)⁻¹'Q:=by
    rintro w ⟨t,rfl⟩
    change A*(η t/A)∈Q
    rw[show A*(η t/A)=η t by field_simp]
    exact hη t
  have hη'E:range η'⊆S.source.E:=by rintro w ⟨t,rfl⟩;exact hQ _ (hη t)
  have hAvoid(i:Fin p)(hi:0 < i.val):criticalOrbit d c i.val∉S.source.E:=by
    intro h
    exact disjoint_left.1 (S.source.phase i.val hi i.isLt) ⟨0,S.source.zero,rfl⟩ (S.source.inner h)
  have hηMem:(c,η')∈MarkedPaths d p:=by
    refine ⟨hJ.target_mem.1,?_,?_,?_⟩
    · change η 0/A=0
      rw[η.source,zero_div]
    · change η 1/A=criticalOrbit d c p
      rw[η.target,show A*Z/A=Z by field_simp,hZ]
    · intro t i hi he
      exact hAvoid i hi (he ▸ hη'E (mem_range_self t))
  obtain ⟨E⟩:=(actual_admissible_source_disk hd S.source S.inverseComponent S.bounded S.full).2.2.2
  exact ⟨η',hη'Q,hJ.trans (actual_disk_paths_joined E hAvoid hJ.target_mem hηMem hγE hη'E)⟩

/-- An actual recovered return into ball 8 forces all real original
intermediate orbit points to stay inside ball 8. This is the genuine
escape inequality, not an additional corrected-orbit estimate. -/
theorem actual_recovered_original_phase_bound {d p:ℕ}(hd:2≤d)
    {c:ℂ}(hc:‖c‖<4)(D:AdmissibleSource d p c)
    (hV:D.V⊆ball (0:ℂ) 8){z:ℂ}(hz:z∈D.E)
    {i:ℕ}(hi:i≤p):‖((criticalIter d c)^[i]) z‖<8:=by
  by_contra! h
  let y:=((criticalIter d c)^[i]) z
  have hy:8≤‖y‖:=h
  have hEsc:=escape hd (r:=1) le_rfl (by linarith:‖c‖≤‖y‖)
    (by linarith:1+1≤‖y‖) (p-i)
  simp only[one_pow,one_mul] at hEsc
  have he:((criticalIter d c)^[p-i]) y=((criticalIter d c)^[p]) z:=by
    dsimp[y]
    rw[←iterate_add_apply,Nat.sub_add_cancel hi]
  rw[he] at hEsc
  exact not_lt_of_ge (hy.trans hEsc) (mem_ball_zero_iff.1 (hV (D.ret hz)))

/-- Restore the real strict open chart fields from one actual recovered
original sample, once the fixed compact chart domains fit inside its
exposed central room. The normalized target cap is controlled by the
uniform recovered physical diameter times the actual coefficient scale.
The analytic near inequality is retained explicitly as a scalar input
from the actual normalized return convergence. -/
theorem actual_recovered_strict_chart_fields
    {d n:ℕ}(hd:2≤d){σ c a:ℂ}
    (hA:(scalePolynomial d n σ).eval c≠0)(hc:‖c‖<4)
    {K Uplus Q T:Set ℂ}{b B ρ r C L nr R:ℝ}
    {Z:ℂ}(hZ:Z=criticalOrbit d c (n+1))
    (S:Sample d (n+1) c Z a K b B ρ r)
    (hV:S.source.V⊆ball (0:ℂ) 8)
    (hDiameter:Metric.diam S.source.V≤C*Metric.diam ((fun z:ℂ=>Z*z) ''K))
    (hL:‖(scalePolynomial d n σ).eval c‖*(C*Metric.diam ((fun z:ℂ=>Z*z) ''K))<L/2)
    (hNear:nr<R)
    (hUp:∀z∈closure Uplus,z/(scalePolynomial d n σ).eval c∈S.source.E)
    (hQ:∀z∈closure Q,z/(scalePolynomial d n σ).eval c∈S.source.E)
    (hT:∀z∈T,z/(scalePolynomial d n σ).eval c∈S.source.E)
    (hPath:IsPathConnected Q)(h0:(0:ℂ)∈Q)
    (hAZ:(scalePolynomial d n σ).eval c*Z∈Q):
    let A:=(scalePolynomial d n σ).eval c
    A≠0∧‖c‖<4∧nr<R∧
    (∀z∈closure Uplus,‖actualReturn d n σ c z‖<L/2)∧
    (∀z∈closure Q,‖z/A‖<8)∧
    (∀i:ℕ,0 < i → i<n+1→∀z∈T,
      ‖((criticalIter d c)^[i]) (z/A)‖<8∧
      A*((criticalIter d c)^[i]) (z/A)∉closure Q)∧
    Linked d (n+1) c ((fun z:ℂ=>A*z)⁻¹'Q) a:=by
  let A:=(scalePolynomial d n σ).eval c
  refine ⟨hA,hc,hNear,?_,?_,?_,?_⟩
  · intro z hz
    let y:=((criticalIter d c)^[n+1]) (z/A)
    have hy:y∈S.source.V:=S.source.ret (hUp z hz)
    have h0V:(0:ℂ)∈S.source.V:=S.source.inner S.source.zero
    have hyBound:‖y‖≤Metric.diam S.source.V:=by
      simpa only[dist_zero_right] using Metric.dist_le_diam_of_mem S.bounded hy h0V
    change ‖A*y‖<L/2
    rw[norm_mul]
    exact ((mul_le_mul_of_nonneg_left (hyBound.trans hDiameter) (norm_nonneg _))).trans_lt hL
  · intro z hz
    exact mem_ball_zero_iff.1 (hV (S.source.inner (hQ z hz)))
  · intro i hi hip z hz
    let y:=((criticalIter d c)^[i]) (z/A)
    have hSrc:z/A∈S.source.E:=hT z hz
    refine ⟨actual_recovered_original_phase_bound hd hc S.source hV hSrc hip.le,?_⟩
    intro hy
    have hyE:y∈S.source.E:=by
      have h1:=hQ (A*y) hy
      rw[show A*y/A=y by rw[mul_comm,mul_div_cancel_right₀ (y) (show A≠0 from hA)]] at h1
      exact h1
    exact disjoint_left.1 (S.source.phase i hi hip) ⟨z/A,hSrc,rfl⟩ (S.source.inner hyE)
  · exact actual_recovered_link_on_scaled_chart hd hA hZ S hPath h0 hAZ
      (fun z hz=>hQ z (subset_closure hz))

end GeneralMultibrot.ActualPrimitiveRecoveredChartStrictReentry
