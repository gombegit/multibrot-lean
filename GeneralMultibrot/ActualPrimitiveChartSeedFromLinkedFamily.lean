/- Source-only actual chart seed from a genuine connected
admissible family with its exact defining center. No proof that
the center itself belongs to a chart about a nonzero hybrid value
is presumed; it supplies only the same-center link. -/
module
public import GeneralMultibrot.ActualPrimitiveOOFrontierFirstExit
public import GeneralMultibrot.ActualPrimitiveLinkedAdmissibleContinuation
public import GeneralMultibrot.ActualPrimitiveRecoveredChartStrictReentry
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveLinkedAdmissibleContinuation
open GeneralMultibrot.ActualPrimitiveAdmissibleSourceDisk
open GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveRecoveredChartStrictReentry
namespace GeneralMultibrot.ActualPrimitiveChartSeedFromLinkedFamily
set_option maxHeartbeats 3500000

/-- The physical link on a literal admissible source disk transfers
to the actual smaller scaled chart Q at the same parameter. -/
theorem actual_linked_source_to_chart_target {d p:ℕ}(hd:2≤d)
    {c a A:ℂ}(hA:A≠0)(D:AdmissibleSource d p c)
    (hE:D.E=connectedComponentIn (((criticalIter d c)^[p])⁻¹'D.V) 0)
    (hVb:IsBounded D.V)(hVf:IsPreconnected D.Vᶜ)
    (hLink:Linked d p c D.E a)
    {Q:Set ℂ}(hQp:IsPathConnected Q)(h0:(0:ℂ)∈Q)
    (hEnd:A*criticalOrbit d c p∈Q)(hQ:∀w∈Q,w/A∈D.E):
    Linked d p c ((fun z:ℂ=>A*z)⁻¹'Q) a:=by
  obtain ⟨γ,hγE,hJ⟩:=hLink
  obtain ⟨η,hη⟩:=hQp.joinedIn 0 h0 (A*criticalOrbit d c p) hEnd
  let η':C(unitInterval,ℂ):=⟨fun t=>η t/A,η.continuous.div_const _⟩
  have hη'Q:range η'⊆(fun w:ℂ=>A*w)⁻¹'Q:=by
    rintro w ⟨t,rfl⟩
    change A*(η t/A)∈Q
    rw[show A*(η t/A)=η t by field_simp]
    exact hη t
  have hη'E:range η'⊆D.E:=by rintro w ⟨t,rfl⟩;exact hQ _ (hη t)
  have hAvoid(i:Fin p)(hi:0 < i.val):criticalOrbit d c i.val∉D.E:=by
    intro h
    exact disjoint_left.1 (D.phase i.val hi i.isLt) ⟨0,D.zero,rfl⟩ (D.inner h)
  have hηMem:(c,η')∈MarkedPaths d p:=by
    refine ⟨hJ.target_mem.1,?_,?_,?_⟩
    · change η 0/A=0
      rw[η.source,zero_div]
    · change η 1/A=criticalOrbit d c p
      rw[η.target,show A*criticalOrbit d c p/A=criticalOrbit d c p by field_simp]
    · intro t i hi he
      exact hAvoid i hi (he ▸ hη'E (mem_range_self t))
  obtain ⟨E⟩:=(actual_admissible_source_disk hd D hE hVb hVf).2.2.2
  exact ⟨η',hη'Q,hJ.trans (actual_disk_paths_joined E hAvoid hJ.target_mem hηMem hγE hη'E)⟩

/-- A genuine original admissible source with the named defining
center already linked supplies a strict seed on the literal
model chart. Actual physical phase bounds are derived via escape
and exact source phase separation. The chart-source fitting and
analytic norm bound are concrete seed data, not link assumptions
in disguise. -/
theorem actual_chart_seed_from_admissible_source {d n:ℕ}(hd:2≤d)
    {c σ a:ℂ}(hA:(scalePolynomial d n σ).eval c≠0)(hc:‖c‖<4)
    {G:ℂ→ℂ}{K U:Set ℂ}(X:ModelChart G K U){Uplus:Set ℂ}{L:ℝ}
    (D:AdmissibleSource d (n+1) c)
    (hE:D.E=connectedComponentIn (((criticalIter d c)^[n+1])⁻¹'D.V) 0)
    (hVb:IsBounded D.V)(hVf:IsPreconnected D.Vᶜ)
    (hLink:Linked d (n+1) c D.E a)
    (hV:D.V⊆ball (0:ℂ) 8)
    (hCap:‖(scalePolynomial d n σ).eval c‖*Metric.diam D.V<L/2)
    (hNear:X.nr d (n+1) (coeffScale d n σ) c<X.R)
    (hUp:∀z∈closure Uplus,z/(scalePolynomial d n σ).eval c∈D.E)
    (hQ:∀z∈closure X.Q,z/(scalePolynomial d n σ).eval c∈D.E)
    (hT:∀z∈closure X.W,z/(scalePolynomial d n σ).eval c∈D.E)
    (hEnd:(scalePolynomial d n σ).eval c*criticalOrbit d c (n+1)∈X.Q):
    c∈X.openClass d (n+1) (coeffScale d n σ) L Uplus a:=by
  let A:=(scalePolynomial d n σ).eval c
  have hQb:IsBounded X.Q:=X.Qcompact.isBounded.subset subset_closure
  have hDomain:TauCeti.IsJordanDomain X.Q:=⟨X.Qopen,
    X.QJordan.isConnected_of_isOpen_of_isBounded X.Qopen hQb,hQb,X.QJordan⟩
  have hPath:IsPathConnected X.Q:=X.Qopen.isConnected_iff_isPathConnected.1 hDomain.isConnected
  have h0Q:(0:ℂ)∈X.Q:=X.WQ (subset_closure (X.HW (subset_closure X.zero)))
  refine ⟨hA,hc,hNear,?_,?_,?_,?_⟩
  · intro z hz
    let y:=((criticalIter d c)^[n+1]) (z/A)
    have hy:y∈D.V:=D.ret (hUp z hz)
    have h0V:(0:ℂ)∈D.V:=D.inner D.zero
    have hyB:‖y‖≤Metric.diam D.V:=by
      simpa only[dist_zero_right] using Metric.dist_le_diam_of_mem hVb hy h0V
    change ‖A*y‖<L/2
    rw[norm_mul]
    exact (mul_le_mul_of_nonneg_left hyB (norm_nonneg _)).trans_lt hCap
  · intro z hz
    exact mem_ball_zero_iff.1 (hV (D.inner (hQ z hz)))
  · intro i hi hip z hz
    let y:=((criticalIter d c)^[i]) (z/A)
    have hSrc:z/A∈D.E:=hT z hz
    refine ⟨actual_recovered_original_phase_bound hd hc D hV hSrc hip.le,?_⟩
    intro hy
    have hyE:y∈D.E:=by
      have h1:=hQ (A*y) hy
      change A*y/A ∈ D.E at h1
      rw [mul_div_cancel_left₀ _ (show A≠0 from hA)] at h1
      exact h1
    exact disjoint_left.1 (D.phase i hi hip) ⟨z/A,hSrc,rfl⟩ (D.inner hyE)
  · exact actual_linked_source_to_chart_target hd hA D hE hVb hVf hLink
      hPath h0Q hEnd (fun z hz=>hQ z (subset_closure hz))

/-- Seed from the literal connected original return family starting
at the exact defining-period center, as opposed to an arbitrary
center found near the parameter. The necessary family incidence
and compact fit must be actual geometric data; no synthetic
path of arbitrary parameter polynomials is introduced. -/
theorem actual_seed_from_connected_named_center_family
    {d n:ℕ}(hd:2≤d){P:Set ℂ}(hP:IsPreconnected P)
    (D:∀x:↥P,AdmissibleSource d (n+1) x)
    (hVGraph:IsOpen {q:↥P × ℂ|q.2∈(D q.1).V})
    (hE:∀x,(D x).E=connectedComponentIn (((criticalIter d x)^[n+1])⁻¹'(D x).V) 0)
    (hVb:∀x,IsBounded (D x).V)(hVf:∀x,IsPreconnected (D x).Vᶜ)
    (hEnd:∀x,criticalOrbit d x (n+1)∈(D x).E)
    (a x:↥P)(ha:IsCenter d a (n+1)){σ:ℂ}
    (hA:(scalePolynomial d n σ).eval (x:ℂ)≠0)(hc:‖(x:ℂ)‖<4)
    {G:ℂ→ℂ}{K U:Set ℂ}(X:ModelChart G K U){Uplus:Set ℂ}{L:ℝ}
    (hV:(D x).V⊆ball (0:ℂ) 8)
    (hCap:‖(scalePolynomial d n σ).eval (x:ℂ)‖*Metric.diam (D x).V<L/2)
    (hNear:X.nr d (n+1) (coeffScale d n σ) x<X.R)
    (hUp:∀z∈closure Uplus,z/(scalePolynomial d n σ).eval (x:ℂ)∈(D x).E)
    (hQ:∀z∈closure X.Q,z/(scalePolynomial d n σ).eval (x:ℂ)∈(D x).E)
    (hT:∀z∈closure X.W,z/(scalePolynomial d n σ).eval (x:ℂ)∈(D x).E)
    (hChartEnd:(scalePolynomial d n σ).eval (x:ℂ)*criticalOrbit d x (n+1)∈X.Q):
    (x:ℂ)∈X.openClass d (n+1) (coeffScale d n σ) L Uplus a:=by
  have hL:=actual_admissible_family_linked_from_center hd hP D hVGraph hE hVb hVf hEnd a ha.periodic.2 x
  exact actual_chart_seed_from_admissible_source hd hA hc X (D x) (hE x) (hVb x) (hVf x)
    hL hV hCap hNear hUp hQ hT hChartEnd

end GeneralMultibrot.ActualPrimitiveChartSeedFromLinkedFamily
