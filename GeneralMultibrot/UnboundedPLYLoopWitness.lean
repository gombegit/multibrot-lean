/- Explicit actual marked-loop input for the ordinary-record bootstrap.
Its fields are geometric data about the original unicritical family,
not the desired multiplier bound. -/
module
public import GeneralMultibrot.UnboundedPLYActualValueLoop
public import GeneralMultibrot.UnboundedOrdinaryCopyTransfer

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ENNReal
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.UnboundedPLYExterior
open GeneralMultibrot.UnboundedPLYActualAnnulus GeneralMultibrot.UnboundedPLYLoopMetric
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.UnboundedPLYActualRays
open GeneralMultibrot.UnboundedPLYActualValuePhase GeneralMultibrot.UnboundedPLYActualValueLoop
open GeneralMultibrot.UnboundedOrdinaryCopyTransfer GeneralMultibrot.UnboundedOffOneActualChart
open GeneralMultibrot.UnboundedGlobalCollar
namespace GeneralMultibrot.UnboundedPLYLoopWitness
set_option maxHeartbeats 1500000

def ActualLoopWitness (d:ℕ) (hd:2≤d) (n m p:ℕ) (a:ℤ) (c μ:ℂ) (ℓ:ℝ) : Prop :=
  0<n ∧ 0<m ∧ 0<p ∧ 0<ℓ ∧ IsCoprime a (p:ℤ) ∧
  ∃ L:LittleReturn d c n,
    L.U=connectedComponentIn (((criticalIter d c)^[n])⁻¹' L.V) 0 ∧
    IsPreconnected L.V ∧ Bornology.IsBounded L.V ∧ IsPreconnected L.Vᶜ ∧
    (∀ z∈L.U,∀ i:ℕ,0 < i → i < n → (criticalIter d c)^[i] z≠0) ∧
    (0:ℂ)∈littleFill L ∧
    (∀ i<n,∀ j<n,i≠j→∀ z∈((criticalIter d c)^[i] '' littleFill L)∩((criticalIter d c)^[j] '' littleFill L),
       (criticalIter d c)^[n] z=z ∧ 1<‖deriv ((criticalIter d c)^[n]) z‖) ∧
    ∃ φ Θ:ℂ→ℂ,Ext (criticalIter d c '' littleFill L) φ Θ ∧
      ∃ γ:ℝ→ℂ,PwSmooth γ ∧ MarkedLoop (criticalIter d c '' littleFill L∪otherCriticalValues d c n)ᶜ φ γ ∧
      len (criticalIter d c '' littleFill L∪otherCriticalValues d c n)ᶜ γ≤ENNReal.ofReal ℓ ∧
      ∃ z:ℂ,z∈criticalIter d c '' littleFill L ∧ orbitPoint d c z (n*m)=z ∧
        cycleMultiplier d c z (n*m)=μ ∧ 1<‖μ‖ ∧
        ∃ θ:ℤ→ℝ,Angles d (n*m) p a θ ∧ ∀ j,θ j∈landingAngles d hd c z

/-- A degree-only nonnegative multiplier constant; the factor 2π
absorbs the weaker but fully checked annulus width normalization. -/
def PLYconstant (d:ℕ):ℝ:=4*π*(Real.log d+4*π*(1+d))

lemma PLYconstant_nonneg {d:ℕ} (hd:2≤d):0≤PLYconstant d:=by
  unfold PLYconstant
  have hdR:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
  positivity [Real.log_nonneg hdR]

theorem ActualLoopWitness.bound {d n m p:ℕ} {hd:2≤d} {a:ℤ} {c μ:ℂ} {ℓ:ℝ}
    (h:ActualLoopWitness d hd n m p a c μ ℓ):
    ‖μ-exp (2*π*I*(a/p))‖≤Real.exp (PLYconstant d*m*(1+ℓ)/p)-1:=by
  obtain ⟨hn,hm,hp,hℓ,hcop,L,hU,hVc,hVb,hVf,hSkip,h0,hTouch,φ,Θ,X,γ,hγ,hMark,hLen,z,hzK,hz,hμ,hRep,θ,hθ,hLand⟩:=h
  have hRep':1<‖cycleMultiplier d c z (n*m)‖:=hμ ▸ hRep
  have h:=actual_critical_value_PLY_from_loop hd hn hm L hU hVc hVb hVf hSkip h0 hTouch X hℓ hγ hMark hLen hzK hz hRep' hp hcop hθ hLand
  rw [hμ] at h
  refine h.trans (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1)
  have hdR:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
  have hC:0≤Real.log (d:ℝ)+4*π*(1+d):=by positivity [Real.log_nonneg hdR]
  unfold PLYconstant
  have he:1+2*π*ℓ≤2*π*(1+ℓ):=by nlinarith [Real.pi_gt_three]
  calc 2*(Real.log d+4*π*(1+d))*m*(1+2*π*ℓ)/p
      ≤2*(Real.log d+4*π*(1+d))*m*(2*π*(1+ℓ))/p:=by gcongr
    _=4*π*(Real.log d+4*π*(1+d))*m*(1+ℓ)/p:=by ring

/-- Full ordinary record-case actual parameter copy contraction from the
explicit physical marked-loop witnesses, on the actual local chart root
component only. In particular this is not a bound on the component alone. -/
theorem actual_regular_copy_shrink_from_loop_witnesses {d:ℕ} (hd:2≤d)
    {A t α θ:ℝ} (hA:0≤A) (ht:0<t) (hα:0≤α) (hθ:0≤θ) (hexp:α+θ<3/4) :
    let β:=1-α-θ
    ∃ p₀:ℕ,1≤p₀ ∧ ∀ p:ℕ,p₀≤p→∀ a:ℤ,∀ N:Set ℂ,IsCompact N→IsPreconnected N→
      ∀ P:ℂ→ℂ,∀ ξ:ℂ,ξ=exp (2*π*I*(a/p))→P ξ∈N→∀ s M:ℝ,0≤s→0≤M→
      DifferentiableOn ℂ P (ball ξ t)→InjOn P (closedBall ξ t)→
      (∀ w∈closedBall ξ t,‖deriv P w‖≤M*s)→
      (∀ w∈closedBall ξ ((p:ℝ)^(-(1/4:ℝ))/2),
        P w∈connectedComponentIn (N∩P '' closedBall ξ ((p:ℝ)^(-(1/4:ℝ))/2)) (P ξ)→w≠ξ→
        ∃ n m:ℕ,∃ ℓ:ℝ,(m:ℝ)≤(p:ℝ)^θ∧ℓ≤A*(p:ℝ)^α∧ActualLoopWitness d hd n m p a (P w) w ℓ)→
      N⊆P '' closedBall ξ (2*PLYconstant d*(1+A)*(p:ℝ)^(-β)) ∧
      (∀ x∈N,∀ y∈N,‖x-y‖≤4*M*s*PLYconstant d*(1+A)*(p:ℝ)^(-β)):=by
  intro β
  obtain ⟨p₀,hp₀,hT⟩:=ordinary_copy_transfer (PLYconstant_nonneg hd) hA ht hα hθ hexp
  refine ⟨p₀,hp₀,?_⟩
  intro p hp a N hN hConn P ξ hξ ha s M hs hM hP hInj hDer hLoops
  apply hT p hp N hN hConn P ξ ha s M hs hM hP hInj hDer
  intro w hw hc hne
  obtain ⟨n,m,ℓ,hm,hℓ,hW⟩:=hLoops w hw hc hne
  exact ⟨(m:ℝ),ℓ,by positivity,hm,hℓ,hξ.symm ▸ hW.bound⟩

end GeneralMultibrot.UnboundedPLYLoopWitness
