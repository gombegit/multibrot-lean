/- SOURCE ONLY. Uniform arbitrary-phase bound from the literal pin
square, without requiring that either of its based inverse factors
is surjective. Evaluate the square at 0 and apply Schwarz--Pick to
each self-map of the unit disk. -/
module
public import GeneralMultibrot.ActualB13ActualTuplePinSquares
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000
local notation "𝔻" => ball (0:ℂ) 1

/-- The square implies a bound on the SAME G, not a replacement
lift. The sole use of the square is at the basepoint. -/
theorem actual_pin_square_zero_bound {G₀ D J J' G:ℂ→ℂ}
    (hG₀m:MapsTo G₀ 𝔻 𝔻)(hDm:MapsTo D 𝔻 𝔻)
    (hJd:DifferentiableOn ℂ J 𝔻)(hJm:MapsTo J 𝔻 𝔻)(hJ0:J 0=0)
    (hJ'd:DifferentiableOn ℂ J' 𝔻)(hJ'm:MapsTo J' 𝔻 𝔻)(hJ'0:J' 0=0)
    (hGd:DifferentiableOn ℂ G 𝔻)(hGm:MapsTo G 𝔻 𝔻)
    (hSquare:EqOn (G∘J∘D) (J'∘G₀) 𝔻):
    dd 0 (G 0)≤dd 0 (D 0)+dd 0 (G₀ 0):=by
  have h0:(0:ℂ)∈𝔻:=by simp
  let v:=J (D 0)
  have hv:v∈𝔻:=hJm (hDm h0)
  have he:G v=J' (G₀ 0):=hSquare h0
  have h1:=dd_map hJd hJm (mem_ball1.1 h0) (mem_ball1.1 (hDm h0))
  rw[hJ0] at h1
  have h2:=dd_map hJ'd hJ'm (mem_ball1.1 h0) (mem_ball1.1 (hG₀m h0))
  rw[hJ'0,←he] at h2
  have h3:=dd_map hGd hGm (mem_ball1.1 hv) (mem_ball1.1 h0)
  have h4:=dd_tri (mem_ball1.1 h0) (mem_ball1.1 (hGm hv)) (mem_ball1.1 (hGm h0))
  rw[dd_comm v 0] at h3
  change dd 0 v≤dd 0 (D 0) at h1
  linarith

/-- Uniform in n, i, j for one fixed actual tower and retained
cross. m,H,C,Hlink,C' and finite δ envelope are fixed once before
n; Emax from the B10 common-middle theorem depends on d, b, m,
max(H,Hlink), max(C,C'), δ, NOT on n or the absolute period. -/
theorem actual_B13_retained_bounded_pin_squares {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C Hlink C' Cx:ℝ}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    (hm:0<m)(hH:0<H)(hC:0≤C):
    ∃Emax Cpin:ℝ,0≤Emax∧Cpin=Emax+Emax+2*(max C C')+π*(d:ℝ)/m∧
      ∀n ϑ,ϑ∈landingAngles d hd c (T.cell (n+2)).y→
      ∃R:RetainedActualB10PinTuple X n ϑ Emax,
      let i₀:=b13PinZero T n
      let j₀:=b13PinIndex T n 0
      let k₀:=b13PinZero T (n+1)
      ∃G₀:ℂ→ℂ,DifferentiableOn ℂ G₀ 𝔻∧MapsTo G₀ 𝔻 𝔻∧dd 0 (G₀ 0)≤Emax+Emax∧
        (∀z∈𝔻,(V.W (n+1) k₀).Φ (G₀ z)=(V.W n i₀).Φ z)∧
        EqOn (G₀∘((V.W n i₀).g j₀).T') (R.selected 0 (Nat.zero_le _)).B (S ((V.W n i₀).childH j₀))∧
        Tendsto (fun t=>G₀ (R.returned (R.β,t))) (𝓝[>] (0:ℝ)) (𝓝 0)∧
        ∀(i:Fin (T.p n))(j:Fin (T.q n)),∃J J' G:ℂ→ℂ,
          DifferentiableOn ℂ J 𝔻∧MapsTo J 𝔻 𝔻∧J 0=0∧
          DifferentiableOn ℂ J' 𝔻∧MapsTo J' 𝔻 𝔻∧J' 0=0∧
          DifferentiableOn ℂ G 𝔻∧MapsTo G 𝔻 𝔻∧dd 0 (G 0)≤Cpin∧
          (∀z∈𝔻,(V.W (n+1) (T.child n i j)).Φ (G z)=(V.W n i).Φ z)∧
          EqOn (G∘J∘R.D) (J'∘G₀) 𝔻:=by
  obtain ⟨Emax,hE,hRound⟩:=actual_retained_B10_pin_tuple X hm hH hC
  refine ⟨Emax,Emax+Emax+2*(max C C')+π*(d:ℝ)/m,hE,rfl,?_⟩
  intro n ϑ hϑ
  obtain ⟨R⟩:=hRound n ϑ hϑ
  obtain ⟨G₀,hG₀d,hG₀m,hG₀N,hPhys,hGerm,hLow,hAll⟩:=actual_B13_squares_of_retained_tuple X R
  refine ⟨R,G₀,hG₀d,hG₀m,hG₀N,hPhys,hGerm,hLow,?_⟩
  intro i j
  obtain ⟨J,J',G,hJd,hJm,hJ0,hJ'd,hJ'm,hJ'0,hGd,hGm,hGPhys,hSquare⟩:=hAll i j
  have hGnear:=actual_pin_square_zero_bound hG₀m R.Dmaps hJd hJm hJ0 hJ'd hJ'm hJ'0 hGd hGm hSquare
  exact ⟨J,J',G,hJd,hJm,hJ0,hJ'd,hJ'm,hJ'0,hGd,hGm,by linarith [R.Dnear],hGPhys,hSquare⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
