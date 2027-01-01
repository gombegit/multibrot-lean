/- Actual marked parent/child round-path data without an assumed
closing winding or assumed child pin. The quantitative constants
are fixed outside the actual physical choice. -/
module
public import GeneralMultibrot.ActualPhysicalRoundCycleFromPathLimits
public import GeneralMultibrot.ActualChildRoundCommonLog
public import GeneralMultibrot.ActualFullBandRoundClosing
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualRayStripPullback
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3800000

structure MarkedRoundPathData (d q:ℕ)(m H C Cmove:ℝ) where
  h:ℕ→ℝ
  hLo:∀i≤q,m≤h i
  hHi:∀i≤q,h i≤H
  hCyc:h q=h 0
  A:ℕ→ℂ→ℂ
  B:ℕ→ℂ→ℂ
  EA:∀i≤q,EmbeddedMarkedStrip (h i) H (A i)
  EB:∀i≤q,EmbeddedMarkedStrip (h i) H (B i)
  x:ℕ→ℂ
  y:ℕ→ℂ
  hx:∀i≤q,(x i).im=h i/2
  hy:∀i≤q,(y i).im=h i/2
  hAx:∀i≤q,dd 0 (A i (x i))≤C
  hBy:∀i≤q,dd 0 (B i (y i))≤C
  e:ℕ→ℕ
  he:∀i<q,0<e i
  hed:∀i<q,e i≤d
  hCrit:∃i<q,2≤e i
  Φ:ℕ→ℂ→ℂ
  G:ℕ→ℂ→ℂ
  G':ℕ→ℂ→ℂ
  hG:∀i<q,DifferentiableOn ℂ (G i) (ball 0 1)∧MapsTo (G i) (ball 0 1) (ball 0 1)∧dd 0 (G i 0)≤Cmove
  hG':∀i<q,DifferentiableOn ℂ (G' i) (ball 0 1)∧MapsTo (G' i) (ball 0 1) (ball 0 1)∧G' i 0=0
  hΦ:∀i<q,DifferentiableOn ℂ (Φ i) (S (h i))∧MapsTo (Φ i) (S (h i)) (S (h (i+1)))∧
    ∀z∈S (h i),Φ i (z+(e i:ℂ))=Φ i z+1
  hEqA:∀i<q,∀z∈S (h i),A (i+1) (Φ i z)=G i (A i z)
  F:ℂ→ℂ
  R:ℂ→ℂ
  Rchild:ℕ→ℂ→ℂ
  hFd:Differentiable ℂ F
  hRchild:∀i≤q,DifferentiableOn ℂ (Rchild i) (ball 0 1)∧
    ∀u∈ball (0:ℂ) 1,deriv (Rchild i) u≠0
  hParent:∀i<q,∀u∈ball (0:ℂ) 1,F (R (G i u))=R u
  hCross:∀i<q,∀u∈ball (0:ℂ) 1,F (Rchild (i+1) (G' i u))=Rchild i u
  hRel:∀i≤q,∀z∈S (h i),R (A i z)=Rchild i (B i z)
  γ:ℕ→ℝ→ℂ
  hγ:∀i≤q,∀ᶠ t in 𝓝[>] (0:ℝ),γ i t∈S (h i)
  hγStep:∀i<q,∀ᶠ t in 𝓝[>] (0:ℝ),γ (i+1) t=Φ i (γ i t)
  hEnd:∀i≤q,Tendsto (fun t=>B i (γ i t)) (𝓝[>] (0:ℝ)) (𝓝 0)
  hAclose:∀z∈S (h 0),A q z=A 0 z

theorem actual_round_path_data_common_middle {d bound:ℕ}{m H C Cmove δ:ℝ}
    (hd:2≤d)(hm:0<m)(hH:0<H)(hC:0≤C)(hMove:0≤Cmove)(hδ:0<δ):
    ∃E:ℝ,0≤E∧∀{q:ℕ}(hq:0<q)(hqb:q≤bound)(W:MarkedRoundPathData d q m H C Cmove)
      {c a:ℂ}(hc:c∈multibrotSet d){Y Kphys:Set ℂ}
      (B:FilledEnd Y Kphys)(ha:a∈Kphys)(haJ:a∈filledJuliaSet d c)
      {b:ℂ}(D:DiskCoordinates B.D b)(Q:RingCoordinates (ball (0:ℂ) 1) (D.ψ '' B.C))
      {r:ℕ}{Z:Fin r→Set ℂ}(hZ:∀i,Z i⊆D.ψ '' B.C){j:Fin r}(hBig:δ≤Metric.diam (Z j))
      {p':ℂ→ℂ}(hp':Univ (physicalDomain (ball (0:ℂ) 1) Z) p')(hp'0:p' 0=D.ψ (B.H a))
      {p P:ℂ→ℂ}(L:ActualLiftedEnd p P (W.h 0))
      (hA0:∀z∈S (W.h 0),W.A 0 z=L.T' z)
      {ξ:ℂ→ℂ}(hξd:DifferentiableOn ℂ ξ (S (W.h 0)))(hξm:MapsTo ξ (S (W.h 0)) (S Q.h))
      (hξp:∀z∈S (W.h 0),ξ (z+1)=ξ z+1)
      (hξLow:∀ε>0,∃δ>0,∀z∈S (W.h 0),z.im<δ→(ξ z).im<ε)
      (hPhys:∀z∈S (W.h 0),B.Q (D.φ (Q.P (ξ z)))=W.R (L.T' z))
      {α β θ₀ θ₁:ℝ}(hSpan:β<α+1)(hθ₀:θ₀∈Icc α β)(hθ₁:θ₁∈Icc α β)
      {u:ℝ×ℝ→ℂ}(huc:ContinuousOn u (Icc α β×ˢIoo 0 1))
      (hum:MapsTo u (Icc α β×ˢIoo 0 1) (ball 0 1))
      (hUphys:∀z∈Icc α β×ˢIoo (0:ℝ) 1,W.R (u z)=physicalStrip hd c (z.2,z.1))
      (hLow₀:Tendsto (fun s:ℝ=>(L.T (u (θ₀,s))).im) (𝓝[>]0) (𝓝 0))
      (hLow₁:Tendsto (fun s:ℝ=>(L.T (u (θ₁,s))).im) (𝓝[>]0) (𝓝 0))
      {κ₀ κ₁:ℝ→ℂ}{l₀ l₁:ℂ→ℂ}
      (L₀:OuterAccessLift p' Q.P Q.h κ₀ l₀)(L₁:OuterAccessLift p' Q.P Q.h κ₁ l₁)
      (hB₀:∀z∈S (W.h 0),W.B 0 z=l₀ (ξ z))
      (hBq:∀z∈S (W.h 0),W.B q z=l₁ (ξ z))
      (hEnd₀:Tendsto (fun s:ℝ=>l₀ (ξ (L.T (u (θ₀,s))))) (𝓝[>]0) (𝓝 0))
      (hEnd₁:Tendsto (fun s:ℝ=>l₁ (ξ (L.T (u (θ₁,s))))) (𝓝[>]0) (𝓝 0)),
      ∀i≤q,∃z∈S (W.h i),z.im=W.h i/2∧dd 0 (W.A i z)≤E∧dd 0 (W.B i z)≤E:=by
  let M:=max 0 (2*(Real.log 2+1-Real.log (δ/4))*Real.exp (C+π/m))
  have hM:0≤M:=le_max_left _ _
  obtain ⟨E,hE,hMain⟩:=actual_physical_round_cycle_from_path_limits (d:=d) (bound:=bound)
    hm hH hC hM (by norm_num:0≤(1:ℝ)) hMove
  refine ⟨E,hE,?_⟩
  intro q hq hqb W c a hc Y Kphys B ha haJ b D Q r Z hZ j hBig p' hp' hp'0 p P L hA0 ξ hξd hξm hξp hξLow
    hPhys α β θ₀ θ₁ hSpan hθ₀ hθ₁ u huc hum hUphys hLow₀ hLow₁ κ₀ κ₁ l₀ l₁ L₀ L₁ hB₀ hBq hEnd₀ hEnd₁
  have hK:D.ψ '' B.C⊆ball (0:ℂ) 1:=(image_mono B.CD).trans D.ψb.mapsTo.image_subset
  obtain ⟨y₀,hy₀,N,hNd,hNe,hNbound,hNperiod⟩:=actual_child_round_common_log Q hK hZ hp' hδ hBig
    (show 0≤C+π/m by positivity)
  obtain ⟨z,hz,hSeed⟩:=actual_full_band_round_closing hd hc B ha haJ D Q hp' hp'0 L hξd hξm hξLow hPhys
    hSpan hθ₀ hθ₁ huc hum hUphys hLow₀ hLow₁ L₀ L₁ hEnd₀ hEnd₁ hNd.continuousOn hNe
  have hEq:∀z∈S (W.h 0),exp (N (W.B q z))=exp (N (W.B 0 (z+(0:ℤ)))):=by
    intro z hz
    rw[Int.cast_zero,add_zero,hBq _ hz,hB₀ _ hz,hNe _ (L₁.maps (hξm hz)),hNe _ (L₀.maps (hξm hz)),
      L₁.proj _ (hξm hz),L₀.proj _ (hξm hz)]
  have hStep:∀z∈S (W.h 0),N (W.B 0 (z+1))=N (W.B 0 z)+(-(2*π*I)):=by
    intro z hz
    have h1:z+1∈S (W.h 0):=by simpa only[Int.cast_one] using add_mem hz (1:ℤ)
    rw[hB₀ _ h1,hB₀ _ hz,hNperiod hξd hξm hξp L₀ _ hz]
    ring
  have hCπ:‖(-(2*π*I):ℂ)‖=2*π:=by
    rw[norm_neg,norm_mul,norm_I,mul_one]
    norm_num [norm_mul,Real.norm_of_nonneg Real.pi_pos.le]
  have hSeed':∃z∈S (W.h 0),‖N (W.B q z)-N (W.B 0 (z+(0:ℤ)))‖≤2*π*1:=by
    refine ⟨z,hz,?_⟩
    simpa only[Int.cast_zero,add_zero,hBq _ hz,hB₀ _ hz,mul_one] using hSeed
  exact hMain hq hqb W.h W.hLo W.hHi W.hCyc W.A W.B W.EA W.EB W.x W.y W.hx W.hy W.hAx W.hBy
    W.e W.he W.hed W.hCrit W.Φ W.G W.G' W.hG W.hG' W.hΦ W.hEqA W.F W.R W.Rchild W.hFd W.hRchild
    W.hParent W.hCross W.hRel W.γ W.hγ W.hγStep W.hEnd 0 (by simpa using W.hAclose)
    N hNd hNbound hEq hCπ hStep hSeed'

end GeneralMultibrot.ActualNormalizedFilledEnd
