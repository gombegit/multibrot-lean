/- Global QC extensions of actual local conformal disk exhaustions,
with exact analytic collars in the already-defined region.
The selected finite source holes have disjoint compact closures
and cover every missing point; each outer collar lies outside all. -/
module
public import GeneralMultibrot.ActualAKLSFinitePhysicalHoles
public import GeneralMultibrot.ActualAKLSFinitePhaseComparisons
public import GeneralMultibrot.ActualAKLSContactContourNesting

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualAKLSFinitePhaseComparisons
open GeneralMultibrot.ActualAKLSFinitePhysicalHoles GeneralMultibrot.ActualAKLSAnalyticAnnularContour
open GeneralMultibrot.ActualAKLSContactContourNesting
open TauCeti
namespace GeneralMultibrot.ActualAKLSPhysicalHoleCharts
set_option maxHeartbeats 5000000

structure HoleChart (C O:Set ℂ) where
  A : ℂ≃ₜℂ
  βA : NoWanderingDomains.BeltramiCoeff
  hA : NoWanderingDomains.IsQCAnalytic (A:ℂ→ℂ) βA
  V : Set ℂ
  hV : ∃z∈Oᶜ,V=connectedComponentIn Cᶜ z
  hClosed : closedDisk A⊆V
  hContains : Oᶜ∩V⊆disk A
  h : ℝ
  hpos : 0<h
  hAnalytic : DifferentiableOn ℂ A (annularBand h)
  hCollar : MapsTo A (annularBand h) (V∩O)

theorem actual_hole_chart {C O:Set ℂ}(P:PhysicalHole C O):
    ∃Q:HoleChart C O,Q.V=P.V:=by
  let r:=P.r
  let h:=P.h
  let R:ℝ:=(1+r⁻¹)/2
  have hr:0<r:=P.rpos
  have hr1:r<1:=P.rlt
  have hR:1<R:=by dsimp [R];linarith [(one_lt_inv₀ hr).2 hr1]
  have hrR:r*R<1:=by dsimp [R];field_simp [hr.ne'];linarith
  let W:=ball (0:ℂ) (1/r)
  have hWr:R<1/r:=(lt_div_iff₀ hr).2 (by simpa [mul_comm] using hrR)
  have hWsub:closedBall (0:ℂ) R⊆W:=closedBall_subset_ball hWr
  let g:ℂ→ℂ:=fun w=>P.D.φ ((r:ℂ)*w)
  have hr0:(r:ℂ)≠0:=ofReal_ne_zero.2 hr.ne'
  have hScale:MapsTo (fun w:ℂ=>(r:ℂ)*w) W (ball (0:ℂ) 1):=by
    intro z hz
    apply mem_ball_zero_iff.2
    rw [norm_mul,norm_real,Real.norm_of_nonneg hr.le]
    exact (mul_comm r ‖z‖ ▸ (lt_div_iff₀ hr).1 (mem_ball_zero_iff.1 hz))
  have hG:DifferentiableOn ℂ g W:=P.D.φd.comp (by fun_prop) hScale
  have hGi:InjOn g W:=P.D.φb.injOn.comp (fun z _ w _ he=>mul_left_cancel₀ hr0 he) hScale
  obtain ⟨A₀,βA,hA,W',hW',hK',hWW,hEq⟩:=actual_globalize_compact_univalent
    isOpen_ball ((convex_ball (0:ℂ) (1/r)).isSimplyConnected ⟨0,mem_ball_self (one_div_pos.2 hr)⟩)
      isBounded_ball (isCompact_closedBall _ R) ⟨0,mem_closedBall_self (by linarith)⟩ hWsub hG hGi
  let A:=hA.1.1.homeomorph A₀
  have hA':NoWanderingDomains.IsQCAnalytic A βA:=hA
  have hAG(w:ℂ)(hw:w∈closedBall (0:ℂ) R):A w=g w:=hEq (hK' hw)
  have hDisk:disk A=P.D.φ '' ball (0:ℂ) r:=by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      rw [hAG _ (closedBall_subset_closedBall hR.le (ball_subset_closedBall hw))]
      exact ⟨(r:ℂ)*w,mem_ball_zero_iff.2 (by rw [norm_mul,norm_real,Real.norm_of_nonneg hr.le];exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hw) hr).trans_eq (mul_one _)),rfl⟩
    · rintro ⟨w,hw,rfl⟩
      let z:=w/(r:ℂ)
      have hz:z∈ball (0:ℂ) 1:=by
        apply mem_ball_zero_iff.2
        dsimp [z];rw [norm_div,norm_real,Real.norm_of_nonneg hr.le,div_lt_one hr]
        exact mem_ball_zero_iff.1 hw
      refine ⟨z,hz,?_⟩
      rw [hAG _ (closedBall_subset_closedBall hR.le (ball_subset_closedBall hz))]
      change P.D.φ ((r:ℂ)*(w/(r:ℂ)))=P.D.φ w
      rw [mul_comm,div_mul_cancel₀ _ hr0]
  have hClosed:closedDisk A⊆P.V:=by
    rintro _ ⟨w,hw,rfl⟩
    have hWR:w∈closedBall (0:ℂ) R:=closedBall_subset_closedBall hR.le hw
    rw [hAG _ hWR]
    exact P.D.φb.mapsTo (hScale (hWsub hWR))
  have hContains:Oᶜ∩P.V⊆disk A:=by rw [hDisk];exact P.contained
  have hCont:Continuous (fun t:ℝ=>Real.exp (2*Real.pi*t)):=by fun_prop
  have hNear:∀ᶠ t in 𝓝 (0:ℝ),Real.exp (2*Real.pi*t)<R:=hCont.continuousAt.eventually
    (Iio_mem_nhds (by simpa using hR))
  obtain ⟨s,hs,hS⟩:=Metric.mem_nhds_iff.1 hNear
  let ε:=min s h/2
  have hε:0<ε:=half_pos (lt_min hs P.hpos)
  have hεs:ε<s:=by dsimp [ε];linarith [min_le_left s h]
  have hεh:ε≤h:=by dsimp [ε];linarith [min_le_right s h,P.hpos]
  have hExp:Real.exp (2*Real.pi*ε)<R:=hS (by rw [mem_ball_zero_iff,Real.norm_of_nonneg hε.le];exact hεs)
  have hBand:annularBand ε⊆closedBall (0:ℂ) R:=fun w hw=>mem_closedBall_zero_iff.2 (hw.2.trans hExp).le
  have hBandW:annularBand ε⊆W' :=hBand.trans hK'
  have hBandH:annularBand ε⊆annularBand h:=by
    intro w hw
    exact ⟨(Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (neg_le_neg hεh) Real.two_pi_pos.le)).trans_lt hw.1,
      hw.2.trans_le (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hεh Real.two_pi_pos.le))⟩
  have hAd:DifferentiableOn ℂ A (annularBand ε):=(hG.mono (hBand.trans hWsub)).congr
    (fun w hw=>hAG w (hBand hw))
  have hCollar:MapsTo A (annularBand ε) (P.V∩O):=by
    intro w hw
    rw [hAG w (hBand hw)]
    have he:=P.collar w (hBandH hw)
    exact ⟨P.D.φb.mapsTo he.1,he.2⟩
  exact ⟨⟨A,βA,hA',P.V,⟨P.z,P.hz,P.hV⟩,hClosed,hContains,ε,hε,hAd,hCollar⟩,rfl⟩

theorem actual_finite_physical_hole_charts {C O:Set ℂ}
    (hC:IsCompact C)(hConn:IsConnected C)(hO:IsOpen O)(hCO:C⊆O)
    (hMiss:IsCompact Oᶜ)(hHull:Oᶜ⊆filledHull C):
    ∃(m:ℕ)(P:Fin m→HoleChart C O),
      (Pairwise fun i j=>Disjoint (P i).V (P j).V)∧
      (Pairwise fun i j=>Disjoint (closedDisk (P i).A) (closedDisk (P j).A))∧
      Oᶜ⊆⋃i,disk (P i).A∧
      ∀i w,w∈annularBand (P i).h→1<‖w‖→
        (P i).A w∈(⋃j,closedDisk (P j).A)ᶜ:=by
  classical
  obtain ⟨S,hS,hCov,hDis⟩:=actual_finite_missing_components hC.isClosed hCO hMiss
  let ι:=↥S
  let m:=S.card
  let e:Fin m≃ι:=Finset.equivFin S |>.symm
  have hEx(i:Fin m):∃P:HoleChart C O,P.V=(e i: Set ℂ):=by
    obtain ⟨z,hz,he⟩:=hS _ (e i).2
    obtain ⟨P,hPV⟩:=actual_one_physical_hole hC hConn hO hCO hMiss hHull hz
    obtain ⟨Q,hQ⟩:=actual_hole_chart P
    -- physical component depends on the chosen source. Match the
    -- witness through the source point retained by the construction.
    exact ⟨Q,hQ.trans (hPV.trans he.symm)⟩
  choose P hP using hEx
  have hPair:Pairwise (fun i j=>Disjoint (P i).V (P j).V):=by
    intro i j hij
    rw [hP i,hP j]
    exact hDis _ (e i).2 _ (e j).2 (fun he=>hij (e.injective (Subtype.ext he)))
  refine ⟨m,P,hPair,?_,?_,?_⟩
  · intro i j hij
    exact (hPair hij).mono (P i).hClosed (P j).hClosed
  · intro z hz
    obtain ⟨U,hU⟩:=mem_iUnion.1 (hCov hz)
    obtain ⟨hUS,hzU⟩:=mem_iUnion.1 hU
    let i:=e.symm ⟨U,hUS⟩
    exact mem_iUnion.2 ⟨i,(P i).hContains ⟨hz,by rw [hP i];simpa [i] using hzU⟩⟩
  · intro i w hw hw1
    have hV: (P i).A w∈(P i).V:=((P i).hCollar hw).1
    intro hC'
    obtain ⟨j,hj⟩:=mem_iUnion.1 hC'
    by_cases he:i=j
    · subst j
      obtain ⟨z,hz,he⟩:=hj
      have he':z=w:=(P i).A.injective he
      exact hw1.not_ge (mem_closedBall_zero_iff.1 (he' ▸ hz))
    · exact disjoint_left.1 (hPair he) hV ((P j).hClosed hj)

end GeneralMultibrot.ActualAKLSPhysicalHoleCharts
