/- The actual parent-center reference path from a physical NF profile
bound. Recharts to ANY B chosen by the genuine B--E transport. -/
module
public import GeneralMultibrot.ActualNFPhaseZeroPassage
public import GeneralMultibrot.ActualNFProfileExistence
public import GeneralMultibrot.SatelliteActualReversePair
public import GeneralMultibrot.ActualMainCenterStart
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real unitInterval
open GeneralMultibrot.UnboundedActualDelayChain GeneralMultibrot.UnboundedActualCenterFrame
open GeneralMultibrot.UnboundedActualCenterCuspFamily GeneralMultibrot.UnboundedCenterIntegerIndex
open GeneralMultibrot.UnboundedActualRayPairEnd GeneralMultibrot.UnboundedActualPairPath
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedNonfixedPairs
open GeneralMultibrot.CenterContactDynamics GeneralMultibrot.FatouComponentCover GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterBasinChart
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLogRayDepth GeneralMultibrot.ActualMovingDepthFamily
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.SatelliteActualReversePair GeneralMultibrot.SatelliteReversePhysicalLength
open GeneralMultibrot.SatelliteActualReferencePath
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 2400000
variable [Deg:CuspDegree]

lemma actual_profile_idx0 {C:ℝ}{Q p:ℕ}{c:ℂ}(P:ActualNFProfile C Q p c):idx P.F.n 0=0:=by simp [idx]

lemma actual_center_mark_prefix_eq {d p:ℕ}{c:ℂ}(hc:IsCenter d c p):
    centerMarks d c=cycleMarkSet d c 0 p:=by
  rw [centerMarks_eq hc]
  ext z
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨⟨j,hj⟩,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j,j.2,rfl⟩

lemma actual_center_prefix_eq_cycle {d p:ℕ}{c:ℂ}:criticalPrefixSet d c p=cycleMarkSet d c 0 p:=rfl

theorem actual_parent_physical_short_from_bound {C:ℝ}{Q p:ℕ}{a:ℂ}
    (P:ActualNFProfile C Q p a){α θ s K:ℝ}(hs:0≤s)(hK:0≤K)
    (hPair:Pair Deg.d P.F.n Deg.hd a P.G 0 α θ)(hNF:NF Deg.d α)
    (hα:α∈Ioo (-(1/2):ℝ) (1/2))
    (hBound:ActualNFBound C Q p a (s/P.F.n) K):
    ParentPhysicalShort Deg.d Deg.hd p a θ s ((A0+8)*Real.exp (2*(K+1))):=by
  have h0:=actual_profile_idx0 P
  have hn:=P.F.n_pos
  have hM:a∈multibrotSet Deg.d:=(GeneralMultibrot.CenterDynamicalLC.center_finite_interiority Deg.hd P.hc).2.2
  have hQ:Univ (centerMarks Deg.d a)ᶜ (P.F.P 0):=P.hS ▸ P.F.P_univ 0
  have hT:=P.hT 0
  rw [h0] at hT
  obtain ⟨L,hL⟩:=actual_pair_end Deg.hd P.hc P.G hQ hT.A_maps hT.A_eq hPair.lands
  have hLen:=hBound P 0 α θ L hα (by rwa [h0]) hNF hL
  have hLen':PairLen Deg.d P.F.n a P.G (P.F.P 0) (P.T 0).A α L s K:=by
    rwa [mul_div_cancel₀ _ (by exact_mod_cast hn.ne')] at hLen
  have hContact:=P.hContact 0
  rw [h0] at hContact
  obtain ⟨hcl,i,hi,hne,hcl'⟩:=hContact
  have hI : 0 < i := by
    by_contra! h
    have hi0:i=0:=by omega
    exact hne (by rw [hi0])
  have ht:∃ i:ℕ,0 < i ∧ i < P.F.n ∧(closure (fatouComponent Deg.d a 0)∩closure (fatouComponent Deg.d a (orbitPoint Deg.d a 0 i))).Nonempty:=by
    refine ⟨i,hI,hi,P.F.P 0 0,?_⟩
    change P.F.P 0 0∈closure (fatouComponent Deg.d a 0)∧_
    exact ⟨by simpa [phaseFatou] using hcl, hcl'⟩
  obtain ⟨R,hR,hRlog⟩:=actual_reference_ray_exists Deg.hd hM hPair.lands s
  have hShort:=actual_reverse_pair_short Deg.hd P.hc P.G ht hQ hT.A_cont hT.A_maps hT.A_eq hL R hR hK hLen'
  intro B
  obtain ⟨BG,hBG⟩:=P.G.chart 0 hn.le
  have hChart:=actual_phase_jordan P.G hn
  have hB:BijOn (P.G.H 0) (ball 0 1) (fatouComponent Deg.d a 0):=by rw [hBG];simpa [orbitPoint] using BG.bijInner
  have hB0:P.G.H 0 0=0:=by rw [hBG,BG.base];simp [orbitPoint]
  have hD:BijOn B.Ψ (ball 0 1) (fatouComponent Deg.d a 0):=B.ψbij.congr B.eqOpen.symm
  have hD0:B.Ψ 0=0:=(B.eqOpen (mem_ball_self one_pos)).trans B.ψ0
  obtain ⟨u,hu,R',hR',hS⟩:=actual_reference_radial_transfer hChart B.jordan hB hD (hB0.trans hD0.symm)
    (norm_phaseAngle α) R hShort
  have hParentMarks:centerMarks Deg.d a=cycleMarkSet Deg.d a 0 p:=by rw [←P.n_eq,actual_center_mark_prefix_eq P.hc]
  rw [hParentMarks] at hS
  refine ⟨u,hu,dynamicalDepthPoint Deg.d Deg.hd a θ s,R',fun t ht=>(hR' t).trans (hRlog t ht),?_,hS⟩
  intro t hMe
  have he:=hR' t
  have hMe':R t∈centerMarks Deg.d a:=by rwa [←hParentMarks,he] at hMe
  obtain ⟨i,hi⟩:=hMe'
  have hI0:(0:ℂ)∈interior (filledJuliaSet Deg.d a):=by
    simpa [orbitPoint] using center_orbit_interior Deg.hd hn P.hc.periodic.2 0
  have hInt:R t∈interior (filledJuliaSet Deg.d a):=hi ▸ criticalOrbit_interior_iter Deg.hd hI0 i
  rcases eq_or_lt_of_le t.2.1 with h0|hpos
  · have heq:t=0:=Subtype.ext h0.symm
    subst t
    rw [R.source] at hInt
    have hBd: P.G.H 0 (phaseAngle α)∈frontier (fatouComponent Deg.d a 0):=by
      have h := actual_center_phase_unit_boundary Deg.hd P.hc P.G hn (norm_phaseAngle α)
      simpa [orbitPoint] using h.1
    exact TauCeti.frontier_connectedComponentIn_subset_compl isOpen_interior 0 hBd hInt
  · rw [hRlog _ hpos] at hInt
    have hposR:0<(Deg.d:ℝ)^(-s)*t:=mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<Deg.d by have := Deg.hd;omega)) _) hpos
    rw [←actual_rayPt_logRay Deg.hd (norm_phaseAngle θ)] at hInt
    exact ray_not_mem_filledJulia Deg.hd (globalChart Deg.d Deg.hd) hM (norm_phaseAngle θ) hposR (interior_subset hInt)

theorem actual_parent_physical_short_main {d:ℕ}(hd:2≤d){a:ℂ}(hc:IsCenter d a 1)
    {θ s:ℝ}(hs:0≤s):ParentPhysicalShort d hd 1 a θ s 12:=by
  have ha:a=0:=by
    have h:=hc.periodic.2
    simpa [criticalOrbit,orbitPoint,criticalIter,zero_pow (show d≠0 by omega)] using h
  subst a
  intro B
  obtain ⟨u,hu,R,hR,hAvoid,hS⟩:=actual_zero_center_start hd B (norm_phaseAngle θ)
    (h:= (d:ℝ)^(-s)) (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<d by omega)) _)
    (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1≤d by omega)) (by linarith))
  exact ⟨u,hu,_,R,hR,hAvoid,hS⟩

end GeneralMultibrot.ActualMotionQuasisymmetry
