/- The actual contour comparison germ is holomorphic and descends
to the canonical Böttcher germ along a literal common physical
low ray. No assumptions on analyticity on the filled Julia set. -/
module
public import GeneralMultibrot.ActualAKLSContactAnalyticRayGerm
public import GeneralMultibrot.ActualAKLSContactQuotientSew
public import GeneralMultibrot.ActualAKLSFiniteEquivariantQuotientSewCollars

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.UnboundedPLYLin
open GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.ActualAKLSContactGapAssignment GeneralMultibrot.ActualAKLSPhysicalAccessContour
open GeneralMultibrot.ActualAKLSContactQuotientSew GeneralMultibrot.ActualAKLSAnalyticAnnularContour
open GeneralMultibrot.ActualAKLSContactQuotientGeometry GeneralMultibrot.ActualAKLSHomotheticLogLift
open GeneralMultibrot.ActualAKLSLogCollarCalibration
open GeneralMultibrot.ActualAKLSReverseMultiplierQuotient GeneralMultibrot.ActualAKLSPhysicalDescendedMatches
open GeneralMultibrot.ActualAKLSContactAnalyticRayGerm
namespace GeneralMultibrot.ActualAKLSAnalyticContourGermDescent
set_option maxHeartbeats 4500000

variable {d:ℕ}{hd:2≤d}{a b x y:ℂ}{n q:ℕ}
  {Ca:ContactCoordinate d hd a x n}{Cb:ContactCoordinate d hd b y n}

lemma actual_rayContour_analytic {c z:ℂ}{C:ContactCoordinate d hd c z n}(A:RayContour C)
    {w:ℂ}(hw:w∈sphere (0:ℂ) 1):AnalyticAt ℂ A.F w:=by
  let h:=min A.h A.h₀
  have hh:0<h:=lt_min A.hpos A.h₀pos
  have hSub(r s:ℝ)(hrs:r≤s):annularBand r⊆annularBand s:=by
    intro p hp
    exact ⟨(Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (neg_le_neg hrs) Real.two_pi_pos.le)).trans_lt hp.1,
      hp.2.trans_le (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hrs Real.two_pi_pos.le))⟩
  have hD:DifferentiableOn ℂ A.F (annularBand h):=by
    apply ((A.Qd.mono (hSub h A.h (min_le_left _ _))).const_mul (transverse C.v^A.shift)).congr
    intro p hp
    exact A.Fcal _ (hSub h A.h₀ (min_le_right _ _) hp)
  have hwN:‖w‖=1:=mem_sphere_zero_iff_norm.1 hw
  have hW:w∈annularBand h:=by
    change _<‖w‖∧‖w‖<_
    rw [hwN]
    exact ⟨Real.exp_lt_one_iff.2 (mul_neg_of_pos_of_neg Real.two_pi_pos (neg_lt_zero.2 hh)),
      Real.one_lt_exp_iff.2 (mul_pos Real.two_pi_pos hh)⟩
  exact hD.analyticOnNhd (annularBand_open h) _ hW

theorem actual_literal_contour_match_analytic (A:RayContour Ca)(B:RayContour Cb)
    {G:ℂ→ℂ}{U:Set ℂ}(hU:IsOpen U)(hUS:sphere (0:ℂ) 1⊆U)
    (hEq:∀w∈U,G (A.F w)=B.F w){ζ:ℂ}(hζ:ζ∈sphere (0:ℂ) 1):
    AnalyticAt ℂ G (A.F ζ):=by
  have hA:=actual_rayContour_analytic A hζ
  have hB:=actual_rayContour_analytic B hζ
  obtain ⟨ε,hε,hVA⟩:=hA.exists_ball_analyticOnNhd
  have hDer:deriv A.F ζ≠0:=TauCeti.deriv_ne_zero_of_injOn hVA.differentiableOn isOpen_ball A.F.injective.injOn (mem_ball_self hε)
  obtain ⟨f,hf,hf0,_,_,hfR⟩:=exists_local_inverse hA rfl hA.differentiableAt.hasDerivAt hDer
  have hC:AnalyticAt ℂ (B.F∘f) (A.F ζ):=by rw [←hf0] at hB;exact hB.comp hf
  apply hC.congr
  have hNear:∀ᶠ w in 𝓝 (A.F ζ),f w∈U:=hf.continuousAt.eventually (hU.mem_nhds (by rw [hf0];exact hUS hζ))
  filter_upwards [hfR,hNear] with w hw hwu
  change B.F (f w)=G w
  rw [←hEq _ hwu,hw]

theorem actual_descended_contour_ray_analytic
    (A:RayContour Ca)(B:RayContour Cb){F N G:ℂ→ℂ}
    (hNc:Continuous N)(hNE:∀z,exp (N z)=G (exp z))
    (hFE:∀z,F (exp z)=exp ((Cb.v/angularDeck)*N (angularDeck*z/Ca.v)))
    (hRay:∀t≤min A.T B.T,F (Ca.ψ (realRayTime d hd a (phaseAngle A.angle) n t))=
        Cb.ψ (realRayTime d hd b (phaseAngle B.angle) n t))
    (hG:∀ζ∈sphere (0:ℂ) 1,AnalyticAt ℂ G (A.F ζ))
    {t:ℝ}(ht:t≤min A.T B.T)
    (haR:realRayTime d hd a (phaseAngle A.angle) n t∈ball x Ca.R)
    (hbR:realRayTime d hd b (phaseAngle B.angle) n t∈ball y Cb.R):
    AnalyticAt ℂ (fun w=>Cb.ψ.symm (F (Ca.ψ w))) (realRayTime d hd a (phaseAngle A.angle) n t):=by
  let l:=A.L t+(A.shift:ℂ)*angularDeck
  have hl:exp l=Ca.ψ (realRayTime d hd a (phaseAngle A.angle) n t):=by
    dsimp [l];rw [exp_add,exp_int_deck,mul_one,A.LE _ (ht.trans (min_le_left _ _))]
  have heq:quotient Ca.v l=A.F (exp (angularDeck*(t:ℂ))):=by
    dsimp [l];rw [quotient_int_add,A.circle_cal,mul_comm];rfl
  have hζ:exp (angularDeck*(t:ℂ))∈sphere (0:ℂ) 1:=mem_sphere_zero_iff_norm.2
    (by rw [norm_exp];unfold angularDeck;simp [mul_re,mul_im])
  have hG':AnalyticAt ℂ G (quotient Ca.v l):=heq.symm ▸ hG _ hζ
  have hF:=actual_reverse_quotient_analytic_at hNc hNE hFE hl hG'
  have hΨ:=Ca.ψd.analyticOnNhd isOpen_ball _ haR
  have hInv:=actual_contact_inverse_analytic Cb hbR
  have hFΨ:=hF.comp hΨ
  rw [←hRay t ht] at hInv
  exact hInv.comp (f:=F∘Ca.ψ) hFΨ

end GeneralMultibrot.ActualAKLSAnalyticContourGermDescent
