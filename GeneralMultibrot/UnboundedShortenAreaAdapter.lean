/- Exact physical half-plane area adapter for true center strands.
The returned projection is everywhere regular and has the required
deck isometries; this is derived from actual critical values. -/
module
public import GeneralMultibrot.UnboundedShortenAgreement
public import GeneralMultibrot.UnboundedShortenAreaContradiction
public import GeneralMultibrot.UnboundedShortenDiskAdapter
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ComplexConjugate UpperHalfPlane ENNReal
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.UnboundedFiniteOrbitArea
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedActualPairPath GeneralMultibrot.UnboundedShortenDiskAdapter
open GeneralMultibrot.UnboundedPuncturedHalfplaneArea GeneralMultibrot.UnboundedPunctureCharts
namespace GeneralMultibrot.UnboundedShorten
variable [D:DynamicsDegree]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

namespace PhysicalStrand
variable {d n:ℕ}{c:ℂ}{G:MarkedPhaseFamily d n c}{τ:ℕ}{K C₀:ℝ}{i:ℕ}
variable (S:PhysicalStrand d n c G τ K C₀ i)

def HpQ (z:ℍ):ℂ:=S.Q (ycay UpperHalfPlane.I z)
def HpJ (m:ℕ)(z:ℍ):ℍ:=toHp (S.J m z)
lemma HpJ_ycay (m:ℕ)(z:ℍ):ycay UpperHalfPlane.I (S.HpJ m z)=S.J m z:=
  toHp_ycay _ (mem_ball_zero_iff.1 (S.J_mem m z))

lemma HpQ_cov (hC:IsCenter d c n):Cov (centerMarks d c)ᶜ S.HpQ:=
  cov_of_univ (centerMarks_finite hC).isClosed.isOpen_compl
    (isPathConnected_compl (centerMarks_finite hC)).isConnected.isPreconnected S.cov UpperHalfPlane.I

lemma HpQ_proj (hd:2≤d)(m:ℕ)(z:ℍ):
    (criticalIter d c)^[m*n] (S.HpQ (S.HpJ m z))=S.HpQ z:=by
  unfold HpQ
  rw [S.HpJ_ycay,S.J_proj hd]

lemma HpJ_hol (m:ℕ):Hol (UnboundedFiniteOrbitArea.up (S.HpJ m)):=by
  have hD:DifferentiableOn ℂ S.R^[m] (ball (0:ℂ) 1):=S.Rd.iterate S.Rm m
  have hJ:Hol (S.J m):=hol_ycay hD UpperHalfPlane.I
  have hHol:=hJ.post (g:=cay UpperHalfPlane.I) (fun z=>diff_cay _ (mem_ball_zero_iff.1 (S.J_mem m z)))
  have he:UnboundedFiniteOrbitArea.up (S.HpJ m)=cay UpperHalfPlane.I ∘ S.J m:=by
    funext z
    unfold UnboundedFiniteOrbitArea.up HpJ toHp
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (cay_im _ (mem_ball_zero_iff.1 (S.J_mem m z)))]
    rfl
  rwa [he]

/-- True half-plane derivative nonzero, via the actual positive
return composed with the actual base universal cover. -/
lemma HpJ_deriv_ne (hd:2≤d)(hc:IsCenter d c n)(m:ℕ)(z:ℍ):
    dh (UnboundedFiniteOrbitArea.up (S.HpJ m)) z≠0:=by
  let P:=S.HpQ
  let J:=S.HpJ m
  let f:ℂ→ℂ:=(criticalIter d c)^[m*n]
  have hP:=S.HpQ_cov hc
  have hf:Differentiable ℂ f:=(differentiable_criticalIter d c).iterate (m*n)
  have he:f∘(P∘J)=P:=funext fun z=>S.HpQ_proj hd m z
  intro h0
  have h:dh (f∘(P∘J)) z=dh P z:=by rw [he]
  rw [dh_post (hP.hol.comp (S.HpJ_hol m)) (hf (P (J z))),dh_comp hP.hol (S.HpJ_hol m),h0,mul_zero,mul_zero] at h
  exact hP.dh_ne z h.symm

/-- If two points have identical physical projection after the actual
inverse return, there is a real base-cover isometry taking one to
the other, and it preserves their returned projection everywhere. -/
lemma HpJ_deck (hd:2≤d)(hc:IsCenter d c n)(m:ℕ){z z':ℍ}
    (he:S.HpQ (S.HpJ m z)=S.HpQ (S.HpJ m z')):
    ∃g:ℍ→ℍ,g z=z'∧(∀w,S.HpQ (S.HpJ m (g w))=S.HpQ (S.HpJ m w))∧
      ∀v w,dist (g v) (g w)=dist v w:=by
  let P:=S.HpQ
  let J:=S.HpJ m
  have hP:=S.HpQ_cov hc
  have hEq:P z'=P z:=by
    change S.HpQ z'=S.HpQ z
    rw [←S.HpQ_proj hd m z',←S.HpQ_proj hd m z,he]
  obtain ⟨g,_,hg,_,hgP,_,hgz,_,_,hgi,_⟩:=hP.exists_iso hP hEq
  let f:ℂ→ℂ:=(criticalIter d c)^[m*n]
  let F:ℍ→ℂ:=fun w=>P (J (g w))
  let G':ℍ→ℂ:=fun w=>P (J w)
  have hF:Continuous F:=((hP.hol.comp (S.HpJ_hol m)).continuous).comp hg.upc
  have hG:Continuous G':=(hP.hol.comp (S.HpJ_hol m)).continuous
  have hFproj:∀w,f (F w)=P w:=by
    intro w;change (criticalIter d c)^[m*n] (S.HpQ (S.HpJ m (g w)))=S.HpQ w
    rw [S.HpQ_proj hd m,hgP]
  have hGproj:∀w,f (G' w)=P w:=fun w=>S.HpQ_proj hd m w
  have hLoc:∀w:ℍ,∃V,IsOpen V∧F w∈V∧InjOn f V:=by
    intro w
    have hdF:Differentiable ℂ f:=(differentiable_criticalIter d c).iterate (m*n)
    have hNe:deriv f (F w)≠0:=by
      apply GeneralMultibrot.LittleCycleDynamics.iterate_deriv_ne_zero hd c (m*n)
      rw [show (criticalIter d c)^[m*n] (F w)=P w from hFproj w]
      rintro ⟨l,hl,he⟩
      exact hP.maps w ⟨l,he⟩
    have hs:HasStrictDerivAt f (deriv f (F w)) (F w):=(hdF.analyticAt (F w)).hasStrictDerivAt
    obtain ⟨V,hV,hVo,hw⟩:=_root_.eventually_nhds_iff.mp (hs.hasStrictFDerivAt_equiv hNe).eventually_left_inverse
    exact ⟨V,hVo,hw,fun u hu v hv hev=>by rw [←hV u hu,←hV v hv,hev]⟩
  have h0:F z=G' z:=by dsimp [F,G'];rw [hgz];exact he.symm
  have hAll:=lift_eq (S:=univ) (q:=f) isPreconnected_univ hF.continuousOn hG.continuousOn
    (fun w _=>hLoc w) (fun w _=>(hFproj w).trans (hGproj w).symm) (mem_univ z) h0
  exact ⟨g,hgz,fun w=>hAll w (mem_univ w),hgi⟩

end PhysicalStrand
end GeneralMultibrot.UnboundedShorten
