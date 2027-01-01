/- Exact previously checked baseline proof with narrower direct QC/ACL imports and a distinct namespace. -/
/- Double complex conjugation of a genuine planar QC map preserves
the full analytic QC bound. This is used in reflection across the
unit circle; no holomorphicity of an orientation-reversing chart
is assumed. -/
module
public import GeneralMultibrot.ActualPrimitiveNarrowSewingCore
public import GeneralMultibrot.TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped ComplexConjugate
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.ActualAKLSLocalQCGlobal
open GeneralMultibrot.ActualPrimitiveNarrowSewingCore
namespace GeneralMultibrot.ActualPrimitiveNarrowQC2Conjugation
set_option maxHeartbeats 3000000

theorem actual_QC_double_conjugation {H:ℂ→ℂ}{b:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H b):
    ∃b':NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic (fun z=>conj (H (conj z))) b'∧b'.K≤b.K:=by
  let C:ℂ≃ₜℂ:=Complex.conjCLE.toHomeomorph
  let Hh:=hH.1.1.homeomorph H
  let G:ℂ→ℂ:=fun z=>conj (H (conj z))
  have hG:IsHomeomorph G:=(C.trans (Hh.trans C)).isHomeomorph
  have hconj:∀z:ℂ,DifferentiableAt ℝ (fun z:ℂ=>conj z) z:=
    fun z=>Complex.conjCLE.differentiableAt
  have hdz(z:ℂ):dz (fun z:ℂ=>conj z) z=0:=by
    unfold dz
    rw [show fderiv ℝ (fun z:ℂ=>conj z) z=(Complex.conjCLE:ℂ→L[ℝ]ℂ) from
      (Complex.conjCLE.hasFDerivAt (x:=z)).fderiv]
    change (1/2:ℂ)*(conj 1-I*conj I)=0
    simp [Complex.I_mul_I]
  have hdb(z:ℂ):dzbar (fun z:ℂ=>conj z) z=1:=by
    unfold dzbar
    rw [show fderiv ℝ (fun z:ℂ=>conj z) z=(Complex.conjCLE:ℂ→L[ℝ]ℂ) from
      (Complex.conjCLE.hasFDerivAt (x:=z)).fderiv]
    change (1/2:ℂ)*(conj 1+I*conj I)=1
    simp [Complex.I_mul_I] <;> ring
  have hMP:MeasurePreserving (fun z:ℂ=>conj z) volume volume:=
    Complex.conjLIE.measurePreserving
  have hHae:=hMP.quasiMeasurePreserving.ae (local_qc_ae_ratio hH b.one_le_K le_rfl)
  have hGae:∀ᵐ z:ℂ,DifferentiableAt ℝ G z∧dz G z≠0∧‖dzbar G z/dz G z‖≤(b.K-1)/(b.K+1):=by
    filter_upwards [hHae] with z hz
    have hD:(DifferentiableAt ℝ (fun w:ℂ=>H (conj w)) z):=hz.1.comp z (hconj z)
    obtain ⟨h₁,h₂⟩:=wirtinger_comp (F:=H) (G:=fun z:ℂ=>conj z) hz.1 (hconj z)
    obtain ⟨h₃,h₄⟩:=wirtinger_comp (F:=fun z:ℂ=>conj z) (G:=fun w:ℂ=>H (conj w)) (hconj _) hD
    simp only [hdz,hdb,mul_zero,map_one,mul_one,zero_add] at h₁
    simp only [hdb,hdz,mul_one,map_zero,mul_zero,add_zero] at h₂
    have hGz:dz G z=conj (dz H (conj z)):=by
      simpa only [G,hdz,hdb,zero_mul,one_mul,zero_add,h₂] using h₃
    have hGb:dzbar G z=conj (dzbar H (conj z)):=by
      simpa only [G,hdz,hdb,zero_mul,one_mul,zero_add,h₁] using h₄
    refine ⟨(hconj _).comp z hD,by rw [hGz];exact (map_ne_zero (starRingEnd ℂ)).2 hz.2.1,?_⟩
    rw [hGz,hGb]
    simpa only [norm_div,norm_conj] using hz.2.2
  have hGeom:=NoWanderingDomains.isQCGeometric_of_isQCAnalytic b.one_le_K
    (normInf_bound_of_K_le b.one_le_K le_rfl) hH
  obtain ⟨gx,gy,hX,hY,_,_⟩:=hGeom.exists_acl_memLp_sliceGradient
  have hX₀:=hX.mono (fun _ h=>h.1)
  have hY₀:=hY.mono (fun _ h=>h.1)
  have hLip:LipschitzWith 1 (fun z:ℂ=>conj z):=Complex.conjLIE.isometry.lipschitz
  have hmk(x y:ℝ):conj (⟨x,y⟩:ℂ)=⟨x,-y⟩:=by apply Complex.ext <;> simp
  apply actual_qc_of_ACL_and_ratio hG b.one_le_K hGae
  · have hRef:∀ᵐ y:ℝ,∀a b:ℝ,AbsolutelyContinuousOnInterval (fun x:ℝ=>H ⟨x,-y⟩) a b:=
      (Measure.measurePreserving_neg (volume:Measure ℝ)).quasiMeasurePreserving.ae hX₀
    filter_upwards [hRef] with y hy a b
    simpa only [G,Function.comp_def,hmk] using hLip.comp_absolutelyContinuousOnInterval (hy a b)
  · filter_upwards [hY₀] with x hx a b
    have hV:AbsolutelyContinuousOnInterval (fun t:ℝ=>H ⟨x,-t⟩) a b:=by
      simpa only [neg_one_mul,add_zero] using
        (AbsolutelyContinuousOnInterval.comp_mul_add (c:=(-1:ℝ)) (d:=0)
          (by simpa only [neg_one_mul,add_zero] using hx (-a) (-b)))
    simpa only [G,Function.comp_def,hmk] using hLip.comp_absolutelyContinuousOnInterval hV

end GeneralMultibrot.ActualPrimitiveNarrowQC2Conjugation
