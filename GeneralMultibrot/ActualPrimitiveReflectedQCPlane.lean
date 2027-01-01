/- Whole-plane reflection of a genuine near-conformal strip pair.
The only seams are the literal integer vertical lines. They have
null planar area and finite contacts with every bounded horizontal
line. The local analytic QC and actual pointwise ratio survive
both ordinary and double-conjugate tiles. -/
module
public import GeneralMultibrot.ActualPrimitiveQCStripClosedPair
public import GeneralMultibrot.ActualPrimitiveLocallyFiniteQCSeam
public import GeneralMultibrot.ActualPrimitiveNarrowQC2Conjugation
public import Mathlib.Topology.Compactness.LocallyFinite
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ComplexConjugate
open GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.ActualPrimitiveCoverLocalQCGerms
open GeneralMultibrot.ActualPrimitiveRoundQCDescent
open GeneralMultibrot.ActualPrimitiveQCStripClosedPair
open GeneralMultibrot.ActualPrimitiveQCStripBoundaryLimits
open GeneralMultibrot.ActualPrimitiveStripTileReflection
open GeneralMultibrot.ActualPrimitiveLocallyFiniteQCSeam
open GeneralMultibrot.ActualPrimitiveNarrowQC2Conjugation
open GeneralMultibrot.BoundedCoverWidth
namespace GeneralMultibrot.ActualPrimitiveReflectedQCPlane
set_option maxHeartbeats 3500000

def reflectionSeam (h:ℝ):Set ℂ:=⋃n:ℤ,{z|z.re=(n:ℝ)*h}

/-- Geometry and null area of every genuine periodic reflection seam. -/
theorem actual_reflection_seam {h:ℝ}(hh:0<h):
    IsClosed (reflectionSeam h)∧volume (reflectionSeam h)=0∧
      (∀ y a b:ℝ,({x:ℝ|(⟨x,y⟩:ℂ)∈reflectionSeam h}∩Ioo a b).Finite)∧
      (∀ᵐ x:ℝ,∀a b:ℝ,({y:ℝ|(⟨x,y⟩:ℂ)∈reflectionSeam h}∩Ioo a b).Finite):=by
  let L:ℤ→Set ℂ:=fun n=>{z|z.re=(n:ℝ)*h}
  let X:Set ℝ:=range (fun n:ℤ=>(n:ℝ)*h)
  have hL:LocallyFinite L:=(tile_locallyFinite hh).subset (fun n z hz=>by
    change z.re=(n:ℝ)*h at hz
    exact ⟨hz.ge,by rw[hz];nlinarith⟩)
  have hC:IsClosed (reflectionSeam h):=hL.isClosed_iUnion fun n=>isClosed_eq continuous_re continuous_const
  have hR:reflectionSeam h=Complex.measurableEquivRealProd ⁻¹' (X×ˢ (univ:Set ℝ)):=by
    ext z;change z∈⋃n:ℤ,L n ↔ (z.re,z.im)∈X×ˢ (univ:Set ℝ)
    simp[L,X,eq_comm]
  have hX:X.Countable:=countable_range _
  have hX0:volume X=0:=hX.measure_zero volume
  have hVol:volume (reflectionSeam h)=0:=by
    rw[hR,Complex.volume_preserving_equiv_real_prod.measure_preimage
      (hX.measurableSet.prod MeasurableSet.univ).nullMeasurableSet,
      Measure.volume_eq_prod,Measure.prod_prod,hX0,zero_mul]
  refine ⟨hC,hVol,?_ ,?_⟩
  · intro y a b
    let B:Set ℂ:=Icc a b ×ℂ Icc y y
    have hB:IsCompact B:=isCompact_Icc.reProdIm isCompact_Icc
    have hf:=hL.finite_nonempty_inter_compact hB
    apply (hf.image (fun n:ℤ=>(n:ℝ)*h)).subset
    intro x hx
    obtain ⟨n,hn⟩:=mem_iUnion.1 hx.1
    have hn':x=(n:ℝ)*h:=hn
    exact ⟨n,⟨⟨x,y⟩,hn,mem_reProdIm.2 ⟨⟨hx.2.1.le,hx.2.2.le⟩,⟨le_rfl,le_rfl⟩⟩⟩,hn'.symm⟩
  · filter_upwards[measure_eq_zero_iff_ae_notMem.1 hX0] with x hx a b
    have he:{y:ℝ|(⟨x,y⟩:ℂ)∈reflectionSeam h}=∅:=by
      ext y;constructor
      · intro hy
        exfalso;apply hx
        obtain ⟨n,hn⟩:=mem_iUnion.1 hy
        exact ⟨n,hn.symm⟩
      · simp
    simp[he]

/-- Double complex conjugation preserves the true coefficient ratio
pointwise, before any reflection-seam gluing. -/
theorem actual_double_conj_ratio {T:ℂ→ℂ}{z:ℂ}
    (hT:DifferentiableAt ℝ T (conj z)) (hDz:dz T (conj z)≠0):
    let G:=fun w:ℂ=>conj (T (conj w))
    DifferentiableAt ℝ G z∧dz G z≠0∧
      ‖dzbar G z/dz G z‖=‖dzbar T (conj z)/dz T (conj z)‖:=by
  let C:ℂ→ℂ:=fun z=>conj z
  have hC:∀z:ℂ,DifferentiableAt ℝ C z:=fun z=>Complex.conjCLE.differentiableAt
  have hdz (z:ℂ):dz C z=0:=by
    unfold dz
    rw[show fderiv ℝ C z=(Complex.conjCLE:ℂ→L[ℝ]ℂ) from
      (Complex.conjCLE.hasFDerivAt (x:=z)).fderiv]
    change (1/2:ℂ)*(conj 1-I*conj I)=0
    simp[Complex.I_mul_I]
  have hdb (z:ℂ):dzbar C z=1:=by
    unfold dzbar
    rw[show fderiv ℝ C z=(Complex.conjCLE:ℂ→L[ℝ]ℂ) from
      (Complex.conjCLE.hasFDerivAt (x:=z)).fderiv]
    change (1/2:ℂ)*(conj 1+I*conj I)=1
    simp[Complex.I_mul_I]<;>ring
  have hTC:=hT.comp z (hC z)
  obtain ⟨e₁,e₂⟩:=wirtinger_comp (F:=T) (G:=C) hT (hC z)
  obtain ⟨e₃,e₄⟩:=wirtinger_comp (F:=C) (G:=T∘C) (hC _) hTC
  simp only[hdz,hdb,mul_zero,map_one,mul_one,zero_add] at e₁
  simp only[hdz,hdb,mul_one,map_zero,mul_zero,add_zero] at e₂
  simp only [Function.comp_def] at e₃ e₄
  have hGz:dz (fun w:ℂ=>conj (T (conj w))) z=conj (dz T (conj z)):=by
    simpa only[Function.comp_apply,hdz,hdb,zero_mul,one_mul,e₂,zero_add] using! e₃
  have hGb:dzbar (fun w:ℂ=>conj (T (conj w))) z=conj (dzbar T (conj z)):=by
    simpa only[Function.comp_apply,hdz,hdb,zero_mul,one_mul,e₁,zero_add] using! e₄
  exact ⟨(hC _).comp z hTC,by rw[hGz];exact (map_ne_zero (starRingEnd ℂ)).2 hDz,
    by rw[hGz,hGb];simp⟩

theorem actual_double_conj_germ {T:ℂ→ℂ}{z:ℂ}(h:HasLocalQC T (conj z)):
    HasLocalQC (fun w:ℂ=>conj (T (conj w))) z:=by
  obtain ⟨g,b,hg,hE⟩:=h
  obtain ⟨β,hβ,_⟩:=actual_QC_double_conjugation hg
  refine ⟨fun w=>conj (g (conj w)),β,hβ,?_⟩
  filter_upwards[Complex.continuous_conj.continuousAt.eventually hE] with w hw
  rw[hw]

theorem actual_QC_reflect_whole_plane {h k K:ℝ}(hh:0<h) (hk:0<k) (hK:1≤K)
    {T R:ℂ→ℂ}{e e':ℤ}
    (P:QCStripMap h k ((K-1)/(K+1)) T e)
    (Q:QCStripMap k h ((K-1)/(K+1)) R e')
    (hRT:∀z∈verticalStrip h,R (T z)=z)
    (hTR:∀z∈verticalStrip k,T (R z)=z):
    ∃H:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H β∧β.K≤K∧EqOn H T (verticalStrip h)∧
      (H 0).re=0∧H I=H 0+(e:ℂ)*I:=by
  have hκ:0≤(K-1)/(K+1):=div_nonneg (by linarith) (by positivity)
  have hκ1:(K-1)/(K+1)<1:=by rw[div_lt_iff₀ (by positivity)];linarith
  obtain ⟨T',R',D,hTe,hRe,hTD,hRD⟩:=actual_QC_strip_closed_pair hh hk hκ hκ1 P Q hRT hTR
  obtain ⟨H,hTile,hHE,hHmap⟩:=actual_reflected_whole_plane hh hk D
  let S:=reflectionSeam h
  obtain ⟨hS,hS0,hX,hY⟩:=actual_reflection_seam hh
  have hLocal:∀z∉S,HasLocalQC H z∧DifferentiableAt ℝ H z∧dz H z≠0∧
      ‖dzbar H z/dz H z‖≤(K-1)/(K+1):=by
    intro z hz
    let n:=tileIndex h z
    have ht:=tileIndex_mem hh z
    have hUpper:=tileIndex_upper hh z
    have hLower:(n:ℝ)*h<z.re:=by
      apply lt_of_le_of_ne ht.1
      intro he
      exact hz (mem_iUnion.2 ⟨n,he.symm⟩)
    let U:Set ℂ:={w|(n:ℝ)*h<w.re∧w.re<((n:ℝ)+1)*h}
    have hU:IsOpen U:=(isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
    have hzU:z∈U:=⟨hLower,hUpper⟩
    have hLo:MapsTo (lower h n) U (verticalStrip h):=by
      intro w hw
      change 0 < (lower h n w).re ∧ (lower h n w).re < h
      by_cases hn:Even n
      · simp only[lower,if_pos hn,verticalStrip,mem_setOf_eq,sub_re,mul_re,intCast_re,ofReal_re,intCast_im,ofReal_im,mul_zero,sub_zero]
        constructor<;>linarith[hw.1,hw.2]
      · simp only[lower,if_neg hn,verticalStrip,mem_setOf_eq,sub_re,conj_re,mul_re,add_re,add_im,intCast_re,ofReal_re,intCast_im,ofReal_im,one_re,one_im,add_zero,mul_zero,sub_zero]
        constructor<;>linarith[hw.1,hw.2]
    have hEv:(raise k n∘T∘lower h n)=ᶠ[𝓝 z]H:=eventually_of_mem (hU.mem_nhds hzU) (fun w hw=>by
      change raise k n (T (lower h n w))=H w
      rw[hTile n w ⟨hw.1.le,hw.2.le⟩,hTe (hLo hw)])
    -- The two literal tile expressions are conjugate-affine
    -- sandwiches. Both have the same local coefficient ratio.
    by_cases hn:Even n
    · let A:ℂ→ℂ:=fun w=>w-(n:ℂ)*(h:ℂ)
      let B:ℂ→ℂ:=fun w=>w+(n:ℂ)*(k:ℂ)
      have hA:Differentiable ℂ A:=by unfold A;fun_prop
      have hB:Differentiable ℂ B:=by unfold B;fun_prop
      have hzA:A z∈verticalStrip h:=by simpa[A,lower,hn] using hLo hzU
      have hE:B∘T∘A=ᶠ[𝓝 z]H:=by simpa[A,B,lower,raise,hn,Function.comp_def] using hEv
      have hAloc:=actual_holomorphic_local_QC isOpen_univ hA.differentiableOn (mem_univ z) (by unfold A;simp)
      have hBloc:=actual_holomorphic_local_QC isOpen_univ hB.differentiableOn (mem_univ (T (A z))) (by unfold B;simp)
      have hR:=P.ratio _ hzA
      obtain ⟨g,b,hg,hgE⟩:=actual_local_QC_comp ((P.cont.continuousAt
        (GeneralMultibrot.BoundedLocalBranches.strip_open h |>.mem_nhds hzA)).comp hA.continuous.continuousAt)
        (actual_local_QC_comp hA.continuous.continuousAt hAloc (P.germs _ hzA)) hBloc
      obtain ⟨hD,hDz,hRatio⟩:=actual_pointwise_conformal_ratio (hA z) (hB _) hR.1
        (by unfold A;simp) (by unfold B;simp) hR.2.1
      have hFD:=hE.fderiv_eq (𝕜:=ℝ)
      have heDz:dz (B∘T∘A) z=dz H z:=by unfold dz;rw[hFD]
      have heDb:dzbar (B∘T∘A) z=dzbar H z:=by unfold dzbar;rw[hFD]
      exact ⟨⟨g,b,hg,hgE.trans hE⟩,hD.congr_of_eventuallyEq hE.symm,heDz▸hDz,
        by rw[←heDz,←heDb,hRatio];exact hR.2.2⟩
    · let A:ℂ→ℂ:=fun w=>((n:ℂ)+1)*(h:ℂ)-w
      let B:ℂ→ℂ:=fun w=>((n:ℂ)+1)*(k:ℂ)-w
      let M:ℂ→ℂ:=fun w=>conj (T (conj w))
      have hA:Differentiable ℂ A:=by unfold A;fun_prop
      have hB:Differentiable ℂ B:=by unfold B;fun_prop
      have hAx:conj (A z)=lower h n z:=by simp[A,lower,hn,map_sub,map_mul]
      have hzA:conj (A z)∈verticalStrip h:=hAx.symm▸hLo hzU
      have hE:B∘M∘A=ᶠ[𝓝 z]H:=by simpa[A,B,M,lower,raise,hn,Function.comp_def,map_sub,map_mul] using hEv
      have hAloc:=actual_holomorphic_local_QC isOpen_univ hA.differentiableOn (mem_univ z) (by unfold A;simp)
      have hBloc:=actual_holomorphic_local_QC isOpen_univ hB.differentiableOn (mem_univ (M (A z))) (by unfold B;simp)
      have hR:=P.ratio _ hzA
      have hMd:=actual_double_conj_ratio hR.1 hR.2.1
      have hMLoc:HasLocalQC M (A z):=actual_double_conj_germ (P.germs _ hzA)
      obtain ⟨g,b,hg,hgE⟩:=actual_local_QC_comp (hMd.1.continuousAt.comp hA.continuous.continuousAt)
        (actual_local_QC_comp hA.continuous.continuousAt hAloc hMLoc) hBloc
      obtain ⟨hD,hDz,hRatio⟩:=actual_pointwise_conformal_ratio (hA z) (hB _) hMd.1
        (by unfold A;simp) (by unfold B;simp) hMd.2.1
      have hFD:=hE.fderiv_eq (𝕜:=ℝ)
      have heDz:dz (B∘M∘A) z=dz H z:=by unfold dz;rw[hFD]
      have heDb:dzbar (B∘M∘A) z=dzbar H z:=by unfold dzbar;rw[hFD]
      exact ⟨⟨g,b,hg,hgE.trans hE⟩,hD.congr_of_eventuallyEq hE.symm,heDz▸hDz,
        by rw[←heDz,←heDb,hRatio,hMd.2.2];exact hR.2.2⟩
  have hAE:∀ᵐ z:ℂ,DifferentiableAt ℝ H z∧dz H z≠0∧
      ‖dzbar H z/dz H z‖≤(K-1)/(K+1):=
    (measure_eq_zero_iff_ae_notMem.1 hS0).mono fun z hz=>(hLocal z hz).2
  obtain ⟨β,hβ,hβK⟩:=actual_locally_finite_contact_QC_sew H.isHomeomorph hS hK hAE
    (Eventually.of_forall hX) hY (fun z hz=>(hLocal z hz).1)
  have h0:0∈closedBand h:=⟨by simp,by simpa using hh.le⟩
  have hI:I∈closedBand h:=⟨by simp,by simpa using hh.le⟩
  refine ⟨H,β,hβ,hβK,fun z hz=>(hHE ⟨hz.1.le,hz.2.le⟩).trans (hTe hz),?_,?_⟩
  · rw[hHE h0];exact D.Tlow _ h0 (by simp)
  · rw[hHE hI,hHE h0]
    simpa using hTD 0 h0 1
end GeneralMultibrot.ActualPrimitiveReflectedQCPlane
