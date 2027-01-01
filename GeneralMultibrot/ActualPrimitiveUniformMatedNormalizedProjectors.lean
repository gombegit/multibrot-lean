/- End-to-end common-parameter-ball actual moving-label principal and
normalized Tan output. The exact physical transfer/Tower is preserved.
This is not yet the moving-label product identity at fixed off-base q.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveUniformMatedFamilyExtract
public import GeneralMultibrot.ActualPrimitiveUniformMatedNormalization
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open TauCeti TauCeti.Contour NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.RigidityGlobalTransfer GeneralMultibrot.RigidityMRMT
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveUniformMatedContourFamily
open GeneralMultibrot.ActualPrimitiveUniformMatedNormalization
open GeneralMultibrot.ActualPrimitiveUniformMatedFamilyExtract
open GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
open GeneralMultibrot.ActualPrimitiveFixedReferencePrincipal
open GeneralMultibrot.ActualPrimitiveCommonBallTanNormalize
open GeneralMultibrot.ActualPrimitiveNormalizedCompactTan
open GeneralMultibrot.ActualPrimitiveBanachSlice
open scoped ComplexConjugate
namespace GeneralMultibrot.ActualPrimitiveUniformMatedNormalizedProjectors
set_option autoImplicit false
set_option maxHeartbeats 6500000

theorem actual_uniform_mated_normalized_projectors
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E]
    {d:ℕ}(hd:2≤d){a:ℕ→ℂ}{a₀:ℂ}(ha:∀j,a j∈multibrotSet d)
    (haLim:Tendsto a atTop (𝓝 a₀))
    {H:ℕ→ℂ≃ₜℂ}{H₀:ℂ≃ₜℂ}{γH:ℕ→BeltramiCoeff}
    (hHq:∀j,IsQCAnalytic (H j) (γH j))
    (hH:∀z,Joint (fun j=>⇑(H j)) H₀ z)
    (hHi:∀z,Joint (fun j=>⇑((H j).symm)) H₀.symm z)
    (hH0:H₀ 0=0)
    {h b c:ℝ}(hh:0<h)(hhb:h<b)(hbc:b≤c)(hcd:c<(d:ℝ)*h)
    (hQ:∀j,DifferentiableOn ℂ (conjugateIter d (a j) (H j))
      {z:ℂ|matedGreen d (a j) (H j) z<h})
    {K U:Set ℂ}(hK:IsCompact K)(hU:IsOpen U)(hKU:K⊆U)
    {I:ℕ→ℂ→ℂ}(hI:∀j,DifferentiableOn ℂ (I j) U)(hIinj:∀j,InjOn (I j) U)
    (hIB:∀j,(I j '' K)⊆{z:ℂ|matedGreen d (a j) (H j) z∈Icc b c})
    {R:ℝ}(hSupport:∀j z,matedGreen d (a j) (H j) z≤c→‖z‖≤R)
    {A:Set E}(hA:IsOpen A){q₀:E}(hq₀:q₀∈A)
    {Uobs:Set ℂ}(hUobs:IsOpen Uobs)(hUobsK:IsCompact (closure Uobs))(hUobs0:(0:ℂ)∈Uobs)
    (hCap:∀z∈closure Uobs,matedGreen d a₀ H₀ z<h)
    (γ:ℝ→ℂ)(hγ:ContDiff ℝ 1 γ)(hEnd:γ 0=γ (2*Real.pi))
    (hBand:∀s∈Icc 0 (2*Real.pi),matedGreen d a₀ H₀ (γ s)∈Ioo (c/(d:ℝ)) h)
    (hOff:∀s∈Icc 0 (2*Real.pi),∀z∈closure Uobs,γ s≠z)
    (hWind:∀z∈Uobs,windingNumber γ 0 (2*Real.pi) z=1)
    {W Wplus:Set ℂ}(hW:IsOpen W)(hWb:Bornology.IsBounded W)(hW0:(0:ℂ)∈W)
    (hWplus:IsOpen Wplus)(hWW:closure W⊆Wplus)(hWplusK:IsCompact (closure Wplus))
    (hWU:closure Wplus⊆Uobs)
    (hBase:DifferentiableOn ℂ (conjugateIter d a₀ H₀) Uobs)
    (hBaseJet:iteratedDeriv d (conjugateIter d a₀ H₀) 0=(d.factorial:ℂ)):
    letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
    ∀{μ:E→C(K,ℂ)},DifferentiableOn ℂ μ A→μ q₀=0→
    ∃r>0,∃Bound:ℝ,0<Bound∧∃β:(ℕ×E)→BeltramiCoeff,∃D:(ℕ×E)→ℂ≃ₜℂ,
      ball q₀ r⊆A∧
      (∀ε>0,∀ᶠ i in atTop×ˢ𝓝 q₀,∀z,dist (D i z) z<ε)∧
      Tendsto (fun i:ℕ×E=>D i (H i.1 0)) (atTop×ˢ𝓝 q₀) (𝓝 0)∧
      Tendsto (fun i:ℕ×E=>actualJetScale d
        (iteratedDeriv d (fun z=>D i (conjugateIter d (a i.1) (H i.1) ((D i).symm z)))
          (D i (H i.1 0))/(d.factorial:ℂ))) (atTop×ˢ𝓝 q₀) (𝓝 1)∧
      (∀ᶠ j in atTop,∃g:E→Tan d W,DifferentiableOn ℂ g (ball q₀ r)∧
        (∀p∈ball q₀ r,∀z∈closure W,‖fn (g p) z‖≤Bound)∧
        (∀p∈ball q₀ r,IsPrincipalSolution (β (j,p)) (D (j,p)))∧
        (∀p∈ball q₀ r,∀z∉{z:ℂ|matedGreen d (a j) (H j) z∈Icc 0 (c/(d:ℝ))∪Icc b c},(β (j,p)).μ z=0)∧
        (∀p∈ball q₀ r,DifferentiableOn ℂ ((D (j,p))∘conjugateIter d (a j) (H j)∘(D (j,p)).symm)
          ((D (j,p)) '' {z:ℂ|matedGreen d (a j) (H j) z<h}))∧
        (∀p∈ball q₀ r,∀z∈closure W,
          let F(q:E × ℂ):ℂ:=D (j,q.1) (conjugateIter d (a j) (H j) ((D (j,q.1)).symm q.2))
          let a'(q:E):ℂ:=D (j,q) (H j 0)
          let u(q:E):ℂ:=actualJetScale d (iteratedDeriv d (fun w=>F (q,w)) (a' q)/(d.factorial:ℂ))
          u p≠0∧fn (g p) z=normalizedReturn F a' u (p,z))∧
        (let K':Set ℂ:=I j '' K
         letI:CompactSpace K':=isCompact_iff_compactSpace.1
           (hK.image_of_continuousOn ((hI j).continuousOn.mono hKU))
         ∃ν:E→C(K',ℂ),DifferentiableOn ℂ ν (ball q₀ r)∧(∀q,‖ν q‖≤‖μ q‖)∧
         (∀q,∀z:K,ν q ⟨I j z,mem_image_of_mem (I j) z.2⟩=
           (deriv (I j) z/conj (deriv (I j) z))*μ q z)∧
         ∀q∈ball q₀ r,Tower (conjugateIter d (a j) (H j))
           {z:ℂ|matedGreen d (a j) (H j) z<h}
           (refRotation (conjugateIter d (a j) (H j))) (seedExt (ν q)) (β (j,q)).μ)):=by
  letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
  intro μ hμ hμ₀
  obtain ⟨r,hr,B,hB,hrA,hData⟩:=actual_uniform_mated_contour_family hd ha haLim hHq hH hHi
    hh hhb hbc hcd hQ hK hU hKU hI hIinj hIB hSupport hA hq₀
    hUobs hUobsK ⟨0,hUobs0⟩ hCap γ hγ hEnd hBand hOff hWind hμ hμ₀
  let P:=ball q₀ r
  let Cert(j:ℕ)(β:E→BeltramiCoeff)(D:E→ℂ≃ₜℂ):Prop:=
    D q₀=Homeomorph.refl ℂ∧
    AnalyticOnNhd ℂ (fun q:E × ℂ=>D q.1 (conjugateIter d (a j) (H j) ((D q.1).symm q.2))) (P×ˢUobs)∧
    (∀q∈P,∀z∈closure Uobs,matedGreen d (a j) (H j) ((D q).symm z)<h∧
          ‖D q (conjugateIter d (a j) (H j) ((D q).symm z))‖≤B)∧
    (∀q∈P,IsPrincipalSolution (β q) (D q))∧
    (∀q∈P,∀z∉{z:ℂ|matedGreen d (a j) (H j) z∈Icc 0 (c/(d:ℝ))∪Icc b c},(β q).μ z=0)∧
    (∀q∈P,DifferentiableOn ℂ ((D q)∘conjugateIter d (a j) (H j)∘(D q).symm)
      ((D q) '' {z:ℂ|matedGreen d (a j) (H j) z<h}))∧
    (let K':Set ℂ:=I j '' K
     letI:CompactSpace K':=isCompact_iff_compactSpace.1
       (hK.image_of_continuousOn ((hI j).continuousOn.mono hKU))
     ∃ν:E→C(K',ℂ),DifferentiableOn ℂ ν P∧(∀q,‖ν q‖≤‖μ q‖)∧
     (∀q,∀z:K,ν q ⟨I j z,mem_image_of_mem (I j) z.2⟩=
       (deriv (I j) z/conj (deriv (I j) z))*μ q z)∧
     ∀q∈P,Tower (conjugateIter d (a j) (H j))
       {z:ℂ|matedGreen d (a j) (H j) z<h}
       (refRotation (conjugateIter d (a j) (H j))) (seedExt (ν q)) (β q).μ)
  have hCert:∀ᶠ j in atTop,∃β:E→BeltramiCoeff,∃D:E→ℂ≃ₜℂ,Cert j β D∧
      ∀q∈P,IsPrincipalSolution (β q) (D q)∧(β q).normInf≤‖μ q‖∧
        (∀z,R<‖z‖→(β q).μ z=0):=by
    filter_upwards[hData] with j hj
    obtain ⟨β,D,hPr,hBound,hSupp,hHol,hD₀,hJoint,hCap,hTower⟩:=hj
    exact ⟨β,D,⟨hD₀,hJoint,hCap,hPr,hSupp,hHol,hTower⟩,fun q hq=>⟨hPr q hq,hBound q hq⟩⟩
  have hp₀:ContinuousAt (fun p=>‖μ p‖) q₀:=
    ((hμ q₀ hq₀).differentiableAt (hA.mem_nhds hq₀)).continuousAt.norm
  obtain ⟨β,D,hChosen,hSmall⟩:=actual_extract_uniform_principal_family
    (ball_mem_nhds _ hr) hp₀ (by rw[hμ₀,norm_zero]) hCert
  have hJ:∀ᶠ j in atTop,AnalyticOnNhd ℂ
      (fun q:E × ℂ=>D (j,q.1) (conjugateIter d (a j) (H j) ((D (j,q.1)).symm q.2))) (P×ˢUobs):=
    hChosen.mono fun _ hh=>hh.2.1
  obtain ⟨hAL,hUL,r',hr',hr'P,hNormalized⟩:=actual_uniform_mated_normalization
    hd haLim hH hHi hH0 hSmall isOpen_ball (mem_ball_self hr)
    hUobs hUobs0 hW hWb hW0 hWplus hWW hWplusK hWU hJ hBase hBaseJet
  refine ⟨r',hr',2*(B+1),by positivity,β,D,hr'P.trans hrA,hSmall,hAL,hUL,?_⟩
  filter_upwards[hChosen,hNormalized] with j hj hN
  obtain ⟨hA,hU,hUn,hSize,g,hg,hEq⟩:=hN
  obtain ⟨ν,hν,hνB,hνEq,hTower⟩:=hj.2.2.2.2.2.2
  have hGbound:∀p∈ball q₀ r',∀z∈closure W,‖fn (g p) z‖≤2*(B+1):=by
    intro p hp z hz
    let F(q:E × ℂ):ℂ:=D (j,q.1) (conjugateIter d (a j) (H j) ((D (j,q.1)).symm q.2))
    let a'(q:E):ℂ:=D (j,q) (H j 0)
    let u(q:E):ℂ:=actualJetScale d (iteratedDeriv d (fun w=>F (q,w)) (a' q)/(d.factorial:ℂ))
    have hs:=hSize p hp
    change ‖u p‖≤2∧‖a' p‖≤1∧∀z∈closure Wplus,a' p+(u p)⁻¹*z∈Uobs at hs
    have hzU:=hs.2.2 z (subset_closure (hWW hz))
    have hZ:‖F (p,a' p+(u p)⁻¹*z)‖≤B:=(hj.2.2.1 p (hr'P hp) _ (subset_closure hzU)).2
    rw[hEq p hp z hz]
    change ‖u p*(F (p,a' p+(u p)⁻¹*z)-a' p)‖≤2*(B+1)
    rw[norm_mul]
    have hSmall:‖F (p,a' p+(u p)⁻¹*z)-a' p‖≤B+1:=
      (norm_sub_le _ _).trans (by linarith[hZ,hs.2.1])
    exact mul_le_mul hs.1 hSmall (norm_nonneg _) (by norm_num)
  exact ⟨g,hg,hGbound,fun p hp=>hj.2.2.2.1 p (hr'P hp),
    (fun p hp=>hj.2.2.2.2.1 p (hr'P hp)),(fun p hp=>hj.2.2.2.2.2.1 p (hr'P hp)),
    fun p hp z hz=>⟨hUn p hp,hEq p hp z hz⟩,
    ν,hν.mono hr'P,hνB,hνEq,fun p hp=>hTower p (hr'P hp)⟩

end GeneralMultibrot.ActualPrimitiveUniformMatedNormalizedProjectors
