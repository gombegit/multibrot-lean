/- Actual degree-only compact frame recovery, retaining the SAME original
measured sample indexed by a cofinal tail. The limiting germ is the
given class limit on the old overlap; its extended limiting frame has
exactly the given virtual core. No compactness of normalized model
shapes or connected physical approximants is assumed. -/
module
public import GeneralMultibrot.ActualPrimitiveDegreeOnlyNearClassRoom
public import GeneralMultibrot.ActualPrimitiveDegreeOnlyTaylorFrame
public import GeneralMultibrot.ActualPrimitiveRecoveredFrameLimit
public import GeneralMultibrot.ActualPrimitiveFrameCoreFill
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveMeasuredRecoverySample
open GeneralMultibrot.ActualPrimitiveDegreeOnlyNearClassRoom
open GeneralMultibrot.ActualPrimitiveDegreeOnlyTaylorFrame
open GeneralMultibrot.ActualPrimitiveRecoveredFrameLimit
open GeneralMultibrot.ActualPrimitiveFrameCoreFill
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.FramedUnicriticalGerm
namespace GeneralMultibrot.ActualPrimitiveDegreeOnlyRecoveredFrameLimit
set_option maxHeartbeats 5000000

structure ScaledSample(d n:ℕ)(c σ Z a:ℂ)(K:Set ℂ)(lo Hi ρ r Bcrit C:ℝ) where
  b₀:ℝ
  B₀:ℝ
  ρ₀:ℝ
  r₀:ℝ
  sample:Sample d (n+1) c Z a K b₀ B₀ ρ₀ r₀
  physicalBound:sample.source.V⊆ball (0:ℂ) 8
  f:ℂ→ℂ
  g:ℂ→ℂ
  fDiff:DifferentiableOn ℂ f (ball 0 1)
  fInj:InjOn f (ball 0 1)
  fZero:f 0=0
  fLo:lo≤‖deriv f 0‖
  fHi:‖deriv f 0‖≤Hi
  gDiff:DifferentiableOn ℂ g (ball 0 1)
  gInj:InjOn g (ball 0 1)
  gZero:g 0=(scalePolynomial d n σ).eval c*Z
  gLo:lo≤‖deriv g 0‖
  gHi:‖deriv g 0‖≤Hi
  criticalBound:‖(scalePolynomial d n σ).eval c*Z‖≤Bcrit
  jet:(deriv f 0)^d=sample.ω*deriv g 0
  targetBound:∀z∈g ''ball 0 1,‖z‖≤max 1 C*Bcrit
  sourceImage:f ''ball 0 1=(fun z:ℂ=>(scalePolynomial d n σ).eval c*z) ''sample.source.E
  targetImage:g ''ball 0 1=(fun z:ℂ=>(scalePolynomial d n σ).eval c*z) ''sample.source.V
  nest:f ''ball 0 1⊆g ''closedBall 0 ρ
  core:((fun z:ℂ=>(scalePolynomial d n σ).eval c*(Z*z)) ''K)⊆f ''closedBall 0 r
  power:∀w∈ball (0:ℂ) 1,
    (scalePolynomial d n σ).eval c*(criticalIter d c)^[n+1] (f w/(scalePolynomial d n σ).eval c)=g (sample.ω*w^d)

def returnMap(d n:ℕ)(c σ:ℂ):ℂ→ℂ:=fun z=>
 (scalePolynomial d n σ).eval c*(criticalIter d c)^[n+1] (z/(scalePolynomial d n σ).eval c)

/-- Quantifiers select the recovered frame constants before every
actual normalized hybrid class limit, independent of n and K. -/
theorem actual_degree_only_recovered_frame_limit {d:ℕ}(hd:2≤d)
    {ν:ℝ}(hν:0<ν)(hWidth:CorrectedMeasuredHeightBound d ν):
    ∃lo Hi ρ r Bcrit C:ℝ,0<lo∧0<Hi∧0<ρ∧ρ<1∧0<r∧r<1∧0<Bcrit∧0<C∧
    ∀{K:Set ℂ}(hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)
      (hKn:K.Nontrivial)(hK0:0∈K)(hK1:1∈K)
      {n:ℕ→ℕ}(hp:∀j,2≤n j+1){c σ a Z:ℕ→ℂ}
      (hσ:∀j,σ j^(d-1)=(d:ℂ)^(n j))
      (hA:∀j,(scalePolynomial d (n j) (σ j)).eval (c j)≠0)
      (hZ:∀j,Z j=(criticalIter d (c j))^[n j+1] 0)(hZ0:∀j,Z j≠0)
      (D:∀j,AdmissibleSource d (n j+1) (c j))
      (hE:∀j,(D j).E=connectedComponentIn (((criticalIter d (c j))^[n j+1])⁻¹'(D j).V) 0)
      (hVb:∀j,Bornology.IsBounded (D j).V)(hVf:∀j,IsPreconnected (D j).Vᶜ)
      {N O:Set ℂ}(hN:IsOpen N)(hNc:IsPreconnected N)(hKN:K⊆N)
      (hScale:∀j,∀z∈N,Z j*z∈(D j).E)
      {g:ℂ→ℂ}(hg:ContinuousOn g N)
      (hConv:TendstoLocallyUniformlyOn
        (fun j z=>(criticalIter d (c j))^[n j+1] (Z j*z)/Z j) g atTop N)
      {y:ℂ}{J:ℂ≃ₜℂ}(hJ0:J 0=0)(hJ:J ''K=filledJuliaSet d y)
      (hConj:∀z∈K,J (g z)=criticalIter d y (J z))
      (hLink:∀j,Linked d (n j+1) (c j) (D j).E (a j))
      {G:ℂ→ℂ}(hO:IsOpen O)(hG:ContinuousOn G O)(hβ:G 0≠0)
      (hβlim:Tendsto (fun j=>(scalePolynomial d (n j) (σ j)).eval (c j)*Z j) atTop (𝓝 (G 0)))
      (hH:TendstoLocallyUniformlyOn (fun j=>returnMap d (n j) (c j) (σ j)) G atTop O)
      (hKO:((fun z:ℂ=>G 0*z) ''K)⊆O)
      (hRelation:∀z∈K,G (G 0*z)=G 0*g z),
      ∃j₀:ℕ,∃S:∀j,ScaledSample d (n (j+j₀)) (c (j+j₀)) (σ (j+j₀)) (Z (j+j₀)) (a (j+j₀)) K lo Hi ρ r Bcrit C,
      ∃l:Ultrafilter ℕ,(l:Filter ℕ)≤atTop∧∃P:ℂ→ℂ,∃L:Frame d P,
      TendstoLocallyUniformlyOn (fun j=>(S j).f) L.source.φ l (ball 0 1)∧
      TendstoLocallyUniformlyOn (fun j=>(S j).g) L.target.φ l (ball 0 1)∧
      Tendsto (fun j=>(S j).sample.ω) l (𝓝 L.ω)∧
      (deriv L.source.φ 0)^d=L.ω*deriv L.target.φ 0∧
      ((fun z:ℂ=>G 0*z) ''K)⊆L.source.φ ''closedBall (0:ℂ) r∧
      fill L=(fun z:ℂ=>G 0*z) ''K∧EqOn P G (L.U∩O):=by
  classical
  obtain ⟨b,C,hb,hC,hRoom⟩:=actual_degree_only_near_class_room hd hν hWidth
  obtain ⟨lo,Hi,ρ,r,Bcrit,hlo,hHi,hρ,hρ1,hr,hr1,hBC,hScaleFrame⟩:=
    actual_uniform_Taylor_frame_from_recovered_room hd hb hC
  refine ⟨lo,Hi,ρ,r,Bcrit,C,hlo,hHi,hρ,hρ1,hr,hr1,hBC,hC,?_⟩
  intro K hK hKc hKf hKn hK0 hK1 n hp c σ a Z hσ hA hZ hZ0 D hE hVb hVf N O hN hNc hKN hScale g hg hConv y J hJ0 hJ hConj hLink G hO hG hβ hβlim hH hKO hRelation
  have hSamples:=hRoom hK hKc hKf hKn hK0 hp D hE hVb hVf hZ hZ0 hN hNc hKN hScale hg hConv hJ0 hJ hConj hLink
  obtain ⟨j₀,hj₀⟩:=eventually_atTop.1 hSamples
  let s:ℕ→ℕ:=fun j=>j+j₀
  have hsat:Tendsto s atTop atTop:=tendsto_atTop.2 fun k=>
    (eventually_ge_atTop k).mono fun j hj=>by dsimp[s];omega
  have hS:∀j,Nonempty (ScaledSample d (n (s j)) (c (s j)) (σ (s j)) (Z (s j)) (a (s j)) K lo Hi ρ r Bcrit C):=by
    intro j
    obtain ⟨b₀,B₀,ρ₀,r₀,hb₀,hB₀,hρ₀,hρ₀1,hr₀,hr₀1,V,hV,hR,hRV,hDia⟩:=hj₀ (s j) (by dsimp[s];omega)
    obtain ⟨hf,hfi,hf0,hfL,hfH,hg,hgi,hg0,hgL,hgH,hB,hJet,hTarget,hEI,hVI,hNest,hCore,hPow⟩:=
      hScaleFrame (hσ (s j)) (hA (s j)) (hZ0 (s j)) (hZ (s j)) hK hKc hK0 hK1 hr₀1 V hR hRV hDia
    exact ⟨⟨b₀,B₀,ρ₀,r₀,V,hV,_,_,hf,hfi,hf0,hfL,hfH,hg,hgi,hg0,hgL,hgH,hB,hJet,hTarget,hEI,hVI,hNest,hCore,hPow⟩⟩
  let S j:=Classical.choice (hS j)
  let l:Ultrafilter ℕ:=Ultrafilter.of atTop
  have hl:(l:Filter ℕ)≤atTop:=Ultrafilter.of_le _
  let K' := (fun z:ℂ=>G 0*z) ''K
  let e:ℂ≃ₜℂ:=Homeomorph.mulLeft₀ (G 0) hβ
  let M(j:ℕ)(x:ℂ):ℂ:=((scalePolynomial d (n (s j)) (σ (s j))).eval (c (s j))*Z (s j))*(x/G 0)
  have hM:∀x∈K',Tendsto (fun j=>M j x) l (𝓝 x):=by
    intro x hx
    have ht:=((hβlim.comp hsat).mul_const (x/G 0)).mono_left hl
    have he:G 0*(x/G 0)=x:=by field_simp[hβ]
    simpa only[M,he] using! ht
  have hCore:∀ᶠ j in l,∀x∈K',M j x∈(S j).f ''closedBall 0 r:=by
    apply Eventually.of_forall
    intro j x hx
    obtain ⟨z,hz,rfl⟩:=hx
    have he:M j (G 0*z)=(scalePolynomial d (n (s j)) (σ (s j))).eval (c (s j))*(Z (s j)*z):=by
      dsimp[M];field_simp[hβ]
    rw[he]
    exact (S j).core (mem_image_of_mem _ hz)
  have hHS:TendstoLocallyUniformlyOn (fun j=>returnMap d (n (s j)) (c (s j)) (σ (s j))) G l O:=by
    intro V hV z hz
    obtain ⟨W,hW,hOn⟩:=hH V hV z hz
    exact ⟨W,hW,(hsat.eventually hOn).filter_mono hl⟩
  have hf:∀ᶠ j in l,DifferentiableOn ℂ (S j).f (ball 0 1)∧InjOn (S j).f (ball 0 1)∧
      ‖(S j).f 0‖≤Bcrit∧lo≤‖deriv (S j).f 0‖∧‖deriv (S j).f 0‖≤Hi:=
    Eventually.of_forall fun j=>⟨(S j).fDiff,(S j).fInj,by rw[(S j).fZero,norm_zero];exact hBC.le,(S j).fLo,(S j).fHi⟩
  have hg:∀ᶠ j in l,DifferentiableOn ℂ (S j).g (ball 0 1)∧InjOn (S j).g (ball 0 1)∧
      ‖(S j).g 0‖≤Bcrit∧lo≤‖deriv (S j).g 0‖∧‖deriv (S j).g 0‖≤Hi:=
    Eventually.of_forall fun j=>⟨(S j).gDiff,(S j).gInj,by rw[(S j).gZero];exact (S j).criticalBound,(S j).gLo,(S j).gHi⟩
  obtain ⟨P,L,hfL,hgL,hω,hJet,hKcap,hKU,hEq⟩:=actual_recovered_frame_limit l hd hlo hρ1 hr1 hf hg
    (Eventually.of_forall fun j=>(S j).nest) (Eventually.of_forall fun j=>(S j).fZero)
    (Eventually.of_forall fun j=>(S j).sample.phase) (Eventually.of_forall fun j=>(S j).jet)
    hO hG hHS (Eventually.of_forall fun j=>(S j).power) hM hCore
  let J':ℂ≃ₜℂ:=e.symm.trans J
  have hK'c:IsCompact K':=hK.image e.continuous
  have hK'co:IsPreconnected K':=hKc.image e e.continuous.continuousOn
  have hK'f:IsPreconnected K'ᶜ:=by
    have he:K'ᶜ=e '' Kᶜ:=by
      ext z;change z∉e ''K ↔ z∈e ''Kᶜ
      constructor
      · intro hz
        exact ⟨e.symm z,by intro h;exact hz ⟨e.symm z,h,e.apply_symm_apply z⟩,e.apply_symm_apply z⟩
      · rintro ⟨x,hx,rfl⟩ ⟨w,hw,he⟩
        exact hx (e.injective he ▸ hw)
    rw[he]
    exact hKf.image e e.continuous.continuousOn
  have hK'n:K'.Nontrivial:=by
    obtain ⟨z,hz,w,hw,hne⟩:=hKn
    exact ⟨e z,mem_image_of_mem _ hz,e w,mem_image_of_mem _ hw,e.injective.ne hne⟩
  have hK'0:(0:ℂ)∈K':=⟨0,hK0,by simp⟩
  have heApply(z:ℂ):e z=G 0*z:=rfl
  have he0:e 0=0:=by rw[heApply,mul_zero]
  have hJ'0:J' 0=0:=by
    change J (e.symm 0)=0
    rw[←he0,e.symm_apply_apply,hJ0,he0]
  have hJ':J' ''K'=filledJuliaSet d y:=by
    change (J∘e.symm) ''(e ''K)=_
    simpa only[image_image,Function.comp_apply,e.symm_apply_apply] using hJ
  have hC':∀z∈K',J' (P z)=criticalIter d y (J' z):=by
    rintro _ ⟨z,hz,rfl⟩
    have hmem:G 0*z∈K':=mem_image_of_mem _ hz
    rw[hEq ⟨hKU hmem,hKO hmem⟩,hRelation z hz]
    change J (e.symm (G 0*g z))=criticalIter d y (J (e.symm (G 0*z)))
    rw[←heApply (g z),←heApply z,e.symm_apply_apply,e.symm_apply_apply]
    exact hConj z hz
  have hFill:=actual_frame_hybrid_core_fill hd L hK'c hK'co hK'f hK'n hKU hK'0 hJ'0 hJ' hC'
  exact ⟨j₀,S,l,hl,P,L,hfL,hgL,hω,hJet,hKcap,hFill,hEq⟩
end GeneralMultibrot.ActualPrimitiveDegreeOnlyRecoveredFrameLimit
